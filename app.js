// Map puzzle engine with family play. Nothing in this file is about one city: the name, colors, map box,
// credit and puzzles all come from city.json and puzzles.json, and the map from base.bin.
(function () {
  'use strict';
  var $ = function (id) { return document.getElementById(id); };
  var city, data, base, saved, cur = 1, box, COS, N = 0, passing = false, pendingPid = null;
  var cv = $('map'), ctx = cv.getContext('2d');
  var marksBox = null;
  var view = { cx: 0, cy: 0, s: 1 }, vw = 0, vh = 0, dpr = 1, minS = 1, maxS = 120000, dirty = true;
  var userMoved = false;
  var COL = { water: '#8db3d4', paper: '#ece6dc', edge: '#cfc4b4', land: '#f6f0e4', local: '#e3dac9', tert: '#d9cdb8', prim: '#cbb99d', moto: '#b49c7c', ruby: '#e0452b', emerald: '#0b7a5c', ink: '#1c2541' };
  var MAX_PLAYERS = 6, MAKER = 'Elle', V = '?v=4';
  var SET = 12;   // the puzzles come in sets of 12, each graded like its own test

  // ---------- players and saved progress (all of it lives behind scores.js) ----------
  function store() { Scores.save(saved); }
  function players() { return Scores.listPlayers(saved); }
  function multi() { return saved.players.length > 1; }
  function nameOf(pid) { var p = saved.players.filter(function (x) { return x.id === pid; })[0]; return p ? p.name : ''; }
  function rec(pid, id) { return Scores.rec(saved, pid, id); }
  function puz(id) { return data.puzzles[id - 1]; }
  function weekOf(p) { return data.weeks[p.week - 1]; }
  function themeDone(pid, wk) { return !!(saved.themes[pid] && saved.themes[pid][wk]); }
  // whose turn it is on a puzzle: someone halfway through first, then the first who has not finished, or nobody
  function whoseTurn(id) {
    var ps = saved.players, i, r;
    for (i = 0; i < ps.length; i++) { r = Scores.peek(saved, ps[i].id, id); if (r && r.g.length && !r.done) return ps[i].id; }
    for (i = 0; i < ps.length; i++) { r = Scores.peek(saved, ps[i].id, id); if (!r || !r.done) return ps[i].id; }
    return null;
  }
  function points(r) { return r && r.done && r.won ? 4 - r.g.length : 0; }
  // a test-style grade: points earned out of 3 for every puzzle this player has finished
  var PASS = 65, GRADES = [[90, 'A'], [80, 'B'], [70, 'C'], [PASS, 'D'], [0, 'F']];
  function setOf(id) { return Math.ceil(id / SET); }
  function setCount() { return Math.ceil(N / SET); }
  function setIds(set) { var a = []; for (var i = (set - 1) * SET + 1; i <= Math.min(N, set * SET); i++) a.push(i); return a; }
  // the next puzzle of a set that somebody still has to play, looking after puzzle `from` first; null when the set is finished
  function nextOpen(set, from) {
    var open = setIds(set).filter(function (i) { return whoseTurn(i) !== null; });
    return open.filter(function (i) { return i > (from || 0); })[0] || open[0] || null;
  }
  // the next set with something left to play, after this one first; null when all of them are finished
  function nextSet(set) {
    for (var k = 1; k <= setCount(); k++) { var s = (set - 1 + k) % setCount() + 1; if (nextOpen(s)) return s; }
    return null;
  }
  // one set, or every puzzle when no set is given
  function gradeOf(pid, set) {
    var done = 0, got = 0, from = set ? (set - 1) * SET + 1 : 1, to = set ? Math.min(N, set * SET) : N, of = to - from + 1;
    for (var i = from; i <= to; i++) { var r = Scores.peek(saved, pid, i); if (r && r.done) { done++; got += points(r); } }
    var pct = done ? Math.round(100 * got / (3 * done)) : 0;
    return { done: done, got: got, max: 3 * done, pct: pct, of: of, all: done === of, letter: GRADES.filter(function (g) { return pct >= g[0]; })[0][1] };
  }

  // ---------- base map ----------
  function parseBase(buf) {
    var dv = new DataView(buf), o = 4, n = dv.getUint8(o++), layers = {};
    for (var i = 0; i < n; i++) {
      var nl = dv.getUint8(o++), name = '';
      for (var k = 0; k < nl; k++) name += String.fromCharCode(dv.getUint8(o++));
      var size = dv.getUint32(o, true); o += 4;
      layers[name] = parseWays(dv, o); o += size;
    }
    return layers;
  }
  function parseWays(dv, o) {
    var cnt = dv.getUint32(o, true); o += 4;
    var pts = [], offs = new Uint32Array(cnt + 1), bb = new Float32Array(cnt * 4), total = 0;
    var arr = [];
    for (var w = 0; w < cnt; w++) {
      var np = dv.getUint16(o, true), x = dv.getUint16(o + 2, true), y = dv.getUint16(o + 4, true); o += 6;
      offs[w] = total; var x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
      for (var j = 0; j < np; j++) {
        if (j) { x += dv.getInt16(o, true); y += dv.getInt16(o + 2, true); o += 4; }
        var X = x * 1e-4 * COS, Y = (box.n - box.s) - y * 1e-4;
        arr.push(X, Y); total++;
        if (X < x0) x0 = X; if (X > x1) x1 = X; if (Y < y0) y0 = Y; if (Y > y1) y1 = Y;
      }
      bb[w * 4] = x0; bb[w * 4 + 1] = y0; bb[w * 4 + 2] = x1; bb[w * 4 + 3] = y1;
    }
    offs[cnt] = total;
    return { n: cnt, xy: new Float32Array(arr), offs: offs, bb: bb };
  }
  function world(lon, lat) { return [(lon - box.w) * COS, box.n - lat]; }

  // ---------- sizing and view ----------
  function resize() {
    if (!box) return;
    var r = cv.getBoundingClientRect(); if (!r.width || !r.height) return;   // the other tab is open: keep the view as it is
    dpr = Math.min(window.devicePixelRatio || 1, 2.5);
    vw = Math.max(r.width, 10); vh = Math.max(r.height, 10);
    cv.width = Math.round(vw * dpr); cv.height = Math.round(vh * dpr);
    var bw = (box.e - box.w) * COS, bh = box.n - box.s;
    minS = Math.min(vw / bw, vh / bh) * 0.5;   // far enough out to see the whole saved map twice over
    if (view.s < minS) view.s = minS;
    if (!userMoved) fit(); else { clamp(); sync(); dirty = true; }
  }
  // the part of the map that is free of the zoom bar and the credit line, in canvas pixels
  function safe() {
    var r = cv.getBoundingClientRect(), b = vh - 8;
    ['zoombar', 'credit'].forEach(function (id) { var q = $(id).getBoundingClientRect(); if (q.width) b = Math.min(b, q.top - r.top - 8); });
    b = Math.max(b, vh * 0.4);
    return { l: 28, t: 28, r: vw - 28, b: b - 10 };
  }
  function clamp() {
    var bw = (box.e - box.w) * COS, bh = box.n - box.s;
    view.s = Math.min(maxS, Math.max(minS, view.s));
    var sx_ = 0.5 * Math.min(vw, vh) / view.s;   // the middle of the view may drift a little past the saved edge
    view.cx = Math.min(bw + sx_, Math.max(-sx_, view.cx));
    view.cy = Math.min(bh + sx_, Math.max(-sx_, view.cy));
  }
  function sync() { $('zoom').value = Math.round(1000 * Math.log(view.s / minS) / Math.log(maxS / minS)); }
  function zoomTo(s, ax, ay) {
    userMoved = true;
    ax = ax == null ? vw / 2 : ax; ay = ay == null ? vh / 2 : ay;
    var wx = view.cx + (ax - vw / 2) / view.s, wy = view.cy + (ay - vh / 2) / view.s;
    view.s = Math.min(maxS, Math.max(minS, s));
    view.cx = wx - (ax - vw / 2) / view.s; view.cy = wy - (ay - vh / 2) / view.s;
    clamp(); sync(); dirty = true;
  }
  function fit() {
    var p = puz(cur), x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
    function see(pt) { var w = world(pt[0], pt[1]); x0 = Math.min(x0, w[0]); x1 = Math.max(x1, w[0]); y0 = Math.min(y0, w[1]); y1 = Math.max(y1, w[1]); }
    var m = p.marks;
    m.dots.forEach(see); m.lines.forEach(function (l) { l.forEach(see); }); m.areas.forEach(function (a) { a.forEach(see); });
    var w0 = Math.max(x1 - x0, 0.09), h0 = Math.max(y1 - y0, 0.07), a = safe();
    var sc = Math.min((a.r - a.l) / w0, (a.b - a.t) / h0);
    if (sc < minS) minS = sc;
    view.s = Math.min(maxS, sc);
    var mx = (x0 + x1) / 2, my = (y0 + y1) / 2;
    view.cx = mx - ((a.l + a.r) / 2 - vw / 2) / view.s; view.cy = my - ((a.t + a.b) / 2 - vh / 2) / view.s;
    userMoved = false; clamp(); sync(); dirty = true;
    marksBox = { x0: x0, y0: y0, x1: x1, y1: y1 };
  }

  // ---------- drawing ----------
  function sx(X) { return (X - view.cx) * view.s + vw / 2; }
  function sy(Y) { return (Y - view.cy) * view.s + vh / 2; }
  function fillWays(L, color) {
    ctx.beginPath();
    for (var w = 0; w < L.n; w++) {
      var a = L.offs[w], b = L.offs[w + 1];
      for (var i = a; i < b; i++) { var X = sx(L.xy[2 * i]), Y = sy(L.xy[2 * i + 1]); if (i === a) ctx.moveTo(X, Y); else ctx.lineTo(X, Y); }
      ctx.closePath();
    }
    ctx.fillStyle = color; ctx.fill();
  }
  function strokeWays(L, color, width) {
    if (!L || !L.n) return;
    var hw = vw / 2 / view.s, hh = vh / 2 / view.s, x0 = view.cx - hw, x1 = view.cx + hw, y0 = view.cy - hh, y1 = view.cy + hh;
    ctx.beginPath();
    for (var w = 0; w < L.n; w++) {
      var q = w * 4; if (L.bb[q + 2] < x0 || L.bb[q] > x1 || L.bb[q + 3] < y0 || L.bb[q + 1] > y1) continue;
      var a = L.offs[w], b = L.offs[w + 1];
      for (var i = a; i < b; i++) { var X = sx(L.xy[2 * i]), Y = sy(L.xy[2 * i + 1]); if (i === a) ctx.moveTo(X, Y); else ctx.lineTo(X, Y); }
    }
    ctx.strokeStyle = color; ctx.lineWidth = width; ctx.lineCap = 'round'; ctx.lineJoin = 'round'; ctx.stroke();
  }
  function draw() {
    dirty = false;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.fillStyle = COL.paper; ctx.fillRect(0, 0, vw, vh);
    if (!base) return;
    var bw = (box.e - box.w) * COS, bh = box.n - box.s;
    ctx.save(); ctx.beginPath(); ctx.rect(sx(0), sy(0), bw * view.s, bh * view.s); ctx.clip();
    ctx.fillStyle = COL.water; ctx.fillRect(0, 0, vw, vh);
    fillWays(base.land, COL.land); if (base.hole.n) fillWays(base.hole, COL.water);
    var z = Math.min(2.2, 0.7 + view.s / 24000);
    if (view.s > 2600) strokeWays(base.local, COL.local, 0.7 * z);
    if (view.s > 1500) strokeWays(base.tertiary, COL.tert, 0.9 * z);
    strokeWays(base.primary, COL.prim, 1.1 * z);
    strokeWays(base.motorway, COL.moto, 1.9 * z);
    ctx.restore();
    ctx.strokeStyle = COL.edge; ctx.lineWidth = 1; ctx.strokeRect(sx(0), sy(0), bw * view.s, bh * view.s);
    if (passing) return;   // between turns the map shows no marks at all
    ctx.save(); ctx.beginPath(); ctx.rect(0, 0, vw, vh); ctx.clip(); drawMarks(); ctx.restore();
  }
  function drawMarks() {
    var p = puz(cur), r = Scores.peek(saved, saved.active, cur) || { done: false }, done = r.done, m = p.marks, col = done ? COL.emerald : COL.ruby;
    var boxes = [];
    // areas
    m.areas.forEach(function (ring) {
      var x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
      ctx.beginPath();
      ring.forEach(function (pt, i) { var w = world(pt[0], pt[1]), X = sx(w[0]), Y = sy(w[1]); if (i) ctx.lineTo(X, Y); else ctx.moveTo(X, Y); x0 = Math.min(x0, X); x1 = Math.max(x1, X); y0 = Math.min(y0, Y); y1 = Math.max(y1, Y); });
      ctx.closePath(); ctx.globalAlpha = 0.6; ctx.fillStyle = col; ctx.fill(); ctx.globalAlpha = 1; ctx.strokeStyle = col; ctx.lineWidth = 1.6; ctx.lineJoin = 'round'; ctx.stroke();
      if (x1 - x0 < 12 && y1 - y0 < 12) { // too small to see at this zoom: add a ring so it can be found
        var cxp = (x0 + x1) / 2, cyp = (y0 + y1) / 2;
        ctx.beginPath(); ctx.arc(cxp, cyp, 8, 0, 6.2832); ctx.lineWidth = 2.2; ctx.strokeStyle = col; ctx.stroke();
      }
    });
    // lines: white casing first so they read on any street
    if (m.lines.length) {
      var wd = Math.min(5, 2.6 + view.s / 30000);
      [[ '#fffaf2', wd + 3 ], [ col, wd ]].forEach(function (st) {
        ctx.beginPath();
        m.lines.forEach(function (l) { l.forEach(function (pt, i) { var w = world(pt[0], pt[1]); if (i) ctx.lineTo(sx(w[0]), sy(w[1])); else ctx.moveTo(sx(w[0]), sy(w[1])); }); });
        ctx.strokeStyle = st[0]; ctx.lineWidth = st[1]; ctx.lineCap = 'round'; ctx.lineJoin = 'round'; ctx.stroke();
      });
    }
    // dots
    var rad = m.dots.length > 40 ? 4.2 : 6;
    m.dots.forEach(function (d) {
      var w = world(d[0], d[1]), X = sx(w[0]), Y = sy(w[1]);
      if (X < -20 || Y < -20 || X > vw + 20 || Y > vh + 20) return;
      ctx.beginPath(); ctx.arc(X, Y, rad + 1.6, 0, 6.2832); ctx.fillStyle = '#fffaf2'; ctx.fill();
      ctx.beginPath(); ctx.arc(X, Y, rad, 0, 6.2832); ctx.fillStyle = col; ctx.fill();
    });
    if (!done) return;
    // labels, only after the puzzle is over. They go beside or above the marks, never on top of them.
    var fs = vw < 520 ? 10.5 : 12;
    ctx.font = '600 ' + fs + 'px "Avenir Next","Helvetica Neue",system-ui,sans-serif'; ctx.textBaseline = 'middle';
    var sf = safe(), placed = [], obst = [];
    m.dots.forEach(function (d) { var w = world(d[0], d[1]), X = sx(w[0]), Y = sy(w[1]); obst.push([X - rad - 3, Y - rad - 3, X + rad + 3, Y + rad + 3]); });
    m.areas.forEach(function (ring) {
      var x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
      ring.forEach(function (pt) { var w = world(pt[0], pt[1]), X = sx(w[0]), Y = sy(w[1]); x0 = Math.min(x0, X); x1 = Math.max(x1, X); y0 = Math.min(y0, Y); y1 = Math.max(y1, Y); });
      var pad = (x1 - x0 < 12 && y1 - y0 < 12) ? 11 : 3; obst.push([x0 - pad, y0 - pad, x1 + pad, y1 + pad]);
    });
    m.lines.forEach(function (l) {
      var px = null;
      l.forEach(function (pt) {
        var w = world(pt[0], pt[1]), X = sx(w[0]), Y = sy(w[1]);
        if (px) { var n = Math.max(1, Math.ceil(Math.hypot(X - px[0], Y - px[1]) / 5)); for (var k = 1; k <= n; k++) { var qx = px[0] + (X - px[0]) * k / n, qy = px[1] + (Y - px[1]) * k / n; obst.push([qx - 5, qy - 5, qx + 5, qy + 5]); } }
        px = [X, Y];
      });
    });
    function hit(a, b) { return a[0] < b[2] && a[2] > b[0] && a[1] < b[3] && a[3] > b[1]; }
    function ok(rc) {
      if (rc[0] < 3 || rc[2] > vw - 3 || rc[1] < 3 || rc[3] > sf.b) return false;
      var i; for (i = 0; i < placed.length; i++) if (hit(rc, placed[i])) return false;
      for (i = 0; i < obst.length; i++) if (hit(rc, obst[i])) return false;
      return true;
    }
    // try spots around an anchor box (ax0..ax1, ay0..ay1), nearest first. Returns true when the text was drawn.
    function around(text, ax0, ay0, ax1, ay1) {
      if (!text) return true;
      var tw = ctx.measureText(text).width, h = 9, cands = [], cx = (ax0 + ax1) / 2, cy = (ay0 + ay1) / 2, g;
      (vw < 520 ? [5, 14, 24, 34] : [5, 14, 30, 45, 66, 90]).forEach(function (gap) {
        cands.push([cx - tw / 2, ay0 - gap - h, gap]);                 // above
        cands.push([ax1 + gap, cy - h, gap]);                           // right
        cands.push([ax0 - gap - tw, cy - h, gap]);                      // left
        cands.push([cx - tw / 2, ay1 + gap, gap]);                      // below
        cands.push([ax1 + gap, ay0 - gap - h, gap]);                    // above right
        cands.push([ax0 - gap - tw, ay0 - gap - h, gap]);              // above left
        cands.push([ax1 + gap, ay1 + gap, gap]);                        // below right
        cands.push([ax0 - gap - tw, ay1 + gap, gap]);                  // below left
      });
      for (var i = 0; i < cands.length; i++) {
        var x = cands[i][0], y = cands[i][1], rc = [x - 3, y, x + tw + 3, y + 2 * h];
        if (!ok(rc)) continue;
        placed.push(rc);
        if (cands[i][2] > 12) { ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(Math.min(rc[2], Math.max(rc[0], cx)), Math.min(rc[3], Math.max(rc[1], cy))); ctx.lineWidth = 1; ctx.strokeStyle = 'rgba(58,29,59,.75)'; ctx.stroke(); }
        ctx.lineWidth = 4; ctx.strokeStyle = 'rgba(255,250,242,.95)'; ctx.lineJoin = 'round'; ctx.strokeText(text, x, y + h);
        ctx.fillStyle = COL.ink; ctx.fillText(text, x, y + h);
        return true;
      }
      return false;
    }
    // lines: try a few points along the line
    p.labels.forEach(function (l) {
      var text = l[2], isLine = m.lines.length > 0, found = false;
      if (isLine) {
        var lw = world(l[0], l[1]), LX = sx(lw[0]), LY = sy(lw[1]), cand = [];
        m.lines.forEach(function (ln) { ln.forEach(function (pt) { var q = world(pt[0], pt[1]), X = sx(q[0]), Y = sy(q[1]); if (X > 4 && X < vw - 4 && Y > 4 && Y < sf.b - 4) cand.push([Math.hypot(X - LX, Y - LY), X, Y]); }); });
        cand.sort(function (a, b) { return a[0] - b[0]; });
        var tries = 0, lastX = -1e9, lastY = -1e9;
        for (var ci = 0; ci < cand.length && !found && tries < 40; ci++) {
          if (Math.hypot(cand[ci][1] - lastX, cand[ci][2] - lastY) < 10) continue;
          lastX = cand[ci][1]; lastY = cand[ci][2]; tries++;
          found = around(text, cand[ci][1] - 1, cand[ci][2] - 1, cand[ci][1] + 1, cand[ci][2] + 1);
        }
      } else {
        var w = world(l[0], l[1]), X = sx(w[0]), Y = sy(w[1]);
        // areas: put it beside the whole shape that holds this point
        var best = null;
        m.areas.forEach(function (ring) {
          var x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
          ring.forEach(function (pt) { var q = world(pt[0], pt[1]), A = sx(q[0]), B = sy(q[1]); x0 = Math.min(x0, A); x1 = Math.max(x1, A); y0 = Math.min(y0, B); y1 = Math.max(y1, B); });
          if (X >= x0 - 2 && X <= x1 + 2 && Y >= y0 - 2 && Y <= y1 + 2 && (!best || (x1 - x0) * (y1 - y0) > (best[2] - best[0]) * (best[3] - best[1]))) best = [x0, y0, x1, y1];
        });
        best = best || [X, Y, X, Y]; if (best[2] - best[0] < 12 && best[3] - best[1] < 12) { var ccx = (best[0] + best[2]) / 2, ccy = (best[1] + best[3]) / 2; best = [ccx - 9, ccy - 9, ccx + 9, ccy + 9]; }
        around(text, best[0], best[1], best[2], best[3]);
      }
    });
    m.dots.forEach(function (d) { if (d[2]) { var w = world(d[0], d[1]), X = sx(w[0]), Y = sy(w[1]); if (X > 0 && X < vw && Y > 0 && Y < vh) around(d[2], X - rad, Y - rad, X + rad, Y + rad); } });
  }
  function frame() { if (dirty) draw(); requestAnimationFrame(frame); }

  // ---------- map input ----------
  var ptrs = new Map(), last = null;
  cv.addEventListener('pointerdown', function (e) {
    cv.setPointerCapture(e.pointerId); ptrs.set(e.pointerId, { x: e.offsetX, y: e.offsetY }); last = null;
  });
  cv.addEventListener('pointermove', function (e) {
    if (!ptrs.has(e.pointerId)) return;
    var prev = ptrs.get(e.pointerId), cur2 = { x: e.offsetX, y: e.offsetY };
    if (ptrs.size === 1) {
      userMoved = true; view.cx -= (cur2.x - prev.x) / view.s; view.cy -= (cur2.y - prev.y) / view.s; clamp(); dirty = true;
    } else if (ptrs.size === 2) {
      var other = null; ptrs.forEach(function (v, k) { if (k !== e.pointerId) other = v; });
      var d0 = Math.hypot(prev.x - other.x, prev.y - other.y), d1 = Math.hypot(cur2.x - other.x, cur2.y - other.y);
      if (d0 > 0 && d1 > 0) zoomTo(view.s * d1 / d0, (cur2.x + other.x) / 2, (cur2.y + other.y) / 2);
      view.cx -= ((cur2.x - prev.x) / 2) / view.s; view.cy -= ((cur2.y - prev.y) / 2) / view.s; clamp(); dirty = true;
    }
    ptrs.set(e.pointerId, cur2);
  });
  function up(e) { ptrs.delete(e.pointerId); }
  cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up); cv.addEventListener('pointerleave', function (e) { if (e.pointerType === 'mouse') up(e); });
  cv.addEventListener('wheel', function (e) { e.preventDefault(); var f = Math.exp(-e.deltaY * (e.ctrlKey ? 0.01 : 0.0016)); zoomTo(view.s * f, e.offsetX, e.offsetY); }, { passive: false });
  cv.addEventListener('dblclick', function (e) { zoomTo(view.s * 1.8, e.offsetX, e.offsetY); });
  cv.addEventListener('keydown', function (e) {
    var step = 80 / view.s, k = e.key, used = true; userMoved = true;
    if (k === 'ArrowLeft') view.cx -= step; else if (k === 'ArrowRight') view.cx += step; else if (k === 'ArrowUp') view.cy -= step; else if (k === 'ArrowDown') view.cy += step;
    else if (k === '+' || k === '=') zoomTo(view.s * 1.4); else if (k === '-' || k === '_') zoomTo(view.s / 1.4); else if (k === '0') { fit(); return; } else used = false;
    if (used) { e.preventDefault(); clamp(); dirty = true; }
  });
  $('zoom').addEventListener('input', function () { zoomTo(minS * Math.pow(maxS / minS, this.value / 1000)); });
  $('zin').addEventListener('click', function () { zoomTo(view.s * 1.5); });
  $('zout').addEventListener('click', function () { zoomTo(view.s / 1.5); });
  $('recenter').addEventListener('click', fit);

  // ---------- the puzzle screen ----------
  function norm(s) { return PuzzleMatch.clean(s).join(' '); }
  function weekLine() {
    var p = puz(cur), wk = weekOf(p);
    $('week').textContent = 'Set ' + setOf(cur) + ' · Week ' + p.week + ' · ' + p.day + ' · Theme: ' + (themeDone(saved.active, p.week) ? wk.theme : '????????');
  }
  // go to a puzzle. When it is someone else's turn, the pass screen comes first and shows nothing about the last player.
  function show(id) {
    cur = Math.min(N, Math.max(1, id)); saved.last = cur;
    var t = whoseTurn(cur);
    if (t && t !== saved.active) {
      if (multi()) { store(); openPass(t); return; }
      saved.active = t;
    }
    store(); render();
  }
  function blankScreen() {
    ['guesses', 'hints', 'famList'].forEach(function (i) { $(i).innerHTML = ''; });
    ['answer', 'blurb', 'verdict', 'names', 'famScore', 'msg', 'themeMsg', 'shareMsg', 'who', 'count', 'pct', 'grade', 'overall'].forEach(function (i) { $(i).textContent = ''; });
    $('shareBox').value = ''; $('shareBox').hidden = true; $('shareLbl').hidden = true;
    $('result').hidden = true; $('famBox').hidden = true; $('form').style.display = 'none';
  }
  function openPass(pid) {
    pendingPid = pid; passing = true; blankScreen(); dirty = true;
    $('passTitle').textContent = 'Pass it to ' + nameOf(pid);
    $('passGo').textContent = 'I am ' + nameOf(pid) + ': show my puzzle';
    $('pass').hidden = false; $('passGo').focus();
  }
  $('passGo').addEventListener('click', function () {
    saved.active = pendingPid; passing = false; $('pass').hidden = true; store(); render();
    if (!$('result').hidden) return; $('guess').focus();
  });
  function render() {
    var p = puz(cur);
    $('which').textContent = '#' + p.id + ' · ' + p.level;
    $('prev').disabled = cur <= 1; $('next').disabled = cur >= N;
    weekLine();
    $('who').hidden = !multi(); $('who').textContent = multi() ? nameOf(saved.active) + ' is playing' : '';
    $('question').textContent = p.q;
    $('msg').textContent = ''; $('themeMsg').textContent = ''; $('shareMsg').textContent = ''; $('shareBox').hidden = true; $('shareLbl').hidden = true;
    renderGuesses();
    fit();
  }
  function renderGuesses() {
    var p = puz(cur), r = rec(saved.active, cur), g = r.g;
    var ul = $('guesses'); ul.innerHTML = '';
    g.forEach(function (x) { var li = document.createElement('li'); li.className = x.ok ? 'good' : 'bad'; li.innerHTML = '<span class="mark">' + (x.ok ? '✓' : '✗') + '</span><span></span>'; li.lastChild.textContent = x.t; ul.appendChild(li); });
    var hl = $('hints'); hl.innerHTML = '';
    var misses = g.filter(function (x) { return !x.ok; });
    misses.slice(0, 2).forEach(function (x, i) {
      var li = document.createElement('li'), b = document.createElement('b'); b.textContent = 'Hint ' + (i + 1) + ': ';
      li.appendChild(b);
      var txt = i === 0 ? p.hint1 : p.hint2, part = PuzzleMatch.partial(x.t, p.partials);
      li.appendChild(document.createTextNode(txt + (part ? ' ' + part : '')));
      hl.appendChild(li);
    });
    var left = 3 - g.length;
    $('count').textContent = r.done ? '' : (g.length === 0 ? 'You have 3 guesses.' : 'Guess ' + (g.length + 1) + ' of 3. ' + left + (left === 1 ? ' guess left.' : ' guesses left.'));
    $('form').style.display = r.done ? 'none' : 'flex';
    renderGrade();
    $('result').hidden = !r.done;
    if (r.done) renderResult();
  }
  function renderGrade() {
    var set = setOf(cur), gr = gradeOf(saved.active, set), all = gradeOf(saved.active);
    $('grade').textContent = 'Set ' + set + (gr.done ? (gr.all ? ' grade: ' : ' so far: ') + gr.pct + '%' : '') + ' · ' + gr.done + ' of ' + gr.of + ' done';
    $('overall').textContent = all.done ? 'Overall: ' + all.pct + '% · ' + all.done + ' of ' + N : 'Your grade starts with your first puzzle.';
    $('btnFinal').hidden = !saved.players.some(function (p) { return gradeOf(p.id, set).all; }); $('btnFinal').textContent = 'Set ' + set + ' result';
  }
  function guessWord(n) { return n + (n === 1 ? ' guess' : ' guesses'); }
  function markNames(p) {
    var m = p.marks, out = [];
    m.dots.forEach(function (d) { if (d[2]) out.push(d[2]); });
    (p.labels || []).forEach(function (l) { if (l[2] && out.indexOf(l[2]) < 0) out.push(l[2]); });
    return out;
  }
  function renderResult() {
    var p = puz(cur), r = rec(saved.active, cur), wk = weekOf(p), n = r.g.length, t = whoseTurn(cur);
    $('verdict').textContent = r.won ? 'You got it in ' + guessWord(n) + '.' : 'Not this time.';
    $('answer').innerHTML = 'The answer: <b></b>'; $('answer').firstChild.nextSibling.textContent = p.answer;
    var pt = points(r); $('pct').textContent = 'This puzzle: ' + Math.round(100 * pt / 3) + '%, ' + pt + ' of 3 points.';
    $('blurb').textContent = p.blurb;
    var nm = markNames(p); $('names').hidden = !nm.length; $('names').textContent = nm.length ? 'On the map: ' + nm.join(', ') + '.' : '';
    if (t && multi()) $('again').textContent = 'Pass it to ' + nameOf(t);
    else $('again').textContent = nextOpen(setOf(cur), cur) ? 'Next puzzle' : 'See your set ' + setOf(cur) + ' result';
    var solved = themeDone(saved.active, p.week);
    $('themeLine').textContent = solved ? 'This week\'s theme: ' + wk.theme + '. ' + wk.say : 'This week\'s theme: ????????';
    $('themeAsk').style.display = solved ? 'none' : 'flex';
    renderFamily(t);
  }
  function renderFamily(t) {
    var box_ = $('famBox'); box_.hidden = !(multi() && !t);
    if (box_.hidden) return;
    var ul = $('famList'); ul.innerHTML = '';
    saved.players.forEach(function (pl) {
      var r = rec(pl.id, cur), li = document.createElement('li');
      li.textContent = r.won ? pl.name + ' got it in ' + guessWord(r.g.length) + '.' : pl.name + ' did not get it.';
      ul.appendChild(li);
    });
    $('famScore').textContent = familyScore();
  }
  // the running family score, said as a sentence
  function familyScore() {
    var ids = []; for (var i = 1; i <= N; i++) if (whoseTurn(i) === null) ids.push(i);
    if (!ids.length) return 'Nobody has a family score yet: it starts once everyone has played a puzzle.';
    var tot = saved.players.map(function (pl) { var s = 0; ids.forEach(function (id) { s += points(Scores.peek(saved, pl.id, id)); }); return { name: pl.name, s: s }; });
    tot.sort(function (a, b) { return b.s - a.s; });
    function pts(k) { return k + (k === 1 ? ' point' : ' points'); }
    var head = 'After ' + ids.length + (ids.length === 1 ? ' puzzle' : ' puzzles') + ' that everyone has played (3 points for a first guess, 2 for a second, 1 for a third): ';
    var lead = tot.filter(function (x) { return x.s === tot[0].s; }), s;
    if (lead.length === tot.length) s = (tot.length === 2 ? tot[0].name + ' and ' + tot[1].name + ' are' : 'everyone is') + ' tied on ' + pts(tot[0].s) + '.';
    else {
      var rest = tot.slice(lead.length).map(function (x) { return x.name + ' with ' + pts(x.s); });
      s = (lead.length === 1 ? lead[0].name + ' leads with ' + pts(lead[0].s) : lead.map(function (x) { return x.name; }).join(' and ') + ' lead together with ' + pts(lead[0].s)) + (rest.length ? ', then ' + rest.join(', ').replace(/, ([^,]*)$/, ' and $1') : '') + '.';
    }
    return head + s;
  }
  function say(el, text) { el.textContent = text; }
  $('form').addEventListener('submit', function (e) {
    e.preventDefault();
    var p = puz(cur), pid = saved.active, r = rec(pid, cur); if (r.done) return;
    var t = $('guess').value.trim(), bad = PuzzleMatch.validate(t, p);
    if (bad) { say($('msg'), bad + ' That did not cost a guess.'); return; }
    if (r.g.some(function (x) { return norm(x.t) === norm(t); })) { say($('msg'), 'You already tried that. It did not cost a guess.'); return; }
    var ok = PuzzleMatch.matches(t, p);
    r.g.push({ t: t, ok: ok }); $('guess').value = ''; say($('msg'), '');
    if (ok || r.g.length >= 3) { r.done = true; r.won = ok; r.at = ++saved.seq; }
    else say($('msg'), 'Not it.');
    store(); renderGuesses();
    if (r.done) { weekLine(); fit(); }
  });
  $('themeForm').addEventListener('submit', function (e) {
    e.preventDefault();
    var p = puz(cur), wk = weekOf(p), pid = saved.active, t = $('themeGuess').value.trim(), bad = PuzzleMatch.validate(t, { aliases: wk.aliases });
    if (bad) { say($('themeMsg'), bad); return; }
    if (PuzzleMatch.matches(t, { aliases: wk.aliases, noise: ['the', 'in', 'of', 'about', 'new', 'york', 'nyc', 'city'] })) {
      (saved.themes[pid] = saved.themes[pid] || {})[p.week] = true; store(); $('themeGuess').value = ''; say($('themeMsg'), ''); renderResult(); weekLine();
    } else {
      var tm = (saved.themeMiss[pid] = saved.themeMiss[pid] || {}); var m = (tm[p.week] = (tm[p.week] || 0) + 1); store();
      say($('themeMsg'), m >= 3 ? 'Not it. It starts with "' + wk.theme[0] + '". You can try as often as you like.' : 'Not it. You can try as often as you like.');
    }
  });
  $('again').addEventListener('click', function () {
    var t = whoseTurn(cur);
    if (t && multi()) { openPass(t); return; }
    var n = nextOpen(setOf(cur), cur);   // the next one still to play in this set, or the set's result
    if (n) show(n); else openFinal();
  });
  $('toList').addEventListener('click', function () { openList(); });
  $('prev').addEventListener('click', function () { show(cur - 1); });
  $('next').addEventListener('click', function () { show(cur + 1); });

  // ---------- share ----------
  function shareText() {
    var p = puz(cur), r = rec(saved.active, cur);
    return city.name + ' #' + p.id + ' (' + p.level + '): ' + (r.won ? 'got it in ' + r.g.length + ' of 3 guesses' : 'missed it, 3 of 3 guesses used');
  }
  function fallbackCopy(t) {
    try { var ta = document.createElement('textarea'); ta.value = t; ta.setAttribute('readonly', ''); ta.style.cssText = 'position:fixed;left:-999px;top:0;opacity:0'; document.body.appendChild(ta); ta.select(); var ok = document.execCommand('copy'); document.body.removeChild(ta); return !!ok; } catch (e) { return false; }
  }
  $('share').addEventListener('click', function () {
    var t = shareText();
    function done(ok) {
      if (ok) { say($('shareMsg'), 'Copied. Paste it anywhere you like.'); $('shareBox').hidden = true; $('shareLbl').hidden = true; }
      else { say($('shareMsg'), 'Your browser would not copy it. Copy it from the box instead.'); $('shareBox').value = t; $('shareBox').hidden = false; $('shareLbl').hidden = false; $('shareBox').focus(); $('shareBox').select(); }
    }
    if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(t).then(function () { done(true); }, function () { done(fallbackCopy(t)); });
    else done(fallbackCopy(t));
  });

  // ---------- list, stats, help, players ----------
  function openModal(title, node) { $('mtitle').textContent = title; var b = $('mbody'); b.innerHTML = ''; b.appendChild(node); $('modal').hidden = false; $('mclose').focus(); }
  function closeModal() { $('modal').hidden = true; }
  $('mclose').addEventListener('click', closeModal);
  $('modal').addEventListener('click', function (e) { if (e.target === $('modal')) closeModal(); });
  document.addEventListener('keydown', function (e) { if (e.key === 'Escape' && !$('modal').hidden) closeModal(); });
  function score(pid, id) {
    var r = Scores.peek(saved, pid, id); if (!r || !r.g.length) return ['–', ''];
    if (!r.done) return [r.g.length + '/3 so far', 'part'];
    return r.won ? [r.g.length + '/3', 'win'] : ['X/3', 'loss'];
  }
  function setLine(pid, s) {
    var g = gradeOf(pid, s);
    return 'Set ' + s + ': ' + (g.all ? g.pct + '%, ' + (g.letter === 'A' || g.letter === 'F' ? 'an ' : 'a ') + g.letter + '.' : g.done ? g.pct + '% so far, ' + g.done + ' of ' + g.of + ' done.' : 'not started yet.');
  }
  function openList(picked) {
    var d = document.createElement('div'), set = picked || setOf(cur), row = document.createElement('div'), sum = document.createElement('p');
    row.className = 'sets'; row.setAttribute('role', 'group'); row.setAttribute('aria-label', 'Pick a set');
    for (var s = 1; s <= setCount(); s++) (function (s) {
      var b = document.createElement('button'); b.className = 'ghost'; b.textContent = 'Set ' + s; b.setAttribute('aria-pressed', s === set);
      b.addEventListener('click', function () { openList(s); document.querySelector('.sets [aria-pressed=true]').focus(); }); row.appendChild(b);
    })(s);
    d.appendChild(row); sum.id = 'setSum'; sum.textContent = setLine(saved.active, set); d.appendChild(sum);
    if (multi()) { var who = document.createElement('p'); who.textContent = 'Scores for ' + nameOf(saved.active) + '.'; d.appendChild(who); }
    data.weeks.filter(function (wk) { return data.puzzles.some(function (p) { return p.week === wk.n && setOf(p.id) === set; }); }).forEach(function (wk) {
      var h = document.createElement('h3'); h.textContent = 'Week ' + wk.n + ' · Theme: ' + (themeDone(saved.active, wk.n) ? wk.theme : '????????'); d.appendChild(h);
      var ul = document.createElement('ul'); ul.className = 'plist';
      data.puzzles.filter(function (p) { return p.week === wk.n; }).forEach(function (p) {
        var li = document.createElement('li'), b = document.createElement('button'), sc = score(saved.active, p.id);
        b.innerHTML = '<span></span><span class="score ' + sc[1] + '"></span>'; b.firstChild.textContent = '#' + p.id + '  ' + p.level + ' · ' + p.day; b.lastChild.textContent = sc[0];
        b.addEventListener('click', function () { closeModal(); show(p.id); });
        li.appendChild(b); ul.appendChild(li);
      });
      d.appendChild(ul);
    });
    openModal('All ' + N + ' puzzles', d); $('modal').firstElementChild.scrollTop = 0;
  }
  function statsFor(pid) {
    var done = [], by = [0, 0, 0, 0];
    for (var i = 1; i <= N; i++) { var r = Scores.peek(saved, pid, i); if (r && r.done) done.push({ id: i, won: r.won, n: r.g.length, at: r.at || 0 }); }
    done.sort(function (a, b) { return a.at - b.at; });
    var won = done.filter(function (o) { return o.won; }).length, streak = 0, best = 0, run = 0, k;
    for (k = done.length - 1; k >= 0 && done[k].won; k--) streak++;
    done.forEach(function (o) { run = o.won ? run + 1 : 0; best = Math.max(best, run); if (o.won) by[o.n - 1]++; else by[3]++; });
    return { played: done.length, won: won, streak: streak, best: best, by: by };
  }
  function openStats() {
    var s = statsFor(saved.active), d = document.createElement('div');
    function para(t) { var p = document.createElement('p'); p.textContent = t; d.appendChild(p); }
    var who = multi() ? nameOf(saved.active) + ', you have ' : 'You have ';
    if (!s.played) para((multi() ? nameOf(saved.active) + ', you have not' : 'You have not') + ' finished a puzzle yet. Your stats show up here once you do.');
    else {
      para(who + 'finished ' + s.played + ' of ' + N + ' puzzles and solved ' + s.won + ' of them.');
      para('Solved on the first guess: ' + s.by[0] + '. On the second: ' + s.by[1] + '. On the third: ' + s.by[2] + '. Missed: ' + s.by[3] + '.');
      para('Your current streak is ' + s.streak + ' in a row and your best is ' + s.best + '.');
    }
    var gr = gradeOf(saved.active); if (gr.done) para('Your overall grade is ' + gr.pct + '%: ' + gr.got + ' of ' + gr.max + ' points.');
    for (var q = 1; q <= setCount(); q++) if (gradeOf(saved.active, q).done) para(setLine(saved.active, q));
    var th = 0; data.weeks.forEach(function (w) { if (themeDone(saved.active, w.n)) th++; });
    para('You have cracked ' + th + ' of the ' + data.weeks.length + ' weekly themes.');
    if (multi()) para(familyScore());
    openModal('Your stats', d);
  }
  // ---------- the result of a set, like a test handed back ----------
  var WARM = { A: 'Top of the class. You know this city cold.', B: 'A strong pass. You clearly get around.', C: 'A solid pass. You know your way home.', D: 'You passed. The city lets you through.', F: 'Not a pass this time, but you finished the whole set, and this city is a tough grader.' };
  function openFinal() {
    var d = document.createElement('div'), set = setOf(cur), next = nextSet(set), row = document.createElement('div');
    function add(tag, t, cls) { var e = document.createElement(tag); e.textContent = t; if (cls) e.className = cls; d.appendChild(e); }
    function button(t, cls, f) { var b = document.createElement('button'); b.className = cls; b.textContent = t; b.addEventListener('click', f); row.appendChild(b); }
    saved.players.forEach(function (pl) {
      var g = gradeOf(pl.id, set), all = gradeOf(pl.id); if (multi()) add('h3', pl.name);
      if (!g.all) { add('p', (g.done ? g.pct + '% so far, with ' : 'Not started yet, with ') + g.done + ' of ' + g.of + ' puzzles done.'); return; }
      add('p', g.pct + '% · ' + g.letter, 'bigGrade');
      add('p', (g.pct >= PASS ? 'Passed. ' : 'Not passed. ') + g.got + ' of ' + g.max + ' points. ' + (g.got === g.max ? 'A perfect score. Every answer on the first guess.' : WARM[g.letter]));
      add('p', all.all ? 'All ' + N + ' puzzles done. Your grade for the whole game is ' + all.pct + '%, ' + (all.letter === 'A' || all.letter === 'F' ? 'an ' : 'a ') + all.letter + '.' : 'Overall you are at ' + all.pct + '%, with ' + all.done + ' of ' + N + ' puzzles done.');
    });
    add('p', 'Passing is ' + PASS + '%, the same as a New York Regents exam.');
    if (next) button((gradeOf(saved.active, next).done ? 'Go on with set ' : 'Start set ') + next, 'primary', function () { closeModal(); show(nextOpen(next)); });
    button('Rate the game', next ? 'ghost' : 'primary', function () { openRate(); });
    row.className = 'row'; d.appendChild(row);
    openModal('Set ' + set + ' result', d);
  }

  // ---------- rate the game: kept in this browser, and sent only when the player sends it ----------
  function gameLink() { return location.origin + location.pathname; }
  function rateText(pid) {
    var r = Scores.rating(saved, pid), g = gradeOf(pid);
    return 'My ' + city.name + ' rating: ' + '★★★★★'.slice(0, r.stars) + '☆☆☆☆☆'.slice(r.stars) + ' (' + r.stars + ' of 5)\n' +
      (r.note.trim() ? 'Note: ' + r.note.trim() + '\n' : '') +
      (g.done ? 'My grade: ' + g.pct + '%, ' : '') + g.done + ' of ' + N + ' puzzles done\n' + gameLink();
  }
  function openRate(who) {
    var pid = who || saved.active, r = Scores.rating(saved, pid), d = document.createElement('div');
    function el(tag, t, id) { var e = document.createElement(tag); if (t) e.textContent = t; if (id) e.id = id; return e; }
    if (multi()) {
      var wl = el('label', 'Who is rating?'), sel = el('select', '', 'rateWho'); wl.htmlFor = 'rateWho';
      saved.players.forEach(function (p) { var o = el('option', p.name); o.value = p.id; sel.appendChild(o); }); sel.value = pid;
      sel.addEventListener('change', function () { openRate(sel.value); $('rateWho').focus(); });
      var wr = el('p'); wr.appendChild(wl); wr.appendChild(document.createTextNode(' ')); wr.appendChild(sel); d.appendChild(wr);
    }
    var fs = el('fieldset', '', 'stars'), lg = el('legend', 'How many stars?'), labs = [], word = el('p', '', 'starWord');
    fs.appendChild(lg);
    function paint() { labs.forEach(function (l, i) { l.classList.toggle('on', i < r.stars); }); word.textContent = r.stars ? r.stars + ' of 5 stars' : 'No stars picked yet'; }
    function keep() { Scores.rate(saved, pid, r.stars, r.note); store(); say(msg, ''); }
    [1, 2, 3, 4, 5].forEach(function (n) {
      var l = el('label'), i = el('input'), s = el('span', '★'); i.type = 'radio'; i.name = 'stars'; i.value = n; i.checked = r.stars === n;
      i.setAttribute('aria-label', n + (n === 1 ? ' star' : ' stars')); s.setAttribute('aria-hidden', 'true');
      i.addEventListener('change', function () { r.stars = n; keep(); paint(); });
      l.appendChild(i); l.appendChild(s); fs.appendChild(l); labs.push(l);
    });
    var nl = el('label', 'Add a note if you like'), nt = el('textarea', '', 'rateNote'); nl.htmlFor = 'rateNote'; nt.maxLength = 300; nt.rows = 3; nt.value = r.note;
    nt.addEventListener('input', function () { r.note = nt.value; keep(); });
    var info = el('p', 'Your rating is saved in this browser only. ' + MAKER + ' sees it only if you send it.');
    var send = el('button', 'Send to ' + MAKER, 'rateSend'), copy = el('button', 'Copy it', 'rateCopy'), row = el('div'), msg = el('p', '', 'rateMsg'), hand = el('textarea', '', 'rateHand');
    send.className = 'primary'; copy.className = 'ghost'; row.className = 'row'; msg.setAttribute('role', 'status'); msg.setAttribute('aria-live', 'polite');
    hand.readOnly = true; hand.hidden = true; hand.rows = 5; hand.setAttribute('aria-label', 'Your rating, to copy by hand');
    function ready() { if (r.stars) return true; say(msg, 'Pick your stars first.'); (fs.querySelector('input')).focus(); return false; }
    function doCopy() {
      var t = rateText(pid);
      function done(ok) {
        hand.hidden = ok;
        if (ok) say(msg, 'Copied. Now paste it in a message to ' + MAKER + '.');
        else { hand.value = t; say(msg, 'Your browser would not copy it. Copy it from the box and send it to ' + MAKER + '.'); hand.focus(); hand.select(); }
      }
      if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(t).then(function () { done(true); }, function () { done(fallbackCopy(t)); });
      else done(fallbackCopy(t));
    }
    copy.addEventListener('click', function () { if (ready()) doCopy(); });
    send.addEventListener('click', function () {
      if (!ready()) return;
      if (!navigator.share) { doCopy(); return; }
      navigator.share({ text: rateText(pid) }).then(function () { say(msg, 'Thank you. If you picked ' + MAKER + ' and sent it, it is on its way.'); },
        function (e) { if (e && e.name === 'AbortError') say(msg, 'Not sent. Your rating is still saved here.'); else doCopy(); });
    });
    row.appendChild(send); row.appendChild(copy);
    [fs, word, nl, nt, info, row, msg, hand].forEach(function (x) { d.appendChild(x); });
    paint(); openModal('Rate the game', d);
  }
  $('btnRate').addEventListener('click', function () { openRate(); });
  $('btnFinal').addEventListener('click', openFinal);

  function openHelp() {
    var d = document.createElement('div');
    ['Each puzzle is a blank map of ' + city.place + ' with some marks on it: dots, lines or areas. There are no labels. Work out what the marks have in common or what they are.',
     'Type your answer in a word or two. You get 3 guesses. A guess that is empty, one letter or gibberish does not count, and neither does repeating one (on a subway line puzzle a single letter is a real guess, so it does count).',
     'Each wrong guess gives you a hint. When you solve it or run out, the map shows labels and the answer.',
     'Your grade works like a test. A first guess earns 3 points, a second earns 2, a third earns 1 and a miss earns none. Your percentage is the points you earned out of the points you could have earned so far. Passing is ' + PASS + '%.',
     'There are ' + N + ' puzzles in ' + setCount() + ' sets of ' + SET + '. Every set gets its own grade, and there is one overall grade for everything you have finished. All the sets are open, so start anywhere.',
     'Each week in a set has three puzzles that share a theme, and you can guess the theme too.',
     'Playing with family? Add players with the Players button, up to ' + MAX_PLAYERS + '. Each player has their own 3 guesses. After each turn the screen asks you to pass it on, and nobody sees another player\'s guesses or the answer until their own turn is done.',
     'Drag to move the map. Pinch, scroll or use the slider to zoom. With a keyboard, click the map and use the arrow keys and plus and minus.',
     'Progress and names stay in this browser, including guesses in a puzzle you have not finished.'].forEach(function (t) { var p = document.createElement('p'); p.textContent = t; d.appendChild(p); });
    openModal('How to play', d);
  }
  function cleanName(s) { return String(s || '').replace(/\s+/g, ' ').trim().slice(0, 20); }
  function uniqueName(n) { var base_ = n, k = 2; while (saved.players.some(function (p) { return p.name.toLowerCase() === n.toLowerCase(); })) n = base_ + ' ' + k++; return n; }
  function openPlayers(confirmPid) {
    var d = document.createElement('div');
    var intro = document.createElement('p'); intro.textContent = saved.players.length === 1 ? 'Playing alone right now. Add a player to take turns on this screen.' : 'Players take turns in this order. Names stay in this browser.'; d.appendChild(intro);
    saved.players.forEach(function (pl) {
      var row = document.createElement('div'); row.className = 'plr';
      var nm = document.createElement('b'); nm.textContent = pl.name; row.appendChild(nm);
      if (saved.players.length > 1) { var rb = document.createElement('button'); rb.className = 'ghost'; rb.textContent = 'Remove ' + pl.name; rb.addEventListener('click', function () { openPlayers(pl.id); }); row.appendChild(rb); }
      d.appendChild(row);
      if (confirmPid === pl.id) {
        var c = document.createElement('div'); c.className = 'confirm'; c.setAttribute('role', 'alert');
        var q = document.createElement('p'); q.textContent = 'Remove ' + pl.name + '? Their guesses and scores are deleted from this browser.'; c.appendChild(q);
        var yes = document.createElement('button'); yes.className = 'primary'; yes.id = 'confirmRemove'; yes.textContent = 'Yes, remove ' + pl.name;
        var no = document.createElement('button'); no.className = 'ghost'; no.textContent = 'Keep ' + pl.name;
        yes.addEventListener('click', function () { removePlayer(pl.id); }); no.addEventListener('click', function () { openPlayers(); });
        var rw = document.createElement('div'); rw.className = 'row'; rw.appendChild(yes); rw.appendChild(no); c.appendChild(rw); d.appendChild(c);
      }
    });
    if (saved.players.length < MAX_PLAYERS) {
      var f = document.createElement('form'); f.className = 'addrow'; f.autocomplete = 'off';
      var inp = document.createElement('input'); inp.type = 'text'; inp.id = 'newName'; inp.placeholder = 'New player\'s name'; inp.maxLength = 20; inp.setAttribute('aria-label', 'New player name');
      var ab = document.createElement('button'); ab.type = 'submit'; ab.className = 'primary'; ab.textContent = 'Add player';
      f.appendChild(inp); f.appendChild(ab);
      f.addEventListener('submit', function (e) { e.preventDefault(); var n = cleanName(inp.value); if (!n) return; Scores.addPlayer(saved, uniqueName(n)); store(); openPlayers(); if (!saved.active) saved.active = saved.players[0].id; renderGuesses(); });
      d.appendChild(f);
    } else { var full = document.createElement('p'); full.textContent = 'That is the most players one screen can hold (' + MAX_PLAYERS + ').'; d.appendChild(full); }
    openModal('Players', d);
  }
  function removePlayer(pid) {
    if (saved.players.length < 2) return;
    var wasActive = saved.active === pid;
    Scores.removePlayer(saved, pid);
    if (wasActive) saved.active = saved.players[0].id;
    store(); closeModal();
    if (wasActive) { passing = false; $('pass').hidden = true; }
    show(cur);
  }
  $('btnList').addEventListener('click', function () { openList(); }); $('btnStats').addEventListener('click', openStats); $('btnHelp').addEventListener('click', openHelp);
  $('btnPlayers').addEventListener('click', function () { openPlayers(); });

  // ---------- first start: who is playing ----------
  function setupRow(val) {
    var row = document.createElement('div'); row.className = 'prow';
    var i = document.createElement('input'); i.type = 'text'; i.maxLength = 20; i.placeholder = 'Name'; i.value = val || ''; i.autocomplete = 'off'; i.setAttribute('aria-label', 'Player name');
    row.appendChild(i); $('setupRows').appendChild(row); return i;
  }
  function openSetup() {
    $('setupRows').innerHTML = ''; setupRow(''); $('setup').hidden = false; $('setupRows').firstChild.firstChild.focus();
  }
  $('setupAdd').addEventListener('click', function () { if ($('setupRows').children.length < MAX_PLAYERS) setupRow('').focus(); });
  $('setupGo').addEventListener('click', function () {
    var names = [].map.call($('setupRows').querySelectorAll('input'), function (i) { return cleanName(i.value); }).filter(Boolean);
    if (!names.length) names = [$('setupRows').children.length > 1 ? 'Player 1' : 'You'];
    saved.players = []; names.forEach(function (n) { Scores.addPlayer(saved, uniqueName(n)); });
    saved.active = saved.players[0].id; store(); $('setup').hidden = true; start();
  });

  // ---------- the two tabs ----------
  var TABS = [['tabStoop', 'stoop'], ['tabMetro', 'metro']];
  function openTab(i) {
    TABS.forEach(function (t, k) { var on = k === i, b = $(t[0]); b.setAttribute('aria-selected', on); b.tabIndex = on ? 0 : -1; $(t[1]).hidden = !on; });
    dirty = true;
  }
  TABS.forEach(function (t, i) {
    $(t[0]).addEventListener('click', function () { openTab(i); });
    $(t[0]).addEventListener('keydown', function (e) {
      var to = { ArrowRight: 1 - i, ArrowLeft: 1 - i, Home: 0, End: 1 }[e.key];
      if (to == null) return;
      e.preventDefault(); openTab(to); $(TABS[to][0]).focus();
    });
  });

  // ---------- start ----------
  function applyCity() {
    var c = city.colors || {}, root = document.documentElement.style;
    var map = { cream: '--cream', paper2: '--paper', ink: '--plum', ink2: '--plum2', mark: '--ruby', done: '--emerald', gold: '--gold', line: '--line', water: '--water', hintbg: '--hintbg' };
    Object.keys(map).forEach(function (k) { if (c[k]) root.setProperty(map[k], c[k]); });
    COL.water = c.water || COL.water; COL.paper = c.paper || COL.paper; COL.edge = c.edge || COL.edge; COL.land = c.land || COL.land; COL.local = c.local || COL.local; COL.tert = c.tert || COL.tert; COL.prim = c.prim || COL.prim; COL.moto = c.moto || COL.moto; COL.ruby = c.mark || COL.ruby; COL.emerald = c.done || COL.emerald; COL.ink = c.ink || COL.ink;
    document.title = city.name + ': a map puzzle for ' + city.place;
    $('brand').textContent = city.name; $('credit').textContent = city.credit;
    cv.setAttribute('aria-label', 'Map of ' + city.place + ' with the puzzle marks. Drag to move, scroll or pinch to zoom, arrow keys to move, plus and minus to zoom.');
    var ic = document.querySelector('link[rel=icon]'); if (ic && city.icon) ic.href = 'data:image/svg+xml,' + encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"><text y="26" font-size="26">' + city.icon + '</text></svg>');
  }
  window.addEventListener('resize', function () { resize(); });
  if (window.visualViewport) window.visualViewport.addEventListener('resize', function () { setTimeout(resize, 60); });
  new ResizeObserver(function () { resize(); }).observe($('mapwrap'));
  function start() {
    resize();
    var id = Math.min(N, Math.max(1, saved.last || 1));
    if (!saved.active || !saved.players.some(function (p) { return p.id === saved.active; })) saved.active = saved.players[0].id;
    show(id);
    if (!window.__started) { window.__started = true; requestAnimationFrame(frame); }
  }
  Promise.all([fetch('city.json' + V).then(function (r) { return r.json(); }), fetch('puzzles.json' + V).then(function (r) { return r.json(); }), fetch('base.bin' + V).then(function (r) { return r.arrayBuffer(); })]).then(function (res) {
    city = res[0]; data = res[1]; box = city.box; N = data.puzzles.length; COS = Math.cos((box.n + box.s) / 2 * Math.PI / 180);
    applyCity(); Scores.init(city.storageKey || city.id);
    saved = Scores.load();
    base = parseBase(res[2]);
    $('loading').hidden = true;
    window.__game = { show: show, view: view, state: function () { return saved; },
      // for the tests: where every mark of the open puzzle is on the screen, and the free part of the map
      marks: function () {
        var p = puz(cur), out = [];
        function add(pt) { var w = world(pt[0], pt[1]); out.push([sx(w[0]), sy(w[1])]); }
        p.marks.dots.forEach(add); p.marks.lines.forEach(function (l) { l.forEach(add); }); p.marks.areas.forEach(function (a) { a.forEach(add); });
        return out;
      }, safe: safe, passing: function () { return passing; } };
    if (!saved.players.length) { resize(); openSetup(); requestAnimationFrame(frame); window.__started = true; } else start();
  }).catch(function (e) { $('loading').textContent = 'Could not load the map: ' + e.message; });
})();
