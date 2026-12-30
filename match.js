// Answer matching for the map puzzle engine. About no city: every answer comes from the puzzle data. No libraries; loads in the page and in Node.
(function (root) {
  var FILLER = ['a', 'an', 'the', 'this', 'that', 'these', 'those', 'is', 'are', 'its', 'it', 'thats', 'theyre', 'they', 'i', 'think', 'maybe', 'guess', 'probably', 'im', 'sure', 'my', 'looks', 'like', 'please', 'um', 'uh', 'hmm', 'ok', 'okay', 'so', 'be', 'would', 'could', 'must', 'might'];
  var DIGITS = { zero: 0, oh: 0, one: 1, two: 2, three: 3, four: 4, five: 5, six: 6, seven: 7, eight: 8, nine: 9 };

  function tokens(s) {
    s = String(s == null ? '' : s).toLowerCase().normalize('NFD').replace(/[̀-ͯ]/g, '');
    s = s.replace(/\b(?:[a-z]\.){2,}/g, function (m) { return m.replace(/\./g, ''); });
    s = s.replace(/&/g, ' and ').replace(/[’‘`']/g, '').replace(/[^a-z0-9]+/g, ' ').trim();
    return s ? s.split(' ') : [];
  }
  // "four oh five" and "four hundred and five" become 405; a lone digit word becomes a digit
  function numbers(t) {
    var out = [], i = 0;
    while (i < t.length) {
      var w = t[i];
      if (DIGITS.hasOwnProperty(w)) {
        if (t[i + 1] === 'hundred' && DIGITS[w] > 0) {
          var j = i + 2; if (t[j] === 'and') j++;
          if (DIGITS.hasOwnProperty(t[j]) && DIGITS[t[j]] > 0) { out.push(String(DIGITS[w]) + '0' + String(DIGITS[t[j]])); i = j + 1; continue; }
        }
        var run = '', k = i;
        while (k < t.length && DIGITS.hasOwnProperty(t[k])) { run += DIGITS[t[k]]; k++; }
        out.push(run); i = k; continue;
      }
      out.push(w); i++;
    }
    return out;
  }
  // keep: one-letter filler words ("a", "i") that are part of an accepted answer, such as the A train
  function clean(s, keep) { return numbers(tokens(s)).filter(function (w) { return FILLER.indexOf(w) < 0 || (keep && keep.indexOf(w) >= 0); }); }
  function keepOf(alias) { return numbers(tokens(alias)).filter(function (w) { return w.length === 1 && FILLER.indexOf(w) >= 0; }); }
  function exact(text, alias) { return numbers(tokens(text)).join(' ') === numbers(tokens(alias)).join(' '); }

  // Damerau-Levenshtein: a swap of two neighbours counts as one mistake
  function dist(a, b) {
    var la = a.length, lb = b.length, d = [], i, j;
    for (i = 0; i <= la; i++) d[i] = [i];
    for (j = 0; j <= lb; j++) d[0][j] = j;
    for (i = 1; i <= la; i++) for (j = 1; j <= lb; j++) {
      var c = a[i - 1] === b[j - 1] ? 0 : 1;
      d[i][j] = Math.min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + c);
      if (i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) d[i][j] = Math.min(d[i][j], d[i - 2][j - 2] + 1);
    }
    return d[la][lb];
  }
  function allowed(aj) {
    if (/[0-9]/.test(aj)) return 0;            // anything with a number must be exact
    if (aj.length < 6) return 0;
    return aj.length >= 12 ? 2 : 1;
  }

  // single-character words ("e" in "e line") must match exactly: a typo allowance must never swallow them
  function sameSingles(g, a) {
    function singles(t) { return t.filter(function (w) { return w.length === 1; }).sort().join(','); }
    return singles(g) === singles(a);
  }

  // Why a guess is not worth a try. Returns a message, or '' when it is fine.
  function validate(text, spec) {
    var raw = String(text == null ? '' : text).trim();
    if (!raw) return 'Type a guess first.';
    // an accepted answer, word for word, is always fine, even one letter or one number
    if (spec && spec.aliases && spec.aliases.some(function (a) { return exact(raw, a); })) return '';
    if (raw.length > 80) return 'Keep it short. A few words is plenty.';
    var s = tokens(raw).join('');
    if (!s) return 'That does not look like an answer.';
    // on a train puzzle, where the answer is one letter, every letter is a real guess and costs one: otherwise the refusals give the answer away
    if (/^[a-z]$/.test(s) && !(spec && spec.aliases && spec.aliases.some(function (a) { return /^[a-z]$/.test(clean(a).join('')); }))) return 'One letter is not enough. Try a word or two.';
    if (/(.)\1{3,}/.test(s)) return 'That does not look like an answer.';
    var letters = s.replace(/[0-9]/g, '');
    if (letters.length >= 5 && !/[aeiouy]/.test(letters)) return 'That does not look like an answer.';
    if (letters.length >= 6 && (/^[asdfghjkl]+$/.test(letters) || /^[zxcvbnm]+$/.test(letters))) return 'That does not look like an answer.';
    return '';
  }

  // spec: { aliases: [...], noise: [...] }. True when the guess is one of the accepted answers.
  function matches(text, spec) {
    var noise = (spec.noise || []).map(function (w) { return tokens(w).join(''); });
    for (var n = 0; n < spec.aliases.length; n++) {
      if (exact(text, spec.aliases[n])) return true;           // the accepted answer, exactly: always passes
      var keep = keepOf(spec.aliases[n]);
      var g = clean(text, keep), gj = g.join('');
      var a = clean(spec.aliases[n], keep); if (!a.length || !g.length) continue;
      var aj = a.join('');
      if (gj === aj) return true;
      // typos, but never in the first letter, and never in the one letter or digit that makes the answer what it is
      if (gj[0] === aj[0] && dist(gj, aj) <= allowed(aj) && sameSingles(g, a)) return true;
      // the accepted words appear in a row, and everything else said is just filler words
      if (a.length === 1 && keep.length) continue;   // a lone "a" or "i" is never found inside other words
      for (var i = 0; i + a.length <= g.length; i++) {
        var hit = true;
        for (var k = 0; k < a.length; k++) if (g[i + k] !== a[k]) { hit = false; break; }
        if (!hit) continue;
        var rest = g.slice(0, i).concat(g.slice(i + a.length));
        if (rest.every(function (w) { return noise.indexOf(w) >= 0; })) return true;
      }
    }
    return false;
  }

  // The "right track" message that fits a wrong guess, or ''
  function partial(text, list) {
    var joined = ' ' + clean(text).join(' ') + ' ';
    for (var i = 0; i < (list || []).length; i++) {
      for (var k = 0; k < list[i].words.length; k++) {
        var w = clean(list[i].words[k]).join(' ');
        if (w && joined.indexOf(' ' + w + ' ') >= 0) return list[i].say;
      }
    }
    return '';
  }

  var api = { validate: validate, matches: matches, partial: partial, clean: clean, dist: dist };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.PuzzleMatch = api;
})(typeof self !== 'undefined' ? self : this);
