// Where scores and players are kept. The page only talks to this file: load, save, list players.
// Today everything stays in this browser (localStorage), under the game's own key. To share scores between homes
// later, only this file has to change. Names typed by players are stored here and nowhere else.
(function (root) {
  var key = 'game', mem = null;
  function blank() { return { v: 2, players: [], nextId: 1, active: null, last: 1, seq: 0, p: {}, themes: {}, themeMiss: {} }; }
  var api = {
    init: function (k) { key = String(k || 'game') + ':save'; },
    // the saved state, or a fresh one
    load: function () {
      try {
        var s = JSON.parse(localStorage.getItem(key));
        if (s && s.v === 2 && Array.isArray(s.players)) return s;
      } catch (e) {}
      return mem || blank();
    },
    save: function (state) { mem = state; try { localStorage.setItem(key, JSON.stringify(state)); } catch (e) {} },
    // [{id, name}] in turn order
    listPlayers: function (state) { return state.players.map(function (p) { return { id: p.id, name: p.name }; }); },
    // one player's record for one puzzle (made when first asked for)
    rec: function (state, pid, puzzleId) {
      var byP = state.p[puzzleId] || (state.p[puzzleId] = {});
      return byP[pid] || (byP[pid] = { g: [], done: false, won: false, at: 0 });
    },
    peek: function (state, pid, puzzleId) { return state.p[puzzleId] && state.p[puzzleId][pid] || null; },
    addPlayer: function (state, name) { var id = 'p' + state.nextId++; state.players.push({ id: id, name: name }); return id; },
    removePlayer: function (state, pid) {
      state.players = state.players.filter(function (p) { return p.id !== pid; });
      Object.keys(state.p).forEach(function (k) { delete state.p[k][pid]; });
      delete state.themes[pid]; delete state.themeMiss[pid];
      if (state.ratings) delete state.ratings[pid];
    },
    // one player's rating of the game: { stars: 0 to 5, note: '' }. Saves from before ratings existed simply have none.
    rating: function (state, pid) { var r = state.ratings && state.ratings[pid]; return { stars: r && r.stars || 0, note: r && r.note || '' }; },
    rate: function (state, pid, stars, note) { (state.ratings = state.ratings || {})[pid] = { stars: stars, note: note }; },
    blank: blank
  };
  root.Scores = api;
})(typeof self !== 'undefined' ? self : this);
