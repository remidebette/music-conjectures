// Explicit pairs of chords with the same shared-note web on note clocks past 31 notes, for the
// forbidden divisors of MusicConjectures/Chords/BCINoteClocks.lean (p², 9 p).
//
// Usage:
//   node scripts/bci_families.js iso N A B        chords as 0,1,4: the renaming of transpositions
//                                                  of an isomorphism of webs, or "false"
//   node scripts/bci_families.js sub N D K        every chord made of the multiples of N / D (a
//                                                  sub-clock of D notes) and K more notes, one per
//                                                  affine class: the pairs with one web
// Same method as scripts/bci_note_clocks.js (refinement and individualisation), on arrays.
'use strict';
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const mod = (x, n) => ((x % n) + n) % n;

function haar(n, A) {
  const adj = [];
  for (let v = 0; v < 2 * n; v++) adj.push([]);
  for (let g = 0; g < n; g++) for (const a of A) { const s = (g + a) % n; adj[g].push(n + s); adj[n + s].push(g); }
  return adj;
}
function refine(ga, gb, ca, cb) {
  const V = ga.length;
  for (;;) {
    const sig = (g, col, x) => col[x] + ':' + g[x].map((y) => col[y]).sort((p, q) => p - q).join(',');
    const sa = [], sb = [];
    for (let x = 0; x < V; x++) { sa.push(sig(ga, ca, x)); sb.push(sig(gb, cb, x)); }
    const keys = [...new Set(sa.concat(sb))].sort();
    const id = new Map(keys.map((k, i) => [k, i]));
    const ha = new Array(keys.length).fill(0), hb = new Array(keys.length).fill(0);
    const before = new Set(ca).size;
    for (let x = 0; x < V; x++) { ca[x] = id.get(sa[x]); cb[x] = id.get(sb[x]); ha[ca[x]]++; hb[cb[x]]++; }
    for (let i = 0; i < keys.length; i++) if (ha[i] !== hb[i]) return false;
    if (keys.length === before) return true;
  }
}
function search(ga, gb, ca, cb, budget) {
  if (budget.left-- <= 0) return null;
  const V = ga.length, size = new Map();
  for (const x of ca) size.set(x, (size.get(x) || 0) + 1);
  let cell = -1, best = Infinity;
  for (const [col, s] of size) if (s > 1 && (s < best || (s === best && col < cell))) { best = s; cell = col; }
  if (cell < 0) {
    const pos = new Map();
    for (let y = 0; y < V; y++) pos.set(cb[y], y);
    const f = ca.map((col) => pos.get(col));
    for (let x = 0; x < V; x++) {
      const img = new Set(ga[x].map((y) => f[y]));
      if (img.size !== gb[f[x]].length || gb[f[x]].some((y) => !img.has(y))) return false;
    }
    budget.map = f;
    return true;
  }
  const x = ca.indexOf(cell), fresh = Math.max(...ca, ...cb) + 1;
  for (let y = 0; y < V; y++) {
    if (cb[y] !== cell) continue;
    const na = ca.slice(), nb = cb.slice();
    na[x] = fresh; nb[y] = fresh;
    if (!refine(ga, gb, na, nb)) continue;
    const r = search(ga, gb, na, nb, budget);
    if (r !== false) return r;
  }
  return false;
}
function isomorphic(n, A, B) {
  if (A.length !== B.length) return { r: false };
  const ga = haar(n, A), gb = haar(n, B), ca = [], cb = [];
  for (let x = 0; x < 2 * n; x++) { ca.push(x < n ? 0 : 1); cb.push(x < n ? 0 : 1); }
  ca[0] = 2; cb[0] = 2;
  if (!refine(ga, gb, ca, cb)) return { r: false };
  const budget = { left: 1e6 };
  const r = search(ga, gb, ca, cb, budget);
  return { r, map: budget.map };
}
const units = (n) => { const u = []; for (let i = 1; i < n; i++) if (gcd(i, n) === 1) u.push(i); return u; };
const less = (v, w) => { for (let i = 0; i < v.length; i++) if (v[i] !== w[i]) return v[i] < w[i]; return false; };
function canon(n, A, U) {
  let best = null;
  for (const u of U) for (const a of A) {
    const v = A.map((x) => mod(u * (x - a), n)).sort((p, q) => p - q);
    if (!best || less(v, best)) best = v;
  }
  return best;
}
const affine = (n, A, B) => canon(n, A, units(n)).join() === canon(n, B, units(n)).join();
module.exports = { isomorphic, affine, canon, units };

if (require.main === module) {
  const [cmd, N, x, y] = process.argv.slice(2);
  const n = Number(N);
  const parse = (t) => t.split(',').map(Number);
  if (cmd === 'iso') {
    const A = parse(x), B = parse(y), { r, map } = isomorphic(n, A, B);
    console.log('affine:', affine(n, A, B));
    console.log(r ? map.slice(0, n).join(' ') : String(r));
  } else if (cmd === 'sub') {
    const d = Number(x), k = Number(y), step = n / d, U = units(n);
    const H = []; for (let i = 0; i < d; i++) H.push(i * step);
    const seen = new Map();
    const rest = []; for (let i = 1; i < n; i++) if (i % step) rest.push(i);
    const rec = (start, chosen) => {
      if (chosen.length === k) {
        const C = canon(n, H.concat(chosen), U), key = C.join();
        if (!seen.has(key)) seen.set(key, C);
        return;
      }
      for (let i = start; i < rest.length; i++) rec(i + 1, chosen.concat([rest[i]]));
    };
    rec(0, []);
    const cls = [...seen.values()], groups = [];
    for (const C of cls) {
      let placed = false;
      for (const g of groups) if (isomorphic(n, g[0], C).r) { g.push(C); placed = true; break; }
      if (!placed) groups.push([C]);
    }
    console.log(`n=${n} sub-clock of ${d} notes + ${k}: ${cls.length} classes, ${groups.length} webs`);
    for (const g of groups) if (g.length > 1) console.log('  ' + g.map((C) => '{' + C.join(',') + '}').join(' ~ '));
  }
}
