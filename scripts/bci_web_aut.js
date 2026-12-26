// Order of the group of a web (side-preserving automorphisms of the Haar graph of a chord A
// on n notes), by orbits along a base: refinement and individualisation, as in bci_families.js.
// Usage: node scripts/bci_web_aut.js N SAMPLES [seed]   random chords; prints, per chord kind,
// how often p^2 divides |G| (case B) and how often G is bigger than its affine part.
'use strict';
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
function haar(n, A) { const adj = []; for (let v = 0; v < 2 * n; v++) adj.push([]); for (let g = 0; g < n; g++) for (const a of A) { const s = (g + a) % n; adj[g].push(n + s); adj[n + s].push(g); } return adj; }
function refine(g, ca, cb) {
  const V = g.length;
  for (;;) {
    const sig = (col, x) => col[x] + ':' + g[x].map((y) => col[y]).sort((p, q) => p - q).join(',');
    const sa = [], sb = []; for (let x = 0; x < V; x++) { sa.push(sig(ca, x)); sb.push(sig(cb, x)); }
    const keys = [...new Set(sa.concat(sb))].sort(); const id = new Map(keys.map((k, i) => [k, i]));
    const ha = new Array(keys.length).fill(0), hb = new Array(keys.length).fill(0); const before = new Set(ca).size;
    for (let x = 0; x < V; x++) { ca[x] = id.get(sa[x]); cb[x] = id.get(sb[x]); ha[ca[x]]++; hb[cb[x]]++; }
    for (let i = 0; i < keys.length; i++) if (ha[i] !== hb[i]) return false;
    if (keys.length === before) return true;
  }
}
function search(g, ca, cb, budget) {
  if (budget.left-- <= 0) throw new Error('budget');
  const V = g.length, size = new Map(); for (const x of ca) size.set(x, (size.get(x) || 0) + 1);
  let cell = -1, best = Infinity; for (const [col, s] of size) if (s > 1 && s < best) { best = s; cell = col; }
  if (cell < 0) {
    const pos = new Map(); for (let y = 0; y < V; y++) pos.set(cb[y], y); const f = ca.map((c) => pos.get(c));
    for (let x = 0; x < V; x++) { const img = new Set(g[x].map((y) => f[y])); if (g[f[x]].some((y) => !img.has(y))) return null; }
    return f;
  }
  const x = ca.indexOf(cell), fresh = Math.max(...ca, ...cb) + 1;
  for (let y = 0; y < V; y++) { if (cb[y] !== cell) continue; const na = ca.slice(), nb = cb.slice(); na[x] = fresh; nb[y] = fresh; if (!refine(g, na, nb)) continue; const r = search(g, na, nb, budget); if (r) return r; }
  return null;
}
// |Aut|, a set of generators, and the levels of a stabilizer chain: levels[i] holds, for the
// stabilizer of the first i base points, one element taking base point i to each point of its orbit
// (the identity included), so every element of the group is levels[0][j0] o levels[1][j1] o ...
function autGroup(n, A, colour) {
  const g = haar(n, A); const V = 2 * n; let c = []; for (let x = 0; x < V; x++) c.push(colour ? colour(x) : x < n ? 0 : 1);
  refine(g, c, c.slice()); c = c.slice(); { const d = c.slice(); refine(g, c, d); }
  let order = 1n; const gens = [], levels = []; const idp = []; for (let x = 0; x < V; x++) idp.push(x);
  for (;;) {
    const size = new Map(); for (const x of c) size.set(x, (size.get(x) || 0) + 1);
    let cell = -1, best = Infinity; for (const [col, s] of size) if (s > 1 && s < best) { best = s; cell = col; }
    if (cell < 0) break;
    const v = c.indexOf(cell), fresh = Math.max(...c) + 1; let orbit = 0; const level = [];
    for (let w = 0; w < V; w++) {
      if (c[w] !== cell) continue;
      if (w === v) { orbit++; level.push(idp); continue; }
      const na = c.slice(), nb = c.slice(); na[v] = fresh; nb[w] = fresh;
      if (!refine(g, na, nb)) continue;
      const f = search(g, na, nb, { left: 2e5 }); if (f) { orbit++; gens.push(f); level.push(f); }
    }
    order *= BigInt(orbit); levels.push(level);
    const nc = c.slice(); nc[v] = fresh; const d = nc.slice(); refine(g, nc, d); c = nc;
  }
  return { order, gens, levels };
}
module.exports = { autGroup, haar, refine, search };
if (require.main === module) {
  const n = +process.argv[2], N = +process.argv[3]; let seed = +(process.argv[4] || 1);
  const rnd = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648);
  const fac = []; { let m = n; for (let d = 2; d <= m; d++) while (m % d === 0) { fac.push(d); m /= d; } }
  const p = Math.max(...fac);
  const U = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) U.push(u);
  const stats = {};
  for (let t = 0; t < N; t++) {
    const k = 3 + Math.floor(rnd() * (n / 2 - 2)); const S = new Set(); while (S.size < k) S.add(Math.floor(rnd() * n)); const A = [...S].sort((a, b) => a - b);
    const AS = new Set(A);
    let mult = 0; for (const u of U) { const uA = A.map((x) => (u * x) % n); let ok = false; for (let s = 0; s < n && !ok; s++) ok = uA.every((x) => AS.has((x + s) % n)); if (ok) mult++; }
    const { order } = autGroup(n, A); const aff = BigInt(n * mult);
    const caseB = order % BigInt(p * p) === 0n; const key = (caseB ? 'B' : 'A') + (order > aff ? '+nonaffine' : '');
    stats[key] = (stats[key] || 0) + 1;
    if (!caseB && order > aff) console.log('case A, non-affine', JSON.stringify(A), String(order), String(aff));
  }
  console.log(n, stats);
}
