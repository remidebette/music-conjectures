// The lift with the minimal group (notes/problems/bci-2qp-draft.md, "Assembly", condition (ii)).
// For a chord A on n and a prime p | n: for each regular dihedral R_2 = <C, σ> in Aut(web), find g in
// H = <R_1, R_2> such that the p-fibres are blocks of <R_1, R_2^g> (the DMMS first step), take
// M = <R_1, R_2^g>^(2), its side-keeping part M_0, and the kernel K of M_0 on the fibres. Checks
// whether M_0/K is 2-closed on the fibres, and whether the image of C^g is conjugate to T̄ in M_0/K.
// Usage: node scripts/bci_lift_minimal.js n p chordsfile [count] [CAP]
'use strict';
const { autGroup, comp } = require('./bci_twofibre.js');
const n = +process.argv[2], p = +process.argv[3]; const N = n / p;
const lines = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').slice(0, +(process.argv[5] || 1e9)).map(JSON.parse);
const CAP = +(process.argv[6] || 100000); const V = 2 * n, W = 2 * N; const md = (x, m) => ((x % m) + m) % m;
const key = (f) => f.join(','); const idV = [...Array(V).keys()];
const inv = (f) => { const h = new Array(f.length); for (let x = 0; x < f.length; x++) h[f[x]] = x; return h; };
function closure(gens, size) { const id = [...Array(size).keys()]; const seen = new Map([[key(id), id]]); const q = [id]; for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = key(h); if (!seen.has(k)) { if (seen.size >= CAP) return null; seen.set(k, h); q.push(h); } } return q; }
function orbitals(gens, size) { const par = [...Array(size * size).keys()]; const find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (const g of gens) for (let x = 0; x < size; x++) for (let y = 0; y < size; y++) { const a = find(x * size + y), b = find(g[x] * size + g[y]); if (a !== b) par[a] = b; }
  const col = new Map(); const O = new Array(size * size); for (let i = 0; i < size * size; i++) { const r = find(i); if (!col.has(r)) col.set(r, col.size); O[i] = col.get(r); } return O; }
const fib = (u) => (u < n ? u % N : N + ((u - n) % N));
const keepsFibres = (g) => { const img = new Map(); for (let u = 0; u < V; u++) { const f = fib(u), h = fib(g[u]); if (img.has(f) && img.get(f) !== h) return false; img.set(f, h); } return true; };
const regular = (c, m, len) => { const o = [0]; for (let i = 1; i < len; i++) o.push(c[o[i - 1]]); if (new Set(o).size < len || c[o[len - 1]] !== 0) return false; const b = [m]; for (let i = 1; i < len; i++) b.push(c[b[i - 1]]); return new Set(b).size === len; };
const cycKey = (c, len) => { const S = []; let g = c; for (let i = 1; i < len; i++) { S.push(key(g)); g = comp(c, g); } return S.sort().join('|'); };
const onFibres = (g) => [...Array(W).keys()].map((F) => fib(g[F < N ? F : n + F - N]));
const tally = {}; const add = (k) => { tally[k] = (tally[k] || 0) + 1; };
const t = idV.map((x) => (x < n ? (x + 1) % n : n + ((x - n + 1) % n))); const d = idV.map((x) => (x < n ? n + md(-x, n) : md(-(x - n), n)));
for (const A of lines) {
  const S = new Set(A); const Mw = new Array(V * V); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { Mw[x * V + y] = 0; Mw[(n + x) * V + n + y] = 0; Mw[x * V + n + y] = S.has(md(y - x, n)) ? 2 : 1; Mw[(n + y) * V + x] = S.has(md(y - x, n)) ? 2 : 1; }
  let Ah; try { Ah = autGroup(Mw, V, new Array(V).fill(0)); } catch (e) { continue; }
  if (Ah.order > BigInt(CAP)) { add('Aut above cap'); continue; }
  const els = closure(Ah.gens, V); const swaps = els.filter((g) => g[0] >= n && key(comp(g, g)) === key(idV));
  const seen = new Set(); const res = {};
  for (const c of els) { if (c[0] >= n || !regular(c, n, n)) continue; const ck = cycKey(c, n); if (seen.has(ck)) continue; seen.add(ck);
    const ci = inv(c); const sg = swaps.find((s) => key(comp(comp(s, c), s)) === key(ci)); if (!sg) continue;
    const H = closure([t, d, c, sg], V); if (!H) { res['H above cap'] = (res['H above cap'] || 0) + 1; continue; }
    const g = H.find((g) => { const gi = inv(g); return keepsFibres(comp(comp(gi, c), g)) && keepsFibres(comp(comp(gi, sg), g)); });
    if (!g) { res['no DMMS conjugate found'] = (res['no DMMS conjugate found'] || 0) + 1; continue; }
    const gi = inv(g); const c2 = comp(comp(gi, c), g), s2 = comp(comp(gi, sg), g);
    const O = orbitals([t, d, c2, s2], V); const vc = idV.map((x) => O[x * V + x] * 2 + (x < n ? 0 : 1));
    const M0 = autGroup(O, V, vc); const Q = closure(M0.gens.map(onFibres), W); if (!Q) { res['M0/K above cap'] = (res['M0/K above cap'] || 0) + 1; continue; }
    const OQ = orbitals(Q, W); const cl = autGroup(OQ, W, [...Array(W).keys()].map((u) => OQ[u * W + u] * 2 + (u < N ? 0 : 1))).order;
    const tq = onFibres(t), cq = onFibres(c2); const tK = cycKey(tq, N); const conj = Q.some((h) => cycKey(comp(comp(h, cq), inv(h)), N) === tK);
    const r = (cl === BigInt(Q.length) ? 'M0/K 2-closed' : 'M0/K NOT 2-closed') + (conj ? ', C̄ ~ T̄' : ', C̄ NOT ~ T̄ in M0/K');
    // (H) at the next level: q the largest odd prime of N; are the cross orbitals of M0/K not invariant under +N/q?
    let hTag = ''; { let q = 0; for (let r = 3; r <= N; r += 2) if (N % r === 0 && [...Array(r).keys()].slice(2).every((s) => r % s)) q = r;
      if (q) { const sh = N / q; const c3 = (j) => OQ[0 * W + N + j]; let inv3 = true; for (let j = 0; j < N; j++) if (c3(j) !== c3((j + sh) % N)) inv3 = false; hTag = inv3 ? ', (H) FAILS at q=' + q : ', (H) holds at q=' + q; } }
    res[r + hTag] = (res[r + hTag] || 0) + 1; }
  add(JSON.stringify(res)); if (process.env.DUMP) console.log(JSON.stringify(A), JSON.stringify(res));
}
console.log(n, p, tally);
