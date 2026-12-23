// The lift from L/K (notes/problems/bci-2qp-draft.md, "Assembly", condition (ii)). For a chord A on
// n and a prime p | n, L = side-keeping web automorphisms permuting the p-fibres (classes mod n/p),
// K = its kernel on the fibres, L/K acting on the 2(n/p) fibres. Lists every cyclic subgroup of L/K
// that is regular on both sides of the fibres, and checks whether it is conjugate to T̄ in L/K.
// If not, checks whether it is the image of a cyclic subgroup of L regular on both sides (by a
// search over L when |L| is below the cap).
// Usage: node scripts/bci_lift_conj.js n p chordsfile [count] [CAP]
'use strict';
const { autGroup, comp } = require('./bci_twofibre.js');
const n = +process.argv[2], p = +process.argv[3]; const N = n / p;
const lines = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').slice(0, +(process.argv[5] || 1e9)).map(JSON.parse);
const CAP = +(process.argv[6] || 200000); const V = 2 * n, W = 2 * N; const md = (x, m) => ((x % m) + m) % m;
const key = (f) => f.join(',');
function closure(gens, size) { const id = [...Array(size).keys()]; const seen = new Map([[key(id), id]]); const q = [id]; for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = key(h); if (!seen.has(k)) { if (seen.size >= CAP) return null; seen.set(k, h); q.push(h); } } return q; }
const fib = (u) => (u < n ? u % N : N + ((u - n) % N));
const regular = (c, m, len) => { const o = [0]; for (let i = 1; i < len; i++) o.push(c[o[i - 1]]); if (new Set(o).size < len || c[o[len - 1]] !== 0) return false; const b = [m]; for (let i = 1; i < len; i++) b.push(c[b[i - 1]]); return new Set(b).size === len; };
const cycKey = (c, len) => { const S = []; let g = c; for (let i = 1; i < len; i++) { S.push(key(g)); g = comp(c, g); } return S.sort().join('|'); };
const inv = (f) => { const h = new Array(f.length); for (let x = 0; x < f.length; x++) h[f[x]] = x; return h; };
const tally = {}; const add = (k) => { tally[k] = (tally[k] || 0) + 1; };
for (const A of lines) {
  const S = new Set(A); const M = new Array(V * V);
  for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { const same = x !== y && md(x - y, N) === 0 ? 3 : 0; M[x * V + y] = same; M[(n + x) * V + n + y] = same; M[x * V + n + y] = S.has(md(y - x, n)) ? 2 : 1; M[(n + y) * V + x] = S.has(md(y - x, n)) ? 2 : 1; }
  const Lg = autGroup(M, V, [...Array(V).keys()].map((u) => (u < n ? 0 : 1)));
  const qgens = Lg.gens.map((g) => [...Array(W).keys()].map((F) => fib(g[F < N ? F : n + F - N])));
  const Q = closure(qgens, W); if (!Q) { add('L/K above cap'); continue; }
  if (process.env.CLOSED) { // is L/K 2-closed on the fibres? Compare with the group of its orbital colouring
    const orb = new Array(W * W).fill(-1); let c = 0;
    for (let i = 0; i < W; i++) for (let j = 0; j < W; j++) if (orb[i * W + j] < 0) { for (const g of Q) orb[g[i] * W + g[j]] = c; c++; }
    const cl = autGroup(orb, W, [...Array(W).keys()].map((u) => (u < N ? 0 : 1))).order;
    add(cl === BigInt(Q.length) ? 'L/K 2-closed' : 'L/K NOT 2-closed'); if (cl !== BigInt(Q.length)) console.log('NOT2CLOSED', JSON.stringify(A), Q.length, String(cl));
  }
  if (process.env.HCHECK) { // (H) for L/K at the next prime q, with the orbitals of L/K itself: are its note–block orbitals (from note fibre 0) invariant under +N/q on the block coordinate?
    const orb = new Array(W * W).fill(-1); let c = 0;
    for (let i = 0; i < W; i++) for (let j = 0; j < W; j++) if (orb[i * W + j] < 0) { for (const g of Q) orb[g[i] * W + g[j]] = c; c++; }
    let q = 0; for (let r = 3; r <= N; r += 2) if (N % r === 0 && [...Array(r).keys()].slice(2).every((s) => r % s)) q = r;
    if (q) { const sh = N / q; let inv3 = true; for (let j = 0; j < N; j++) if (orb[N + j] !== orb[N + ((j + sh) % N)]) inv3 = false; add(inv3 ? '(H) FAILS for L/K at q=' + q : '(H) holds for L/K at q=' + q); if (inv3) console.log('HFAIL', JSON.stringify(A)); }
  }
  const tq = [...Array(W).keys()].map((F) => (F < N ? (F + 1) % N : N + ((F - N + 1) % N)));
  const tK = cycKey(tq, N); const conjKeys = new Set(Q.map((g) => cycKey(comp(comp(g, tq), inv(g)), N)));
  const seen = new Set(); let bad = [];
  for (const c of Q) { if (!regular(c, N, N)) continue; const k = cycKey(c, N); if (seen.has(k)) continue; seen.add(k); if (!conjKeys.has(k)) bad.push(c); }
  if (!bad.length) { add('all regular cyclic subgroups of L/K conjugate to T̄'); continue; }
  // does a bad one lift to a regular cyclic subgroup of L?
  const L = Lg.order <= BigInt(CAP) ? closure(Lg.gens, V) : null;
  if (!L) { add('non-conjugate in L/K; L above cap'); console.log('UNDECIDED', JSON.stringify(A)); continue; }
  const badKeys = new Set(bad.map((c) => cycKey(c, N))); let lifts = 0;
  for (const g of L) { if (!regular(g, n, n)) continue; const q = [...Array(W).keys()].map((F) => fib(g[F < N ? F : n + F - N])); if (badKeys.has(cycKey(q, N))) lifts++; }
  if (lifts) { add('LIFT FAILS: a regular C\' in L maps to a non-conjugate subgroup'); console.log('FAIL', JSON.stringify(A)); }
  else add('non-conjugate subgroups in L/K, none lifts to a regular C\'');
}
console.log(n, p, tally);
