// The lift from L/K (notes/problems/bci-2qp-draft.md, "Assembly"). For a chord A on n and a
// prime p | n: L = side-keeping web automorphisms that permute the p-fibres (classes mod n/p),
// K = those that fix every fibre. Compares |L/K| with the group of the quotient web on n/p, coloured
// in two ways: (T) the slice X_δ ⊆ Z_p up to translation; (A) up to affine maps of Z_p.
// L/K equal to the (T)-coloured group would make the lift an induction on coloured webs.
// Usage: node scripts/bci_lift_quotient.js n p chordsfile [count]
'use strict';
const { autGroup } = require('./bci_twofibre.js');
const n = +process.argv[2], p = +process.argv[3]; const N = n / p;
const lines = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').slice(0, +(process.argv[5] || 1e9)).map(JSON.parse);
const V = 2 * n; const md = (x, m) => ((x % m) + m) % m;
const crtP = (x) => x % p; const units = [...Array(p).keys()].slice(1);
const canon = (X, affine) => { if (X.length === 0) return 'empty'; if (X.length === p) return 'full'; let best = null; for (const u of affine ? units : [1]) for (let b = 0; b < p; b++) { const k = X.map((x) => md(u * x + b, p)).sort((a, b) => a - b).join(','); if (best === null || k < best) best = k; } return best; };
const tally = {}; const add = (k) => { tally[k] = (tally[k] || 0) + 1; };
for (const A of lines) {
  const S = new Set(A);
  const M = new Array(V * V); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { M[x * V + y] = (x !== y && md(x - y, N) === 0) ? 3 : 0; M[(n + x) * V + n + y] = (x !== y && md(x - y, N) === 0) ? 3 : 0; M[x * V + n + y] = S.has(md(y - x, n)) ? 2 : 1; M[(n + y) * V + x] = S.has(md(y - x, n)) ? 2 : 1; }
  const side = [...Array(V).keys()].map((u) => (u < n ? 0 : 1));
  const L = autGroup(M, V, side).order; const K = autGroup(M, V, [...Array(V).keys()].map((u) => (u < n ? u % N : n + ((u - n) % N)))).order;
  // slices: X_δ = { b ∈ Z_p : the element with residue δ mod N and residue b mod p is in A }
  const res = (d, b) => { for (let x = 0; x < n; x++) if (x % N === d && x % p === b) return x; };
  const colQ = (affine) => { const cols = new Map(); const c = []; for (let d = 0; d < N; d++) { const X = []; for (let b = 0; b < p; b++) if (S.has(res(d, b))) X.push(b); const k = canon(X, affine); if (!cols.has(k)) cols.set(k, cols.size); c.push(cols.get(k) + 1); } return c; };
  const quot = (c) => { const W = 2 * N; const Mq = new Array(W * W).fill(0); for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) { Mq[x * W + N + y] = c[md(y - x, N)]; Mq[(N + y) * W + x] = 100 + c[md(y - x, N)]; } return autGroup(Mq, W, [...Array(W).keys()].map((u) => (u < N ? 0 : 1))).order; };
  const LK = L / K; const QT = quot(colQ(false)), QA = quot(colQ(true));
  add('L/K ' + (LK === QT ? '= T-coloured group' : LK < QT ? '< T-coloured group' : '> T-coloured (?)') + ', ' + (LK === QA ? '= A-coloured group' : LK < QA ? '< A-coloured group' : '> A-coloured (?)'));
  if (LK !== QT && process.env.DUMP) console.log(JSON.stringify(A), 'L/K', String(LK), 'T', String(QT), 'A', String(QA));
}
console.log(n, p, tally);
