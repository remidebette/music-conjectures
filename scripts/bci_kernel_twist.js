// Searches for a BCI counterexample of the "twisted fibre" kind (notes/problems/bci-2qp-draft.md,
// "The fibre step as a cohomology class"). For a chord A on n notes and a prime p | n, K is the
// group of web automorphisms that keep the sides and every p-fibre (class mod n/p). For each k in K,
// c = t∘k is tried: if it is regular on notes and on blocks, the chord A' read off along c (note i =
// c^i(note 0), block j = c^j(block 0)) has a web isomorphic to A's, and BCI says A' = u A + b.
// Prints the chords for which some A' is not an affine image (counterexamples), and counts.
// Usage: node scripts/bci_kernel_twist.js n p chordsfile [CAP]
'use strict';
const { autGroup, comp } = require('./bci_twofibre.js');
const n = +process.argv[2], p = +process.argv[3]; const lines = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').map(JSON.parse);
const CAP = +(process.argv[5] || 200000); const V = 2 * n; const md = (x) => ((x % n) + n) % n;
const id = [...Array(V).keys()]; const key = (f) => f.join(',');
function closure(gens) { const seen = new Map([[key(id), id]]); const q = [id]; for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = key(h); if (!seen.has(k)) { if (seen.size >= CAP) return null; seen.set(k, h); q.push(h); } } return q; }
const gcd = (a, b) => (b ? gcd(b, a % b) : a); const units = [...Array(n).keys()].filter((u) => gcd(u, n) === 1);
const t = id.map((x) => (x < n ? (x + 1) % n : n + ((x - n + 1) % n)));
const tally = {}; const add = (k) => { tally[k] = (tally[k] || 0) + 1; };
for (const A of lines) {
  const S = new Set(A); const M = new Array(V * V); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { M[x * V + y] = 0; M[(n + x) * V + n + y] = 0; M[x * V + n + y] = S.has(md(y - x)) ? 2 : 1; M[(n + y) * V + x] = S.has(md(y - x)) ? 2 : 1; }
  const vcol = id.map((u) => (u < n ? u % (n / p) : n + ((u - n) % (n / p))));
  const Kg = autGroup(M, V, vcol); const K = closure(Kg.gens); if (!K) { add('K above cap'); continue; }
  const affKeys = new Set(); for (const u of units) for (let b = 0; b < n; b++) affKeys.add(A.map((x) => md(u * x + b)).sort((a, b) => a - b).join(','));
  let reg = 0, bad = null;
  for (const k of K) { const c = comp(t, k); const nk = [0]; for (let i = 1; i < n; i++) nk.push(c[nk[i - 1]]); if (new Set(nk).size < n) continue; const bk = [n]; for (let i = 1; i < n; i++) bk.push(c[bk[i - 1]]); if (new Set(bk).size < n) continue;
    reg++; const Ap = []; for (let j = 0; j < n; j++) if (M[nk[0] * V + bk[j]] === 2) Ap.push(j);
    if (!affKeys.has(Ap.join(','))) { bad = Ap; break; } }
  add(bad ? 'COUNTEREXAMPLE ' + JSON.stringify(A) + ' -> ' + JSON.stringify(bad) : '|K| ' + K.length + ', all ' + reg + ' regular t∘k give affine images');
}
console.log(n, p, tally);
