// Lemma 3 of the wreath case (notes/problems/bci-2qp-draft.md): are the coupling basic sets
// closed under multipliers? For a two-fibre structure with group K, the coupling basic sets are
// the orbits of the stabiliser K_0 of note 0 on the blocks, read as subsets of ZMod n (block z
// is z). Schur's multiplier theorem says the basic sets of the note Schur ring are permuted by
// x -> u x for u prime to n; this checks the same for the coupling sets, for every such u.
// Usage: node scripts/bci_coupling_multipliers.js n file [count]   (lines: chords or structures)
'use strict';
const { autGroup } = require('./bci_twofibre.js');
const n = +process.argv[2]; const V = 2 * n; const md = (x) => ((x % n) + n) % n; const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const lines = require('fs').readFileSync(process.argv[3], 'utf8').trim().split('\n').slice(0, +(process.argv[4] || 1e9)).map(JSON.parse);
const tally = {};
for (const v of lines) {
  const S = Array.isArray(v) ? (() => { const a = new Set(v); return { cN: Array(n).fill(0), cB: Array(n).fill(0), cH: [...Array(n).keys()].map((x) => (a.has(x) ? 1 : 0)) }; })() : v;
  const M = new Array(V * V); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { M[x * V + y] = S.cN[md(y - x)]; M[(n + x) * V + n + y] = 1000 + S.cB[md(y - x)]; M[x * V + n + y] = 2000 + S.cH[md(y - x)]; M[(n + y) * V + x] = 3000 + S.cH[md(y - x)]; }
  const c0 = []; for (let x = 0; x < V; x++) c0.push(x < n ? 1 : 2); c0[0] = 0; const K0 = autGroup(M, V, c0);
  // orbits of K_0 on blocks, from its generators
  const lab = new Array(n).fill(-1); let k = 0; for (let z = 0; z < n; z++) { if (lab[z] >= 0) continue; const q = [z]; lab[z] = k; for (let i = 0; i < q.length; i++) for (const g of K0.gens) { const w = g[n + q[i]] - n; if (lab[w] < 0) { lab[w] = k; q.push(w); } } k++; }
  let ok = true, bad = null; for (let u = 2; u < n && ok; u++) { if (gcd(u, n) !== 1) continue; const img = new Map(); for (let z = 0; z < n && ok; z++) { const a = lab[z], b = lab[md(u * z)]; if (img.has(a) && img.get(a) !== b) { ok = false; bad = u; } img.set(a, b); } }
  const key = ok ? 'coupling sets permuted by every multiplier' : 'not permuted (multiplier ' + bad + ')'; tally[key] = (tally[key] || 0) + 1;
  if (!ok && process.env.VERBOSE) console.log(key, JSON.stringify(v));
}
console.log(n, tally);
