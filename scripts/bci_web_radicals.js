// The wreath condition on both sides of a web (notes/problems/bci-2qp-draft.md, "The wreath
// case"). For chords on n notes: the Schur rings of G on the notes and on the blocks, and for each
// the pairs L < U (L nontrivial, U proper) with every basic set outside U a union of cosets of L.
// Per chord, reports whether some L serves both sides (with some U on each side), whether each side
// has one at all, and whether G is 2-closed on the notes.
// Usage: node scripts/bci_web_radicals.js scripts/bci_web_aut.js n chordsfile [CAP]
'use strict';
const { autGroup } = require(require('path').resolve(process.argv[2]));
const n = +process.argv[3]; const chords = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').map(JSON.parse);
const CAP = BigInt(process.argv[5] || '100000000');
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const periodic = (A) => { const T = new Set(A); for (let s = 1; s < n; s++) if (A.every((x) => T.has((x + s) % n))) return true; return false; };
const disconnected = (A) => A.reduce((g, x) => gcd(g, (x - A[0] + n) % n), n) > 1;
const divs = []; for (let d = 1; d <= n; d++) if (n % d === 0) divs.push(d);
function basicOf(gens, off) { // orbits of the stabilizer of point off on points off..off+n-1, as a labelling of ZMod n
  const id = new Int32Array(n * n).fill(-1); let k = 0;
  for (let s = 0; s < n * n; s++) { if (id[s] >= 0) continue; const q = [s]; id[s] = k; for (let i = 0; i < q.length; i++) { const x = (q[i] / n) | 0, y = q[i] % n; for (const g of gens) { const t = (g[off + x] - off) * n + (g[off + y] - off); if (id[t] < 0) { id[t] = k; q.push(t); } } } k++; }
  return (x) => id[x]; }
// L (order l) is a subgroup of the Schur ring (its cosets are blocks of G) iff no basic set meets
// both L and its complement
function inRing(basic, l) { const L = n / l; const inside = new Map(); for (let x = 0; x < n; x++) { const b = basic(x), i = x % L === 0; if (inside.has(b) && inside.get(b) !== i) return false; inside.set(b, i); } return true; }
// the generalized wreath condition needs U and L to be subgroups of the Schur ring (Evdokimov and
// Ponomarenko's S-condition)
function wreathLs(basic) { const Ls = new Set(); for (const u of divs) for (const l of divs) { if (l === 1 || u === n || u % l) continue; const U = n / u, L = n / l;
  if (!inRing(basic, u) || !inRing(basic, l)) continue;
  let ok = true; for (let x = 0; x < n && ok; x++) { if (x % U === 0) continue; if (basic(x) !== basic((x + L) % n)) ok = false; } if (ok) Ls.add(l); } return Ls; }
const st = {}; const bump = (k) => (st[k] = (st[k] || 0) + 1); const shown = [];
for (const A of chords) {
  if (periodic(A) || disconnected(A)) continue;
  const { order, gens } = autGroup(n, A); if (order > CAP) { bump('above cap'); continue; }
  const bN = basicOf(gens, 0), bB = basicOf(gens, n);
  const LN = wreathLs(bN), LB = wreathLs(bB);
  const both = [...LN].filter((l) => LB.has(l) && inRing(bN, l) && inRing(bB, l));
  const key = (LN.size ? 'notes: wreath' : 'notes: none') + ', ' + (LB.size ? 'blocks: wreath' : 'blocks: none') + ', ' + (both.length ? 'a common L' : 'no common L');
  if (process.env.LIST && both.length) console.log('COMMON', JSON.stringify(A), both.join(','));
  bump(key); if (LN.size && LB.size && !both.length && shown.length < 5) shown.push(JSON.stringify(A) + ' notes L ' + [...LN] + ' blocks L ' + [...LB]);
}
console.log(n, st); for (const s of shown) console.log('  ', s);
