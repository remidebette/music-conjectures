// The dihedral form of two-fibre conjugacy (notes/problems/bci-2qp-draft.md, "The wreath case").
// For BCI only cyclic groups C = φ T φ^{-1} matter, and these come with a side-swapping involution
// σ in the full group (σ c σ = c^{-1}), the image of the duality d. Test: for self-dual two-fibre
// structures (cB(x) = cN(-x)), the full automorphism group Â (sides may be swapped) and its
// side-preserving half K: is every cyclic C ≤ K regular on both sides and inverted by some
// involution of Â swapping the sides conjugate in K to T? Compared with the same test without the
// involution condition, which fails when K is not faithful.
// Usage: node scripts/bci_dihedral_conj.js n count seed   (SAMPLE draws when |Â| > 20000)
'use strict';
const { autGroup, comp } = require('./bci_twofibre.js');
const n = +process.argv[2], COUNT = +process.argv[3]; let seed = +process.argv[4]; const SAMPLE = +(process.env.SAMPLE || 20000);
const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
const V = 2 * n, md = (x) => ((x % n) + n) % n; const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const divs = []; for (let q = 1; q <= n; q++) if (n % q === 0) divs.push(q);
const piece = () => { const q1 = divs[Math.floor(rnd() * divs.length)], q2 = divs[Math.floor(rnd() * divs.length)]; const g1 = [...Array(q1)].map(() => (rnd() < 0.6 ? 0 : 1)), g2 = [...Array(q2)].map(() => (rnd() < 0.7 ? 0 : 1)); return [...Array(n).keys()].map((x) => g1[x % q1] * 2 + g2[x % q2]); };
const tally = {};
for (let it = 0; it < COUNT; it++) {
  const cN = rnd() < 0.5 ? new Array(n).fill(0) : piece(); const cB = cN.map((_, x) => cN[md(-x)]); const cH = piece();
  const M = new Array(V * V); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { M[x * V + y] = cN[md(y - x)]; M[(n + x) * V + n + y] = cB[md(y - x)]; M[x * V + n + y] = 2000 + cH[md(y - x)]; M[(n + y) * V + x] = 2000 + cH[md(y - x)]; }
  let A; try { A = autGroup(M, V, new Array(V).fill(0)); } catch (e) { continue; }
  let els; if (A.order <= 20000n) { let cur = [[...Array(V).keys()]]; for (let i = A.levels.length - 1; i >= 0; i--) { const nx = []; for (const t of A.levels[i]) for (const g of cur) nx.push(comp(t, g)); cur = nx; } els = cur; } else { els = []; for (let s = 0; s < SAMPLE; s++) { let g = [...Array(V).keys()]; for (const L of A.levels) g = comp(g, L[Math.floor(rnd() * L.length)]); els.push(g); } }
  const swaps = els.filter((g) => g[0] >= n && comp(g, g).every((v, x) => v === x));
  const keepsSides = (g) => g[0] < n;
  const seen = new Set(); let reg = 0, fail = 0, dreg = 0, dfail = 0;
  for (const g of els) { if (!keepsSides(g)) continue;
    const nk = [0]; for (let i = 1; i < n; i++) nk.push(g[nk[i - 1]]); if (new Set(nk).size < n || g[nk[n - 1]] !== 0) continue; const bk = [n]; for (let i = 1; i < n; i++) bk.push(g[bk[i - 1]]); if (new Set(bk).size < n) continue;
    const key = nk.join() + '|' + bk.join(); if (seen.has(key)) continue; seen.add(key); reg++;
    // conjugate to T in K: the structure seen from g equals the original under y -> u y + a
    let ok = false; for (const u of units) { let good = true; for (let k = 0; k < n && good; k++) good = M[nk[k]] === cN[md(u * k)] && M[bk[0] * V + bk[k]] === cB[md(u * k)]; if (!good) continue; for (let s = 0; s < n && !ok; s++) { let h = true; for (let k = 0; k < n && h; k++) h = M[nk[0] * V + bk[k]] - 2000 === cH[md(u * k + s)]; if (h) ok = true; } if (ok) break; }
    const inv = []; for (let x = 0; x < V; x++) inv[g[x]] = x; const dihedral = swaps.some((s) => comp(comp(s, g), s).every((v, x) => v === inv[x]));
    if (!ok) fail++; if (dihedral) { dreg++; if (!ok) dfail++; } }
  const key = (fail ? 'some C not conjugate' : 'all C conjugate') + '; ' + (dfail ? 'DIHEDRAL C NOT CONJUGATE' : 'all dihedral C conjugate') + (swaps.length ? '' : ' (no swap found)');
  tally[key] = (tally[key] || 0) + 1; if (dfail && process.env.VERBOSE) console.log(key, JSON.stringify({ cN, cB, cH }), reg, fail, dreg, dfail);
}
console.log(n, tally);
