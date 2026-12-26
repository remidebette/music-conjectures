// The first step of Dobson–Morris–Muzychuk–Spiga's Theorem 5.4 (arXiv:2602.08802, p. 12), adapted
// to R_1 = D_{4m} acting on the web of a chord (notes/problems/bci-2qp-draft.md, "Dobson–Morris
// Theorem 8.4 applied to webs"). For the full group Â of the web (sides may be swapped), R_1 =
// <T, d> and every other regular dihedral subgroup R_2 = <C, σ> (C regular on both sides, σ a
// side-swapping involution inverting C): is there g in H = <R_1, R_2> such that the orbits of the
// subgroup of order p of T (p the largest prime of n) form a block system of <R_1, R_2^g>?
// Also checks that the sides are a block system of H (they always should be).
// Usage: node scripts/bci_dmms_step.js n chordsfile [count] [CAP]
'use strict';
const { autGroup, comp } = require('./bci_twofibre.js');
const n = +process.argv[2]; const lines = require('fs').readFileSync(process.argv[3], 'utf8').trim().split('\n').slice(0, +(process.argv[4] || 1e9)).map(JSON.parse);
const CAP = +(process.argv[5] || 200000); const V = 2 * n; const md = (x) => ((x % n) + n) % n;
let p = 1; for (let q = 2; q <= n; q++) if (n % q === 0 && [...Array(q).keys()].slice(2).every((d) => q % d)) p = q;
const id = [...Array(V).keys()]; const inv = (f) => { const h = new Array(V); for (let x = 0; x < V; x++) h[f[x]] = x; return h; };
const key = (f) => f.join(',');
function closure(gens) { const seen = new Map([[key(id), id]]); const q = [id]; for (let i = 0; i < q.length; i++) { for (const g of gens) { const h = comp(g, q[i]); const k = key(h); if (!seen.has(k)) { if (seen.size >= CAP) return null; seen.set(k, h); q.push(h); } } } return q; }
// partition into orbits of the subgroup of order p of T: point x (side s) in class (x mod n/p, s)
const cls = (x) => (x < n ? x % (n / p) : n + ((x - n) % (n / p)));
const preserves = (g, lab) => { const img = new Map(); for (let x = 0; x < V; x++) { const a = lab[x], b = lab[g[x]]; if (img.has(a) && img.get(a) !== b) return false; img.set(a, b); } return true; };
const tally = {};
for (const A of lines) {
  const S = new Set(A); const M = new Array(V * V); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { M[x * V + y] = 0; M[(n + x) * V + n + y] = 0; M[x * V + n + y] = S.has(md(y - x)) ? 2 : 1; M[(n + y) * V + x] = S.has(md(y - x)) ? 2 : 1; }
  let Ah; try { Ah = autGroup(M, V, new Array(V).fill(0)); } catch (e) { continue; }
  if (Ah.order > BigInt(CAP)) { tally['group above cap'] = (tally['group above cap'] || 0) + 1; continue; }
  const els = closure(Ah.gens); if (!els) { tally['group above cap'] = (tally['group above cap'] || 0) + 1; continue; }
  const t = id.map((x) => (x < n ? (x + 1) % n : n + ((x - n + 1) % n))); const d = id.map((x) => (x < n ? n + md(-x) : md(-(x - n))));
  if (!els.some((g) => key(g) === key(d))) { tally['duality not in group (check)'] = (tally['duality not in group (check)'] || 0) + 1; continue; }
  const swaps = els.filter((g) => g[0] >= n && key(comp(g, g)) === key(id));
  const lab0 = id.map(cls); let r2count = 0, bad = 0, sidesBad = 0; const seen = new Set();
  for (const c of els) { if (c[0] >= n) continue; const nk = [0]; for (let i = 1; i < n; i++) nk.push(c[nk[i - 1]]); if (new Set(nk).size < n || c[nk[n - 1]] !== 0) continue; const bk = [n]; for (let i = 1; i < n; i++) bk.push(c[bk[i - 1]]); if (new Set(bk).size < n) continue;
    const ci = inv(c); const sg = swaps.find((s) => key(comp(comp(s, c), s)) === key(ci)); if (!sg) continue;
    const k2 = key(nk) + '|' + key(bk); if (seen.has(k2)) continue; seen.add(k2); r2count++;
    const H = closure([t, d, c, sg]); if (!H) { bad++; continue; }
    // sides a block system of H
    const side = id.map((x) => (x < n ? 0 : 1)); if (![t, d, c, sg].every((g) => preserves(g, side))) sidesBad++;
    // search g in H with R_2^g preserving the partition: equivalently R_2 preserves g(partition)
    let ok = false; const tried = new Set();
    for (const g of H) { const lab = new Array(V); for (let x = 0; x < V; x++) lab[g[x]] = lab0[x]; const kk = key(lab); if (tried.has(kk)) continue; tried.add(kk); if (preserves(c, lab) && preserves(sg, lab)) { ok = true; break; } }
    if (!ok) bad++; }
  const k = r2count ? (bad ? 'STEP FAILS for ' + bad + ' of ' + r2count : 'step holds for all ' + r2count + ' R_2') + (sidesBad ? ', sides not a block system ' + sidesBad : '') : 'no R_2 found';
  tally[k] = (tally[k] || 0) + 1;
}
console.log(n, 'p =', p, tally);
