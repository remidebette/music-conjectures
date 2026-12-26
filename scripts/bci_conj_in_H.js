// For the web of a chord on n notes: for every regular dihedral R_2 = <C, σ> in Aut(web) (C regular
// on both sides, σ a side-swapping involution inverting C), is <C> conjugate to <T> already in
// H = <R_1, R_2>, R_1 = <T, d>, without any closure? If not, is it conjugate in the side-keeping
// part of Aut(web)? Also records, for each R_2, the divisors d of n on which T_d and C_d have the
// same orbits on both sides before any conjugation.
// Usage: node scripts/bci_conj_in_H.js n chordsfile [count] [CAP]
'use strict';
const { autGroup, comp } = require('./bci_twofibre.js');
const n = +process.argv[2]; const lines = require('fs').readFileSync(process.argv[3], 'utf8').trim().split('\n').slice(0, +(process.argv[4] || 1e9)).map(JSON.parse);
const CAP = +(process.argv[5] || 100000); const V = 2 * n; const md = (x) => ((x % n) + n) % n;
const id = [...Array(V).keys()]; const inv = (f) => { const h = new Array(V); for (let x = 0; x < V; x++) h[f[x]] = x; return h; };
const key = (f) => f.join(',');
function closure(gens) { const seen = new Map([[key(id), id]]); const q = [id]; for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = key(h); if (!seen.has(k)) { if (seen.size >= CAP) return null; seen.set(k, h); q.push(h); } } return q; }
const pw = (g, k) => { let r = id; for (let i = 0; i < k; i++) r = comp(g, r); return r; };
const cycKey = (c) => { const S = []; let g = c; for (let i = 1; i < n; i++) { S.push(key(g)); g = comp(c, g); } return S.sort().join('|'); };
const orbitsKey = (g, ord) => { const lab = new Array(V).fill(-1); let k = 0; for (let x = 0; x < V; x++) if (lab[x] < 0) { let y = x; do { lab[y] = k; y = g[y]; } while (y !== x); k++; } const canon = new Map(); return lab.map((l) => { if (!canon.has(l)) canon.set(l, canon.size); return canon.get(l); }).join(','); };
const divs = [...Array(n).keys()].slice(1).filter((d) => n % d === 0 && d > 1 && d < n);
const tally = {};
const add = (k) => { tally[k] = (tally[k] || 0) + 1; };
for (const A of lines) {
  const S = new Set(A); const M = new Array(V * V); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { M[x * V + y] = 0; M[(n + x) * V + n + y] = 0; M[x * V + n + y] = S.has(md(y - x)) ? 2 : 1; M[(n + y) * V + x] = S.has(md(y - x)) ? 2 : 1; }
  let Ah; try { Ah = autGroup(M, V, new Array(V).fill(0)); } catch (e) { continue; }
  if (Ah.order > BigInt(CAP)) { add('group above cap'); continue; }
  const els = closure(Ah.gens); if (!els) { add('group above cap'); continue; }
  const t = id.map((x) => (x < n ? (x + 1) % n : n + ((x - n + 1) % n))); const d = id.map((x) => (x < n ? n + md(-x) : md(-(x - n))));
  const tK = cycKey(t); const swaps = els.filter((g) => g[0] >= n && key(comp(g, g)) === key(id));
  const seen = new Set(); let tot = 0, inH = 0, in2 = 0, notInH = [];
  for (const c of els) { if (c[0] >= n) continue; const nk = [0]; for (let i = 1; i < n; i++) nk.push(c[nk[i - 1]]); if (new Set(nk).size < n || c[nk[n - 1]] !== 0) continue; const bk = [n]; for (let i = 1; i < n; i++) bk.push(c[bk[i - 1]]); if (new Set(bk).size < n) continue;
    const cK = cycKey(c); if (seen.has(cK)) continue; seen.add(cK);
    const ci = inv(c); const sg = swaps.find((s) => key(comp(comp(s, c), s)) === key(ci)); if (!sg) continue;
    tot++; const H = closure([t, d, c, sg]); if (!H) { add('H above cap'); continue; }
    let ok = false; for (const g of H) { if (cycKey(comp(comp(inv(g), c), g)) === tK) { ok = true; break; } }
    if (ok) inH++; else {
      // 2-closure of H: automorphisms of its orbital colouring
      const gens = [t, d, c, sg]; const par = [...Array(V * V).keys()]; const find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
      for (const g of gens) for (let x = 0; x < V; x++) for (let y = 0; y < V; y++) { const a = find(x * V + y), b = find(g[x] * V + g[y]); if (a !== b) par[a] = b; }
      const col = new Map(); const M2 = new Array(V * V); for (let i = 0; i < V * V; i++) { const r = find(i); if (!col.has(r)) col.set(r, col.size); M2[i] = col.get(r); }
      const vc = id.map((x) => M2[x * V + x]); let H2 = null; try { const A2 = autGroup(M2, V, vc); H2 = A2.order <= BigInt(CAP) ? closure(A2.gens) : null; } catch (e) {}
      let ok2 = H2 ? H2.some((g) => cycKey(comp(comp(inv(g), c), g)) === tK) : null; if (ok2) in2++;
      if (process.env.DUMP && H2) { const hk = new Set(H.map(key)); const g = H2.find((g) => cycKey(comp(comp(inv(g), c), g)) === tK);
        const aff = (f, off) => { for (let u = 1; u < n; u++) for (let b = 0; b < n; b++) { let okk = true; for (let x = 0; x < n && okk; x++) if (f[off + x] !== (off ? n : 0) + md(u * x + b) && f[off + x] !== (off ? 0 : n) + md(u * x + b)) okk = false; if (okk) return [u, b]; } return null; };
        const extra = H2.find((h) => !hk.has(key(h)));
        console.log('chord', JSON.stringify(A), 'conj in H2 \\ H?', !hk.has(key(g)), 'conj side-keeping?', g[0] < n, 'extra elt of H2: notes', JSON.stringify(extra.slice(0, n).map((y) => y % n)), 'blocks', JSON.stringify(extra.slice(n).map((y) => y % n)), 'affine notes', JSON.stringify(aff(extra, 0)), 'affine blocks', JSON.stringify(aff(extra, n)), 'C on notes', JSON.stringify(nk)); }
      const agree = divs.filter((e) => orbitsKey(pw(t, n / e)) === orbitsKey(pw(c, n / e))); notInH.push({ H: H.length, H2: H2 ? H2.length : 'cap', conjInH2: ok2, agree }); } }
  add(tot ? (inH === tot ? 'all ' + tot + ' conjugate in H' : 'NOT in H: ' + (tot - inH) + ' of ' + tot + ', of those conjugate in H^(2): ' + in2 + ' ' + JSON.stringify(notInH.slice(0, 3))) : 'no R_2');
}
console.log(n, tally);
