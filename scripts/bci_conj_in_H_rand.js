// Like bci_conj_in_H.js, for web groups too large to list: R_2 = x^{-1} R_1 x for random x in
// Aut(web) (every regular dihedral R_2 is of this form when BCI holds, so the sample is fair for
// the question asked: is <C> conjugate to T inside H = <R_1, R_2>, or else in H^(2)?).
// Usage: node scripts/bci_conj_in_H_rand.js n chordsfile [count] [samples] [CAP]
'use strict';
const { autGroup, comp } = require('./bci_twofibre.js');
const n = +process.argv[2]; const lines = require('fs').readFileSync(process.argv[3], 'utf8').trim().split('\n').slice(0, +(process.argv[4] || 1e9)).map(JSON.parse);
const SAMP = +(process.argv[5] || 20); const CAP = +(process.argv[6] || 200000); const V = 2 * n; const md = (x) => ((x % n) + n) % n;
const id = [...Array(V).keys()]; const inv = (f) => { const h = new Array(V); for (let x = 0; x < V; x++) h[f[x]] = x; return h; };
const key = (f) => f.join(',');
function closure(gens) { const seen = new Map([[key(id), id]]); const q = [id]; for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = key(h); if (!seen.has(k)) { if (seen.size >= CAP) return null; seen.set(k, h); q.push(h); } } return q; }
const cycKey = (c) => { const S = []; let g = c; for (let i = 1; i < n; i++) { S.push(key(g)); g = comp(c, g); } return S.sort().join('|'); };
let seed = 7; const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
const tally = {}; const add = (k) => { tally[k] = (tally[k] || 0) + 1; };
for (const A of lines) {
  const S = new Set(A); const M = new Array(V * V); for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { M[x * V + y] = 0; M[(n + x) * V + n + y] = 0; M[x * V + n + y] = S.has(md(y - x)) ? 2 : 1; M[(n + y) * V + x] = S.has(md(y - x)) ? 2 : 1; }
  let Ah; try { Ah = autGroup(M, V, new Array(V).fill(0)); } catch (e) { continue; }
  const t = id.map((x) => (x < n ? (x + 1) % n : n + ((x - n + 1) % n))); const d = id.map((x) => (x < n ? n + md(-x) : md(-(x - n))));
  const tK = cycKey(t); let x = id; let nIn = 0, n2 = 0, big = 0, sizes = new Set();
  for (let s = 0; s < SAMP; s++) {
    for (let k = 0; k < 30; k++) x = comp(Ah.gens[Math.floor(rnd() * Ah.gens.length)], x);
    const xi = inv(x); const c = comp(comp(xi, t), x); const sg = comp(comp(xi, d), x);
    const H = closure([t, d, c, sg]); if (!H) { big++; continue; } sizes.add(H.length);
    if (H.some((g) => cycKey(comp(comp(inv(g), c), g)) === tK)) { nIn++; continue; }
    const par = [...Array(V * V).keys()]; const find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
    for (const g of [t, d, c, sg]) for (let u = 0; u < V; u++) for (let v = 0; v < V; v++) { const a = find(u * V + v), b = find(g[u] * V + g[v]); if (a !== b) par[a] = b; }
    const col = new Map(); const M2 = new Array(V * V); for (let i = 0; i < V * V; i++) { const r = find(i); if (!col.has(r)) col.set(r, col.size); M2[i] = col.get(r); }
    const A2 = autGroup(M2, V, id.map((u) => M2[u * V + u])); const H2 = A2.order <= BigInt(CAP) ? closure(A2.gens) : null;
    const g2 = H2 && H2.find((g) => cycKey(comp(comp(inv(g), c), g)) === tK);
    if (g2 && process.env.DUMP) { const hk = new Set(H.map(key)); const ex = H2.filter((h) => !hk.has(key(h)) && h[0] < n);
      // describe an element of H^(2) \ H that keeps the sides: in CRT coordinates, multiplier on each prime coordinate by class mod each prime
      const ps = [2, 3, 5, 7, 11, 13].filter((q) => n % q === 0); const e = ex.find((h) => h.slice(0, n).every((y, i) => y === h[n + i] - n)) || ex[0];
      const desc = ps.map((pp) => { const by = {}; for (let y = 0; y < n; y++) { const k = ps.filter((q) => q !== pp).map((q) => y % q).join(','); const v = [e[y] % pp, e[(y + n / pp) % n] % pp]; by[k] = by[k] || new Set(); by[k].add(md(v[1] - v[0]) % pp); } return pp + ':' + JSON.stringify(Object.fromEntries(Object.entries(by).slice(0, 8).map(([k, v]) => [k, [...v]]))); });
      console.log('extra side-keeping elt (same on both sides: ' + e.slice(0, n).every((y, i) => y === e[n + i] - n) + '), multiplier on each p-coordinate by the other coordinates:', desc.join('  ')); }
    if (g2) n2++;
    if (process.env.KER) { // is <C> conjugate to T in <H, K_p>, K_p the kernel of Aut(web) on the orbits of T_p (p = KER)?
      const pp = +process.env.KER; const vcol = id.map((u) => (u < n ? u % (n / pp) : n + ((u - n) % (n / pp))));
      const Kp = autGroup(M, V, vcol); const HK = closure([t, d, c, sg, ...Kp.gens]);
      const okK = HK ? HK.some((g) => cycKey(comp(comp(inv(g), c), g)) === tK) : null; const TK = closure([t, c, ...Kp.gens]); const okT = TK ? TK.some((g) => cycKey(comp(comp(inv(g), c), g)) === tK) : null; add('conj in <T, C, K_' + pp + '> (no reflections): ' + okT); add('conj in <H, K_' + pp + '>: ' + okK + (HK ? ' |<H,K>| ' + HK.length + ' |K| ' + Kp.order : ''));
    } else add('NOT in H^(2) (or H^(2) above cap): ' + JSON.stringify(A) + ' |H| ' + H.length + ' |H2| ' + A2.order);
  }
  add('|Aut| ' + Ah.order + ': in H ' + nIn + ', only in H^(2) ' + n2 + ', H above cap ' + big + ' of ' + SAMP + ', |H| in ' + JSON.stringify([...sizes].sort((a, b) => a - b).slice(0, 6)));
}
console.log(n, tally);
