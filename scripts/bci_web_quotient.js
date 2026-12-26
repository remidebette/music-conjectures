// The radical (kind W) case of the structure question (notes/problems/bci-2qp-draft.md, "Toward the
// structure theorem"). For chords on n notes: the Schur ring of G on the notes (orbits of the
// stabilizer of note 0), its pairs L < U of subgroups with every basic set outside U a union of
// cosets of L (the generalized wreath condition), and for each such L: whether the cosets of L are
// blocks of G on notes and on blocks, the order of the image Gbar of G on those cosets, and the
// order of the full group of the quotient web (notes y + L, blocks z + L, coloured by
// |A ∩ (z - y + L)|). Induction on n would need Gbar to be that full group.
// Usage: node scripts/bci_web_quotient.js scripts/bci_web_aut.js n chordsfile [CAP]
'use strict';
const { autGroup } = require(require('path').resolve(process.argv[2]));
const n = +process.argv[3]; const chords = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').map(JSON.parse);
const CAP = BigInt(process.argv[5] || '100000');
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const comp = (f, g) => f.map((_, x) => f[g[x]]);
function closureSize(gens, V) { const id = [...Array(V).keys()]; const seen = new Set([id.join()]); const q = [id];
  for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = h.join(); if (!seen.has(k)) { seen.add(k); q.push(h); } } return q.length; }
// order of the automorphism group of a coloured complete digraph on V points (refinement + search)
function autOrder(M, V) {
  const refine = (ca, cb) => { for (;;) { const sig = (col, x) => col[x] + ':' + Array.from({ length: V }, (_, y) => M[x * V + y] * 4096 + col[y]).sort((p, q) => p - q).join(',');
    const sa = [], sb = []; for (let x = 0; x < V; x++) { sa.push(sig(ca, x)); sb.push(sig(cb, x)); } const keys = [...new Set(sa.concat(sb))].sort(); const id = new Map(keys.map((s, i) => [s, i]));
    const ha = new Array(keys.length).fill(0), hb = new Array(keys.length).fill(0); const before = new Set(ca).size;
    for (let x = 0; x < V; x++) { ca[x] = id.get(sa[x]); cb[x] = id.get(sb[x]); ha[ca[x]]++; hb[cb[x]]++; } for (let i = 0; i < keys.length; i++) if (ha[i] !== hb[i]) return false; if (keys.length === before) return true; } };
  const search = (ca, cb) => { const size = new Map(); for (const x of ca) size.set(x, (size.get(x) || 0) + 1); let cell = -1, best = Infinity; for (const [c, s] of size) if (s > 1 && s < best) { best = s; cell = c; }
    if (cell < 0) { const pos = new Map(); for (let y = 0; y < V; y++) pos.set(cb[y], y); const f = ca.map((c) => pos.get(c)); for (let x = 0; x < V; x++) for (let y = 0; y < V; y++) if (M[x * V + y] !== M[f[x] * V + f[y]]) return null; return f; }
    const x = ca.indexOf(cell), fresh = Math.max(...ca, ...cb) + 1; for (let y = 0; y < V; y++) { if (cb[y] !== cell) continue; const na = ca.slice(), nb = cb.slice(); na[x] = fresh; nb[y] = fresh; if (!refine(na, nb)) continue; const r = search(na, nb); if (r) return r; } return null; };
  let c = new Array(V).fill(0); refine(c, c.slice()); let ord = 1n;
  for (;;) { const size = new Map(); for (const x of c) size.set(x, (size.get(x) || 0) + 1); let cell = -1, best = Infinity; for (const [col, s] of size) if (s > 1 && s < best) { best = s; cell = col; }
    if (cell < 0) break; const v = c.indexOf(cell), fresh = Math.max(...c) + 1; let orbit = 0;
    for (let w = 0; w < V; w++) { if (c[w] !== cell) continue; if (w === v) { orbit++; continue; } const na = c.slice(), nb = c.slice(); na[v] = fresh; nb[w] = fresh; if (!refine(na, nb)) continue; if (search(na, nb)) orbit++; }
    ord *= BigInt(orbit); const nc = c.slice(); nc[v] = fresh; refine(nc, nc.slice()); c = nc; }
  return ord;
}
const periodic = (A) => { const T = new Set(A); for (let s = 1; s < n; s++) if (A.every((x) => T.has((x + s) % n))) return true; return false; };
const disconnected = (A) => A.reduce((g, x) => gcd(g, (x - A[0] + n) % n), n) > 1;
const divs = []; for (let d = 1; d <= n; d++) if (n % d === 0) divs.push(d);
const st = {}; const bump = (k) => (st[k] = (st[k] || 0) + 1); const shown = [];
for (const A of chords) {
  if (periodic(A) || disconnected(A)) continue;
  const { order, gens } = autGroup(n, A); if (order > CAP) { bump('above cap'); continue; }
  // basic sets: orbits of the stabilizer of 0 = orbit of (0, x) under G on pairs
  const id = new Int32Array(n * n).fill(-1); let k = 0;
  for (let s = 0; s < n * n; s++) { if (id[s] >= 0) continue; const q = [s]; id[s] = k; for (let i = 0; i < q.length; i++) { const x = (q[i] / n) | 0, y = q[i] % n; for (const g of gens) { const t = g[x] * n + g[y]; if (id[t] < 0) { id[t] = k; q.push(t); } } } k++; }
  const basic = (x) => id[x];
  let any = false;
  for (const u of divs) for (const l of divs) {
    if (l === 1 || u === n || u % l) continue; const U = n / u, L = n / l; // U, L: generators of the subgroups of orders u, l
    let ok = true; for (let x = 0; x < n && ok; x++) { if (x % U === 0) continue; if (basic(x) !== basic((x + L) % n)) ok = false; }
    if (!ok) continue; any = true;
    const q = n / l; // quotient note clock ZMod (n / l): coset of x is x mod L... cosets of the subgroup generated by L = residues mod L
    const V = 2 * L; const cosetN = (x) => x % L, cosetB = (z) => L + (z % L);
    // block system check and image
    let blocks = true; const img = [];
    for (const g of gens) { const f = new Array(V).fill(-1); for (let x = 0; x < n && blocks; x++) { const a = cosetN(x), b = cosetN(g[x]); if (f[a] < 0) f[a] = b; else if (f[a] !== b) blocks = false; }
      for (let z = 0; z < n && blocks; z++) { const a = cosetB(z), b = L + ((g[n + z] - n) % L); if (f[a] < 0) f[a] = b; else if (f[a] !== b) blocks = false; } img.push(f); }
    if (!blocks) { bump('L-cosets not blocks on both sides'); continue; }
    const gbar = closureSize(img, V);
    const S = new Set(A); const M = new Array(V * V).fill(0);
    for (let a = 0; a < L; a++) for (let b = 0; b < L; b++) { M[a * V + b] = 1000; M[(L + a) * V + (L + b)] = 2000; let c = 0; for (let t = 0; t < l; t++) if (S.has(((b - a) % L + L) % L + t * L)) c++; M[a * V + L + b] = c; M[(L + b) * V + a] = 500 + c; }
    const full = Number(autOrder(M, V));
    const key = 'wreath L of order ' + l + ': Gbar ' + (gbar === full ? '=' : '<') + ' full group of the quotient web';
    bump(key); if (gbar !== full && shown.length < 6) shown.push(JSON.stringify(A) + ' L ' + l + ' U ' + u + ' |Gbar| ' + gbar + ' full ' + full);
  }
  if (!any) bump('no wreath condition');
}
console.log(n, st); for (const s of shown) console.log('  ', s);
