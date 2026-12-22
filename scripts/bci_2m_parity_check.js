// Checks two steps of the 2m argument in notes/problems/bci-2qp-draft.md ("The holonomy").
// n = 2m, m odd; A_e = residues x of ZMod m with (e, x) in A under ZMod n = ZMod 2 x ZMod m.
// (F) A_0, A_1 aperiodic in ZMod m and A_1 not a translate of A_0. Under (F) the stabilizer K of
//     the two parity classes of notes should act faithfully on the even notes.
// (P) every regular cyclic C in G (notes and blocks) has a G-conjugate whose odd part has the
//     parity classes as its orbits on the notes (Muzychuk-Ponomarenko, Theorem 2.1).
// Usage: node scripts/bci_2m_parity_check.js scripts/bci_web_aut.js n chordsfile CAP
'use strict';
const { autGroup } = require(require('path').resolve(process.argv[2]));
const n = +process.argv[3], m = n / 2, CAP = +process.argv[5], V = 2 * n;
const chords = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').map(JSON.parse);
const comp = (f, g) => { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = f[g[x]]; return h; };
const inv = (f) => { const h = new Array(V); for (let x = 0; x < V; x++) h[f[x]] = x; return h; };
function closure(gens, cap) { const id = [...Array(V).keys()]; const seen = new Set([id.join()]); const q = [id];
  for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = h.join(); if (!seen.has(k)) { if (seen.size > cap) return null; seen.add(k); q.push(h); } } return q; }
// CRT: x in ZMod n <-> (x mod 2, x mod m)
const half = (A, e) => A.filter((x) => x % 2 === e).map((x) => x % m).sort((a, b) => a - b);
const periodic = (S) => { const T = new Set(S); for (let s = 1; s < m; s++) if (S.every((x) => T.has((x + s) % m))) return true; return false; };
const translate = (S, R) => { if (S.length !== R.length) return false; const T = new Set(R); for (let s = 0; s < m; s++) if (S.every((x) => T.has((x + s) % m))) return true; return false; };
const st = {}; const bump = (k) => (st[k] = (st[k] || 0) + 1);
for (const A of chords) {
  const A0 = half(A, 0), A1 = half(A, 1);
  const F = A0.length > 0 && A1.length > 0 && A0.length < m && A1.length < m && !periodic(A0) && !periodic(A1) && !translate(A0, A1);
  const { order, gens } = autGroup(n, A); if (order > BigInt(CAP)) { bump('skipped'); continue; }
  const G = closure(gens, CAP);
  const K = G.filter((g) => { const e = g[0] % 2; for (let x = 0; x < n; x += 2) if (g[x] % 2 !== e) return false; return true; });
  const why = F ? 'F' : !A0.length || !A1.length || A0.length === m || A1.length === m ? 'half empty or full' : periodic(A0) || periodic(A1) ? 'half periodic' : 'A_1 a translate of A_0';
  const faithful = K.filter((g) => { for (let x = 0; x < n; x += 2) if (g[x] !== x) return false; return true; }).length === 1;
  bump(why + (faithful ? ': faithful on even notes' : ': NOT faithful'));
  // (P)
  let bad = 0, cnt = 0;
  for (const c of G) {
    const s = [0]; for (let i = 1; i < n; i++) s.push(c[s[i - 1]]); if (new Set(s).size < n) continue;
    const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]); if (new Set(r).size < n) continue;
    if (++cnt > 20) break;
    const c2 = comp(c, c); let ok = false;
    for (const g of G) { const d = comp(comp(inv(g), c2), g); let fine = true; for (let x = 0; x < n && fine; x++) fine = d[x] % 2 === x % 2; if (fine) { ok = true; break; } }
    if (!ok) bad++;
  }
  bump(bad ? 'P fails' : 'P holds');
}
console.log(n, st);
