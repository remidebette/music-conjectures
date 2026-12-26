// The multiplier that removes a twist in the 2m argument (notes/problems/bci-2qp-draft.md,
// "The holonomy", (ii b)). For chords on n = 2m whose group has at most CAP elements: finds the
// twists lambda != 1 (odd parts of regular cyclic subgroups adding 1 on the even notes and lambda on
// the odd notes, in the coordinates of ZMod m), and checks: the sizes of the period groups of the
// two halves A_0, A_1; that lambda is a multiplier of both; and that G holds an element
// y -> lambda y + k on the even notes and y -> y + r on the odd notes (mu).
// Usage: node scripts/bci_2m_multiplier.js scripts/bci_web_aut.js n chordsfile CAP
'use strict';
const { autGroup } = require(require("path").resolve(process.argv[2])); const n = +process.argv[3], m = n / 2, CAP = +process.argv[5], V = 2 * n;
const chords = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').map(JSON.parse);
const comp = (f, g) => { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = f[g[x]]; return h; };
function closure(gens, cap) { const id = [...Array(V).keys()]; const seen = new Set([id.join()]); const q = [id];
  for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = h.join(); if (!seen.has(k)) { if (seen.size > cap) return null; seen.add(k); q.push(h); } } return q; }
const idx = []; for (let e = 0; e < 2; e++) { idx.push([]); for (let y = 0; y < m; y++) for (let x = 0; x < n; x++) if (x % 2 === e && x % m === y) idx[e].push(x); }
const half = (A, e) => A.filter((x) => x % 2 === e).map((x) => x % m);
const per = (S) => { const T = new Set(S); const P = []; for (let s = 0; s < m; s++) if (S.every((x) => T.has((x + s) % m))) P.push(s); return P; };
const periodicN = (A) => { const T = new Set(A); for (let s = 1; s < n; s++) if (A.every((x) => T.has((x + s) % n))) return true; return false; };
const transl = (S, R) => { const T = new Set(R); for (let s = 0; s < m; s++) if (S.every((x) => T.has((x + s) % m))) return s; return -1; };
const st = {}; const bump = (k) => (st[k] = (st[k] || 0) + 1);
for (const A of chords) {
  if (periodicN(A)) continue;
  const { order, gens } = autGroup(n, A); if (order > BigInt(CAP)) continue;
  const G = closure(gens, CAP);
  // twisted lambdas: d = (t_1 even, t_lam odd) with d = c^2, c regular
  const lams = new Set();
  for (const d of G) { let ok = true; for (let y = 0; y < m && ok; y++) ok = d[idx[0][y]] === idx[0][(y + 1) % m]; if (!ok) continue;
    let lam = -1; for (let l = 2; l < m && lam < 0; l++) { let f = true; for (let y = 0; y < m && f; y++) f = d[idx[1][y]] === idx[1][(y + l) % m]; if (f) lam = l; } if (lam < 0) continue;
    for (const c of G) { if (comp(c, c).join() !== d.join()) continue; const s = [0]; for (let i = 1; i < n; i++) s.push(c[s[i - 1]]); if (new Set(s).size < n) continue; const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]); if (new Set(r).size < n) continue; lams.add(lam); break; } }
  if (!lams.size) continue;
  const A0 = half(A, 0), A1 = half(A, 1);
  for (const lam of lams) {
    const mult0 = transl(A0.map((x) => (lam * x) % m), A0), mult1 = transl(A1.map((x) => (lam * x) % m), A1);
    let mu = false;
    for (const g of G) { const k = g[idx[0][0]] ; if (k % 2) continue; const kk = k % m; let ok = true; for (let y = 0; y < m && ok; y++) ok = g[idx[0][y]] === idx[0][(lam * y + kk) % m]; if (!ok) continue; const r = g[idx[1][0]]; if (r % 2 === 0) continue; const rr = r % m; for (let y = 0; y < m && ok; y++) ok = g[idx[1][y]] === idx[1][(y + rr) % m]; if (ok) { mu = true; break; } }
    const key = 'lam ' + lam + ': per0 ' + per(A0).length + ' per1 ' + per(A1).length + ', lam multiplier of A0 ' + (mult0 >= 0) + ' of A1 ' + (mult1 >= 0) + ', mu in G ' + mu;
    bump(key); if (!mu) console.log('NO MU', JSON.stringify(A), lam);
  }
}
console.log(n, st);
