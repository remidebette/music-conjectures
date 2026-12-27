// The twist left in case (ii) of the 2m argument (notes/problems/bci-2qp-draft.md, "The
// holonomy"). For chords on n = 2m, lists the elements of G that add m + 1 on the even notes
// (one step of ZMod m) and an even d on the odd notes; lambda = d mod m. Prints, per chord, the
// lambda that occur as c^2 for a c in G regular on notes and blocks; lambda != 1 is a twisted
// odd part. Chords with a period are skipped.
// Usage: node scripts/bci_2m_twist.js scripts/bci_web_aut.js n chordsfile CAP
'use strict';
const { autGroup } = require(require("path").resolve(process.argv[2])); const n = +process.argv[3], m = n / 2, CAP = +process.argv[5], V = 2 * n;
const chords = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').map(JSON.parse);
const comp = (f, g) => { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = f[g[x]]; return h; };
const inv = (f) => { const h = new Array(V); for (let x = 0; x < V; x++) h[f[x]] = x; return h; };
function closure(gens, cap) { const id = [...Array(V).keys()]; const seen = new Set([id.join()]); const q = [id];
  for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = h.join(); if (!seen.has(k)) { if (seen.size > cap) return null; seen.add(k); q.push(h); } } return q; }
const ordm = (l) => { let k = 1, x = l % m; while (x !== 1) { x = (x * l) % m; k++; if (k > m) return -1; } return k; };
const periodicN = (A) => { const T = new Set(A); for (let s = 1; s < n; s++) if (A.every((x) => T.has((x + s) % n))) return true; return false; };
const st = {};
for (const A of chords) {
  if (periodicN(A)) continue;
  const { order, gens } = autGroup(n, A); if (order > BigInt(CAP)) continue;
  const G = closure(gens, CAP); const lams = new Set(); const pure = new Set();
  for (const d of G) { // d translates even notes by m+1 and odd notes by an even amount
    let ok = true; for (let x = 0; x < n && ok; x += 2) ok = d[x] === (x + m + 1) % n; if (!ok) continue;
    const e = (d[1] - 1 + n) % n; if (e % 2) continue; for (let x = 1; x < n && ok; x += 2) ok = d[x] === (x + e) % n; if (!ok) continue;
    // is d the square of a regular element? (some c in G with c^2 = d and c regular on notes and blocks)
    const lam = e % m;
    let sq = false; for (const c of G) { if (comp(c, c).join() !== d.join()) continue; const s = [0]; for (let i = 1; i < n; i++) s.push(c[s[i - 1]]); if (new Set(s).size < n) continue; const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]); if (new Set(r).size < n) continue; sq = true; break; }
    lams.add(lam); if (sq) pure.add(lam);
  }
  for (const l of pure) if (l !== 1) { const k = 'lambda ' + l + ' (order ' + ordm(l) + ')'; st[k] = (st[k] || 0) + 1; }
  if ([...pure].some((l) => l !== 1)) console.log(JSON.stringify(A), [...pure].join(','));
}
console.log(n, st);
