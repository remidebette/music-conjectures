// For chords on n = 2m: for regular cyclic C in G (listed in full), H = <T, C>. Report |H|, the
// pi(m)-part of |H| against m, and whether H is solvable (derived series by closure).
// Chords file: one JSON chord per line. Solvability is tested on a derived series built from 40
// random commutators per step, so a 'not solvable' answer is certain, a 'solvable' one probable.
// Usage: node scripts/bci_2m_hall_probe.js scripts/bci_web_aut.js n chordsfile CAP
'use strict';
const { autGroup } = require(require('path').resolve(process.argv[2])); const n = +process.argv[3], m = n / 2, CAP = +process.argv[5]; const V = 2 * n;
const chords = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').map(JSON.parse);
const comp = (f, g) => { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = f[g[x]]; return h; };
const inv = (f) => { const h = new Array(V); for (let x = 0; x < V; x++) h[f[x]] = x; return h; };
function closure(gens, cap) { const id = [...Array(V).keys()]; const seen = new Map([[id.join(), id]]); const q = [id];
  for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = h.join(); if (!seen.has(k)) { if (seen.size > cap) return null; seen.set(k, h); q.push(h); } } return q; }
function solvable(G) { let H = G; for (let it = 0; it < 30; it++) { if (H.length === 1) return true; const gens = []; for (let i = 0; i < 40; i++) { const a = H[Math.floor(Math.random() * H.length)], b = H[Math.floor(Math.random() * H.length)]; gens.push(comp(comp(inv(a), inv(b)), comp(a, b))); } const D = closure(gens, H.length + 1); if (D.length === H.length) return false; H = D; } return true; }
const pim = []; { let x = m; for (let p = 3; p <= x; p += 2) if (x % p === 0) { pim.push(p); while (x % p === 0) x /= p; } }
const pipart = (N) => { let r = 1; for (const p of pim) while (N % p === 0) { N /= p; r *= p; } return r; };
const t = []; for (let x = 0; x < n; x++) t.push((x + 1) % n); for (let x = 0; x < n; x++) t.push(n + ((x + 1) % n));
const st = {};
for (const A of chords) {
  const { order, gens } = autGroup(n, A); if (order > BigInt(CAP)) continue;
  const G = closure(gens, CAP); if (!G) continue;
  let k = 0;
  for (const c of G) {
    const s = [0]; for (let i = 1; i < n; i++) s.push(c[s[i - 1]]); if (new Set(s).size < n) continue;
    const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]); if (new Set(r).size < n) continue;
    if (c.every((y, x) => y === t[x])) continue; if (++k > 20) break;
    const H = closure([t, c], CAP); const key = 'pi-part ' + (pipart(H.length) === m ? '= m' : '> m') + (solvable(H) ? ', solvable' : ', NOT solvable');
    st[key] = (st[key] || 0) + 1;
    if (pipart(H.length) !== m) console.log(JSON.stringify(A), '|G|', G.length, '|H|', H.length);
  }
}
console.log(n, st);
