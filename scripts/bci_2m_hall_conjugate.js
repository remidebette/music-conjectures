// For chords on n = 2m: for each regular cyclic C in G (listed in full; up to 20 per chord), look
// for g in G such that H = <T, C^g> is solvable and the pi(m)-part of |H| is m (odd primes of m).
// Then T_m and the odd part of C^g are Hall subgroups of H, so conjugate (P. Hall), and Lemma 2 of
// notes/problems/bci-2qp-draft.md conjugates C to T. Prints 'hall', 'solvable' (only a solvable H
// found) or 'none' per C.
// Chords file: one JSON chord per line. Solvability is tested on the exact derived series.
// Usage: node scripts/bci_2m_hall_conjugate.js scripts/bci_web_aut.js n chordsfile CAP
'use strict';
const { autGroup } = require(require('path').resolve(process.argv[2])); const n = +process.argv[3], m = n / 2, CAP = +process.argv[5]; const V = 2 * n;
const chords = require('fs').readFileSync(process.argv[4], 'utf8').trim().split('\n').map(JSON.parse);
const comp = (f, g) => { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = f[g[x]]; return h; };
const inv = (f) => { const h = new Array(V); for (let x = 0; x < V; x++) h[f[x]] = x; return h; };
function closure(gens, cap) { const id = [...Array(V).keys()]; const seen = new Map([[id.join(), id]]); const q = [id];
  for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = h.join(); if (!seen.has(k)) { if (seen.size > cap) return null; seen.set(k, h); q.push(h); } } return q; }
// exact derived series: the derived subgroup is the normal closure of the commutators of generators
function derived(gens) {
  const D = []; for (const a of gens) for (const b of gens) D.push(comp(comp(inv(a), inv(b)), comp(a, b)));
  let E = closure(D, Infinity); let keys = new Set(E.map((f) => f.join()));
  for (let grew = true; grew;) { grew = false; for (const d of D.slice()) for (const h of gens) { const c = comp(comp(inv(h), d), h); if (!keys.has(c.join())) { D.push(c); grew = true; } } if (grew) { E = closure(D, Infinity); keys = new Set(E.map((f) => f.join())); } }
  return { gens: D, size: E.length };
}
function solvable(gens, size) { let g = gens, s = size; for (;;) { if (s === 1) return true; const d = derived(g); if (d.size === s) return false; g = d.gens; s = d.size; } }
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
    // look for g in G with <T, C^g> solvable and with pi(m)-part m
    let best = 'none'; const ci = c;
    for (let j = 0; j < G.length && best !== 'hall'; j++) { const g = G[j]; const cg = comp(comp(inv(g), ci), g); const H = closure([t, cg], CAP); if (!solvable([t, cg], H.length)) continue; best = pipart(H.length) === m ? 'hall' : 'solvable'; }
    st[best] = (st[best] || 0) + 1; if (best !== 'hall') console.log(JSON.stringify(A), '|G|', G.length, best);
  }
}
console.log(n, st);
