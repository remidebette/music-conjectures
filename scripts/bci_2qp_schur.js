// The Schur ring of the group G of a web, restricted to the notes: basic sets = orbits of the
// stabilizer of note 0 on the notes (Schur; Wielandt, Finite Permutation Groups, Thm 24.1).
// For sampled structured chords on n notes: is G faithful on the notes, is the Schur ring
// cyclotomic (orbits of a group of units), a generalized wreath product (subgroups L < U with
// every basic set outside U a union of L-cosets, L > 0, U < ZMod n), and how this matches
// "G larger than its affine part" and the fibre kernels.
// Usage: node scripts/bci_2qp_schur.js scripts/bci_web_aut.js N SAMPLES [seed]
'use strict';
const { autGroup, haar, refine, search } = require(require('path').resolve(process.argv[2]));
const n = +process.argv[3], N = +process.argv[4]; let seed = +(process.argv[5] || 3);
const rnd = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const divs = []; for (let d = 2; d < n; d++) if (n % d === 0) divs.push(d);
const subs = [1, ...divs, n]; // subgroup of order k = multiples of n/k
const U = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) U.push(u);
function basicSets(A) {
  const g = haar(n, A), V = 2 * n; const base = []; for (let x = 0; x < V; x++) base.push(x < n ? 0 : 1);
  base[0] = 2; { const d = base.slice(); refine(g, base, d); }
  const comp = new Array(n).fill(-1); let k = 0;
  for (let w = 0; w < n; w++) {
    if (comp[w] >= 0) continue; comp[w] = k;
    for (let v = w + 1; v < n; v++) {
      if (comp[v] >= 0 || base[v] !== base[w]) continue;
      const ca = base.slice(), cb = base.slice(), f = Math.max(...base) + 1; ca[w] = f; cb[v] = f;
      if (!refine(g, ca, cb)) continue;
      if (search(g, ca, cb, { left: 2e5 })) comp[v] = k;
    }
    k++;
  }
  const sets = []; for (let i = 0; i < k; i++) sets.push([]); for (let x = 0; x < n; x++) sets[comp[x]].push(x);
  return sets;
}
function cyclotomic(sets) {
  // the basic set of 1 is an orbit of a unit group M; check all sets are M-orbits
  const s1 = sets.find((s) => s.includes(1)); if (!s1.every((x) => gcd(x, n) === 1)) return false;
  const M = s1; const id = new Map(); sets.forEach((s, i) => s.forEach((x) => id.set(x, i)));
  return sets.every((s) => s.every((x) => M.every((m) => id.get((m * x) % n) === id.get(x))) && M.every((m) => s.includes((m * s[0]) % n)));
}
function gwreath(sets) {
  // L of order l > 1, U of order u < n, L <= U: basic sets outside U are unions of L-cosets
  const out = [];
  for (const l of subs) for (const u of subs) {
    if (l === 1 || u === n || u % l !== 0) continue;
    const Ustep = n / u, Lstep = n / l;
    const ok = sets.every((s) => { if (s[0] % Ustep === 0) return true; const S = new Set(s); return s.every((x) => S.has((x + Lstep) % n)); });
    if (ok) out.push(l + '<' + u);
  }
  return out;
}
const seen = new Set(), st = {};
const bump = (k) => (st[k] = (st[k] || 0) + 1);
for (let t = 0; t < N; t++) {
  const d = divs[Math.floor(rnd() * divs.length)]; const pf = rnd(), pe = rnd() * (1 - pf); const A = [];
  for (let c = 0; c < d; c++) { const r = rnd(); if (r < pf) { for (let x = c; x < n; x += d) A.push(x); } else if (r < pf + pe) { } else { for (let x = c; x < n; x += d) if (rnd() < 0.5) A.push(x); } }
  if (A.length < 3 || A.length > n / 2) continue; A.sort((a, b) => a - b); if (seen.has(A.join())) continue; seen.add(A.join());
  const AS = new Set(A); let mult = 0; for (const u of U) { const uA = A.map((x) => (u * x) % n); let ok = false; for (let s = 0; s < n && !ok; s++) ok = uA.every((x) => AS.has((x + s) % n)); if (ok) mult++; }
  try {
    const G = autGroup(n, A); const nonAff = G.order > BigInt(n * mult);
    // faithful on notes: group fixing every note
    const Kn = autGroup(n, A, (x) => (x < n ? x : n));
    const sets = basicSets(A); const cyc = cyclotomic(sets), gw = gwreath(sets);
    const kind = cyc ? 'cyclotomic' : gw.length ? 'gen.wreath' : 'other';
    bump((nonAff ? 'nonAffine ' : 'affine ') + kind + (Kn.order > 1n ? ' (not faithful)' : ''));
    if ((nonAff && kind !== 'gen.wreath') || (!nonAff && kind !== 'cyclotomic')) console.log('NOTE', nonAff ? 'nonAffine' : 'affine', kind, JSON.stringify(A), String(G.order), JSON.stringify(sets.map((s) => s.length)));
  } catch (e) { bump('budget'); }
}
console.log(n, st);
