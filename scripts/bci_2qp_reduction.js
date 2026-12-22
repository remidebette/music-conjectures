// The reduction lemma, tested: when the group G of the web of a chord A on n notes is larger than
// its affine part, is A built from a smaller note clock in one of two ways?
//   W (generalized wreath): subgroups 0 < L <= U < ZMod n and a coset t + U such that
//     A minus t + U is a union of cosets of L. Then adding an element of L on each coset of U
//     (the same on notes and blocks) keeps the web.
//   T (tensor with a complete factor): a factor d >= 4 of n with gcd(d, n / d) = 1 and a
//     translate A - t whose fibres along the subgroup D of order d are each empty, the point of D,
//     all of the coset but that point, or the whole coset. Then Sym(d) on the D coordinate (by
//     the Chinese remainder theorem) keeps the web.
// Both make G larger than its affine part; the question is the converse.
// Usage: node scripts/bci_2qp_reduction.js scripts/bci_web_aut.js N SAMPLES [seed]
'use strict';
const { autGroup } = require(require('path').resolve(process.argv[2]));
const n = +process.argv[3], N = +process.argv[4]; let seed = +(process.argv[5] || 11);
// mulberry32 (the multiply-and-modulo generator of the older scripts loses precision in doubles
// and falls into short cycles)
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const mod = (x) => ((x % n) + n) % n;
const divs = []; for (let d = 2; d < n; d++) if (n % d === 0) divs.push(d);
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const crt = divs.filter((d) => d >= 4 && gcd(d, n / d) === 1);

// W: orders l | u, l > 1, u < n; U = multiples of n/u, L = multiples of n/l
function isW(A) {
  const S = new Set(A);
  for (const u of [1, ...divs]) for (const l of divs) {
    if (u % l !== 0) continue; const us = n / u, ls = n / l;
    for (let c = 0; c < us; c++) {
      let ok = true;
      for (const x of A) { if (x % us === c) continue; if (!S.has((x + ls) % n)) { ok = false; break; } }
      if (ok) return l + '<=' + u + '@' + c;
    }
  }
  return null;
}
// T: D = multiples of n/d; the point of D in the coset k + D is the one that is 0 modulo d
function isT(A) {
  for (const d of crt) {
    const e = n / d; // cosets of D are the classes modulo e
    for (let t = 0; t < n; t++) {
      const S = new Set(A.map((x) => mod(x - t))); let ok = true;
      for (let k = 0; k < e && ok; k++) {
        let cnt = 0, pt = -1; for (let x = k; x < n; x += e) { if (x % d === 0) pt = x; if (S.has(x)) cnt++; }
        const hasPt = S.has(pt);
        ok = cnt === 0 || cnt === d || (cnt === 1 && hasPt) || (cnt === d - 1 && !hasPt);
      }
      if (ok) return 'd=' + d + '@' + t;
    }
  }
  return null;
}
// T in general: a factor d coprime to n / d whose fibres (in the coordinate of ZMod d) are all
// empty, full, one set R or its complement, where the web of R on d notes is larger than affine
// (R a point: Sym(d); R a difference set with a 2-transitive group, as the Fano plane on 7)
const affCache = new Map();
function nonAffineOn(d, R) {
  const key = d + ':' + R.join(); if (affCache.has(key)) return affCache.get(key);
  const S = new Set(R); let mult = 0;
  for (let u = 1; u < d; u++) { if (gcd(u, d) !== 1) continue; const uR = R.map((x) => (u * x) % d); let ok = false; for (let s = 0; s < d && !ok; s++) ok = uR.every((x) => S.has((x + s) % d)); if (ok) mult++; }
  const r = autGroup(d, R).order > BigInt(d * mult); affCache.set(key, r); return r;
}
function isTgen(A) {
  const S = new Set(A);
  for (const d of divs) {
    if (gcd(d, n / d) !== 1 || d < 4) continue; const e = n / d; const fib = new Set();
    for (let k = 0; k < e; k++) { const f = []; for (let x = k; x < n; x += e) if (S.has(x)) f.push(x % d); f.sort((a, b) => a - b); if (f.length && f.length < d) fib.add(f.join()); }
    const fs = [...fib].map((s) => s.split(',').map(Number)); if (!fs.length) continue;
    const R = fs[0], RS = new Set(R);
    if (!fs.every((f) => f.join() === R.join() || (f.length === d - R.length && f.every((x) => !RS.has(x))))) continue;
    const small = R.length <= d / 2 ? R : [...Array(d).keys()].filter((x) => !RS.has(x));
    if (small.length && nonAffineOn(d, small)) return 'd=' + d + ' R=' + JSON.stringify(R);
  }
  return null;
}
// samplers
function structured() {
  const d = divs[ri(divs.length)], pf = rnd(), pe = rnd() * (1 - pf), A = [];
  for (let c = 0; c < d; c++) { const r = rnd(); if (r < pf) for (let x = c; x < n; x += d) A.push(x); else if (r >= pf + pe) for (let x = c; x < n; x += d) if (rnd() < 0.5) A.push(x); }
  return A;
}
function tensor() {
  if (!crt.length) return structured();
  const d = crt[ri(crt.length)], e = n / d, A = [];
  for (let k = 0; k < e; k++) { const ty = ri(4); for (let x = k; x < n; x += e) { const pt = x % d === 0; if (ty === 1 || (ty === 2 && pt) || (ty === 3 && !pt)) A.push(x); } }
  return A;
}
function nested() {
  const u = [1, ...divs][ri(divs.length + 1)], ls = divs.filter((l) => u % l === 0); if (!ls.length) return structured();
  const l = ls[ri(ls.length)], us = n / u, A = [], inner = rnd() < 0.5 ? tensor() : structured(), IS = new Set(inner);
  for (let x = 0; x < n; x += us) if (IS.has(x) || rnd() < 0.3) A.push(x);
  const full = new Map(); for (let x = 0; x < n; x++) { if (x % us === 0) continue; const r = x % (n / l); if (!full.has(r)) full.set(r, rnd() < 0.3); if (full.get(r)) A.push(x); }
  return A;
}
function orbitUnion() {
  // union of orbits of a random cyclic group of units, plus a few stray notes
  const m = units[ri(units.length)], A = new Set();
  for (let k = 0; k < 1 + ri(3); k++) { let x = ri(n); for (let i = 0; i < n; i++) { A.add(x); x = (x * m) % n; if (A.has(x)) break; } }
  if (rnd() < 0.3) A.add(ri(n));
  return [...A];
}
function random() { const A = []; const k = 3 + ri(n / 2 - 2); while (A.length < k) { const x = ri(n); if (!A.includes(x)) A.push(x); } return A; }
const samplers = [structured, tensor, nested, orbitUnion, random];
const seen = new Set(), st = {}; const bump = (k) => (st[k] = (st[k] || 0) + 1);
for (let t = 0; t < N; t++) {
  if (t && t % 200 === 0) console.log('after', t, JSON.stringify(st));
  const which = t % samplers.length; let A = [...new Set(samplers[which]().map(mod))];
  if (A.length < 3 || A.length > n / 2) continue; A.sort((a, b) => a - b);
  if (seen.has(A.join())) continue; seen.add(A.join());
  const AS = new Set(A); let mult = 0;
  for (const u of units) { const uA = A.map((x) => (u * x) % n); let ok = false; for (let s = 0; s < n && !ok; s++) ok = uA.every((x) => AS.has((x + s) % n)); if (ok) mult++; }
  let G; try { G = autGroup(n, A); } catch (e) { bump('budget'); continue; }
  const nonAff = G.order > BigInt(n * mult); const w = isW(A), tt = w ? null : isT(A) || isTgen(A);
  const kind = (nonAff ? 'larger' : 'affine') + ' ' + (w ? 'W' : tt ? 'T' : '-');
  bump(samplers[which].name + ': ' + kind);
  if ((nonAff && !w && !tt) || (!nonAff && (w || tt))) console.log('CHECK', kind, JSON.stringify(A), String(G.order), n * mult, w || tt || '');
}
console.log(n, st);
