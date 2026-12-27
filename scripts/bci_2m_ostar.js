// Probe of (O*) for n = 2m with k = 5 odd primes at level 2 (notes/problems/bci-2m-ostar.md; read-only:
// nothing here is used by a proof). Helpers are copied from scripts/bci_2m_k5.js, which runs its own main
// on load, so it is not required here.
// Shape (30030 = 2·3·5·7·11·13 unless other primes are given): Z_{2q} positions at level 2, H_2 = 0
// (N*_2 = {0}, one level-2 component per 2-fibre), one cluster. Row 0 is the inside row; rows D = 1..5
// are B-rows (constant in y2) or empty. B-rows at even D and at odd D take their roles from two lists:
// that is what lets a level be seen by the B-rows of even D only, so that it has two classes
// ({0, 2, 4} and {1, 3, 5}) and θ_{0,u} may carry a multiplier −1 there on the odd components (a *bad*
// level, bci-2m-ostar.md section 1).
// c' = π (t κ) π^{-1}, π uniform with y2-multiplier 2 on odd positions and 1 on even ones (a non-trivial
// class at level 2), and, at each level of the family's list SG, multiplier −1 on odd positions: so c' has
// y2-multipliers 2, 1/2 alternately and multiplier −1 at the levels of SG on every fibre, and the inside
// slices satisfy A_{2e} = (−1 at SG)(A_e) without being symmetric. This is what makes the map on y2
// alone fail (the weak point of scripts/bci_2m_k5.js). κ: a shear (y5 += g(y4), y4 += g(y3)) or none. A
// shear by a function g of Z_{p4} into Z_{p5} that is not constant fills every y5-row at d4 ≠ 0 of the
// orbit closure (g(y + d) − g(y) is not constant in y), so it makes 5 nested over 4; the families that
// need a joint y4–y5 structure take κ = none and get it from the free choice of the y5-rows at each d4.
// Families (row 0 closures; B-roles at even D | odd D; SG; κ):
//   C5   5 nested over 3 inside, 5 not seen by B-rows | T3, T34 | T3, T34 | SG 5   Lemma C applies
//   O2s  row 0 sees 3, 4 (not 5) | S35 | T3 | SG 4, 5 (4 inside only, 5 B-rows only)  Lemma C applies
//   F5   5 nested over 3 and 4 | S5 (sees 3, 4, 5), T34, T3 | T3, T34 | SG 5   Lemma F applies
//   F4   4 nested over 3, row 0 misses 5 | S4 (sees 3, 4) | T3, T35 | SG 4    Lemma F applies
//   O5   5 nested over 3 only (rows at d3 = 0 vary with d4) | S5o, T34, T3 | T3, T34 | SG 5   open: Lemma F's
//        nest between 4 and 5 fails
//   O43  4 nested over 3, 5 free | S (3, 4, 5) | T35, T3 | SG 4             open: bad 4 below the good 5 of L_c
//   O45  4 over 3, 5 over 3 and 4 | S45 | T3 | SG 4, 5                       open: two bad levels
//   O43q, O45q  as O43, O45 with multiplier 3 (order 5 mod 11) at level 4 on odd positions
//   X45, X45b   crossing classes: 4 seen by the joining row at 3 (classes u mod 3), 5 by those at 2, 4
//               (classes u mod 2); multipliers 3^(pos mod 3) at level 4, (−1)^pos at level 5
//   R2, R2q     L_in = {3, 4}; joining rows at even D see 3, 4, 5 (4 over 3), at odd D see 3, 5 (5 outside)
//   (the last six: bci-2m-ostar2.md section 5)
//   O2          (O′) with 3 bad below the global 4 (Lemma F does not apply): 3 seen inside and by the rows
//               at 2, 4; 4 by every row; 5 outside, by the row at 3 only (multiplier −1 at 3 by parity only)
//   O1, O1q     (O′): 4 inside, bad, seen by the joining rows at 2, 4; 5 outside, seen by the row at 3 only
//               (bci-2m-ostar3.md section 4)
// Tests, for c', unit powers of it, and elements c' λ (λ a y4- or y5-translation constant on components):
//   babai  conjType (fail = a BCI counterexample, printed with the chord)
//   psi    class-step maps Ψ = Φ_0 ∘ M_u^{-1} (M_u fixes y2; its y_l-part is the l-part of a source map,
//          evaluated at the input point), checked to be a web automorphism and uniform:
//          y2only   every level from θ_{0,u} (this is Φ_0 on y2 and the identity above)
//          lemmaC   levels of L_B from θ_{0,u}, levels of L_in \ L_B from θ_{0,u}^M (y2-part killed)
//          lemmaF   as lemmaC, but each bad level from θ_{b,u}, b the base of the class of u at that level
//          perLevel every level from θ_{a_l(u),u}, a_l(u) the base of the l-class (the (O4*) candidate)
//          perLevelPow  every level from the ϖ'-part of θ_{a_l(u),u}; iotaIn: the map ι of bci-2m-ostar3.md
//                   section 3 checked on the inside row only
//          lemmaG   Lemma G* of bci-2m-ostar2.md: L_B-parts from ζ_u = Y(u) θ_{b_1(u),u}, the rest of L_in from
//                   ι_u = Y(u) (θ_{b_1(u),u})_{ϖ'}; lemmaG0 the same with Y = 1 (a control); lemmaGp Lemma G*′
//                   of bci-2m-ostar3.md (outside levels from ξ_u = T_j(u) θ_{b_j(u),u}), tag OUTP when (Out′) fails
//   probes indXY (crossing levels X < Y: the Y-part of θ does not depend on y_X), powL (the L-part of
//          θ_{a_L(u),u} equals that of its ϖ'-part); IND-FAIL is printed when (Ind) fails
//   tags   L_in, L_B, L_c = L_in ∩ L_B, the bad levels, the nests, (H*), and whether the hypotheses of
//          Lemma C and Lemma F hold.
// Usage: node scripts/bci_2m_ostar.js P1,..,P5 FAMILIES COUNT CHORDS SEED TIMELIMIT_S
//   OS_POW unit powers per chord (default 1), OS_LAMBDA elements c' λ per chord (default 2), OS_MIX regular
//   words in c', its unit powers, t and the λ per chord (default 0), OS_RHO
//   density scale (default 0.5), OS_MAXA largest chord (default 7000), OS_HALVES_ONLY=1 only the map of
//   bci-2m-class-step-uniform.md (and Babai), OS_Y2RAND=1 random y2-multipliers of π by position mod 6.
//   A line CHORD with the running tallies is printed after each chord (the last one counts if a run is cut off).
'use strict';
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); if (m === 1) return 0; for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const P = (process.argv[2] || '3,5,7,11,13').split(',').map(Number);
const FAMS = (process.argv[3] || 'C5,O2s,F5,F4,O5,O43,O45,O43q,O45q,X45,X45b,R2,R2q').split(',');
const COUNT = +(process.argv[4] || 4), CHORDS = +(process.argv[5] || 2);
let seed = +(process.argv[6] || 1);
const TL = +(process.argv[7] || 280) * 1000, NPOW = +(process.env.OS_POW ?? 1), NLAM = +(process.env.OS_LAMBDA ?? 2), NMIX = +(process.env.OS_MIX ?? 0);
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const pick = (a) => a[ri(a.length)];

const k = P.length; if (k !== 5) throw new Error('k = 5 only');
const N = [2], M = [];
for (let i = 0; i < k; i++) N.push(N[i] * P[i]);
const n = N[k], V = 2 * n;
for (let i = 0; i <= k; i++) M.push(n / N[i]);
const MODS = [2, ...P];
const E = MODS.map((m) => { const o = n / m; return (o * inv(o % m, m)) % n; });
const enc = (v) => { let x = 0; for (let j = 0; j <= k; j++) x += v[j] * E[j]; return x % n; };
const dec = (x) => MODS.map((m) => x % m);
const MAXA = +(process.env.OS_MAXA || 7000);
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const CE = []; for (let i = 0; i <= k; i++) { CE.push([]); for (let j = i; j < k; j++) { const o = M[i] / P[j]; CE[i][j] = o === 1 ? 1 % M[i] : (o * inv(o % P[j], P[j])) % M[i]; } }
const M2Q = N[1];
// ϖ: the primes of p2 (p2 − 1)
const VARPI = (() => { const s = new Set(), x = P[1] * (P[1] - 1); let y = x; for (let p = 2; p <= y; p++) while (y % p === 0) { s.add(p); y /= p; } return [...s]; })();

// ---------- permutations of the web (notes 0..n−1, blocks n..2n−1) ----------
const compose = (a, b) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; };
const ident = () => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = x; return r; };
const inverse = (a) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[a[x]] = x; return r; };
const power = (c, e) => { if (e < 0) { c = inverse(c); e = -e; } let r = ident(), b = c; while (e > 0) { if (e & 1) r = compose(b, r); e = Math.floor(e / 2); if (e) b = compose(b, b); } return r; };
const tpow = (e) => { const r = new Int32Array(V); for (let x = 0; x < n; x++) { r[x] = md(x + e, n); r[n + x] = n + md(x + e, n); } return r; };
const pair = (f, g) => { const c = new Int32Array(V); for (let x = 0; x < n; x++) { c[x] = f[x]; c[n + x] = n + g[x]; } return c; };
function regular(c) { let x = 0, kk = 0; do { x = c[x]; kk++; } while (x !== 0 && kk <= n); if (kk !== n) return false; x = n; kk = 0; do { x = c[x]; kk++; } while (x !== n && kk <= n); return kk === n; }
function induced(c, m) {
  const fn = new Int32Array(m).fill(-1), fb = new Int32Array(m).fill(-1);
  for (let x = 0; x < n; x++) {
    if (c[x] >= n) return null;
    const a = x % m, b = c[x] % m, e = (c[n + x] - n) % m;
    if (fn[a] < 0) fn[a] = b; else if (fn[a] !== b) return null;
    if (fb[a] < 0) fb[a] = e; else if (fb[a] !== e) return null;
  }
  return { fn, fb };
}
const transl = (f, m) => { const a = md(f[0], m); for (let u = 0; u < m; u++) if (f[u] !== md(u + a, m)) return null; return a; };
function levelMap(c, side, pos, L, hi) {
  const v = dec(pos % N[L - 1]).slice(0, L); const p = P[L - 1], off = side * n;
  const pt = (s) => enc(v.concat([s], hi));
  const im = (s) => c[off + pt(s)] - off;
  const b = im(0) % p, mu = md(im(1) % p - b, p);
  for (let s = 2; s < p; s++) if (im(s) % p !== md(mu * s + b, p)) return null;
  return [mu, b];
}
function uniformOK(c) {
  for (let L = 1; L <= k; L++) for (const side of [0, 1]) for (let t = 0; t < 40; t++) {
    const pos = ri(N[L - 1]), hi = []; for (let j = L; j < k; j++) hi.push(ri(P[j]));
    if (!levelMap(c, side, pos, L, hi)) return false;
  }
  for (let L = 1; L <= k; L++) if (!induced(c, N[L])) return false;
  return true;
}
// order of a permutation (BigInt), from its cycles
function permOrder(c) {
  const seen = new Uint8Array(V); let o = 1n;
  const bg = (a, b) => (b ? bg(b, a % b) : a);
  for (let x = 0; x < V; x++) if (!seen[x]) { let y = x, len = 0; while (!seen[y]) { seen[y] = 1; y = c[y]; len++; } const L = BigInt(len); o = (o / bg(o, L)) * L; }
  return o;
}
// θ^M with M ≡ 0 mod the ϖ-part of ord θ and M ≡ 1 mod the rest: the ϖ'-part of θ (its y2-part is trivial)
function varpiPrimePart(th) {
  const o = permOrder(th); let ov = 1n, rest = o;
  for (const p of VARPI) { const bp = BigInt(p); while (rest % bp === 0n) { rest /= bp; ov *= bp; } }
  if (ov === 1n) return th;
  // M = ov · (ov^{-1} mod rest)
  const modinv = (a, m) => { let [r0, r1, s0, s1] = [a % m, m, 1n, 0n]; while (r1) { const q = r0 / r1; [r0, r1] = [r1, r0 - q * r1]; [s0, s1] = [s1, s0 - q * s1]; } return ((s0 % m) + m) % m; };
  const Mx = rest === 1n ? 0n : (ov * modinv(ov % rest, rest)) % o;
  if (Mx > BigInt(Number.MAX_SAFE_INTEGER)) return null;
  return power(th, Number(Mx));
}

// ---------- elements ----------
function uniformPerm(U) {
  const f = new Int32Array(n), v = new Array(k + 1);
  for (let x = 0; x < n; x++) { v[0] = x % 2; for (let i = 1; i <= k; i++) { const pos = x % N[i - 1], p = P[i - 1]; v[i] = md(U.a[i](pos) * (x % p) + U.b[i](pos), p); } f[x] = enc(v); }
  return f;
}
const permInv = (f) => { const r = new Int32Array(n); for (let x = 0; x < n; x++) r[f[x]] = x; return r; };
const yc = (pos, i) => pos % P[i - 1];
const FAM = {
  C5: { SG: [5], kappa: ['none', 'y5y4'], in: [[5, 'd3']], ev: ['T3', 'T34'], od: ['T3', 'T34'] },
  O2s: { SG: [4, 5], kappa: ['none'], in: [[5, 'all']], ev: ['S35'], od: ['T3'] },
  F5: { SG: [5], kappa: ['none', 'y4y3'], in: [[5, 'd34']], ev: ['S5', 'S5', 'T34', 'T3'], od: ['T3', 'T34'] },
  F4: { SG: [4], kappa: ['none'], in: [[4, 'd3'], [5, 'all']], ev: ['S4'], od: ['T3', 'T35'] },
  O5: { SG: [5], kappa: ['none'], in: [[5, 'd3']], ev: ['S5o', 'S5o', 'T34', 'T3'], od: ['T3', 'T34'] },
  O43: { SG: [4], kappa: ['none'], in: [[4, 'd3']], ev: ['S'], od: ['T35', 'T3'] },
  O45: { SG: [4, 5], kappa: ['none'], in: [[4, 'd3'], [5, 'd34']], ev: ['S45'], od: ['T3'] },
  // bci-2m-ostar.md section 9: multipliers of order 5 at level 4 (5 | 11 − 1: bad for i = 2, ϖ = {2, 5})
  O43q: { SG: [], mult: { 4: [2, 3] }, kappa: ['none'], in: [[4, 'd3']], ev: ['S'], od: ['T35', 'T3'] },
  O45q: { SG: [5], mult: { 4: [2, 3] }, kappa: ['none'], in: [[4, 'd3'], [5, 'd34']], ev: ['S45'], od: ['T3'] },
  // crossing classes: level 4 seen by the joining row 3 only (classes u mod 3), level 5 by rows 2, 4 only
  // (classes u mod 2); multiplier of order 5 at level 4 by position mod 3, −1 at level 5 by parity
  X45: { SG: [], mult: { 4: [3, 3], 5: [2, -1] }, kappa: ['none'], in: [[4, 'd3'], [5, 'd3']], byD: [null, ['T3'], ['S5n'], ['S4n'], ['S5n'], ['T3']] },
  X45b: { SG: [], mult: { 4: [3, 3], 5: [2, -1] }, kappa: ['none'], in: [[4, 'd3'], [5, 'd34']], byD: [null, ['T3', 'T34'], ['S5'], ['S'], ['S5'], ['T3', 'T34']] },
  // an outside level seen by joining rows that miss the bad level: L_in = {3, 4}, 5 only on joining rows
  R2: { SG: [4, 5], kappa: ['none'], in: [[4, 'd3'], [5, 'all']], ev: ['S'], od: ['T35'] },
  R2q: { SG: [5], mult: { 4: [2, 3] }, kappa: ['none'], in: [[4, 'd3'], [5, 'all']], ev: ['S'], od: ['T35'] },
  // (O′) by design (bci-2m-ostar3.md section 4): 4 inside, nested over 3, seen by the joining rows at 2, 4
  // (classes u mod 2, multiplier (−1)^pos, bad); 5 outside, seen by the joining row at 3 only, which misses 4
  // (multiplier (−1)^[pos mod 3 = 1] at 5: it differs at positions 2 apart, so the rows at 2, 4 are full in y5)
  O1: { SG: [], mult: { 4: [2, -1], 5: [3, -1] }, kappa: ['none'], in: [[4, 'd3'], [5, 'all']], byD: [null, ['T3'], ['S'], ['T35'], ['S'], ['T3']] },
  // the same with multiplier 3 (order 5 mod 11) at level 4 by parity, and 4 nested over 3 on the rows at 2, 4
  // (O′) outside Lemma F: 3 bad (multiplier (−1)^pos), seen inside and by the rows at 2, 4; 4 global (every row
  // and the inside row see it), so l* = 3 is not the largest level of L_c; 5 outside, seen by the row at 3 only
  O2: { SG: [], mult: { 3: [2, -1], 5: [3, -1] }, kappa: ['none'], in: [[5, 'all']], byD: [null, ['T4'], ['T34'], ['T45'], ['T34'], ['T4']] },
  O1q: { SG: [], mult: { 4: [2, 3], 5: [3, -1] }, kappa: ['none'], in: [[4, 'd3'], [5, 'all']], byD: [null, ['T3'], ['S'], ['T35'], ['S'], ['T3']] },
};
const ROLE = {
  T3: [[2, 'all'], [4, 'all'], [5, 'all']], T34: [[2, 'all'], [5, 'all']], T35: [[2, 'all'], [4, 'all']],
  S35: [[2, 'all'], [4, 'all']], S5: [[2, 'all'], [5, 'd34']], S5o: [[2, 'all'], [5, 'd3']],
  S4: [[2, 'all'], [4, 'd3'], [5, 'all']], S: [[2, 'all'], [4, 'd3']], S45: [[2, 'all'], [4, 'd3'], [5, 'd34']],
  S4n: [[2, 'all'], [5, 'all'], [4, 'd3']], T45: [[2, 'all'], [3, 'all']], T4: [[2, 'all'], [3, 'all'], [5, 'all']], S5n: [[2, 'all'], [4, 'all'], [5, 'd3']],
};
function makeElement(fam) {
  const F = FAM[fam], [, P2, P3, P4, P5] = P;
  const U = { a: [null], b: [null] };
  U.a.push(() => 1); U.b.push(() => 0);
  const b2 = rnd() < 0.5 ? ri(P2) : 0;
  // OS_Y2RAND=1: y2-multipliers of π random by position mod 6 (so ρ is not a function of the half, and the
  // transfer of bci-2m-class-step-uniform.md has to normalise it first)
  const a2r = Array.from({ length: 6 }, () => 1 + ri(P2 - 1));
  U.a.push(process.env.OS_Y2RAND ? (pos) => a2r[pos % 6] : (pos) => (pos % 2 ? 2 : 1)); U.b.push(() => b2);
  const b3 = Array.from({ length: P2 }, () => ri(P3)), m3 = pick(['c', 'y2']);
  const mu3 = F.mult && F.mult[3];
  U.a.push(mu3 ? (pos) => (pos % 2 ? P3 - 1 : 1) : () => 1); U.b.push((pos) => b3[m3 === 'c' ? 0 : yc(pos, 2)]);
  for (const l of [4, 5]) {
    const p = P[l - 1], sg = F.SG.includes(l), mu = F.mult && F.mult[l];
    // mult[l] = [r, g]: multiplier g^(pos mod r) (g = −1 allowed); SG: −1 on odd positions
    const pw = (g, e) => { let x = 1; for (let j = 0; j < e; j++) x = md(x * g, p); return x; };
    // mult [3, −1] at a level: (−1)^[pos mod 3 = 1]
    U.a.push(mu && mu[0] === 3 && mu[1] === -1 ? (pos) => (pos % 3 === 1 ? p - 1 : 1) : mu ? (pos) => pw(mu[1], pos % mu[0]) : sg ? (pos) => (pos % 2 ? p - 1 : 1) : () => 1);
    const bl = ri(p); U.b.push(() => bl);
  }
  const kind = pick(F.kappa);
  const g = kind === 'y5y4' ? Array.from({ length: P4 }, () => ri(P5)) : kind === 'y4y3' ? Array.from({ length: P3 }, () => ri(P4)) : null;
  const kap = new Int32Array(n);
  for (let x = 0; x < n; x++) { const v = dec(x); if (kind === 'y5y4') v[5] = md(v[5] + g[v[4]], P5); if (kind === 'y4y3') v[4] = md(v[4] + g[v[3]], P4); kap[x] = enc(v); }
  const pN = uniformPerm(U), iN = permInv(pN), f = new Int32Array(n);
  for (let x = 0; x < n; x++) f[x] = pN[(kap[iN[x]] + 1) % n];
  return { c: pair(f, f), info: `${fam} SG=${F.SG.join('')} mult=${JSON.stringify(F.mult || {})} kappa=${kind} b3=${m3}` };
}

// ---------- chords ----------
function diffClasses(c) {
  const par = new Int32Array(n); for (let a = 0; a < n; a++) par[a] = a;
  const find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let x = 0; x < n; x++) { const fx = c[x]; for (let a = 0; a < n; a++) { const d = md(c[n + (x + a) % n] - n - fx, n); const r1 = find(a), r2 = find(d); if (r1 !== r2) par[r1] = r2; } }
  const cl = new Map(); for (let a = 0; a < n; a++) { const r = find(a); if (!cl.has(r)) cl.set(r, []); cl.get(r).push(a); }
  return [...cl.values()];
}
function aperiodic(A) { const S = new Set(A); for (const p of MODS) if (A.every((a) => S.has((a + n / p) % n))) return false; return true; }
const cond = { all: () => true, d3: (a) => a % P[2] !== 0, d4: (a) => a % P[3] !== 0, d34: (a) => a % P[2] !== 0 || a % P[3] !== 0 };
function plan(fam) {
  const F = FAM[fam], role = new Array(M2Q);
  role[0] = 'in';
  for (let D = 1; D < M2Q; D++) role[D] = rnd() < (F.byD ? 0.1 : 0.2) ? 'E' : pick(F.byD ? F.byD[D] : D % 2 ? F.od : F.ev);
  const sc = +(process.env.OS_RHO || 0.5);
  return { role, clos: (D) => (D === 0 ? F.in : ROLE[role[D]] || []), rho: Array.from({ length: M2Q }, () => sc * (0.2 + 0.5 * rnd())) };
}
function makeChord(cls, idx, pl) {
  const par = cls.map((_, i) => i), find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let ci = 0; ci < cls.length; ci++) {
    const C = cls[ci], D = C[0] % M2Q;
    for (const [j, cd] of pl.clos(D)) for (const a of C) { if (!cond[cd](a)) continue; const r1 = find(ci), r2 = find(idx[(a + E[j]) % n]); if (r1 !== r2) par[r1] = r2; }
  }
  const groups = new Map(); cls.forEach((C, i) => { const r = find(i); if (!groups.has(r)) groups.set(r, []); groups.get(r).push(...C); });
  let A = [];
  for (const G of groups.values()) { const D = G[0] % M2Q, rl = pl.role[D]; if (rl === 'E') continue; if (rnd() < pl.rho[D]) A.push(...G); }
  if (A.length < 3 || A.length > MAXA) return null;
  A.sort((a, b) => a - b); return aperiodic(A) ? A : null;
}

// ---------- classification ----------
function classify(A) {
  const out = { NS: [], slices: [], g: [] };
  for (let L = 2; L <= k; L++) {
    const m = N[L - 1], mm = M[L - 1], p = P[L - 1], rows = []; for (let D = 0; D < m; D++) rows.push([]);
    for (const x of A) rows[x % m].push(x % mm);
    const NS = [], slices = [];
    for (let D = 0; D < m; D++) {
      const sl = []; for (let s = 0; s < p; s++) sl.push([]);
      for (const v of rows[D]) sl[v % p].push(v % M[L]);
      const keys = sl.map((x) => x.sort((a, b) => a - b).join(','));
      if (keys.some((x) => x !== keys[0])) NS.push(D);
      slices.push(L === 2 ? sl : null);
    }
    let g = m; for (const D of NS) g = gcd(g, D - NS[0]);
    out.NS[L] = NS; out.slices[L] = slices; out.g[L] = NS.length ? g : m;
  }
  return out;
}
function seenBy(L, X) { if (!X.length || X.length === M[L]) return []; const S = new Uint8Array(M[L]); for (const v of X) S[v] = 1; const out = []; for (let j = L; j < k; j++) { const e = CE[L][j]; if (!X.every((v) => S[(v + e) % M[L]])) out.push(j + 1); } return out; }
// H_l contains Z_{p_m} (m < l) iff p_m does not divide g[l]: otherwise l is nested over m
const Hhas = (kc, l, m) => kc.g[l] % (m === 0 ? 2 : P[m - 1]) !== 0;
const nested = (kc, a, b) => { const lo = Math.min(a, b), hi = Math.max(a, b); return !Hhas(kc, hi, lo); };

function analyse(kc) {
  if (kc.NS[2].join() !== '0') return { why: 'H2' };
  const sl = kc.slices[2], nontriv = (X) => X.length > 0 && X.length < M[2];
  const B = [], seen = {}, setsSeen = [], Lin = new Set(), LB = new Set(), Lall = new Set();
  for (let D = 0; D < M2Q; D++) {
    if (!sl[D].some(nontriv)) continue;
    const lv = new Set(); for (const X of sl[D]) { const s = seenBy(2, X); for (const l of s) lv.add(l); if (s.length) setsSeen.push(s); }
    seen[D] = lv; for (const l of lv) Lall.add(l);
    if (D === 0) for (const l of lv) Lin.add(l); else { B.push(D); for (const l of lv) LB.add(l); }
  }
  if (!B.length) return { why: 'noB' };
  if (!Lin.size) return { why: 'noNTinside' };
  if (Lall.size < 3) return { why: 'fewLevels' };
  const fails = [];
  for (const j of Lall) for (const m of Lall) if (m < j && !Hhas(kc, j, m)) fails.push(`${j}/${m}`);
  const LBin = [...LB].every((l) => Lin.has(l));
  const Lc = [...Lin].filter((l) => LB.has(l)).sort();
  return { B, seen, setsSeen, Lin, LB, Lall, Lc, Hfails: fails, LBin, ostar: fails.length > 0 || !LBin };
}

function conjType(c, ctx) {
  const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]);
  const Bp = []; for (let i = 0; i < n; i++) if (ctx.ASb[r[i] - n]) Bp.push(i);
  const key = Bp.join(','); const hit = ctx.cache.get(key); if (hit) return hit;
  let res = 'fail';
  const tryU = (u) => { const ub0 = (u * Bp[0]) % n; for (const a of ctx.A) { const t = md(a - ub0, n); let good = true; for (const b of Bp) if (!ctx.ASb[(u * b + t) % n]) { good = false; break; } if (good) return true; } return false; };
  if (tryU(1)) res = 'T'; else for (const u of units) if (u !== 1 && tryU(u)) { res = 'Tu'; break; }
  ctx.cache.set(key, res); return res;
}
const bump = (o, key, f) => { o[key] = o[key] || {}; for (const [a, v] of Object.entries(f)) o[key][a] = (o[key][a] || 0) + (v === true ? 1 : v === false ? 0 : v); };
const isAutIn = (psi, ctx) => { for (let x = 0; x < n; x++) { const px = psi[x]; if (px >= n) return false; for (const a of ctx.A) { if (a % M2Q) continue; const pb = psi[n + (x + a) % n]; if (pb < n || !ctx.ASb[md(pb - n - px, n)]) return false; } } return true; };
const isAut = (psi, ctx) => { for (let x = 0; x < n; x++) { const px = psi[x]; if (px >= n) return false; for (const a of ctx.A) { const pb = psi[n + (x + a) % n]; if (pb < n || !ctx.ASb[md(pb - n - px, n)]) return false; } } return true; };

// ---------- the uniform class step of bci-2m-class-step-uniform.md (transfer, then halves) ----------
// ℓ-part of a permutation: th^e with e ≡ 1 mod the ℓ-part of its order and e ≡ 0 mod the rest
function primePart(th, ell) {
  const o = permOrder(th), bl = BigInt(ell); let ov = 1n, rest = o;
  while (rest % bl === 0n) { rest /= bl; ov *= bl; }
  if (ov === 1n) return ident();
  const modinv = (a, m) => { let [r0, r1, s0, s1] = [a % m, m, 1n, 0n]; while (r1) { const q = r0 / r1; [r0, r1] = [r1, r0 - q * r1]; [s0, s1] = [s1, s0 - q * s1]; } return ((s0 % m) + m) % m; };
  const e = rest === 1n ? 1n : (rest * modinv(rest % ov, ov)) % o;
  if (e > BigInt(Number.MAX_SAFE_INTEGER)) return null;
  return power(th, Number(e));
}
// c acts on the 2-fibres (positions Z_6) by +1 on both sides; H_2 = 0, N*_2 = {0} (e_0 = 0), so the
// components are the positions and the pieces for ℓ = 2 are the halves (position mod 2).
// 1. rho: the y2-translation of c^6 on each 2-fibre (6.2*_2: one value per component).
// 2. Lemma Tr (transfer): if rho is not already a function of the half with values of 2-power order (up to a
//    constant), conjugate c by Π^a, Π = Φ_0 Φ_2 Φ_4 (the 2-normalisation), then by Π_full^b, Π_full = Φ_0 ⋯ Φ_5
//    (the odd part of p2 − 1, prime to 6), Φ_x = t^X c^{-X}, X ≡ x mod 6, X ≡ 0 mod n/6.
// 3. ξ = 2-part of Φ_m = t^m c^{-m} (m = n/2: the half flip, 0 at every odd prime). Ψ = identity on the
//    half 0; on the half 1, ξ at y2 and at the levels of L_in^P \ L_B^P (as functions of the input), the
//    identity at the levels of L_B^P (and at the levels no slice of K sees). Checked: a uniform web
//    automorphism, and Ψ c Ψ^{-1} has one y2-translation ρ on every 2-fibre (the class of the 2-part killed).
//    Control halvesFull: ξ at every level on the half 1. Probe xiTrivLc: ξ is the identity at the levels of
//    L_c^P = L_in^P ∩ L_B^P on the fibres of the half 1. Control halvesY2: ξ at y2 only, the identity above.
function halvesStep(c, ctx, an) {
  const m6 = M2Q, p2 = P[1], res = {}, zeros = (len) => new Array(len).fill(0);
  if (m6 !== 6 || (p2 - 1) % 3 === 0) return { res: { halves: 'skip' }, tag: 'skip' };
  const Phi = (cc, x) => { let X = 0; while (X % m6 !== md(x, m6) || X % M[1] !== 0) X++; return compose(tpow(X), power(cc, -X)); };
  const rhoOf = (cc) => { const r = [[], []]; for (const side of [0, 1]) for (let h = 0; h < m6; h++) { const lm = levelMap(power(cc, m6), side, h, 2, zeros(k - 2)); if (!lm || lm[0] !== 1) return null; r[side].push(lm[1]); } return r; };
  let two = 1; while ((p2 - 1) % (2 * two) === 0) two *= 2; const odd = (p2 - 1) / two;
  // the 2-part and the odd part of a unit mod p2, via exponents
  const pw = (x, e) => { let r = 1; for (let j = 0; j < e; j++) r = (r * x) % p2; return r; };
  const crt = (e2, eo) => { for (let e = 0; e < p2 - 1; e++) if (e % two === md(e2, two) && e % odd === md(eo, odd)) return e; return 0; };
  const eTwo = crt(1, 0), eOdd = crt(0, 1);
  const normalOK = (r) => { // 2-parts of ratios depend on the half only, odd parts of ratios trivial
    for (const side of [0, 1]) for (let h = 0; h < m6; h++) { const q = (r[side][h] * inv(r[side][0], p2)) % p2, q2 = (r[side][(h + 2) % m6] * inv(r[side][0], p2)) % p2;
      if (pw(q, eOdd) !== 1 || pw(q, eTwo) !== pw(q2, eTwo)) return false; }
    return true;
  };
  let cN = c, r = rhoOf(cN); if (!r) return { res: { halves: 'noRho' }, tag: 'noRho' };
  if (!normalOK(r)) {
    res.normalised = true;
    let a = 0; while (!((3 * a) % two === 1 % two && a % odd === 0)) a++;
    const Pi = compose(compose(Phi(cN, 0), Phi(cN, 2)), Phi(cN, 4)), psi = power(Pi, a);
    cN = compose(compose(psi, cN), inverse(psi));
    if (odd > 1) { let b = 0; while (!((6 * b) % odd === 1 % odd && b % two === 0)) b++;
      let Pf = ident(); for (let x = 0; x < m6; x++) Pf = compose(Pf, Phi(cN, x)); const psi2 = power(Pf, b); cN = compose(compose(psi2, cN), inverse(psi2)); }
    r = rhoOf(cN); if (!r || !normalOK(r)) return { res: { halves: 'normFail', normalised: true }, tag: 'normFail' };
  }
  const LinP = new Set(an.Lin), LBP = new Set();
  for (const D of an.B) for (const l of an.seen[D]) (D % 2 ? LBP : LinP).add(l);
  const LcP = [...LinP].filter((l) => LBP.has(l)).sort();
  res.LcPsize = LcP.length;
  const xi = primePart(Phi(cN, m6 / 2), 2); if (!xi) return { res: { ...res, halves: 'bigOrder' }, tag: 'bigOrder' };
  // probe: ξ is the identity at the levels of L_c^P on the fibres of the half 1
  let triv = true;
  for (const l of LcP) for (let t = 0; t < 12 && triv; t++) { const side = ri(2); let pos = ri(N[l - 1]); while (pos % 2 !== 1) pos = ri(N[l - 1]); const lm = levelMap(xi, side, pos, l, zeros(k - l)); if (!lm || lm[0] !== 1 || lm[1] !== 0) triv = false; }
  res.xiTrivLc = triv;
  const make = (full) => {
    const psi = new Int32Array(V), cache = new Map();
    const coef = (side, l, pos) => { const key = (side * 8 + l) * n + pos; if (!cache.has(key)) cache.set(key, levelMap(xi, side, pos, l, zeros(k - l))); return cache.get(key); };
    for (const side of [0, 1]) { const off = side * n;
      for (let x = 0; x < n; x++) {
        if ((x % m6) % 2 === 0) { psi[off + x] = off + x; continue; }
        const v = dec(x), w = v.slice();
        for (let l = 2; l <= k; l++) {
          if (!(full === true || l === 2 || (full === false && LinP.has(l) && !LBP.has(l)))) continue;
          const lm = coef(side, l, x % N[l - 1]); if (!lm) return null; w[l] = md(lm[0] * v[l] + lm[1], P[l - 1]);
        }
        psi[off + x] = off + enc(w);
      } }
    return psi;
  };
  for (const [name, full] of [['halves', false], ['halvesFull', true], ['halvesY2', 'y2']]) {
    const psi = make(full); if (!psi) { res[name] = 'noParts'; continue; }
    const seen = new Uint8Array(V); let bij = true; for (let y = 0; y < V; y++) { if (seen[psi[y]]) { bij = false; break; } seen[psi[y]] = 1; }
    if (!bij) { res[name] = 'notBij'; continue; }
    const aut = isAut(psi, ctx), uni = aut && uniformOK(psi);
    let killed = false;
    if (aut && uni) { const r2 = rhoOf(compose(compose(psi, cN), inverse(psi))); killed = !!r2 && [...r2[0], ...r2[1]].every((x) => x === r2[0][0]); }
    res[name] = aut && uni && killed ? 'ok' : aut && uni ? 'notKilled' : aut ? 'notUniform' : 'notAut';
  }
  return { res, tag: `LinP=${[...LinP].sort().join('')} LBP=${[...LBP].sort().join('')} LcP=${LcP.join('') || '-'}${res.normalised ? ' normalised' : ''}` };
}

// ---------- the class step at level 2 ----------
function runPsi(c0, ctx, kc, an, st, rec, info) {
  const m = M2Q, MI = M[1];
  const ind0 = induced(c0, m); if (!ind0) { bump(st, 'skip', { noInd: 1 }); return; }
  const a = transl(ind0.fn, m), b = transl(ind0.fb, m); if (a === null || b === null || a !== b || gcd(a, m) !== 1) { bump(st, 'skip', { notTransl: 1 }); return; }
  let uu = 0; const ai = inv(a, m); while (uu % m !== ai || uu % MI !== 1 % MI) uu++;
  const c = uu === 1 ? c0 : power(c0, uu);
  const up = new Map(); const U_ = (lab) => { if (!up.has(lab)) { let x = 0; while (x % m !== lab || x % MI !== 0) x++; up.set(lab, { x, p: power(c, x), q: power(c, -x) }); } return up.get(lab); };
  const thC = new Map(); const theta = (la, lb) => { const key = la * 100 + lb; if (!thC.has(key)) { const A_ = U_(la), B_ = U_(lb); thC.set(key, compose(compose(A_.p, tpow(B_.x - A_.x)), B_.q)); } return thC.get(key); };
  const thM = new Map(); const thetaM = (la, lb) => { const key = la * 100 + lb; if (!thM.has(key)) thM.set(key, varpiPrimePart(theta(la, lb)) ?? undefined); return thM.get(key); };
  const base = {};
  for (let l = 3; l <= k; l++) {
    const par = Array.from({ length: m }, (_, i) => i), find = (x) => { while (par[x] !== x) x = par[x]; return x; };
    for (const D of an.B) if (an.seen[D].has(l)) for (let f = 0; f < m; f++) { const r1 = find(f), r2 = find((f + D) % m); if (r1 !== r2) par[Math.max(r1, r2)] = Math.min(r1, r2); }
    base[l] = (u) => find(u);
  }
  // bad levels of L_c: θ_{0,u} has, on some l-fibre of Γ_u, a multiplier whose order has a prime of ϖ
  const bad = [];
  for (const l of an.Lc) {
    let isBad = false;
    for (let u = 1; u < m && !isBad; u++) {
      const th = theta(0, u);
      for (let t = 0; t < 12 && !isBad; t++) {
        const v = dec(u).slice(0, 2); for (let i = 2; i < l; i++) v.push(ri(P[i - 1]));
        const pos = enc(v.concat(new Array(k + 1 - v.length).fill(0))) % N[l - 1], hi = []; for (let i = l; i < k; i++) hi.push(0);
        for (const side of [0, 1]) { const lm = levelMap(th, side, pos, l, hi); if (lm && VARPI.some((p) => ordMod(lm[0], P[l - 1]) % p === 0)) isBad = true; }
      }
    }
    if (isBad) bad.push(l);
  }
  // hypotheses: Lemma C (no bad level); Lemma F (one bad level l*, the largest of L_c, and every set seen
  // that sees l* is nested between l* and each of its other levels)
  const hypC = bad.length === 0;
  let hypF = bad.length === 1 && bad[0] === Math.max(...an.Lc);
  if (hypF) { const ls = bad[0]; for (const s of an.setsSeen) if (s.includes(ls)) for (const l of s) if (l !== ls && !nested(kc, l, ls)) hypF = false; }
  // Lemma G (bci-2m-ostar.md section 9): Λ = the non-global levels of L_c (H_2 = 0: l is global iff π(H_l) = Z_6,
  // i.e. gcd(g_l, 6) = 1), ordered from the finest classes to the coarsest. ζ_u = Y(u) θ_{b_1(u),u} with
  // Y(u) = y_r^{-1} ⋯ y_1^{-1}, y_j = ϖ'-part of θ_{b_j(u), b_{j+1}(u)}, b_{r+1} = a = 0, and ι_u = Y(u) (θ_{b_1(u),u})_{ϖ'}.
  // M_u takes its L_B-parts from ζ_u and its (L_in \ L_B)-parts from ι_u. Hypotheses: (Ch) the classes of Λ
  // form a chain under refinement; (Out) every joining row that sees a level of L_B \ L_in sees a level of Λ
  // with the finest classes. lemmaG0 is the control with Y = 1.
  const Lam = an.Lc.filter((l) => gcd(kc.g[l], m) !== 1);
  const ncl = (l) => new Set(Array.from({ length: m }, (_, u) => base[l](u))).size;
  Lam.sort((x, y) => ncl(y) - ncl(x) || x - y);
  let chain = true;
  for (let j = 0; j + 1 < Lam.length; j++) for (let u = 0; u < m; u++) if (base[Lam[j + 1]](u) !== base[Lam[j + 1]](base[Lam[j]](u))) chain = false;
  const samePart = (l1, l2) => { for (let u = 0; u < m; u++) if (base[l1](u) !== base[l2](u)) return false; return true; };
  const finest = Lam.length ? Lam.filter((l) => samePart(l, Lam[0])) : [];
  let outOK = true;
  if (Lam.length) for (const D of an.B) { const sd = an.seen[D]; if ([...sd].some((l) => !an.Lin.has(l)) && !finest.some((l) => sd.has(l))) outOK = false; }
  const hypG = chain && outOK;
  const bj = (j, u) => (j < Lam.length ? base[Lam[j]](u) : 0);
  const zC = new Map(), iC = new Map();
  // T_j(u) = y_{r−1}^{-1} ∘ ⋯ ∘ y_j^{-1} (0-indexed, y_j = (θ_{b_j(u), b_{j+1}(u)})_{ϖ'}), Y(u) = T_0(u). The factors
  // compose so that Y(u) runs from a to b_0(u) like θ_{a,b_0(u)} (bci-2m-ostar3.md section 1: an earlier version
  // composed them in the opposite order, which differs from Lemma G* when |Λ| ≥ 2)
  const Tof = (u, j0) => { let Y = ident(); for (let j = j0; j < Lam.length; j++) { const y = varpiPrimePart(theta(bj(j, u), bj(j + 1, u))); if (!y) return null; Y = compose(inverse(y), Y); } return Y; };
  const Yof = (u) => Tof(u, 0);
  // Lemma G*′ (bci-2m-ostar3.md section 4): an outside level l_o takes its part from ξ_u = T_j(u) θ_{b_j(u),u},
  // j = j_0 of the joining rows that see l_o ((Out′): they all have the same j_0; j_0(D) is the first index of
  // the finest partition among the levels of Λ that D sees, r = |Λ| if none)
  const gidx = Lam.map((l, j) => Lam.findIndex((l2) => samePart(l2, l)));
  const j0of = (D) => { let j0 = Lam.length; Lam.forEach((l, j) => { if (an.seen[D].has(l)) j0 = Math.min(j0, gidx[j]); }); return j0; };
  const jOut = {}; let outP = true;
  for (const D of an.B) for (const l of an.seen[D]) if (!an.Lin.has(l)) { const j0 = j0of(D); if (jOut[l] === undefined) jOut[l] = j0; else if (jOut[l] !== j0) outP = false; }
  const xC = new Map(); const xi = (u, j) => { const key = u * 16 + j; if (!xC.has(key)) { const T = Tof(u, j); xC.set(key, T ? compose(T, theta(bj(j, u), u)) : undefined); } return xC.get(key); };
  const zeta = (u, useY) => { const key = u * 2 + (useY ? 1 : 0); if (!zC.has(key)) { const Y = useY ? Yof(u) : ident(); zC.set(key, Y ? compose(Y, theta(bj(0, u), u)) : undefined); } return zC.get(key); };
  const iota = (u, useY) => { const key = u * 2 + (useY ? 1 : 0); if (!iC.has(key)) { const Y = useY ? Yof(u) : ident(), tm = varpiPrimePart(theta(bj(0, u), u)); iC.set(key, Y && tm ? compose(Y, tm) : undefined); } return iC.get(key); };
  const phi0C = new Map(); const phi0 = (u) => { if (!phi0C.has(u)) phi0C.set(u, compose(tpow(U_(u).x), U_(u).q)); return phi0C.get(u); };
  const sources = {
    y2only: (l, u) => theta(0, u),
    lemmaC: (l, u) => (an.LB.has(l) ? theta(0, u) : an.Lin.has(l) ? thetaM(0, u) : null),
    lemmaF: (l, u) => (bad.includes(l) ? theta(base[l](u), u) : an.LB.has(l) ? theta(0, u) : an.Lin.has(l) ? thetaM(0, u) : null),
    perLevel: (l, u) => theta(base[l](u), u),
    // bci-2m-ostar3.md: every level from the ϖ'-part of θ_{a_l(u),u} (the map ι of (P1), checked on all edges)
    perLevelPow: (l, u) => thetaM(base[l](u), u),
    lemmaG: (l, u) => (an.LB.has(l) ? zeta(u, true) : an.Lin.has(l) ? iota(u, true) : null),
    lemmaGp: (l, u) => (!outP || !chain ? undefined : an.Lin.has(l) ? (an.LB.has(l) ? zeta(u, true) : iota(u, true)) : xi(u, jOut[l] ?? Lam.length)),
    lemmaG0: (l, u) => (an.LB.has(l) ? zeta(u, false) : an.Lin.has(l) ? iota(u, false) : null),
  };
  const build = (src) => {
    const Mi = new Int32Array(V);
    for (const side of [0, 1]) for (let h = 0; h < m; h++) {
      const u = h, off = side * n, coef = {};
      for (let l = 3; l <= k; l++) {
        const th = src(l, u); if (th === undefined) return null; if (th === null) { coef[l] = null; continue; }
        const sz = N[l - 1] / N[1]; coef[l] = new Array(sz);
        for (let r = 0; r < sz; r++) {
          const v = dec(h).slice(0, 2); let rr = r; for (let i = 2; i < l; i++) { v.push(rr % P[i - 1]); rr = Math.floor(rr / P[i - 1]); }
          const hi = []; for (let i = l; i < k; i++) hi.push(0);
          const pos = enc(v.concat(new Array(k + 1 - v.length).fill(0))) % N[l - 1];
          const lm = levelMap(th, side, pos, l, hi); if (!lm) return null; coef[l][r] = lm;
        }
      }
      for (let x = h; x < n; x += m) {
        const v = dec(x), w = v.slice();
        for (let l = 3; l <= k; l++) { if (!coef[l]) continue; let r = 0, mul = 1; for (let i = 2; i < l; i++) { r += v[i] * mul; mul *= P[i - 1]; } const [mu, bb] = coef[l][r]; w[l] = md(mu * v[l] + bb, P[l - 1]); }
        Mi[off + enc(w)] = off + x;
      }
    }
    const psi = new Int32Array(V);
    for (let y = 0; y < V; y++) { const side = y >= n ? 1 : 0, h = (y - side * n) % m; psi[y] = phi0(h)[Mi[y]]; }
    return psi;
  };
  const res = {};
  const ONLYH = !!process.env.OS_HALVES_ONLY;
  for (const [name, src] of Object.entries(sources)) {
    if (ONLYH) { res[name] = 'skipped'; continue; }
    if (name === 'lemmaF' && bad.length === 0) { res[name] = res.lemmaC; continue; }
    let psi = null; try { psi = build(src); } catch (e) { psi = null; }
    if (!psi) { res[name] = 'noParts'; continue; }
    const aut = isAut(psi, ctx), uni = aut && uniformOK(psi);
    res[name] = aut && uni ? 'ok' : aut ? 'notUniform' : 'notAut';
  }
  // bci-2m-ostar3.md: ι (levels of L_c from (θ_{a_l(u),u})_{ϖ'}, the rest of L_in from θ_{0,u}^M), checked on the
  // edges of the inside row only: this is (P1) for the per-level map, without the joining rows
  if (!ONLYH) { let psi = null; try { psi = build((l, u) => (an.Lc.includes(l) ? thetaM(base[l](u), u) : an.Lin.has(l) ? thetaM(0, u) : theta(0, u))); } catch (e) { psi = null; }
    res.iotaIn = psi ? (isAutIn(psi, ctx) ? 'ok' : 'notAut') : 'noParts'; }
  const half = halvesStep(c, ctx, an);
  Object.assign(res, half.res);
  if (half.res.halves !== 'ok') rec('HALVES-FAIL ' + half.res.halves, `${half.tag} ${info}`);
  // probes (bci-2m-ostar3.md sections 2, 3): (Ind) for crossing pairs, and whether the l-part of θ_{a_l(u),u}
  // equals that of its ϖ'-part (the quantity (P1) needs), on sampled points of the fibres of K
  const partAt = (th, side, h, l, low) => { const v = dec(h).slice(0, 2).concat(low); const pos = enc(v.concat(new Array(k + 1 - v.length).fill(0))) % N[l - 1]; const hi = []; for (let i = l; i < k; i++) hi.push(0); return levelMap(th, side, pos, l, hi); };
  const rlow = (l) => { const w = []; for (let i = 2; i < l; i++) w.push(ri(P[i - 1])); return w; }; // coordinates of the levels 2..l−1
  const refines = (l1, l2) => { for (let u = 0; u < m; u++) if (base[l2](u) !== base[l2](base[l1](u))) return false; return true; };
  const probe = {};
  if (!ONLYH) for (const l1 of Lam) for (const l2 of Lam) if (l1 < l2 && !refines(l1, l2) && !refines(l2, l1)) {
    let indOK = true;
    for (let u = 0; u < m && indOK; u++) for (const th of [theta(base[l2](u), u), theta(0, u), theta(base[l1](u), u)]) for (let t = 0; t < 6 && indOK; t++) {
      const h = ri(m), side = ri(2), low = rlow(l2), ref = partAt(th, side, h, l2, low);
      for (let y = 0; y < P[l1 - 1] && indOK; y++) { low[l1 - 2] = y; const pm = partAt(th, side, h, l2, low); if (!ref || !pm || pm[0] !== ref[0] || pm[1] !== ref[1]) indOK = false; }
    }
    probe['ind' + l1 + l2] = indOK;
    if (!indOK) rec('IND-FAIL', `${l1}<${l2} ${info}`);
  }
  if (!ONLYH) for (const l of an.Lc) {
    let agree = true;
    for (let u = 0; u < m && agree; u++) { const th = theta(base[l](u), u), tm = thetaM(base[l](u), u); if (!tm) { agree = false; break; }
      for (let t = 0; t < 8 && agree; t++) { const side = ri(2), low = rlow(l), a1 = partAt(th, side, u, l, low), a2 = partAt(tm, side, u, l, low); if (!a1 || !a2 || a1[0] !== a2[0] || a1[1] !== a2[1]) agree = false; } }
    probe['pow' + l] = agree;
  }
  let nontriv = false; for (let u = 0; u < m && !nontriv; u++) { const lm = levelMap(phi0(u), 0, u, 2, new Array(k - 2).fill(0)); if (lm && lm[0] !== 1) nontriv = true; }
  const tag = `Lin=${[...an.Lin].sort().join('')} LB=${[...an.LB].sort().join('')} Lc=${an.Lc.join('')} bad=${bad.join('') || '-'} Lam=${Lam.join('') || '-'}${chain ? '' : ' CROSS'}${outOK ? '' : ' OUT'}${outP ? '' : ' OUTP'} H*=${an.Hfails.length ? 'fails:' + an.Hfails.join(',') : 'holds'} hyp=${hypC ? 'C' : hypF ? 'F' : 'open'}${hypG ? '+G' : ''}`;
  bump(st, 'psi ' + tag, { inst: 1, classNontriv: nontriv, y2only: res.y2only === 'ok', lemmaC: res.lemmaC === 'ok', lemmaF: res.lemmaF === 'ok', perLevel: res.perLevel === 'ok', perLevelPow: res.perLevelPow === 'ok', iotaIn: res.iotaIn === 'ok', ...Object.fromEntries(Object.entries(probe).map(([a, v]) => [a, v ? 1 : 0])), lemmaG: res.lemmaG === 'ok', lemmaGp: res.lemmaGp === 'ok', lemmaG0: res.lemmaG0 === 'ok', halves: res.halves === 'ok', halvesFull: res.halvesFull === 'ok', halvesY2: res.halvesY2 === 'ok', normalised: res.normalised ? 1 : 0, xiTrivLc: res.xiTrivLc ? 1 : 0, LcP: res.LcPsize || 0 });
  if (!ONLYH && hypG && res.lemmaG !== 'ok') rec('LEMMA-G-FAIL ' + res.lemmaG, `${tag} ${info}`);
  if (!ONLYH && chain && outP && res.lemmaGp !== 'ok') rec('LEMMA-GP-FAIL ' + res.lemmaGp, `${tag} ${info}`);
  if (process.env.OS_DEBUG) console.log('DEBUG-RES', JSON.stringify(res));
  if (!ONLYH && hypC && res.lemmaC !== 'ok') rec('LEMMA-C-FAIL ' + res.lemmaC, `${tag} ${info}`);
  if (!ONLYH && hypF && res.lemmaF !== 'ok') rec('LEMMA-F-FAIL ' + res.lemmaF, `${tag} ${info}`);
  return tag;
}

// ---------- main ----------
const t0 = Date.now(), ST = {}, seenKeys = new Set(); let printed = 0;
console.log(`n=${n}=2·${P.join('·')} families ${FAMS.join(',')} seed ${seed} varpi=${VARPI.join(',')}`);
for (const fam of FAMS) {
  const st = ST[fam] = {};
  for (let it = 0; it < COUNT && Date.now() - t0 < TL; it++) {
    const el = makeElement(fam); if (!regular(el.c)) { bump(st, 'skip', { noElement: 1 }); continue; }
    const c0 = el.c, cls = diffClasses(c0), idx = new Int32Array(n); cls.forEach((C, i) => { for (const a of C) idx[a] = i; });
    if (cls.some((C) => C.some((a) => a % M2Q !== C[0] % M2Q))) { bump(st, 'skip', { classAcrossRows: 1 }); continue; }
    let made = 0;
    for (let t = 0; t < CHORDS * 15 && made < CHORDS && Date.now() - t0 < TL; t++) {
      const pl = plan(fam), A = makeChord(cls, idx, pl); if (!A) { bump(st, 'chordGen', { none: 1 }); continue; }
      const key = A.join(','); if (seenKeys.has(key)) continue; seenKeys.add(key);
      const kc = classify(A), an = analyse(kc); if (an.why) { bump(st, 'chordGen', { [an.why]: 1 }); continue; }
      if (!an.ostar) { bump(st, 'chordGen', { notOstar: 1 }); continue; }
      made++;
      const ctx = { A, ASb: new Uint8Array(n), cache: new Map() }; for (const x of A) ctx.ASb[x] = 1;
      const once = new Set();
      const rec = (type, inf) => { st.fails = st.fails || {}; st.fails[type] = (st.fails[type] || 0) + 1; if (once.has(type)) return; once.add(type); if (printed++ < 40) console.log('FAIL', type, inf, 'chord size', A.length, 'roles', pl.role.join(',')); };
      const elems = [c0]; for (let q = 0; q < NPOW; q++) elems.push(power(c0, pick(units)));
      const lams = [];
      for (let q = 0; q < NLAM; q++) {
        const l = pick([4, 5]), gl = kc.g[l], N0 = kc.NS[l][0] ?? 0, gam = Array.from({ length: gl }, () => ri(P[l - 1])), lam = new Int32Array(V);
        for (let x = 0; x < n; x++) { const Pp = x % N[l - 1], v = dec(x), w = v.slice(); v[l] = md(v[l] + gam[Pp % gl], P[l - 1]); w[l] = md(w[l] + gam[md(Pp - N0, gl)], P[l - 1]); lam[x] = enc(v); lam[n + x] = n + enc(w); }
        if (!isAut(lam, ctx)) { bump(st, 'lambda', { notAut: 1 }); continue; }
        lams.push(lam);
        const c2 = compose(c0, lam); if (regular(c2)) { elems.push(c2); bump(st, 'lambda', { regular: 1 }); } else bump(st, 'lambda', { notRegular: 1 });
      }
      // OS_MIX: regular words in c', t and the λ found (bci-2m-ostar3.md section 5), not of the form π t π^{-1}
      for (let q = 0, tries = 0; q < NMIX && tries < 40 * NMIX; tries++) {
        const fac = [c0, power(c0, pick(units)), tpow(1 + ri(n - 1)), ...lams]; let w = c0;
        for (let j = 0, L = 2 + ri(4); j < L; j++) w = compose(pick(fac), w);
        if (regular(w)) { elems.push(w); q++; bump(st, 'mix', { regular: 1 }); }
      }
      for (const c of elems) {
        if (Date.now() - t0 > TL + 60000) break;
        if (!regular(c)) continue;
        const cj = conjType(c, ctx); bump(st, 'babai', { [cj]: 1 });
        if (cj === 'fail') console.log('BCIFAIL', el.info, 'chord', JSON.stringify(A));
        const tag = runPsi(c, ctx, kc, an, st, rec, el.info);
        if (process.env.OS_DEBUG) console.log('DEBUG', fam, tag, 'babai', cj, 'size', A.length, 'wall', Math.round((Date.now() - t0) / 1000));
      }
      console.log('CHORD ' + JSON.stringify({ wall: Math.round((Date.now() - t0) / 1000), fam, size: A.length, st }));
    }
    console.log('PARTIAL ' + JSON.stringify({ wall: Math.round((Date.now() - t0) / 1000), fam, it, st }));
  }
}
console.log('SUMMARY ' + JSON.stringify({ n, wall: Math.round((Date.now() - t0) / 1000), ST }, null, 0));
