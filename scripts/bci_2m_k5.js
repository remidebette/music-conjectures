// Probe of BCI for n = 2m, m odd squarefree with k = 5 odd primes (notes/problems/bci-2m-k5.md; read-only:
// nothing here is used by a proof). Helpers are copied from scripts/bci_2m_o4.js (which copies
// scripts/bci_2m_mixed.js and scripts/bci_2m_gaps.js), made generic in k; those scripts run their own
// main on load, so none is required here.
// Shape (30030 = 2·3·5·7·11·13 unless other primes are given): Z_{2q} positions at level 2, H_2 = 0
// (one level-2 component per 2-fibre, N*_2 = {0}), one cluster. Row 0 is the inside row, rows
// 1..2q−1 are B-rows (constant in y2) or empty or full. The chord is a union of <t, c'>-orbits of
// differences, closed under the coordinate translations e_j that the family asks for (some only for
// differences whose y3- or y4-coordinate is not 0: the nests of bci-2m-k5.md, section 4). Families:
//   G     no nest: row 0 unrestricted, B-rows T (sees y3 only), X (sees anything), empty or full;
//         c' with level-4 multipliers of order p2 = 5 depending on y2 (5 | 11 − 1: a spiral at level
//         2 driven by level 4, two levels up) and level-5 multipliers of order 3 (3 | 13 − 1)
//   N53   y5 seen only at y3-difference 0 (Z_{p3} not in H_5), y4 seen freely (a y4–y5 shear
//         allowed): row 0 closed under e5 off d3 = 0; B-rows T, nested, empty or full; level-5
//         multipliers depending on y3
//   N54   y5 seen only at y4-difference 0 (Z_{p4} not in H_5); level-5 multipliers depending on y4
//   N53P  as N53, with an extra level-5 sign −1 at odd positions, coupled with the y2-multiplier 2
//         there (as the key y0y1y3 of bci_2m_o4.js), so that the inside slices need not be symmetric
//         under the y2-multipliers
//   N53B  as N53, but row 0 closed under e5 (y5 seen by B-rows only: 5 in L_B, not in L_in)
//   O2a   as N53, but row 0 closed under e4 and e5 (L_in = {3}; levels 4, 5 seen by B-rows only)
//   N2    double nest: y4 seen only at d3 = 0, y5 only at d3 = d4 = 0; level-4 multipliers depending
//         on y3, level-5 on (y3, y4)
// c' = π (t κ) π^{-1}, π uniform (multipliers and shifts at each level functions of the coarser
// coordinates), κ a unitriangular shear (y5 += g(y4), or y4 += g(y3)), plus a y4- or y5-shift by a
// function of the position on Z_{2q}.
// Tests, for c', random unit powers of it, and elements c' λ (λ as for K5_LAMBDA below):
//   S      Lemma S (bci-2m-k5.md, section 2) in its consequence 6.2*_j: for j = 2..k, ζ = c'^{2m_{<j}}
//          is a y_j-translation ρ on every j-fibre, and ρ(note f) = ρ(block f + D) for every D in N*_j.
//          Tagged: pairs where ζ has a level-l multiplier ≠ 1 (l > j) inside the pair ("multNot1"),
//          of order divisible by p_j ("spiral"), and pairs whose slices see a level l whose H_l misses
//          an intermediate coordinate ("nested").
//   H      the refined condition (H_2) of bci-2m-k5.md, section 3 (every seen level j, every seen
//          intermediate m: Z_{p_m} in H_j); recorded per chord.
//   psi    the class step at level 2 by the per-level recipe of bci-2m-k5.md, section 4 (conjecture
//          (O4*)): Ψ = Φ_0 ∘ M_u^{-1} on Γ_u, M_u fixing y2 and taking its y_l-part (the whole
//          affine part, coefficients functions of (y2, y3, …, y_{l−1})) from θ_{a_l(u), u}, a_l(u)
//          the base of the l-class of u (components joined by B-rows that see y_l). Checked: web
//          automorphism, uniform. Controls: one base for every level (ctl1), M_u = id (ctl0).
//   babai  conjType of each element (fail = a BCI counterexample, printed).
// Usage: node scripts/bci_2m_k5.js P1,..,P5 FAMILIES COUNT CHORDS SEED TIMELIMIT_S
//   COUNT elements per family, CHORDS chords per element; K5_POW extra unit powers (default 1);
//   K5_LAMBDA elements c' λ per chord (default 3; λ a y4- or y5-translation constant on the components of
//   A); K5_RHO scales the densities (default 0.5); K5_MAXA skips larger chords (default 7000); K5_DEBUG prints rejections.
'use strict';
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); if (m === 1) return 0; for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const P = (process.argv[2] || '3,5,7,11,13').split(',').map(Number);
const FAMS = (process.argv[3] || 'G,N53,N54,N2').split(',');
const COUNT = +(process.argv[4] || 6), CHORDS = +(process.argv[5] || 2);
let seed = +(process.argv[6] || 1);
const TL = +(process.argv[7] || 280) * 1000, NPOW = +(process.env.K5_POW ?? 1);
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
const MAXA = +(process.env.K5_MAXA || 7000); // larger chords are skipped (the checks cost n·|A|)
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const CE = []; for (let i = 0; i <= k; i++) { CE.push([]); for (let j = i; j < k; j++) { const o = M[i] / P[j]; CE[i][j] = o === 1 ? 1 % M[i] : (o * inv(o % P[j], P[j])) % M[i]; } }
const M2Q = N[1];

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
// level-L map of a permutation on the L-fibre at position pos (side 0 notes, 1 blocks), at the point
// with coordinates `hi` above L: returns [mu, b] with y_L -> mu y_L + b, or null when not affine.
function levelMap(c, side, pos, L, hi) {
  const v = dec(pos % N[L - 1]).slice(0, L); const p = P[L - 1], off = side * n;
  const pt = (s) => { const w = v.concat([s], hi); return enc(w); };
  const im = (s) => c[off + pt(s)] - off;
  const b = im(0) % p, mu = md(im(1) % p - b, p);
  for (let s = 2; s < p; s++) if (im(s) % p !== md(mu * s + b, p)) return null;
  return [mu, b];
}
function uniformOK(c) {
  // affine at every level, checked at random points of every fibre (and fibres kept: image position)
  for (let L = 1; L <= k; L++) for (const side of [0, 1]) for (let t = 0; t < 40; t++) {
    const pos = ri(N[L - 1]), hi = []; for (let j = L; j < k; j++) hi.push(ri(P[j]));
    if (!levelMap(c, side, pos, L, hi)) return false;
  }
  // fibre systems kept
  for (let L = 1; L <= k; L++) if (!induced(c, N[L])) return false;
  return true;
}

// ---------- elements ----------
function uniformPerm(U) {
  const f = new Int32Array(n), v = new Array(k + 1);
  for (let x = 0; x < n; x++) { v[0] = x % 2; for (let i = 1; i <= k; i++) { const pos = x % N[i - 1], p = P[i - 1]; v[i] = md(U.a[i](pos) * (x % p) + U.b[i](pos), p); } f[x] = enc(v); }
  return f;
}
const permInv = (f) => { const r = new Int32Array(n); for (let x = 0; x < n; x++) r[f[x]] = x; return r; };
const withOrd = (j, e) => { const L = []; for (let a = 1; a < P[j]; a++) if (e % ordMod(a, P[j]) === 0) L.push(a); return L; };
const ofOrdExactly = (j, e) => { const L = []; for (let a = 1; a < P[j]; a++) if (ordMod(a, P[j]) === e) L.push(a); return L; };
// coordinates of a position pos in Z_{N[L-1]}: y_i = pos % P[i-1]
const yc = (pos, i) => pos % P[i - 1];
function makeElement(fam) {
  const [, P2, P3, P4, P5] = P;
  const sgn = (p) => (rnd() < 0.5 ? p - 1 : 1);
  const tab = (sz, f) => { const t = Array.from({ length: sz }, f); return t; };
  const U = { a: [null], b: [null] };
  U.a.push(() => 1); U.b.push(() => 0); // y1
  const r2of = (pos) => (pos % 2 ? 2 : 1); const b2 = rnd() < 0.5 ? ri(P2) : 0;
  U.a.push(r2of); U.b.push(() => b2); // y2: multipliers 1, 2 by parity (the class at level 2)
  let info = fam;
  // level 3: multiplier 1 (shift constant or by y2-layer)
  const b3 = tab(P2, () => ri(P3)), m3 = pick(['c', 'y2']);
  U.a.push(() => 1); U.b.push((pos) => b3[m3 === 'c' ? 0 : yc(pos, 2)]);
  // levels 4, 5: multipliers by family
  let a4, a5;
  if (fam === 'G') {
    const o5 = ofOrdExactly(3, P2).length ? ofOrdExactly(3, P2) : [P4 - 1], t4 = tab(P2, () => pick(o5.concat([1])));
    const o3 = ofOrdExactly(4, P[0]).length ? ofOrdExactly(4, P[0]) : [P5 - 1], t5 = tab(2, () => pick(o3.concat([1])));
    a4 = (pos) => t4[yc(pos, 2)]; a5 = (pos) => t5[pos % 2];
    info += ` r4(y2)=${t4.join('.')} r5(y0)=${t5.join('.')}`;
  } else if (fam === 'N53' || fam === 'N53B' || fam === 'O2a' || fam === 'N53P') {
    const t5 = tab(P3, () => sgn(P5)), s4 = sgn(P4), par = fam === 'N53P' ? (pos) => (pos % 2 ? P5 - 1 : 1) : () => 1;
    a4 = () => s4; a5 = (pos) => md(t5[yc(pos, 3)] * par(pos), P5);
    info += ` r4=${s4} r5(y3)=${t5.join('.')}`;
  } else if (fam === 'N54') {
    const t5 = tab(P4, () => sgn(P5)), s4 = sgn(P4); a4 = () => s4; a5 = (pos) => t5[yc(pos, 4)];
    info += ` r4=${s4} r5(y4)=${t5.join('.')}`;
  } else {
    const t4 = tab(P3, () => sgn(P4)), t5 = tab(P3 * P4, () => sgn(P5)); a4 = (pos) => t4[yc(pos, 3)]; a5 = (pos) => t5[yc(pos, 3) * P4 + yc(pos, 4)];
    info += ` r4(y3) r5(y3,y4)`;
  }
  const b4 = ri(P4), b5 = ri(P5);
  U.a.push(a4); U.b.push(() => b4); U.a.push(a5); U.b.push(() => b5);
  // κ: a shear, y5 += g(y4) (G, N53) or y4 += g(y3) (N54, N2), or nothing
  const kind = pick(fam === 'N54' || fam === 'N2' ? ['y4y3', 'none'] : ['y5y4', 'y5y4', 'none']);
  const g = kind === 'y5y4' ? tab(P4, () => ri(P5)) : kind === 'y4y3' ? tab(P3, () => ri(P4)) : null;
  // and a shift of y_l (l = 4 or 5) by a function of the position (y0, y1) on Z_{2q}, which need not cancel in θ
  const hl = rnd() < 0.7 ? pick([4, 5]) : 0, hp = Array.from({ length: M2Q }, () => (hl ? ri(P[hl - 1]) : 0));
  const kap = new Int32Array(n);
  for (let x = 0; x < n; x++) { const v = dec(x); if (kind === 'y5y4') v[5] = md(v[5] + g[v[4]], P5); if (kind === 'y4y3') v[4] = md(v[4] + g[v[3]], P4); if (hl) v[hl] = md(v[hl] + hp[x % M2Q], P[hl - 1]); kap[x] = enc(v); }
  info += ` kappa=${kind}${hl ? ' h' + hl : ''}`;
  const pN = uniformPerm(U), iN = permInv(pN), f = new Int32Array(n);
  for (let x = 0; x < n; x++) f[x] = pN[(kap[iN[x]] + 1) % n];
  return { c: pair(f, f), info };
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
// closures: [coordinate index in MODS, condition]; condition on the difference a: 'all', 'd3' (y3 ≠ 0),
// 'd4' (y4 ≠ 0), 'd34' (y3 ≠ 0 or y4 ≠ 0)
const cond = { all: () => true, d3: (a) => a % P[2] !== 0, d4: (a) => a % P[3] !== 0, d34: (a) => a % P[2] !== 0 || a % P[3] !== 0 };
const ROLES = {
  G: { in: [], B: { T: [[2, 'all'], [4, 'all'], [5, 'all']], X: [[2, 'all']] } },
  N53: { in: [[5, 'd3']], B: { T: [[2, 'all'], [4, 'all'], [5, 'all']], Sn: [[2, 'all'], [5, 'd3']] } },
  N54: { in: [[5, 'd4']], B: { T: [[2, 'all'], [4, 'all'], [5, 'all']], Sn: [[2, 'all'], [5, 'd4']] } },
  N53P: { in: [[5, 'd3']], B: { T: [[2, 'all'], [4, 'all'], [5, 'all']], Sn: [[2, 'all'], [5, 'd3']] } },
  N53B: { in: [[5, 'all']], B: { T: [[2, 'all'], [4, 'all'], [5, 'all']], Sn: [[2, 'all'], [5, 'd3']] } },
  O2a: { in: [[4, 'all'], [5, 'all']], B: { T: [[2, 'all'], [4, 'all'], [5, 'all']], Sn: [[2, 'all'], [5, 'd3']] } },
  N2: { in: [[4, 'd3'], [5, 'd34']], B: { T: [[2, 'all'], [4, 'all'], [5, 'all']], Sn: [[2, 'all'], [4, 'd3'], [5, 'd34']] } },
};
function plan(fam) {
  const R = ROLES[fam], role = new Array(M2Q), names = Object.keys(R.B);
  role[0] = 'in';
  for (let D = 1; D < M2Q; D++) role[D] = pick([...names, ...names, 'E']);
  const sc = +(process.env.K5_RHO || 0.5);
  return { role, clos: (D) => (D === 0 ? R.in : R.B[role[D]] || []), rho: Array.from({ length: M2Q }, () => sc * (0.2 + 0.5 * rnd())) };
}
function makeChord(cls, idx, pl) {
  const par = cls.map((_, i) => i), find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let ci = 0; ci < cls.length; ci++) {
    const C = cls[ci], D = C[0] % M2Q;
    for (const [j, cd] of pl.clos(D)) for (const a of C) { if (!cond[cd](a)) continue; const r1 = find(ci), r2 = find(idx[(a + E[j]) % n]); if (r1 !== r2) par[r1] = r2; }
  }
  const groups = new Map(); cls.forEach((C, i) => { const r = find(i); if (!groups.has(r)) groups.set(r, []); groups.get(r).push(...C); });
  let A = [];
  for (const G of groups.values()) { const D = G[0] % M2Q, rl = pl.role[D]; if (rl === 'E') continue; if (rl === 'F' || rnd() < pl.rho[D]) A.push(...G); }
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
      slices.push(L === 2 || NS.includes(D) ? sl : null);
    }
    let g = m; for (const D of NS) g = gcd(g, D - NS[0]);
    out.NS[L] = NS; out.slices[L] = slices; out.g[L] = NS.length ? g : m;
  }
  return out;
}
// levels (1-based) seen by a slice X ⊂ Z_{M[L]} at level L
function seenBy(L, X) { if (!X.length || X.length === M[L]) return []; const S = new Uint8Array(M[L]); for (const v of X) S[v] = 1; const out = []; for (let j = L; j < k; j++) { const e = CE[L][j]; if (!X.every((v) => S[(v + e) % M[L]])) out.push(j + 1); } return out; }
// H_l contains Z_{p_m} (m < l) iff p_m does not divide g[l]
const Hhas = (kc, l, m) => kc.g[l] % (m === 0 ? 2 : P[m - 1]) !== 0;

function analyse(kc) {
  if (kc.NS[2].join() !== '0') return { why: 'H2' };
  const sl = kc.slices[2], nontriv = (X) => X.length > 0 && X.length < M[2];
  const B = [], seen = {}, Lin = new Set(), LB = new Set(), Lall = new Set();
  for (let D = 0; D < M2Q; D++) {
    if (!sl[D].some(nontriv)) continue;
    const lv = new Set(); for (const X of sl[D]) for (const l of seenBy(2, X)) lv.add(l);
    seen[D] = lv; for (const l of lv) Lall.add(l);
    if (D === 0) for (const l of lv) Lin.add(l); else { B.push(D); for (const l of lv) LB.add(l); }
  }
  if (!B.length) return { why: 'noB' };
  if (!Lin.size) return { why: 'noNTinside' };
  // refined (H_2): for every seen level j and seen intermediate m (2 < m < j): Z_{p_m} in H_j
  const fails = [];
  for (const j of Lall) for (const m of Lall) if (m < j && !Hhas(kc, j, m)) fails.push(`${j}/${m}`);
  const LBin = [...LB].every((l) => Lin.has(l));
  const tag = `H2=${fails.length ? 'fails:' + fails.join(',') : 'holds'} Lin=${[...Lin].sort().join('')} LB=${[...LB].sort().join('')} LBinLin=${LBin}`;
  return { B, seen, Lin, LB, Lall, Hfails: fails, LBin, tag };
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
const isAut = (psi, ctx) => { for (let x = 0; x < n; x++) { const px = psi[x]; if (px >= n) return false; for (const a of ctx.A) { const pb = psi[n + (x + a) % n]; if (pb < n || !ctx.ASb[md(pb - n - px, n)]) return false; } } return true; };

// ---------- Lemma S, consequence 6.2*_j ----------
function testS(c, kc, st, rec, info) {
  for (let j = 2; j <= k; j++) {
    const m = N[j - 1], p = P[j - 1], z = power(c, m), rho = [new Int32Array(m), new Int32Array(m)];
    let ok = true;
    for (const side of [0, 1]) for (let pos = 0; pos < m && ok; pos++) {
      const hi = []; for (let l = j; l < k; l++) hi.push(0);
      const lm = levelMap(z, side, pos, j, hi); const img = z[side * n + enc(dec(pos).slice(0, j).concat([0], hi))] - side * n;
      if (!lm || lm[0] !== 1 || img % m !== pos) { ok = false; break; }
      rho[side][pos] = lm[1];
    }
    if (!ok) { rec('S-notTranslation', `j=${j} ${info}`); continue; }
    for (const D of kc.NS[j]) {
      // levels seen by the slices of D at level j, and the flags
      const sl = kc.slices[j][D], lv = new Set(); for (const X of sl) for (const l of seenBy(j, X)) lv.add(l);
      let nested = false; for (const l of lv) for (let mm = j + 1; mm < l; mm++) if (!Hhas(kc, l, mm)) nested = true;
      for (let pos = 0; pos < m; pos += Math.max(1, Math.floor(m / 60))) {
        // multipliers of ζ at seen levels l > j inside the note fibre pos (sampled)
        let multNot1 = false, spiral = false;
        for (const l of lv) for (let t = 0; t < 6; t++) {
          const v = dec(pos).slice(0, j); for (let i = j; i < l; i++) v.push(ri(P[i - 1]));
          const q = enc(v.concat(new Array(k + 1 - v.length).fill(0))) % N[l - 1];
          const hi = []; for (let i = l; i < k; i++) hi.push(0);
          const lm = levelMap(z, 0, q, l, hi); if (lm && lm[0] !== 1) { multNot1 = true; if (ordMod(lm[0], P[l - 1]) % p === 0) spiral = true; }
        }
        const okp = rho[0][pos] === rho[1][(pos + D) % m] && rho[0][pos] !== 0;
        bump(st, 'S j=' + j, { pairs: 1, ok: okp, multNot1, spiral, nested });
        if (!okp) rec('S-FAIL', `j=${j} D=${D} pos=${pos} ${info}`);
      }
    }
  }
}

// ---------- the class step at level 2, per-level recipe ----------
function runPsi(c0, ctx, an, st, rec, info) {
  const m = M2Q, MI = M[1];
  const ind0 = induced(c0, m); if (!ind0) { bump(st, 'skip', { noInd: 1 }); return; }
  const a = transl(ind0.fn, m), b = transl(ind0.fb, m); if (a === null || b === null || a !== b || gcd(a, m) !== 1) { bump(st, 'skip', { notTransl: 1 }); return; }
  let uu = 0; const ai = inv(a, m); while (uu % m !== ai || uu % MI !== 1 % MI) uu++;
  const c = uu === 1 ? c0 : power(c0, uu);
  const up = new Map(); const U_ = (lab) => { if (!up.has(lab)) { let x = 0; while (x % m !== lab || x % MI !== 0) x++; up.set(lab, { x, p: power(c, x), q: power(c, -x) }); } return up.get(lab); };
  const thC = new Map(); const theta = (la, lb) => { const key = la * 100 + lb; if (!thC.has(key)) { const A_ = U_(la), B_ = U_(lb); thC.set(key, compose(compose(A_.p, tpow(B_.x - A_.x)), B_.q)); } return thC.get(key); };
  const comp = (side, h) => h % m; // H_2 = 0, N*_2 = {0}: component u = note fibre u = block fibre u
  // l-classes
  const base = {};
  for (let l = 3; l <= k; l++) {
    const par = Array.from({ length: m }, (_, i) => i), find = (x) => { while (par[x] !== x) x = par[x]; return x; };
    for (const D of an.B) if (an.seen[D].has(l)) for (let f = 0; f < m; f++) { const r1 = find(f), r2 = find((f + D) % m); if (r1 !== r2) par[Math.max(r1, r2)] = Math.min(r1, r2); }
    base[l] = (u) => find(u);
  }
  const phi0C = new Map(); const phi0 = (u) => { if (!phi0C.has(u)) phi0C.set(u, compose(tpow(U_(u).x), U_(u).q)); return phi0C.get(u); };
  const build = (mode) => {
    const Mi = new Int32Array(V);
    for (const side of [0, 1]) for (let h = 0; h < m; h++) {
      const u = comp(side, h), off = side * n, src = (l) => (mode === 'perLevel' ? base[l](u) : 0);
      // coefficient tables: for level l, key (s, y3..y_{l−1}) → [mu, b]
      const coef = {};
      if (mode !== 'id') for (let l = 3; l <= k; l++) {
        const th = theta(src(l), u), sz = N[l - 1] / N[1]; coef[l] = new Array(sz);
        for (let r = 0; r < sz; r++) { // r encodes (y2, .., y_{l−1}) as a position above level 1
          const v = dec(h).slice(0, 2); let rr = r; for (let i = 2; i < l; i++) { v.push(rr % P[i - 1]); rr = Math.floor(rr / P[i - 1]); }
          const hi = []; for (let i = l; i < k; i++) hi.push(0);
          const pos = enc(v.concat(new Array(k + 1 - v.length).fill(0))) % N[l - 1];
          const lm = levelMap(th, side, pos, l, hi); if (!lm) return null; coef[l][r] = lm;
        }
      }
      for (let x = h; x < n; x += m) { // points of the 2-fibre h... all x ≡ h mod 2q
        const v = dec(x), w = v.slice();
        if (mode !== 'id') for (let l = 3; l <= k; l++) { let r = 0, mul = 1; for (let i = 2; i < l; i++) { r += v[i] * mul; mul *= P[i - 1]; } const [mu, bb] = coef[l][r]; w[l] = md(mu * v[l] + bb, P[l - 1]); }
        Mi[off + enc(w)] = off + x;
      }
    }
    const psi = new Int32Array(V);
    for (let y = 0; y < V; y++) { const side = y >= n ? 1 : 0, h = (y - side * n) % m; psi[y] = phi0(comp(side, h))[Mi[y]]; }
    return psi;
  };
  const res = {};
  for (const mode of ['perLevel', 'oneBase', 'id']) {
    const psi = build(mode); if (!psi) { res[mode] = 'noParts'; continue; }
    const aut = isAut(psi, ctx), uni = aut && uniformOK(psi);
    res[mode] = aut && uni ? 'ok' : aut ? 'notUniform' : 'notAut';
  }
  // the class: y2-multipliers of Φ_0 not all 1
  let nontriv = false; for (let u = 0; u < m && !nontriv; u++) { const lm = levelMap(phi0(u), 0, u, 2, new Array(k - 2).fill(0)); if (lm && lm[0] !== 1) nontriv = true; }
  bump(st, 'psi ' + an.tag, { inst: 1, perLevel: res.perLevel === 'ok', oneBase: res.oneBase === 'ok', id: res.id === 'ok', classNontrivial: nontriv });
  if (res.perLevel !== 'ok') rec('PSI-perLevel ' + res.perLevel, `${an.tag} ${info} oneBase=${res.oneBase} id=${res.id}`);
}

// ---------- main ----------
const t0 = Date.now(), ST = {}, seenKeys = new Set(); let printed = 0;
const NLAM = +(process.env.K5_LAMBDA ?? 3);
console.log(`n=${n}=2·${P.join('·')} families ${FAMS.join(',')} seed ${seed}`);
for (const fam of FAMS) {
  const st = ST[fam] = {};
  for (let it = 0; it < COUNT && Date.now() - t0 < TL; it++) {
    const el = makeElement(fam); if (!regular(el.c)) { bump(st, 'skip', { noElement: 1 }); continue; }
    const c0 = el.c, cls = diffClasses(c0), idx = new Int32Array(n); cls.forEach((C, i) => { for (const a of C) idx[a] = i; });
    if (cls.some((C) => C.some((a) => a % M2Q !== C[0] % M2Q))) { bump(st, 'skip', { classAcrossRows: 1 }); continue; }
    if (process.env.K5_DEBUG) { const per = new Array(M2Q).fill(0); for (const C of cls) per[C[0] % M2Q]++; console.log('DEBUG classes per row', per.join(','), 'max size', Math.max(...cls.map((C) => C.length)), el.info); }
    let made = 0;
    for (let t = 0; t < CHORDS * 15 && made < CHORDS && Date.now() - t0 < TL; t++) {
      const pl = plan(fam), A = makeChord(cls, idx, pl); if (!A) { bump(st, 'chordGen', { none: 1 }); continue; }
      const key = A.join(','); if (seenKeys.has(key)) continue; seenKeys.add(key);
      const kc = classify(A), an = analyse(kc); if (an.why) { bump(st, 'chordGen', { [an.why]: 1 }); if (process.env.K5_DEBUG) console.log('DEBUG reject', an.why, 'NS2', kc.NS[2].join(','), 'roles', pl.role.join(','), 'size', A.length); continue; }
      if (fam !== 'G' && !an.Hfails.length) { bump(st, 'chordGen', { noNest: 1 }); if (process.env.K5_DEBUG) console.log('DEBUG noNest', an.tag); continue; }
      made++; bump(st, 'config', { [an.tag]: 1 });
      const ctx = { A, ASb: new Uint8Array(n), cache: new Map() }; for (const x of A) ctx.ASb[x] = 1;
      const once = new Set();
      const rec = (type, inf) => { st.fails = st.fails || {}; st.fails[type] = (st.fails[type] || 0) + 1; if (once.has(type)) return; once.add(type); if (printed++ < 40) console.log('FAIL', type, fam, inf, 'chord size', A.length); };
      const elems = [c0]; for (let q = 0; q < NPOW; q++) elems.push(power(c0, pick(units)));
      // c'' = c' λ, λ a y_l-translation (l = 4 or 5) constant on the l-components of A (a web automorphism:
      // a row outside N*_l is constant in y_l): regular elements whose θ need not be trivial on the B-pairs
      for (let q = 0; q < NLAM; q++) {
        const l = pick([4, 5]), gl = kc.g[l], N0 = kc.NS[l][0], gam = Array.from({ length: gl }, () => ri(P[l - 1])), lam = new Int32Array(V);
        for (let x = 0; x < n; x++) { const Pp = x % N[l - 1], v = dec(x), w = v.slice(); v[l] = md(v[l] + gam[Pp % gl], P[l - 1]); w[l] = md(w[l] + gam[md(Pp - N0, gl)], P[l - 1]); lam[x] = enc(v); lam[n + x] = n + enc(w); }
        if (!isAut(lam, ctx)) { bump(st, 'lambda', { notAut: 1 }); continue; }
        const c2 = compose(c0, lam); if (regular(c2)) { elems.push(c2); bump(st, 'lambda', { regular: 1 }); } else bump(st, 'lambda', { notRegular: 1 });
      }
      if (process.env.K5_DEBUG) console.log('DEBUG chord', an.tag, 'size', A.length, 'elements', elems.length, 'wall', Math.round((Date.now() - t0) / 1000));
      for (const c of elems) {
        if (!regular(c)) continue;
        const cj = conjType(c, ctx); bump(st, 'babai', { [cj]: 1 });
        if (cj === 'fail') console.log('BCIFAIL', fam, el.info, 'chord size', A.length);
        testS(c, kc, st, rec, el.info);
        runPsi(c, ctx, an, st, rec, el.info);
      }
    }
    console.log('PARTIAL ' + JSON.stringify({ wall: Math.round((Date.now() - t0) / 1000), fam, it }));
  }
}
console.log('SUMMARY ' + JSON.stringify({ n, wall: Math.round((Date.now() - t0) / 1000), ST }, null, 0));
