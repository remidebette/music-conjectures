// Probe of the open "mixed" clusters of notes/problems/bci-2m-k4-rest.md, section 2a, item 6 (ii),
// k = 4 (read-only: nothing here is used by a proof). Helpers are copied from scripts/bci_2m_gaps.js
// and scripts/bci_2m_sdelta.js (gaps.js runs its own main on load, so neither is required here).
// Elements c' (known regular, so no full group is needed):
//   K    c' = t κ, κ a layer map fixing the 2-fibres: y2 ↦ a2 y2 + b2 by 2-fibre, y3 ↦ m3(comp) y3 + b3,
//        y4 ↦ m4(comp) λ(y3) y4 + b4 (+ h(y3)), multipliers varying with the 2-fibre modulo 2, q or 2q
//        (so by level-2 component) and, at level 4, with y3; blocks sometimes get other shifts;
//   PI   c' = π t π^{-1}, π uniform (iterated wreath form), as family R of gaps.js.
// Chords: A is a union of orbits of <t, c'> on differences (so c' is a web automorphism), assembled
// row by row at level 2 from a plan: D0 = 0 and the rows of a chosen H_2 (Z_2-factor, Z_q-factor or
// 0) are inside rows (N: random; Tin: closed under y4-translations; Rin: under y3-translations),
// the other rows are B-rows closed under y2-translations, of shape S (no other closure), T (y4) or
// R (y3), or empty. The classification (N*_2, H_2 = g2 Z_{2q}, Nt, clusters, shapes, L_in, L_B,
// Lc) is recomputed from A; the plan only biases it.
// Configuration tags (k4-rest 2a): C1 = every B-row sees every level of Lc; mixA = B-rows of shapes
// S and T and 4 in L_in; mixB = a B-row of shape S and a level of L_B outside L_in; MIXED = not C1
// and (mixA or mixB) (item 6 (ii)); mixLoose = (mixA or mixB) with C1.
// For each element (its power acting as t on Z_{2q}, as in gaps.js probeG2) and each cluster K:
//   reps    u' ≡ r (mod 2q), r in the coset u + H_2 and 0 mod each prime of 2q whose factor lies in
//           H_2; u' ≡ 0 (mod p2 p3 p4); θ_{a,b} = c'^{a'} t^{b'−a'} c'^{−b'};
//   mult    for every ordered pair of components meeting K: level-3 and level-4 multipliers of θ on
//           the fibres of K, split by rule_l (b − a in H_2 + π(H_l)) and by the role of l (Lc, L_B
//           only, L_in only); Lemma Theta: rule_l ⇒ multiplier 1 and l-components kept (all fibres);
//           dep: θ_{a_K,u}'s level-3 map depends on y2, level-4 map depends on y3 (on K);
//   corr    τ per fibre F of K, y2 fixed and y2-independent: its y3- and y4-parts read off (at y2 = 0)
//           from ζ3(u), ζ4(u), ζ in {id, θ_{a_K,u}, its powers M (0 mod p2(p2−1), 1 mod p3p4), M1
//           (0 mod p2(p2−1)(p4−1), 1 mod p3), M2 (0 mod p2(p2−1)p3(p3−1), 1 mod p4), θ_{b_l(u),u}
//           (b_l the base of the l-class of u: components joined by B-rows seeing l) and its power
//           M1 (l = 3) or M2 (l = 4)}: 49 choices. Ψ = Φ_u τ^{-1} on Γ_u; Ψ keeps the edges in K iff
//           ω = θ_{a_K,u} τ^{-1} (fibrewise) does: checked edge by edge, inside rows and B-rows
//           apart. R0 = (θ, θ) (Case I), R4 = item 4's τ (L_B levels from θ, L_in∖L_B from θ^M).
//           mf = τ has multiplier 1 at both levels (translations and y4-shears only);
//   babai   conjType of c' (T, Tu, fail = a BCI counterexample, printed).
// Usage: node scripts/bci_2m_mixed.js P1,P2,P3,P4 FAMILIES COUNT CHORDS SEED TIMELIMIT_S
//   COUNT elements per family, CHORDS chords per element; MIX_POW extra unit powers (default 1).
//   Family RSTAR: the residual shape R* (section below); BCI_GROUP_S, MIX_SAMPLES, MIX_NOGROUP.
'use strict';
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); if (m === 1) return 0; for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const P = (process.argv[2] || '3,5,7,11').split(',').map(Number);
const FAMS = (process.argv[3] || 'K,PI').split(',');
const COUNT = +(process.argv[4] || 20), CHORDS = +(process.argv[5] || 4);
let seed = +(process.argv[6] || 1);
const TL = +(process.argv[7] || 840) * 1000, NPOW = +(process.env.MIX_POW ?? 1);
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const pick = (a) => a[ri(a.length)];

const k = P.length; if (k !== 4) throw new Error('k = 4 only');
const N = [2], M = [];
for (let i = 0; i < k; i++) N.push(N[i] * P[i]);
const n = N[k], V = 2 * n;
for (let i = 0; i <= k; i++) M.push(n / N[i]);
const MODS = [2, ...P];
const E = MODS.map((m) => { const o = n / m; return (o * inv(o % m, m)) % n; });
const enc = (v) => { let x = 0; for (let j = 0; j <= k; j++) x += v[j] * E[j]; return x % n; };
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const CE = []; for (let i = 0; i <= k; i++) { CE.push([]); for (let j = i; j < k; j++) { const o = M[i] / P[j]; CE[i][j] = o === 1 ? 1 % M[i] : (o * inv(o % P[j], P[j])) % M[i]; } }
const basis = (a, b) => [(b * inv(b % a, a)) % (a * b), (a * inv(a % b, b)) % (a * b)];
const SB = [null]; for (let L = 1; L <= k; L++) SB.push(basis(N[L - 1], P[L - 1]));
const sub = (L, u, s) => (u * SB[L][0] + s * SB[L][1]) % N[L];
const [Q, P2, P3, P4] = P, M2Q = N[1];

// ---------- permutations of the web (notes 0..n−1, blocks n..2n−1) ----------
const compose = (a, b) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; };
const ident = () => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = x; return r; };
const inverse = (a) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[a[x]] = x; return r; };
const power = (c, e) => { if (e < 0) { c = inverse(c); e = -e; } let r = ident(), b = c; while (e > 0) { if (e & 1) r = compose(b, r); e = Math.floor(e / 2); if (e) b = compose(b, b); } return r; };
const tpow = (e) => { const r = new Int32Array(V); for (let x = 0; x < n; x++) { r[x] = md(x + e, n); r[n + x] = n + md(x + e, n); } return r; };
const tt = tpow(1);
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
const chain = (c) => { const out = []; for (let i = 0; i <= k; i++) { const r = induced(c, N[i]); if (!r) return null; out.push(r); } return out; };
const transl = (f, m) => { const a = md(f[0], m); for (let u = 0; u < m; u++) if (f[u] !== md(u + a, m)) return null; return a; };
function affine(img, p) { const g0 = img[0], mu = md(img[1] - g0, p); for (let u = 0; u < p; u++) if (img[u] !== md(mu * u + g0, p)) return null; return [mu, g0]; }
function affLevel(ind, L) {
  const m = N[L - 1], p = P[L - 1], sN = [], sB = [], img = new Int32Array(p);
  for (const [arr, f] of [[sN, ind[L].fn], [sB, ind[L].fb]]) for (let u = 0; u < m; u++) {
    for (let s = 0; s < p; s++) img[s] = f[sub(L, u, s)] % p;
    const af = affine(img, p); if (!af) return null; arr.push(af);
  }
  return { sN, sB };
}

// ---------- elements ----------
function uniformPerm(U) {
  const f = new Int32Array(n), v = new Array(k + 1);
  for (let x = 0; x < n; x++) { v[0] = x % 2; for (let i = 1; i <= k; i++) { const pos = x % N[i - 1], p = P[i - 1]; v[i] = md(U.a[i][pos] * (x % p) + U.b[i][pos], p); } f[x] = enc(v); }
  return f;
}
const permInv = (f) => { const r = new Int32Array(n); for (let x = 0; x < n; x++) r[f[x]] = x; return r; };
const withOrd = (j, e) => { const L = []; for (let a = 1; a < P[j]; a++) if (e % ordMod(a, P[j]) === 0) L.push(a); return L; };
function randLevel(i, mode, ord) {
  const m = N[i - 1], p = P[i - 1], a = new Array(m).fill(1), b = new Array(m).fill(0);
  const mults = withOrd(i - 1, ord), nt = mults.filter((x) => x !== 1), pm = () => (nt.length && rnd() < 0.85 ? pick(nt) : pick(mults));
  if (mode === 'id') return { a, b };
  if (mode === 'const') { a.fill(pm()); b.fill(ri(p)); return { a, b }; }
  if (mode === 'dep') { const j = ri(i), mj = MODS[j], tA = [], tB = []; for (let r = 0; r < mj; r++) { const tr = rnd() < 0.4; tA.push(tr ? 1 : pm()); tB.push(ri(p)); } for (let pos = 0; pos < m; pos++) { const r = pos % mj; a[pos] = tA[r]; b[pos] = tB[r]; } return { a, b }; }
  if (mode === 'few') { const r = 1 + ri(3); for (let t = 0; t < r; t++) { const pos = ri(m); a[pos] = pm(); b[pos] = ri(p); } return { a, b }; }
  throw new Error(mode);
}
const ordPref = (i) => { const p = P[i - 1], ds = []; for (let d = 2; d <= p - 1; d++) if ((p - 1) % d === 0) ds.push(d); const sp = ds.filter((d) => P.slice(0, i - 1).includes(d)); return sp.length && rnd() < 0.7 ? pick(sp) : ds.length ? pick(ds) : 1; };
const cloneU = (U) => ({ a: U.a.map((x) => x && x.slice()), b: U.b.map((x) => x && x.slice()) });
function randUniformPI() {
  const U = { a: [null], b: [null] };
  for (let i = 1; i <= k; i++) {
    const mode = i === 1 ? 'id' : i === k ? pick(['dep', 'dep', 'few', 'const', 'id']) : pick(['id', 'dep', 'few']);
    const L = randLevel(i, mode, ordPref(i)); U.a.push(L.a); U.b.push(L.b);
  }
  return U;
}
function variant(U) { const W = cloneU(U); const i = 2 + ri(k - 1), L = randLevel(i, 'few', ordPref(i)); for (let pos = 0; pos < N[i - 1]; pos++) if (L.a[pos] !== 1 || L.b[pos] !== 0) { W.a[i][pos] = L.a[pos]; W.b[i][pos] = L.b[pos]; } return W; }
function makePI() {
  const U = randUniformPI(), r = rnd(), U2 = r < 0.4 ? U : r < 0.7 ? randUniformPI() : variant(U);
  const pN = uniformPerm(U), pB = uniformPerm(U2), f = new Int32Array(n), g = new Int32Array(n), iN = permInv(pN), iB = permInv(pB);
  for (let x = 0; x < n; x++) { f[x] = pN[(iN[x] + 1) % n]; g[x] = pB[(iB[x] + 1) % n]; }
  return { c: pair(f, g), info: 'PI' };
}
// c' = t κ, κ a layer map fixing the 2-fibres, multipliers by component
function makeK() {
  for (let t = 0; t < 400; t++) {
    const cm = pick([2, Q, 2 * Q]);
    const o3 = pick([2, 3, P3 - 1].filter((d) => (P3 - 1) % d === 0)), o4 = pick([2, 5, P4 - 1].filter((d) => (P4 - 1) % d === 0));
    const pool3 = withOrd(2, o3), pool4 = withOrd(3, o4), pool2 = withOrd(1, 4);
    const pr = 0.25 + 0.5 * rnd(), fibShift = rnd() < 0.2;
    const m2 = new Array(M2Q).fill(rnd() < 0.8 ? 1 : pick(pool2)), b2 = Array.from({ length: M2Q }, () => ri(P2));
    if (!fibShift) b2.fill(b2[0]);
    const per = (pool) => { if (rnd() < 0.4) return new Array(cm).fill(rnd() < 0.5 ? 1 : pick(pool)); return Array.from({ length: cm }, () => (rnd() < pr ? pick(pool) : 1)); };
    const m3 = per(pool3), m4 = per(pool4);
    const lam3 = Array.from({ length: P3 }, () => (rnd() < 0.3 ? P4 - 1 : 1)), useLam = rnd() < 0.4;
    const h3 = Array.from({ length: P3 }, () => ri(P4)), useH = rnd() < 0.6;
    const b3mode = fibShift ? pick(['fib', 'pos']) : 'const', b3 = Array.from({ length: N[2] }, () => ri(P3)), b4 = Array.from({ length: N[3] }, () => ri(P4));
    if (b3mode === 'const') b3.fill(b3[0]); if (!fibShift) b4.fill(b4[0]);
    const mk = (shift) => {
      const U = { a: [null, new Array(2).fill(1)], b: [null, new Array(2).fill(0)] };
      const a2 = [], c2 = []; for (let pos = 0; pos < N[1]; pos++) { a2.push(m2[pos]); c2.push(md(b2[pos] + shift[2], P2)); }
      const a3 = [], c3 = []; for (let pos = 0; pos < N[2]; pos++) { a3.push(m3[pos % cm]); c3.push(md((b3mode === 'fib' ? b3[pos % M2Q] : b3[pos]) + shift[3], P3)); }
      const a4 = [], c4 = []; for (let pos = 0; pos < N[3]; pos++) { const y3 = pos % P3; a4.push(md(m4[pos % cm] * (useLam ? lam3[y3] : 1), P4)); c4.push(md(b4[pos % M2Q] + (useH ? h3[y3] : 0) + shift[4], P4)); }
      U.a.push(a2, a3, a4); U.b.push(c2, c3, c4); return U;
    };
    const s0 = [0, 0, 0, 0, 0], s1 = rnd() < 0.5 ? s0 : [0, 0, 0, rnd() < 0.5 ? ri(P3) : 0, ri(P4)];
    const kap = pair(uniformPerm(mk(s0)), uniformPerm(mk(s1))), c = compose(tt, kap);
    if (regular(c)) return { c, info: `K cm=${cm} fib=${fibShift ? 1 : 0} m3=${m3} m4=${m4} lam=${useLam ? lam3 : '-'} h3=${useH ? 1 : 0}` };
  }
  return null;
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
const TR = { S: [2], T: [2, 4], R: [2, 3], Tin: [4], Rin: [3], N: [], F: [] };
function randPlan() {
  const H = pick([[0, Q], Array.from({ length: Q }, (_, i) => 2 * i), [0]]), Hs = new Set(H), role = new Array(M2Q);
  role[0] = pick(['N', 'N', 'Tin', 'Rin']);
  for (let D = 1; D < M2Q; D++) role[D] = Hs.has(D) ? pick(['N', 'E', 'E', role[0]]) : pick(['S', 'S', 'T', 'R', 'E']);
  const Bs = []; for (let D = 0; D < M2Q; D++) if (!Hs.has(D)) Bs.push(D);
  if (!Bs.some((D) => role[D] === 'S')) role[pick(Bs)] = 'S';
  if (Bs.length > 1 && rnd() < 0.6 && !Bs.some((D) => role[D] === 'T')) { const o = Bs.filter((D) => role[D] !== 'S'); if (o.length) role[pick(o)] = 'T'; }
  const rho = Array.from({ length: M2Q }, () => 0.15 + 0.4 * rnd());
  return { role, rho, H: H.join('') };
}
function makeChord(cls, idx, plan) {
  const par = cls.map((_, i) => i), find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let ci = 0; ci < cls.length; ci++) {
    const C = cls[ci], D = C[0] % M2Q, tr = TR[plan.role[D]]; if (!tr || !tr.length) continue;
    for (const a of C) for (const j of tr) { const r1 = find(ci), r2 = find(idx[(a + E[j]) % n]); if (r1 !== r2) par[r1] = r2; }
  }
  const groups = new Map(); cls.forEach((C, i) => { const r = find(i); if (!groups.has(r)) groups.set(r, []); groups.get(r).push(...C); });
  let A = [];
  for (const G of groups.values()) { const D = G[0] % M2Q; if (plan.role[D] === 'E') continue; if (plan.role[D] === 'F' || rnd() < plan.rho[D]) A.push(...G); }
  if (A.length < 3 || A.length > n - 3) return null;
  A.sort((a, b) => a - b); if (!aperiodic(A)) return null;
  return A;
}

// ---------- classification ----------
function classify(A) {
  const out = { rows: [], NS: [], slices: [], g: [] };
  for (let L = 2; L <= k; L++) {
    const m = N[L - 1], mm = M[L - 1], p = P[L - 1], rows = []; for (let D = 0; D < m; D++) rows.push([]);
    for (const x of A) rows[x % m].push(x % mm);
    const NS = [], slices = [];
    for (let D = 0; D < m; D++) {
      const sl = []; for (let s = 0; s < p; s++) sl.push([]);
      for (const v of rows[D]) sl[v % p].push(v % M[L]);
      const keys = sl.map((x) => x.sort((a, b) => a - b).join(','));
      if (keys.some((x) => x !== keys[0])) NS.push(D);
      slices.push(sl);
    }
    let g = m; for (const D of NS) g = gcd(g, D - NS[0]);
    out.rows[L] = rows; out.NS[L] = NS; out.slices[L] = slices; out.g[L] = NS.length ? g : 0;
  }
  return out;
}
function perOf(L, X) { const S = new Uint8Array(M[L]); for (const v of X) S[v] = 1; const J = []; for (let j = L; j < k; j++) { const e = CE[L][j]; if (X.every((v) => S[(v + e) % M[L]])) J.push(j); } return J; }
function analyse(kc) {
  const NS = kc.NS[2]; if (!NS.length) return { why: 'noNS' };
  const g2 = kc.g[2]; if (g2 <= 1) return { why: 'oneComp' };
  const D0 = NS[0], sl = kc.slices[2], MM = M[2], nontriv = (X) => X.length > 0 && X.length < MM, inside = (D) => md(D - D0, g2) === 0;
  const Nt = [], B = [], shape = {}, seen = {}, Lin = new Set(), LB = new Set();
  for (let D = 0; D < M2Q; D++) {
    if (!sl[D].some(nontriv)) continue;
    Nt.push(D); const lv = new Set();
    for (const X of sl[D]) if (nontriv(X)) { const J = perOf(2, X); if (!J.includes(2)) lv.add(3); if (!J.includes(3)) lv.add(4); }
    seen[D] = lv;
    if (inside(D)) for (const l of lv) Lin.add(l);
    else { B.push(D); const J = perOf(2, sl[D][0]); shape[D] = J.includes(3) ? 'T' : J.includes(2) ? 'R' : 'S'; for (const l of lv) LB.add(l); }
  }
  if (!B.length) return { why: 'noB' };
  if (!Lin.size) return { why: 'noNTinside' };
  const Lc = [...Lin].filter((l) => LB.has(l)), Bsh = new Set(B.map((D) => shape[D]));
  const C1 = B.every((D) => Lc.every((l) => seen[D].has(l)));
  const mixA = Bsh.has('S') && Bsh.has('T') && Lin.has(4), mixB = Bsh.has('S') && [...LB].some((l) => !Lin.has(l));
  // clusters: note fibres 0..2q−1, block fibres 2q..4q−1
  const par = Array.from({ length: 2 * M2Q }, (_, i) => i), find = (a) => { while (par[a] !== a) a = par[a] = par[par[a]]; return a; };
  for (const D of Nt) for (let f = 0; f < M2Q; f++) { const r1 = find(f), r2 = find(M2Q + (f + D) % M2Q); if (r1 !== r2) par[r1] = r2; }
  const cmap = new Map(); for (let i = 0; i < 2 * M2Q; i++) { const r = find(i); if (!cmap.has(r)) cmap.set(r, { notes: new Set(), blocks: new Set() }); if (i < M2Q) cmap.get(r).notes.add(i); else cmap.get(r).blocks.add(i - M2Q); }
  const clusters = [...cmap.values()].filter((K) => K.notes.size && K.blocks.size);
  const tag = `${!C1 && (mixA || mixB) ? 'MIXED' : mixA || mixB ? 'mixLoose' : 'plain'} c2=${g2} Lin=${[...Lin].sort().join('')} LB=${[...LB].sort().join('')} Bsh=${B.map((D) => shape[D]).join('')}`;
  return { g2, D0, Nt, B, shape, seen, Lin, LB, Lc, C1, mixA, mixB, mixed: !C1 && (mixA || mixB), loose: mixA || mixB, clusters, tag, isB: (D) => B.includes(D) };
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

// ---------- powers M, M1, M2 ----------
const findM = (zero, one) => { if (gcd(zero, one) !== 1) return 0; for (let x = zero; ; x += zero) if (x % one === 1 % one) return x; };
const MM0 = findM(P2 * (P2 - 1), P3 * P4), MM1 = findM(P2 * (P2 - 1) * (P4 - 1), P3), MM2 = findM(P2 * (P2 - 1) * P3 * (P3 - 1), P4);

// ---------- the cluster test ----------
const S77 = P3 * P4;
function corrCheck(K, an, ctx, z3, z4, thOf, compN, compB) {
  const tauInv = [new Map(), new Map()]; let mf = true;
  for (const side of [0, 1]) for (const F of side ? K.blocks : K.notes) {
    const u = side ? compB(F) : compN(F), Z3 = z3(u), Z4 = z4(u), off = side * n;
    const tab = new Int32Array(S77), seen = new Uint8Array(S77);
    for (let x3 = 0; x3 < P3; x3++) for (let x4 = 0; x4 < P4; x4++) {
      const pt = enc([F % 2, F % Q, 0, x3, x4]);
      const y3 = Z3 ? (Z3[off + pt] - off) % P3 : x3, y4 = Z4 ? (Z4[off + pt] - off) % P4 : x4, j = y3 * P4 + y4;
      if (seen[j]) return { bij: false }; seen[j] = 1; tab[x3 * P4 + x4] = j;
    }
    const d3 = Math.floor(tab[0] / P4);
    for (let x3 = 0; x3 < P3 && mf; x3++) { const h = md(tab[x3 * P4] % P4, P4); for (let x4 = 0; x4 < P4; x4++) { const j = tab[x3 * P4 + x4]; if (md(Math.floor(j / P4) - x3, P3) !== d3 || md(j % P4 - x4 - h, P4) !== 0) { mf = false; break; } } }
    const ti = new Int32Array(S77); for (let i = 0; i < S77; i++) ti[tab[i]] = i; tauInv[side].set(F, ti);
  }
  const om = ident();
  for (let x = 0; x < n; x++) for (const side of [0, 1]) {
    const F = x % M2Q, ti = tauInv[side].get(F); if (!ti) continue;
    const j = ti[(x % P3) * P4 + (x % P4)], xp = enc([x % 2, x % Q, x % P2, Math.floor(j / P4), j % P4]);
    const th = thOf(side ? compB(F) : compN(F)); om[side * n + x] = th[side * n + xp];
  }
  let inOK = true, bOK = true;
  for (let x = 0; x < n && (inOK || bOK); x++) {
    if (!K.notes.has(x % M2Q)) continue; const ox = om[x];
    for (const a of ctx.A) { const z = (x + a) % n; if (!K.blocks.has(z % M2Q)) continue; if (!ctx.ASb[md(om[n + z] - n - ox, n)]) { if (an.isB(a % M2Q)) bOK = false; else inOK = false; } }
  }
  return { bij: true, mf, inOK, bOK, ok: inOK && bOK };
}

function runElement(c0, ctx, an, st, rec, fam, info) {
  const m = M2Q, MI = M[1];
  const ind0 = induced(c0, m); if (!ind0) { bump(st, 'skip', { noInd: 1 }); return; }
  const a = transl(ind0.fn, m), b = transl(ind0.fb, m); if (a === null || b === null || a !== b || gcd(a, m) !== 1) { bump(st, 'skip', { notTransl: 1 }); return; }
  let uu = 0; const ai = inv(a, m); while (uu % m !== ai || uu % MI !== 1 % MI) uu++;
  const c = uu === 1 ? c0 : power(c0, uu), g2 = an.g2, kc = ctx.kc;
  const repOf = (lab) => { for (let r = lab; r < m; r += g2) { if (Q % g2 === 0 && r % 2) continue; if (2 % g2 === 0 && r % Q) continue; return r; } throw new Error('rep'); };
  const upC = new Map(); const up = (lab) => { if (!upC.has(lab)) { const r = repOf(lab); let x = 0; while (x % m !== r || x % MI !== 0) x++; upC.set(lab, { x, p: power(c, x), q: power(c, -x) }); } return upC.get(lab); };
  const thC = new Map(); const theta = (la, lb) => { const key = la * 100 + lb; if (!thC.has(key)) { const A_ = up(la), B_ = up(lb); thC.set(key, compose(compose(A_.p, tpow(B_.x - A_.x)), B_.q)); } return thC.get(key); };
  const compN = (f) => f % g2, compB = (gg) => md(gg - an.D0, g2);
  const gl = { 3: kc.g[3], 4: kc.g[4] };
  const tg = an.tag, ttag = (an.mixed ? 'MIXED' : an.loose ? 'mixLoose' : 'plain');
  for (const K of an.clusters) {
    const comps = new Set(); for (const f of K.notes) comps.add(compN(f)); for (const gg of K.blocks) comps.add(compB(gg));
    const cs = [...comps].sort((x, y) => x - y), aK = cs[0];
    // multipliers of θ_{a,b}
    let depY2 = false, depY3 = false;
    for (const la of cs) for (const lb of cs) {
      if (la === lb) continue;
      const th = theta(la, lb), ind = chain(th); if (!ind) { rec('thetaNotChain', `${tg}`); continue; }
      let fix = true; for (let d = 0; d < m; d++) if (ind[1].fn[d] !== d || ind[1].fb[d] !== d) fix = false;
      if (!fix) rec('thetaMoves2fibre', tg);
      for (const l of [3, 4]) {
        const af = affLevel(ind, l); if (!af) { rec('thetaNotAffine', tg); continue; }
        const glv = gl[l], rule = md(lb - la, gcd(g2, gcd(glv || N[l - 1], m))) === 0;
        let ne1 = 0, tot = 0, allOne = true, compKept = true;
        for (const side of [0, 1]) { const S = side ? af.sB : af.sN, Fs = side ? K.blocks : K.notes, f = side ? ind[l - 1].fb : ind[l - 1].fn;
          for (let pos = 0; pos < N[l - 1]; pos++) { if (S[pos][0] !== 1) allOne = false; if (glv && md(f[pos] - pos, glv) !== 0) compKept = false; if (!Fs.has(pos % m)) continue; tot++; if (S[pos][0] !== 1) ne1++; } }
        const role = an.Lc.includes(l) ? 'Lc' : an.LB.has(l) ? 'LBonly' : an.Lin.has(l) ? 'Linonly' : 'unused';
        const base = la === aK ? 'aK' : 'other';
        bump(st, `mult ${ttag} L${l} ${role} ${rule ? 'rule' : 'nonrule'} ${base}`, { pairs: 1, ne1: ne1 > 0, fibresNe1: ne1, fibres: tot });
        if (rule && (!allOne || !compKept)) rec('LemmaTheta', `${tg} l=${l} a=${la} b=${lb} allOne=${allOne} compKept=${compKept} g${l}=${glv} ${info}`);
        if (la === aK && l === 3) for (const side of [0, 1]) { const S = side ? af.sB : af.sN; for (let pos = 0; pos < N[2]; pos++) if (S[pos].join() !== S[sub(2, pos % m, 0)].join()) depY2 = true; }
        if (la === aK && l === 4) for (const side of [0, 1]) { const S = side ? af.sB : af.sN, Fs = side ? K.blocks : K.notes; for (let pos = 0; pos < N[3]; pos++) if (Fs.has(pos % m) && S[pos].join() !== S[sub(3, pos % N[2], 0)].join()) depY3 = true; }
      }
    }
    // l-classes and bases
    const baseL = {};
    for (const l of [3, 4]) {
      const par = new Map(cs.map((x) => [x, x])), find = (x) => { while (par.get(x) !== x) x = par.get(x); return x; };
      for (const D of an.B) if (an.seen[D].has(l)) for (const f of K.notes) { const gg = (f + D) % m; if (!K.blocks.has(gg)) continue; const r1 = find(compN(f)), r2 = find(compB(gg)); if (r1 !== r2) par.set(r1, Math.min(r1, r2)), par.set(r2, Math.min(r1, r2)); }
      baseL[l] = (u) => { let r = find(u); for (const x of cs) if (find(x) === r && x < r) r = x; return r; };
    }
    const pw = new Map(); const pwr = (la, lb, e) => { const key = `${la},${lb},${e}`; if (!pw.has(key)) pw.set(key, e === 1 ? theta(la, lb) : power(theta(la, lb), e)); return pw.get(key); };
    const Z = (name, l) => (u) => {
      if (name === 'id' || u === aK && name.startsWith('th')) return null;
      if (name === 'th') return pwr(aK, u, 1);
      if (name === 'thM') return pwr(aK, u, MM0);
      if (name === 'thM1') return MM1 ? pwr(aK, u, MM1) : undefined;
      if (name === 'thM2') return pwr(aK, u, MM2);
      const bu = baseL[l](u); if (bu === u) return null;
      if (name === 'bl') return pwr(bu, u, 1);
      if (name === 'blP') { const e = l === 3 ? MM1 : MM2; return e ? pwr(bu, u, e) : undefined; }
      throw new Error(name);
    };
    const NAMES = ['th', 'id', 'thM', 'thM1', 'thM2', 'bl', 'blP'];
    const r4 = (l) => (an.LB.has(l) ? 'th' : an.Lin.has(l) ? 'thM' : 'id');
    const combos = [['th', 'th'], [r4(3), r4(4)]]; for (const x of NAMES) for (const y of NAMES) combos.push([x, y]);
    const thOf = (u) => (u === aK ? ident0 : theta(aK, u));
    const res = {}, tried = new Set(); let anyOK = false, anyMF = false, anyB = false, anyIn = false, firstOK = null;
    for (let ci = 0; ci < combos.length; ci++) {
      const [x, y] = combos[ci], key = x + '/' + y; if (tried.has(key) && ci > 1) continue; tried.add(key);
      let bad = false; for (const u of cs) { if (Z(x, 3)(u) === undefined || Z(y, 4)(u) === undefined) bad = true; } if (bad) continue;
      const r = corrCheck(K, an, ctx, Z(x, 3), Z(y, 4), thOf, compN, compB);
      if (ci === 0) { res.R0 = r.ok; res.R0B = !!r.bOK; res.R0in = !!r.inOK; }
      if (ci === 1) { res.R4 = r.ok; res.R4B = !!r.bOK; res.R4in = !!r.inOK; }
      if (!r.bij) continue;
      if (r.bOK) anyB = true; if (r.inOK) anyIn = true;
      if (r.ok) { if (!anyOK) firstOK = key; anyOK = true; if (r.mf) anyMF = true; }
      if (anyOK && anyMF && ci > 1) break;
    }
    const f = { inst: 1, R0: res.R0, R0B: res.R0B, R0in: res.R0in, R4: res.R4, R4B: res.R4B, R4in: res.R4in, any: anyOK, anyMF, onlyWithMult: anyOK && !anyMF, anyB, anyIn, depY2, depY3, comps: cs.length };
    if (firstOK) f['first ' + firstOK] = 1;
    bump(st, `corr ${ttag}`, f);
    bump(st, `corrTag ${tg}${depY3 ? ' depY3' : ''}`, { inst: 1, any: anyOK, R0: res.R0, R4: res.R4 });
    if (!anyOK) rec('noCorrection', `${tg} depY3=${depY3} R0B=${res.R0B} R0in=${res.R0in} anyB=${anyB} anyIn=${anyIn} K=${[...K.notes]}|${[...K.blocks]} ${info}`);
    if (an.mixed && !res.R4) rec('R4fails(mixed)', `${tg} R4B=${res.R4B} R4in=${res.R4in} any=${anyOK} ${info}`);
  }
}
const ident0 = ident();

// ---------- web group (census code), copied from scripts/bci_2m_gaps.js ----------
const RS = 1 << 15, R1 = new Int32Array(RS), R2 = new Int32Array(RS);
{ let h = 0x9e3779b9; for (let i = 0; i < RS; i++) { h = Math.imul(h ^ (h >>> 15), 0x85ebca6b) ^ i; R1[i] = h; h = Math.imul(h ^ (h >>> 13), 0xc2b2ae35) + i; R2[i] = h; } }
let chordDeadline = Infinity;
const flatHaar = (nn, A) => { const kk = A.length, adj = new Int32Array(2 * nn * kk); for (let x = 0; x < nn; x++) for (let i = 0; i < kk; i++) { const b = (x + A[i]) % nn; adj[x * kk + i] = nn + b; adj[(nn + b) * kk + i] = x; } return { deg: kk, adj, V: 2 * nn }; };
function refineF(g, ca, cb) {
  const Vn = g.V, kk = g.deg, adj = g.adj, W = 2 * Vn;
  const col = new Int32Array(W), h1 = new Int32Array(W), h2 = new Int32Array(W), idx = new Int32Array(W);
  let before = 0; { const S = new Uint8Array(W + 2); for (let x = 0; x < Vn; x++) if (!S[ca[x]]) { S[ca[x]] = 1; before++; } }
  for (;;) {
    for (let side = 0; side < 2; side++) { const c = side ? cb : ca, o = side * Vn; for (let x = 0; x < Vn; x++) { let s1 = 0, s2 = 0; const b = x * kk; for (let i = 0; i < kk; i++) { const cy = c[adj[b + i]] & (RS - 1); s1 = (s1 + R1[cy]) | 0; s2 = (s2 + Math.imul(R2[cy], R2[cy] | 1)) | 0; } col[o + x] = c[x]; h1[o + x] = s1; h2[o + x] = s2; idx[o + x] = o + x; } }
    idx.sort((i, j) => col[i] - col[j] || h1[i] - h1[j] || h2[i] - h2[j]);
    const ha = new Int32Array(W + 1), hb = new Int32Array(W + 1); let id = -1, keys = 0;
    for (let t = 0; t < W; t++) { const i = idx[t]; if (t === 0 || col[i] !== col[idx[t - 1]] || h1[i] !== h1[idx[t - 1]] || h2[i] !== h2[idx[t - 1]]) { id++; keys++; } if (i < Vn) { ca[i] = id; ha[id]++; } else { cb[i - Vn] = id; hb[id]++; } }
    for (let i = 0; i < keys; i++) if (ha[i] !== hb[i]) return false;
    if (keys === before) return true; before = keys;
  }
}
function searchF(g, ca, cb, budget) {
  if (budget.left-- <= 0) throw new Error('budget');
  if ((budget.left & 15) === 0 && Date.now() > chordDeadline) throw new Error('time');
  const Vn = g.V, size = new Map(); for (const x of ca) size.set(x, (size.get(x) || 0) + 1);
  let cell = -1, best = Infinity; for (const [col, s] of size) if (s > 1 && s < best) { best = s; cell = col; }
  if (cell < 0) {
    const pos = new Int32Array(2 * Vn + 2); for (let y = 0; y < Vn; y++) pos[cb[y]] = y; const f = Int32Array.from(ca, (c) => pos[c]);
    const kk = g.deg, adj = g.adj, mark = new Int32Array(Vn).fill(-1);
    for (let x = 0; x < Vn; x++) { for (let i = 0; i < kk; i++) mark[f[adj[x * kk + i]]] = x; const fx = f[x]; for (let i = 0; i < kk; i++) if (mark[adj[fx * kk + i]] !== x) return null; }
    return f;
  }
  const x = ca.indexOf(cell); let fresh = 0; for (const c of ca) if (c >= fresh) fresh = c + 1;
  for (let y = 0; y < Vn; y++) { if (cb[y] !== cell) continue; const na = ca.slice(), nb = cb.slice(); na[x] = fresh; nb[y] = fresh; if (!refineF(g, na, nb)) continue; const r = searchF(g, na, nb, budget); if (r) return r; }
  return null;
}
function autGroup(nn, A) {
  const g = flatHaar(nn, A), Vn = 2 * nn; let c = new Int32Array(Vn); for (let x = nn; x < Vn; x++) c[x] = 1;
  refineF(g, c, c.slice());
  let order = 1n; const levels = []; const idp = new Int32Array(Vn); for (let x = 0; x < Vn; x++) idp[x] = x;
  const budget = { left: +(process.env.BCI_BUDGET || 4e4) };
  for (;;) {
    const size = new Map(); for (const x of c) size.set(x, (size.get(x) || 0) + 1);
    let cell = -1, best = Infinity; for (const [col, s] of size) if (s > 1 && s < best) { best = s; cell = col; }
    if (cell < 0) break;
    const v = c.indexOf(cell); let fresh = 0; for (const x of c) if (x >= fresh) fresh = x + 1;
    const reps = new Map([[v, idp]]), lg = [];
    const close = () => { const q = [...reps.keys()]; for (let i = 0; i < q.length; i++) { const r = reps.get(q[i]); for (const h of lg) { const w = h[q[i]]; if (!reps.has(w)) { const m = new Int32Array(Vn); for (let x = 0; x < Vn; x++) m[x] = h[r[x]]; reps.set(w, m); q.push(w); } } } };
    for (let w = 0; w < Vn; w++) {
      if (c[w] !== cell || reps.has(w)) continue;
      if (Date.now() > chordDeadline) throw new Error('time');
      const na = c.slice(), nb = c.slice(); na[v] = fresh; nb[w] = fresh;
      if (!refineF(g, na, nb)) continue;
      const f = searchF(g, na, nb, budget); if (f) { lg.push(f); close(); }
    }
    order *= BigInt(reps.size); levels.push([...reps.values()]);
    const nc = c.slice(); nc[v] = fresh; refineF(g, nc, nc.slice()); c = nc;
  }
  return { order, levels };
}


// ---------- the residual shape R* (coordinator's paper analysis) ----------
// Row 0 the only N*_2 row (H_2 = 0, six components {note u, block u}), with a shape-S slice;
// B-row 2 = Z_{p2} × (T × Z_{p4}) with H_3 of index 2 (π(H_3) = Z_q); B-row 3 = Z_{p2} × (Z_{p3} × R)
// with H_4 of index 3; rows 1, 4, 5 empty or full. c' = π t π^{-1}, π uniform with y2 ↦ r2(pos) y2,
// r2 = (1,2,1,2,1,2) on Z_6 (so c' has y2-multipliers 2 and 3), y3 ↦ r3(parity) y3, r3 = (1,−1),
// y4 ↦ r4(y1) y4, r4 = (1,−1,1) (order 2), plus random constant shifts.
// Tests: (1) in the full web group, an automorphism fixing every 2-fibre with y2-multiplier
// r2(0)/r2(u) on both fibres of Γ_u (closure of the generators' level-2 shadows: fibre permutation
// and y2-multipliers); (2) Babai: conjType of c', and of sampled regular elements of t·G_v.
const RS2 = [1, 2, 1, 2, 1, 2], RS3 = [1, P3 - 1], RS4 = [1, P4 - 1, 1];
function makeRSTAR() {
  const U = { a: [null, [1, 1]], b: [null, [0, 0]] }, sh = rnd() < 0.5;
  const lv = (len, f, p) => ({ a: Array.from({ length: len }, (_, pos) => f(pos)), b: new Array(len).fill(sh ? ri(p) : 0) });
  for (const L of [lv(N[1], (pos) => RS2[pos % 6], P2), lv(N[2], (pos) => RS3[pos % 2], P3), lv(N[3], (pos) => RS4[pos % Q], P4)]) { U.a.push(L.a); U.b.push(L.b); }
  const pN = uniformPerm(U), iN = permInv(pN), f = new Int32Array(n);
  for (let x = 0; x < n; x++) f[x] = pN[(iN[x] + 1) % n];
  return { c: pair(f, f), info: 'RSTAR' + (sh ? ' shifts' : '') };
}
function rstarPlan() { const role = ['N', pick(['E', 'F']), 'T', 'R', pick(['E', 'F']), pick(['E', 'F'])]; return { role, rho: Array.from({ length: 6 }, () => 0.2 + 0.5 * rnd()), H: '0' }; }
function rstarOK(kc) {
  if (kc.NS[2].join() !== '0' || kc.g[3] !== 2 || kc.g[4] !== 3) return false;
  const sl = kc.slices[2], MM = M[2], nt = (X) => X.length > 0 && X.length < MM;
  if (!sl[0].some((X) => nt(X) && perOf(2, X).length === 0)) return false;
  const J2 = perOf(2, sl[2][0]), J3 = perOf(2, sl[3][0]);
  if (!nt(sl[2][0]) || !(J2.includes(3) && !J2.includes(2))) return false;
  if (!nt(sl[3][0]) || !(J3.includes(2) && !J3.includes(3))) return false;
  for (const D of [1, 4, 5]) if (sl[D].some(nt)) return false;
  return true;
}
function rstarGroup(c, ctx, st, info) {
  chordDeadline = Date.now() + 1000 * +(process.env.BCI_GROUP_S || 300);
  let G; try { G = autGroup(n, ctx.A); } catch (e) { bump(st, 'group', { skip: 1 }); console.log('GROUP skipped', e.message); return; }
  console.log('GROUP |G|=' + G.order, 'levels', G.levels.map((l) => l.length).join(','));
  bump(st, 'group', { done: 1 });
  // level-2 shadows of all transversal elements
  const gens = []; let bad = 0;
  for (const L of G.levels) for (const g of L) {
    const i1 = induced(g, M2Q), i2 = induced(g, N[2]); if (!i1 || !i2) { bad++; continue; }
    const sig = [...i1.fn, ...[...i1.fb].map((x) => x + M2Q)], mu = [];
    for (const side of [0, 1]) for (let u = 0; u < M2Q; u++) { const f = side ? i2.fb : i2.fn, img = []; for (let s = 0; s < P2; s++) img.push(f[sub(2, u, s)] % P2); const af = affine(img, P2); if (!af) { bad = -1e9; break; } mu.push(af[0]); }
    if (mu.length === 2 * M2Q) gens.push({ sig, mu });
  }
  if (bad) { console.log('GROUP shadows: non-fibre-preserving or non-affine generators', bad); bump(st, 'shadow', { bad: 1 }); }
  // closure: state (sig, mu); g∘h: sig = sg[sh], mu(F) = mg(sh F) mh(F)
  const keyOf = (x) => x.sig.join(',') + '|' + x.mu.join(',');
  const id = { sig: Array.from({ length: 2 * M2Q }, (_, i) => i), mu: new Array(2 * M2Q).fill(1) };
  const target = []; for (const side of [0, 1]) for (let u = 0; u < M2Q; u++) target.push(md(RS2[0] * inv(RS2[u], P2), P2));
  const tkey = id.sig.join(',') + '|' + target.join(',');
  const seen = new Set([keyOf(id)]), q = [id]; let found = false, fixMults = new Set();
  for (let i = 0; i < q.length && q.length < 3e6; i++) {
    const h = q[i];
    for (const g of gens) {
      const sig = h.sig.map((x) => g.sig[x]), mu = h.mu.map((m, F) => (g.mu[h.sig[F]] * m) % P2), x = { sig, mu }, kk = keyOf(x);
      if (seen.has(kk)) continue; seen.add(kk); q.push(x);
    }
  }
  for (const x of q) if (x.sig.every((v, i) => v === i)) fixMults.add(x.mu.join(''));
  found = seen.has(tkey);
  console.log(`SHADOW closure ${q.length}${q.length >= 3e6 ? ' (capped)' : ''}; fixing all 2-fibres: ${fixMults.size} multiplier vectors ${[...fixMults].slice(0, 12).join(' ')}; target ${target.join('')} ${found ? 'FOUND' : 'NOT FOUND'}`);
  bump(st, 'classStepPsi', { [found ? 'found' : 'notFound']: 1 });
  // Babai on sampled regular elements of t·G_v
  const rest = G.levels.slice(1), SAMP = +(process.env.MIX_SAMPLES || 300), tally = {};
  for (let t = 0; t < SAMP && rest.length; t++) {
    let g = pick(rest[rest.length - 1]);
    for (let i = rest.length - 2; i >= 0; i--) { const u = pick(rest[i]); const h = new Int32Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
    const cc = new Int32Array(V); for (let x = 0; x < V; x++) cc[x] = tt[g[x]];
    if (!regular(cc)) continue;
    const cj = conjType(cc, ctx); tally[cj] = (tally[cj] || 0) + 1;
    if (cj === 'fail') console.log('BCIFAIL sampled', info, 'chord', JSON.stringify(ctx.A));
  }
  console.log('GROUPSAMPLES', JSON.stringify(tally)); bump(st, 'groupSamples', tally);
}

// ---------- main ----------
const t0 = Date.now(), ST = {}, seenKeys = new Set(); let printed = 0;
console.log(`n=${n}=2·${P.join('·')} families ${FAMS.join(',')} seed ${seed} M=${MM0} M1=${MM1} M2=${MM2}`);
for (const fam of FAMS) {
  const st = ST[fam] = {};
  for (let it = 0; it < COUNT && Date.now() - t0 < TL; it++) {
    const el = fam === 'K' ? makeK() : fam === 'RSTAR' ? makeRSTAR() : makePI(); if (!el || !regular(el.c)) { bump(st, 'skip', { noElement: 1 }); continue; }
    const c0 = el.c, cls = diffClasses(c0), idx = new Int32Array(n); cls.forEach((C, i) => { for (const a of C) idx[a] = i; });
    if (cls.some((C) => C.some((a) => a % M2Q !== C[0] % M2Q))) { bump(st, 'skip', { classAcrossRows: 1 }); continue; }
    let made = 0;
    for (let t = 0; t < CHORDS * 12 && made < CHORDS && Date.now() - t0 < TL; t++) {
      const plan = fam === 'RSTAR' ? rstarPlan() : randPlan(), A = makeChord(cls, idx, plan); if (!A) { bump(st, 'chordGen', { none: 1 }); continue; }
      const key = A.join(','); if (seenKeys.has(key)) continue; seenKeys.add(key);
      const ASb = new Uint8Array(n); for (const x of A) ASb[x] = 1;
      const kc = classify(A), an = analyse(kc);
      if (fam === 'RSTAR' && !an.why && !rstarOK(kc)) { bump(st, 'chordGen', { notRstar: 1 }); continue; }
      if (an.why) { bump(st, 'chordGen', { [an.why]: 1 }); continue; }
      made++;
      bump(st, 'config', { [an.tag]: 1 }); bump(st, 'configKind', { [an.mixed ? 'MIXED' : an.loose ? 'mixLoose' : 'plain']: 1, ['c3=' + kc.g[3]]: 1, ['c4=' + kc.g[4]]: 1 });
      const ctx = { A, ASb, cache: new Map(), kc }, once = new Set();
      const rec = (type, inf) => {
        st.fails = st.fails || {}; st.fails[type] = (st.fails[type] || 0) + 1;
        if (once.has(type)) return; once.add(type);
        if (printed++ < 150) console.log('FAIL', type, fam, inf, 'chord', JSON.stringify(A));
      };
      const elems = [c0]; for (let q = 0; q < NPOW; q++) elems.push(power(c0, pick(units)));
      for (const c of elems) {
        if (!regular(c)) continue;
        const cj = conjType(c, ctx); bump(st, 'babai ' + (an.mixed ? 'MIXED' : an.loose ? 'mixLoose' : 'plain'), { [cj]: 1 });
        if (cj === 'fail') console.log('BCIFAIL', fam, el.info, 'chord', JSON.stringify(A));
        runElement(c, ctx, an, st, rec, fam, el.info);
      }
      if (fam === 'RSTAR') { console.log('RSTAR chord', an.tag, el.info, 'size', A.length, 'chord', JSON.stringify(A)); if (!process.env.MIX_NOGROUP) rstarGroup(c0, ctx, st, el.info); }
    }
    if (it % 5 === 4) console.log('PARTIAL ' + JSON.stringify({ wall: Math.round((Date.now() - t0) / 1000), fam, it, ST: ST[fam] }));
  }
}
console.log('SUMMARY ' + JSON.stringify({ n, wall: Math.round((Date.now() - t0) / 1000), ST }));
