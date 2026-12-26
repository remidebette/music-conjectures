// Probe of (S_Δ), notes/problems/bci-2m-r1-gap1.md, Gap 1 (bottom level, case (b)), k = 4
// (read-only: nothing here is used by a proof). Helpers are copied from scripts/bci_2m_gaps.js
// (which copies scripts/bci_2m_census.js); that script runs its own main on load, so it is not
// required here.
// Construction: κ is a uniform map fixing the classes, with y_1-multiplier −1 on every class (so
// m = m' = −1), translations at levels 2 and 3 (or multipliers μ(y_2) at level 3), and at level 4
// y_4 ↦ λ(key) y_4 + β(key), key one of y_3, y_2, (y_2, y_3). c' = κ t, so Δ = c' t^{−1} = κ. The
// chord A is a union of the orbits of κ on differences (diffClasses), so κ and c' are web
// automorphisms; one half (η) is a union of classes closed under y_1-translation (constant row Y),
// the other a random union of classes, kept when it is not constant (case (b)).
// Families (level-4 multipliers λ, level-3 multipliers μ):
//   L3     λ(y_3) ∈ {±1}, product over the 7 layers 1, not all 1 (the probe of the note)
//   L3any  λ(y_3) ∈ {±1}, any product (all −1 allowed)
//   Lneg   λ ≡ −1 at level 4 (product −1 over the layers)
//   L3o    λ(y_3) in the subgroup of order r (r = 5 on 11, 3 on 13), or of order 2r, product 1
//   L2     λ(y_2) (H_4 misses Z_{p_2} when the NC rows see y_4; seen at several y_3-differences)
//   L23    λ(y_2, y_3)
//   M3     μ(y_2) ∈ {±1} or of order 3 at level 3 (3 | 7 − 1), λ with a random key
// For each chord and element c' (case (b) only; m read from c'):
//   babai    conjType of c' (T, Tu, fail)
//   SΔ       for B ∈ {Δ, Δ^S, Δ_S} (S a product of p_2..p_4; Δ_S = c'^S t^{−S}) and each level l
//            seen by Y: T_l = B's level-l part on M (y_l ↦ B(x)_l, all other coordinates of x
//            kept), the identity elsewhere; pass when T_l is a bijection of M keeping every edge
//            with both ends in M (the NC rows)
//   mult1    B's level-l multipliers on M are all 1 at the seen levels
//   onM      B on M (all coordinates), identity elsewhere: web automorphism and kills the class
//   constr   B on M with the seen levels dropped: web automorphism and kills the class
//   PsiC     the Ψ proposed on paper: Δ' = Δ_{p_2 p_3}; L1 = levels seen by Y and by some NC row,
//            L0 = the other levels seen by Y, e = ∏_{l∈L1} p_l; Ψ = Δ'^{(1−e)/2} ∘ (Δ'^e on M with
//            the L0-coordinates dropped, identity off M); pass when it fixes the classes, kills the
//            class and is a web automorphism
//   ratio    search for a class-fixing Ψ = (B1 on M, coordinates mask1) ∪ (B2 off M, mask2),
//            B1, B2 among id, Δ^a, Δ_S, Δ∘Φ_u, Φ_u∘Δ, Δ_S∘Φ_u, t^u (Φ_u = t^u c'^{−u}, 6 | u),
//            whose y_1-multipliers kill the class (ratio m between M and its complement), and
//            which is a web automorphism
// Usage: node scripts/bci_2m_sdelta.js P1,P2,P3,P4 FAMILIES COUNT CHORDS SEED TIMELIMIT_S
//   COUNT maps κ per family, CHORDS chords per κ. Prints FAIL lines (with κ and the chord), PARTIAL
//   and SUMMARY lines.
'use strict';
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const lcm = (a, b) => a / gcd(a, b) * b;
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); if (m === 1) return 0; for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const P = (process.argv[2] || '3,5,7,11').split(',').map(Number);
const FAMS = (process.argv[3] || 'L3,L3any,L3o,L2,L23,M3').split(',');
const COUNT = +(process.argv[4] || 10), CHORDS = +(process.argv[5] || 3);
let seed = +(process.argv[6] || 1);
const TL = +(process.argv[7] || 840) * 1000;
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

// ---------- permutations of the web (notes 0..n−1, blocks n..2n−1) ----------
const compose = (a, b) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; };
const ident = () => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = x; return r; };
const inverse = (a) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[a[x]] = x; return r; };
const power = (c, e) => { if (e < 0) { c = inverse(c); e = -e; } let r = ident(), b = c; while (e > 0) { if (e & 1) r = compose(b, r); e = Math.floor(e / 2); if (e) b = compose(b, b); } return r; };
const tpow = (e) => { const r = new Int32Array(V); for (let x = 0; x < n; x++) { r[x] = md(x + e, n); r[n + x] = n + md(x + e, n); } return r; };
const tt = tpow(1), ttInv = tpow(-1);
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
function affine(img, p) { const g0 = img[0], mu = md(img[1] - g0, p); for (let u = 0; u < p; u++) if (img[u] !== md(mu * u + g0, p)) return null; return [mu, g0]; }
function affLevel(ind, L) {
  const m = N[L - 1], p = P[L - 1], sN = [], sB = [], img = new Int32Array(p);
  for (const [arr, f] of [[sN, ind[L].fn], [sB, ind[L].fb]]) for (let u = 0; u < m; u++) {
    for (let s = 0; s < p; s++) img[s] = f[sub(L, u, s)] % p;
    const af = affine(img, p); if (!af) return null; arr.push(af);
  }
  return { sN, sB };
}
const DOF = [[], []]; for (let e = 0; e < 2; e++) for (let y = 0; y < P[0]; y++) DOF[e].push(sub(1, e, y));
const yaff = (f) => { const q = P[0], out = []; for (let e = 0; e < 2; e++) { const img = []; for (let y = 0; y < q; y++) { const F = f[DOF[e][y]]; if (F % 2 !== 1 - e) return null; img.push(F % q); } const a = img[0], m = md(img[1] - a, q); for (let y = 0; y < q; y++) if (img[y] !== md(m * y + a, q)) return null; out.push(m); } return out; };

function uniformPerm(U) {
  const f = new Int32Array(n), v = new Array(k + 1);
  for (let x = 0; x < n; x++) { v[0] = x % 2; for (let i = 1; i <= k; i++) { const pos = x % N[i - 1], p = P[i - 1]; v[i] = (U.a[i][pos] * (x % p) + U.b[i][pos]) % p; } f[x] = enc(v); }
  return f;
}
function diffClasses(c) {
  const par = new Int32Array(n); for (let a = 0; a < n; a++) par[a] = a;
  const find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let x = 0; x < n; x++) { const fx = c[x]; for (let a = 0; a < n; a++) { const d = md(c[n + (x + a) % n] - n - fx, n); const r1 = find(a), r2 = find(d); if (r1 !== r2) par[r1] = r2; } }
  const cl = new Map(); for (let a = 0; a < n; a++) { const r = find(a); if (!cl.has(r)) cl.set(r, []); cl.get(r).push(a); }
  return [...cl.values()];
}
function aperiodic(A) { const S = new Set(A); for (const p of MODS) if (A.every((a) => S.has((a + n / p) % n))) return false; return true; }

// ---------- classification (as in bci_2m_census.js) ----------
function classify(A) {
  const out = { rows: [], NS: [], slices: [], g: [] };
  for (let L = 2; L <= k; L++) {
    const m = N[L - 1], mm = M[L - 1], p = P[L - 1], rows = []; for (let D = 0; D < m; D++) rows.push([]);
    for (const x of A) rows[x % m].push(x % mm);
    for (const r of rows) r.sort((a, b) => a - b);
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

// ---------- the maps κ ----------
const poolOrd = (p, e) => { const L = []; for (let a = 1; a < p; a++) if (e % ordMod(a, p) === 0) L.push(a); return L; };
const oddR = (p) => { const r = P.filter((x) => x < p && (p - 1) % x === 0); return r.length ? Math.max(...r) : 0; };
function table(size, pool, prod1, p) {
  for (let t = 0; t < 200; t++) {
    const T = []; for (let i = 0; i < size; i++) T.push(pick(pool));
    if (prod1) { let pr = 1; for (let i = 0; i < size - 1; i++) pr = (pr * T[i]) % p; T[size - 1] = inv(pr, p); if (!pool.includes(T[size - 1])) continue; }
    if (T.every((x) => x === 1) && pool.some((x) => x !== 1)) continue;
    return T;
  }
  return null;
}
const KEYS = { y3: (pos) => pos % P[2], y2: (pos) => pos % P[1], y23: (pos) => (pos % P[1]) * P[2] + (pos % P[2]) };
const KSIZE = { y3: P[2], y2: P[1], y23: P[1] * P[2] };
function makeKappa(fam) {
  const p4 = P[3], p3 = P[2], q = P[0], r4 = oddR(p4), r3 = oddR(p3);
  const pm4 = [1, p4 - 1], pm3 = [1, p3 - 1];
  let key4, pool4, prod1 = true, mu = null;
  if (fam === 'L3') { key4 = 'y3'; pool4 = pm4; }
  else if (fam === 'L3any') { key4 = 'y3'; pool4 = pm4; prod1 = false; }
  else if (fam === 'Lneg') { key4 = 'y3'; pool4 = [p4 - 1]; prod1 = false; }
  else if (fam === 'L3o') { key4 = 'y3'; pool4 = poolOrd(p4, rnd() < 0.5 ? r4 : 2 * r4); }
  else if (fam === 'L2') { key4 = 'y2'; pool4 = rnd() < 0.5 ? pm4 : poolOrd(p4, rnd() < 0.5 ? r4 : 2 * r4); prod1 = rnd() < 0.7; }
  else if (fam === 'L23') { key4 = 'y23'; pool4 = rnd() < 0.5 ? pm4 : poolOrd(p4, rnd() < 0.5 ? r4 : 2 * r4); prod1 = rnd() < 0.7; }
  else if (fam === 'M3') { key4 = pick(['y3', 'y2', 'y23']); pool4 = rnd() < 0.6 ? pm4 : poolOrd(p4, 2 * r4); prod1 = rnd() < 0.7; mu = table(P[1], rnd() < 0.5 ? pm3 : poolOrd(p3, r3 || 2), rnd() < 0.7, p3); }
  else throw new Error('family ' + fam);
  const lam = table(KSIZE[key4], pool4, prod1, p4); if (!lam) return null;
  for (let tries = 0; tries < 60; tries++) {
    const s2 = ri(P[1]), d2 = rnd() < 0.7 ? 0 : ri(P[1]), s3 = ri(p3), d3 = rnd() < 0.7 ? 0 : ri(p3);
    const sig3 = mu ? Array.from({ length: P[1] }, () => ri(p3)) : null;
    const b1 = [[ri(q), ri(q)], [ri(q), ri(q)]];
    const bet = Array.from({ length: KSIZE[key4] }, () => ri(p4)), d4 = rnd() < 0.6 ? 0 : ri(p4), e4 = [0, rnd() < 0.5 ? 0 : ri(p4)];
    const U = [0, 1].map((side) => {
      const a = [null], b = [null];
      a.push([q - 1, q - 1]); b.push(b1[side].slice());
      a.push(new Array(N[1]).fill(1)); b.push(new Array(N[1]).fill(md(s2 + side * d2, P[1])));
      const a3 = new Array(N[2]).fill(1), b3 = new Array(N[2]).fill(md(s3 + side * d3, p3));
      if (mu) for (let pos = 0; pos < N[2]; pos++) { a3[pos] = mu[pos % P[1]]; b3[pos] = md(sig3[pos % P[1]] + side * d3, p3); }
      a.push(a3); b.push(b3);
      const a4 = new Array(N[3]), b4 = new Array(N[3]);
      for (let pos = 0; pos < N[3]; pos++) { const kk = KEYS[key4](pos); a4[pos] = lam[kk]; b4[pos] = md(bet[kk] + e4[pos % 2] + side * d4, p4); }
      a.push(a4); b.push(b4);
      return { a, b };
    });
    const kap = pair(uniformPerm(U[0]), uniformPerm(U[1])), c = compose(kap, tt);
    if (regular(c)) return { kap, c, info: { fam, key4, lam, mu, prod1, s2, d2, s3, d3, d4, b1 } };
  }
  return null;
}

// ---------- chords from the classes of κ ----------
function makeChord(cls, eta) {
  const idx = new Int32Array(n); cls.forEach((C, i) => { for (const a of C) idx[a] = i; });
  const par = cls.map((_, i) => i), find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  const perY = rnd() < 0.5 ? [E[1], E[2]] : [E[1]]; // Y constant in y_1; half the time Per(Y) ⊇ Z_{p_2}
  for (const C of cls) { if (C[0] % 2 !== eta) continue; for (const a of C) for (const e of perY) { const r1 = find(idx[a]), r2 = find(idx[(a + e) % n]); if (r1 !== r2) par[r1] = r2; } }
  const groups = new Map(); cls.forEach((C, i) => { if (C[0] % 2 !== eta) return; const r = find(i); if (!groups.has(r)) groups.set(r, []); groups.get(r).push(...C); });
  const G = [...groups.values()], NCc = cls.filter((C) => C[0] % 2 !== eta);
  const small = (C) => C.length <= M[2] ? 0.45 : 0.15;
  const y3d0 = (C) => C.every((a) => a % P[2] === 0);
  const nestY = rnd() < 0.6, rhoN = 0.15 + 0.5 * rnd();
  let A = [];
  for (const C of G) { if (nestY && !y3d0(C) && rnd() < 0.85) continue; if (rnd() < small(C)) A.push(...C); }
  for (const C of NCc) if (rnd() < rhoN) A.push(...C);
  if (A.length < 3 || A.length > n - 3) return null;
  if (2 * A.length > n) { const S = new Set(A); A = []; for (let x = 0; x < n; x++) if (!S.has(x)) A.push(x); }
  A.sort((a, b) => a - b); if (!aperiodic(A)) return null;
  return A;
}

// ---------- maps on M ----------
// part of B on the note class nc and block class bc: coordinate j (1..k) from B when bit j−1 of
// mask is set, from x otherwise; ε from x. Written into psi; returns false if B moves a class.
function putPart(psi, B, nc, bc, mask) {
  const v = new Array(k + 1);
  for (const side of [0, 1]) for (let x = 0; x < n; x++) {
    if (x % 2 !== (side ? bc : nc)) continue;
    const off = side * n, y = B[off + x] - off; if (y < 0 || y >= n || y % 2 !== x % 2) return false;
    v[0] = x % 2; for (let j = 1; j <= k; j++) v[j] = (mask >> (j - 1)) & 1 ? y % P[j - 1] : x % P[j - 1];
    psi[off + x] = off + enc(v);
  }
  return true;
}
function isPerm(psi) { const seen = new Uint8Array(V); for (let x = 0; x < V; x++) { if (seen[psi[x]]) return false; seen[psi[x]] = 1; } return true; }
// edges from note class a to block class b kept by psi
function keepsEdges(psi, a, b, ctx) {
  for (let x = a; x < n; x += 2) { const px = psi[x]; for (const d of ctx.A) { const z = (x + d) % n; if (z % 2 !== b) continue; if (!ctx.ASb[md(psi[n + z] - n - px, n)]) return false; } }
  return true;
}
const isAut = (psi, ctx) => keepsEdges(psi, 0, 0, ctx) && keepsEdges(psi, 0, 1, ctx) && keepsEdges(psi, 1, 0, ctx) && keepsEdges(psi, 1, 1, ctx);
// y_1-multiplier of psi on each class: [notes ε = 0, 1], [blocks ε = 0, 1]
function y1mult(psi) {
  const q = P[0], out = [[0, 0], [0, 0]];
  for (const side of [0, 1]) for (let e = 0; e < 2; e++) { const x0 = DOF[e][0], x1 = DOF[e][1]; out[side][e] = md((psi[side * n + x1] - side * n) % q - (psi[side * n + x0] - side * n) % q, q); }
  return out;
}
// Ψ^{-1} c' Ψ has y_1-multipliers 1: a(ε+1) = m_ε a(ε) on both sides
const kills = (a, mc) => [0, 1].every((s) => [0, 1].every((e) => md(a[s][1 - e] - mc[s][e] * a[s][e], P[0]) === 0));
const subsetsProd = (arr) => { const out = []; for (let m = 0; m < 1 << arr.length; m++) { let p = 1; for (let i = 0; i < arr.length; i++) if (m >> i & 1) p *= arr[i]; out.push(p); } return out; };
const hashPerm = (p) => { let h1 = 0, h2 = 7; for (let x = 0; x < V; x++) { h1 = (Math.imul(h1, 31) + p[x]) | 0; h2 = (Math.imul(h2 ^ p[x], 0x9e3779b1)) | 0; } return h1 + ':' + h2; };

function probe(c, kap, info, ctx, st, rec) {
  const ind = chain(c); if (!ind) { bump(st, 'skip', { notChain: 1 }); return; }
  const yN = yaff(ind[1].fn), yB = yaff(ind[1].fb); if (!yN || !yB) { bump(st, 'skip', { notYaff: 1 }); return; }
  const kc = ctx.kc, rows = kc.rows[2];
  const half = [0, 1].map((eta) => { const rs = DOF[eta].map((D) => rows[D].join(',')); if (rs.some((r) => r !== rs[0])) return 'NC'; const Y = rows[DOF[eta][0]]; return Y.length === 0 || Y.length === M[1] ? 'CT' : 'CN'; });
  const cs = half.includes('CT') ? 'a' : half[0] === 'NC' && half[1] === 'NC' ? 'c' : half[0] === 'CN' && half[1] === 'CN' ? 'cc' : 'b';
  if (cs !== 'b') { bump(st, 'skip', { ['case ' + cs]: 1 }); return; }
  const etaP = half[0] === 'NC' ? 0 : 1, Y = rows[DOF[1 - etaP][0]], J = perOf(1, Y);
  const seen = []; for (let j = 1; j < k; j++) if (!J.includes(j)) seen.push(j + 1);
  const nc = 1, bc = (1 + etaP) % 2, mc = [yN, yB];
  // shape: components, H_l without Z_{p_2}, NC rows seeing l at several intermediate tuples
  const shape = seen.map((l) => {
    const g = kc.g[l], miss = g && g % P[1] === 0;
    const tup = new Set(); for (const D of kc.NS[l]) if (D % 2 === etaP) { const t = []; for (let j = 2; j < l; j++) t.push(D % P[j - 1]); tup.add(t.join(',')); }
    return `l${l}:c${g || 0}${miss ? 'noZ' + P[1] : ''}${tup.size > 1 ? ':tup' + tup.size : tup.size ? ':tup1' : ':ncNo'}`;
  }).join(' ');
  const key = `${info.fam} m=${yN[0]} seen=${seen.join('')} ${shape}`;
  const skey = `seen=${seen.join('')}${/noZ/.test(shape) ? ' noZ' + P[1] : ''}${/tup([2-9]|\d\d)/.test(shape) ? ' tup>1' : ''}${info.prod1 ? '' : ' prodAny'}`;
  st.inst = (st.inst || 0) + 1; bump(st, 'shapes', { [key]: 1 });
  const MAIN = new Set(['D', 'Dj' + P[1] * P[2], 'DN' + P[2], 'DN' + P[1] * P[2]]);
  const cj = ctx.curConj;
  const seenMask = seen.reduce((s, l) => s | (1 << (l - 1)), 0), allMask = (1 << k) - 1;
  const prods = subsetsProd(P.slice(1)).filter((S) => S > 1);
  const Bs = [['D', kap]];
  for (const S of prods) Bs.push(['Dj' + S, power(kap, S)]);
  for (const S of prods) Bs.push(['DN' + S, compose(power(c, S), tpow(-S))]);
  const fr = {};
  for (const [nm, B] of Bs) {
    const iB = chain(B); const tag = nm.replace(/\d+$/, '');
    // multipliers at seen levels on M
    let m1 = !!iB; if (iB) for (const l of seen) { const a = affLevel(iB, l); if (!a) { m1 = false; break; } for (let u = 0; u < N[l - 1]; u++) { if (u % 2 === nc && a.sN[u][0] !== 1) m1 = false; if (u % 2 === bc && a.sB[u][0] !== 1) m1 = false; } }
    if (MAIN.has(nm)) fr['mult1 ' + nm] = m1;
    // (S_Δ) per seen level
    let sAll = true;
    for (const l of seen) {
      const psi = ident(); let ok = putPart(psi, B, nc, bc, 1 << (l - 1)) && isPerm(psi) && keepsEdges(psi, nc, bc, ctx);
      if (MAIN.has(nm)) fr[`SD ${nm} l${l}`] = ok;
      if (!ok) { sAll = false; if (nm === 'D') rec(`SD:D:l${l}`, `${key} conj=${cj}`); }
    }
    if (MAIN.has(nm)) fr['SD ' + nm + ' all'] = sAll;
    // B on M whole, and with the seen levels dropped
    for (const [what, mask] of [['onM', allMask], ['constr', allMask & ~seenMask]]) {
      const psi = ident(); let ok = putPart(psi, B, nc, bc, mask) && isPerm(psi);
      ok = ok && kills(y1mult(psi), mc) && isAut(psi, ctx);
      if (MAIN.has(nm)) fr[what + ' ' + nm] = ok;
      if (what === 'constr') { fr['constr ' + tag + ' any'] = (fr['constr ' + tag + ' any'] || 0) || ok; if (ok) fr._some = true; }
    }
    if (nm === 'D' && !fr['constr D']) rec('constr:D', `${key} conj=${cj} SDall=${sAll}`);
  }
  for (const t of ['D', 'Dj', 'DN']) fr['constr ' + t + ' any'] = !!fr['constr ' + t + ' any'];
  fr['constr some'] = !!fr._some; delete fr._some;
  // coordinator's Ψ: Δ' = Δ_N (N = p_2 p_3), L1 = L_Y ∩ L_NC, L0 = L_Y \ L_NC, e = ∏_{l∈L1} p_l,
  // Ψ_M = Δ'^e on M with the L0-coordinates dropped, Ψ = Δ'^x ∘ Ψ_M, x = (1 − e)/2
  {
    const LNC = new Set(); for (const D of DOF[etaP]) { const Jn = perOf(1, rows[D]); for (let j = 1; j < k; j++) if (!Jn.includes(j)) LNC.add(j + 1); }
    const L1 = seen.filter((l) => LNC.has(l)), L0 = seen.filter((l) => !LNC.has(l));
    const e = L1.reduce((s, l) => s * P[l - 1], 1), x = (1 - e) / 2, L0mask = L0.reduce((s, l) => s | (1 << (l - 1)), 0);
    const Dp = compose(power(c, P[1] * P[2]), tpow(-P[1] * P[2]));
    const psiM = ident(); let ok = putPart(psiM, power(Dp, e), nc, bc, allMask & ~L0mask) && isPerm(psiM);
    let why = ok ? '' : 'notPerm';
    const psi = ok ? compose(power(Dp, x), psiM) : null;
    if (ok) { for (let y = 0; y < V; y++) if (psi[y] % 2 !== y % 2 || (psi[y] >= n) !== (y >= n)) { ok = false; why = 'classes'; break; } }
    if (ok && !kills(y1mult(psi), mc)) { ok = false; why = 'ratio'; }
    if (ok && !isAut(psi, ctx)) { ok = false; why = 'notAut'; }
    fr['PsiC pass'] = ok; fr['PsiC e=' + e] = 1; if (!ok) { fr['PsiC fail ' + why] = 1; rec('PsiC:' + why, `${key} e=${e} L1=${L1} L0=${L0} LNC=${[...LNC]} conj=${cj}`); }
  }
  // ratio-form search
  const found = ratioSearch(c, kap, ctx, nc, bc, mc, prods);
  fr['ratio found'] = !!found; if (found) fr['ratio via ' + found.replace(/\d+/g, '#')] = 1;
  if (!found) rec('ratio:none', `${key} conj=${cj}`);
  bump(st, skey, fr);
}
function ratioSearch(c, kap, ctx, nc, bc, mc, prods) {
  const base = [['id', ident()], ['D', kap], ['D2', power(kap, 2)], ['D3', power(kap, 3)]];
  for (const S of prods) { base.push(['Dj' + S, power(kap, S)]); base.push(['DN' + S, compose(power(c, S), tpow(-S))]); }
  for (const S of [1, ...prods]) {
    const u = N[1] * S; if (u >= n) continue;
    const Phi = compose(tpow(u), power(c, -u));
    base.push(['Phi' + S, Phi], ['DPhi' + S, compose(kap, Phi)], ['PhiD' + S, compose(Phi, kap)], ['T' + S, tpow(u)]);
    base.push(['DN35Phi' + S, compose(compose(power(c, P[1] * P[2]), tpow(-P[1] * P[2])), Phi)]);
  }
  const parts = [[], []]; // [set][...] = {nm, psi-part, mult}
  for (let set = 0; set < 2; set++) {
    const a = set ? 1 - nc : nc, b = set ? 1 - bc : bc, hs = new Set();
    for (const [nm, B] of base) for (let mask = 0; mask < 1 << k; mask++) {
      if (nm !== 'id' && !(mask & 1)) continue;
      const psi = ident(); if (!putPart(psi, B, a, b, mask) || !isPerm(psi)) continue;
      const h = hashPerm(psi); if (hs.has(h)) continue; hs.add(h);
      if (!keepsEdges(psi, a, b, ctx)) continue;
      parts[set].push({ nm: nm + ':' + mask.toString(2), psi, mu: y1mult(psi) });
    }
  }
  let checks = 0;
  for (const p1 of parts[0]) for (const p2 of parts[1]) {
    const psi = ident();
    for (let x = 0; x < V; x++) { const e = x % 2, side = x >= n ? 1 : 0; const inM = side ? e === bc : e === nc; psi[x] = inM ? p1.psi[x] : p2.psi[x]; }
    const a = y1mult(psi); if (!kills(a, mc)) continue;
    if (++checks > 4000) return null;
    if (keepsEdges(psi, nc, 1 - bc, ctx) && keepsEdges(psi, 1 - nc, bc, ctx)) return p1.nm + '|' + p2.nm;
  }
  return null;
}

// ---------- main ----------
const t0 = Date.now(), ST = {}, seenKeys = new Set(); let printed = 0;
console.log(`n=${n}=2·${P.join('·')} families ${FAMS.join(',')} seed ${seed}`);
for (const fam of FAMS) {
  const st = ST[fam] = {};
  for (let it = 0; it < COUNT && Date.now() - t0 < TL; it++) {
    const K = makeKappa(fam); if (!K) { bump(st, 'skip', { noKappa: 1 }); continue; }
    const cls = diffClasses(K.c);
    let made = 0;
    for (let t = 0; t < CHORDS * 15 && made < CHORDS && Date.now() - t0 < TL; t++) {
      const eta = ri(2), A = makeChord(cls, eta); if (!A) continue;
      const key = A.join(','); if (seenKeys.has(key)) continue; seenKeys.add(key);
      const ASb = new Uint8Array(n); for (const x of A) ASb[x] = 1;
      const ctx = { A, ASb, cache: new Map(), kc: classify(A) };
      const once = new Set();
      const rec = (type, inf) => {
        st.fails = st.fails || {}; st.fails[type] = (st.fails[type] || 0) + 1;
        if (once.has(type)) return; once.add(type);
        if (printed++ < 200) console.log('FAIL', type, inf, 'kappa', JSON.stringify(K.info), 'chord', JSON.stringify(A));
      };
      st.chords = (st.chords || 0) + 1;
      const elems = [['c', K.c]]; const u = pick(units.filter((x) => x % 2 === 1)); elems.push(['c^' + u, power(K.c, u)]);
      let any = false;
      for (const [nm, c] of elems) {
        if (!regular(c)) continue;
        const cj = conjType(c, ctx); ctx.curConj = cj; bump(st, 'babai', { [cj]: 1 });
        if (cj === 'fail') console.log('BCIFAIL', fam, 'kappa', JSON.stringify(K.info), 'chord', JSON.stringify(A));
        const kap = compose(c, ttInv);
        const before = st.inst || 0; probe(c, kap, K.info, ctx, st, rec); if ((st.inst || 0) > before) any = true;
      }
      if (any) made++;
    }
    console.log('PARTIAL ' + JSON.stringify({ wall: Math.round((Date.now() - t0) / 1000), fam, it, ST: ST[fam] }));
  }
}
console.log('SUMMARY ' + JSON.stringify({ n, wall: Math.round((Date.now() - t0) / 1000), ST }));
