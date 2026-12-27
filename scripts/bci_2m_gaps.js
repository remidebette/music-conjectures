// Probes of the gaps of notes/problems/bci-2m-squarefree-proof.md, section 9, on n = 2·p_1⋯p_k
// (read-only: nothing here is used by a proof). Group code, classification and Babai's test follow
// scripts/bci_2m_census.js; the bottom-level Ψ search follows levelQ of scripts/bci_2qrp_census.js.
// Chords are built to carry a known regular element c' (no full group is needed):
//   R, G1, G2  c' = π t π^{-1}, π a uniform map (iterated wreath form) of chosen shape on each side,
//              A a union of orbits of <t, c'> on the differences (so c' is a web automorphism);
//              G1: π flips y_1 on one half (bottom multiplier −1), G2: π trivial on Z_{2p_1};
//   K          c' = t κ, κ uniform fixing the 2-fibres; chord as above;
//   NGA        level-2 slices ({0} × S) ∪ (T × Z_{p_k}) in Z_{p_3} × Z_{p_k} (k = 4; "nested Gap A":
//              the slice sees y_k at one y_3 value only, H_k without the Z_{p_3} factor), with
//              c' = t κ_C, κ_C acting on y_k by y_k ↦ ±y_k + β_c on the notes and blocks with y_3 = c ∈ C.
// For each chord and each element c' (and GAPS_POW powers c'^u, u a unit):
//   conj      'T' (some translate of the partner chord is A: c' conjugate to T in the web group),
//             'Tu' (an affine image: Babai passes), 'fail' (a BCI counterexample, printed);
//   R_L       (L = 2..k−1; L = k−1 is a control, proved there) for ζ = c'^{N_{L−1}}: L62 (ζ a y_L-
//             translation, equal across N*_L pairs), L42 (level-L multipliers of c' equal across
//             N*_L pairs), Nstab (c' maps N*_L-pairs to N*_L-pairs), and (C_L) on rows of N*_L with no
//             trivial slice: the pair map x ↦ φ'(w + x) − φ(w) is independent of w modulo Per of the
//             image slice (welldef), and the same for every pair of (L+1)-fibres (compat);
//   G1        bottom case (b) (y_1-multiplier m ≠ 1, one half constant non-trivial Y, the other not
//             constant): Per(Y), the seen levels, their component counts, the multipliers of
//             Δ = c't^{-1} at the seen levels on M (route (i)), and a search for Ψ on M among Δ, Δ^j,
//             Δ_N, Δ∘Φ_u, Φ_u∘Δ (Φ_u = t^u c'^{-u}, N_1 | u), each with any coordinates ≥ 2 dropped;
//   G2_i      (i = 2..k−2) c' replaced by the power acting as t on Z_{N_{i−1}}; with several
//             i-components, B ≠ ∅ and an N*_i-row with a non-trivial slice: for representatives
//             u' ≡ r (mod N_{i−1}), u' ≡ 0 (mod M_{i−1}), θ_{a,b} = c'^{a'} t^{b'−a'} c'^{−b'}; whether
//             it has multiplier 1 at the levels above i where B-rows see, and whether its shifts on each B-pair are one value modulo
//             Per(X) ('rule' pairs: b' − a' in the intersection of the projections of the H_l);
//   NGA       for every level-2 row D ∈ N*_2 with a slice seeing y_k at exactly one y_3 value and H_k
//             without the Z_{p_3} factor, for ζ = c'^{N_2}, c'^{2N_2}, c'^{N_3}: the level-k multiplier
//             and shift of ζ on the 4-fibres of the joined 3-fibres, as functions of y_3 (constant or not).
// Usage: node scripts/bci_2m_gaps.js P1,…,Pk FAMILIES COUNT CHORDS SEED TIMELIMIT_S
//   COUNT elements c' per family, CHORDS chords per element. Environment: GAPS_POW (extra powers, default
//   2), GAPS_GROUP=1 (also compute the web group of each NGA chord, census code, and classify SAMPLES
//   sampled regular elements of t·G_v; GAPS_SAMPLES default 300, BCI_GROUP_S default 120).
'use strict';
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const lcm = (a, b) => a / gcd(a, b) * b;
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); if (m === 1) return 0; for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const P = (process.argv[2] || '3,5,7,11').split(',').map(Number);
const FAMS = (process.argv[3] || 'R,G1,G2,K,NGA').split(',');
const COUNT = +(process.argv[4] || 10), CHORDS = +(process.argv[5] || 4);
let seed = +(process.argv[6] || 1);
const TL = +(process.argv[7] || 840) * 1000, NPOW = +(process.env.GAPS_POW ?? 2);
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const pick = (a) => a[ri(a.length)];

const k = P.length, N = [2], M = [];
for (let i = 0; i < k; i++) N.push(N[i] * P[i]);
const n = N[k], V = 2 * n;
for (let i = 0; i <= k; i++) M.push(n / N[i]);
const MODS = [2, ...P];
const E = MODS.map((m) => { const o = n / m; return (o * inv(o % m, m)) % n; });
const enc = (v) => { let x = 0; for (let j = 0; j <= k; j++) x += v[j] * E[j]; return x % n; };
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const withOrd = (j, e) => { const L = []; for (let a = 1; a < P[j]; a++) if (e % ordMod(a, P[j]) === 0) L.push(a); return L; };
// CRT element of Z_{M_i} that is 1 mod P[j] and 0 mod the other primes of M_i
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
const DOF = [[], []]; for (let e = 0; e < 2; e++) for (let y = 0; y < P[0]; y++) DOF[e].push(sub(1, e, y));
const yaff = (f) => { const q = P[0], out = []; for (let e = 0; e < 2; e++) { const img = []; for (let y = 0; y < q; y++) { const F = f[DOF[e][y]]; if (F % 2 !== 1 - e) return null; img.push(F % q); } const a = img[0], m = md(img[1] - a, q); for (let y = 0; y < q; y++) if (img[y] !== md(m * y + a, q)) return null; out.push(m); } return out; };

// ---------- uniform maps: y_i ↦ a_i(pos) y_i + b_i(pos), pos = x mod N_{i−1} ----------
function uniformPerm(U) {
  const f = new Int32Array(n), v = new Array(k + 1);
  for (let x = 0; x < n; x++) { v[0] = x % 2; for (let i = 1; i <= k; i++) { const pos = x % N[i - 1], p = P[i - 1]; v[i] = (U.a[i][pos] * (x % p) + U.b[i][pos]) % p; } f[x] = enc(v); }
  return f;
}
const permInv = (f) => { const r = new Int32Array(n); for (let x = 0; x < n; x++) r[f[x]] = x; return r; };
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
function randUniform(fam) {
  const U = { a: [null], b: [null] };
  for (let i = 1; i <= k; i++) {
    let mode;
    if (i === 1) mode = 'id';
    else if (fam === 'G2' && i === 2) mode = pick(['dep', 'few', 'const']);
    else if (i === k) mode = pick(['dep', 'dep', 'few', 'const', 'id']);
    else mode = pick(['id', 'dep', 'few']);
    const L = randLevel(i, mode, ordPref(i)); U.a.push(L.a); U.b.push(L.b);
  }
  if (fam === 'G1') { const e = ri(2); U.a[1] = [1, 1]; U.a[1][e] = P[0] - 1; U.b[1] = [ri(P[0]), ri(P[0])]; }
  return U;
}
const cloneU = (U) => ({ a: U.a.map((x) => x && x.slice()), b: U.b.map((x) => x && x.slice()) });
function makeElement(fam) {
  if (fam === 'K') {
    for (let t = 0; t < 50; t++) {
      const U = randUniform('K'); U.a[1].fill(1); U.b[1].fill(0);
      const U2 = rnd() < 0.5 ? U : (() => { const W = cloneU(U); const i = 2 + ri(k - 1), L = randLevel(i, 'few', ordPref(i)); for (let pos = 0; pos < N[i - 1]; pos++) if (L.a[pos] !== 1 || L.b[pos] !== 0) { W.a[i][pos] = L.a[pos]; W.b[i][pos] = L.b[pos]; } return W; })();
      const c = compose(tt, pair(uniformPerm(U), uniformPerm(U2)));
      if (regular(c)) return c;
    }
    return null;
  }
  const U = randUniform(fam), r = rnd();
  const U2 = r < 0.4 ? U : r < 0.7 ? randUniform(fam) : (() => { const W = cloneU(U); const i = 2 + ri(k - 1), L = randLevel(i, 'few', ordPref(i)); for (let pos = 0; pos < N[i - 1]; pos++) if (L.a[pos] !== 1 || L.b[pos] !== 0) { W.a[i][pos] = L.a[pos]; W.b[i][pos] = L.b[pos]; } return W; })();
  if (fam === 'G1') { U2.a[1] = U.a[1]; U2.b[1] = U.b[1]; }
  const pN = uniformPerm(U), pB = uniformPerm(U2), f = new Int32Array(n), g = new Int32Array(n), iN = permInv(pN), iB = permInv(pB);
  for (let x = 0; x < n; x++) { f[x] = pN[(iN[x] + 1) % n]; g[x] = pB[(iB[x] + 1) % n]; }
  return pair(f, g);
}
// orbits of <t, c'> on differences: union-find of a ~ g(x + a) − f(x)
function diffClasses(c) {
  const par = new Int32Array(n); for (let a = 0; a < n; a++) par[a] = a;
  const find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let x = 0; x < n; x++) { const fx = c[x]; for (let a = 0; a < n; a++) { const d = md(c[n + (x + a) % n] - n - fx, n); const r1 = find(a), r2 = find(d); if (r1 !== r2) par[r1] = r2; } }
  const cl = new Map(); for (let a = 0; a < n; a++) { const r = find(a); if (!cl.has(r)) cl.set(r, []); cl.get(r).push(a); }
  return [...cl.values()];
}
function aperiodic(A) { const S = new Set(A); for (const p of MODS) if (A.every((a) => S.has((a + n / p) % n))) return false; return true; }
function chordsFromClasses(cls, cnt) {
  const out = [];
  for (let t = 0; t < cnt * 20 && out.length < cnt; t++) {
    const rho = 0.15 + 0.5 * rnd(); let A = []; for (const C of cls) if (rnd() < rho) A.push(...C);
    if (A.length < 3 || A.length > n - 3) continue;
    if (2 * A.length > n) { const S = new Set(A); A = []; for (let x = 0; x < n; x++) if (!S.has(x)) A.push(x); }
    A.sort((a, b) => a - b); if (!aperiodic(A)) continue; out.push(A);
  }
  return out;
}
// NGA chords (k = 4 shape, any primes): level-2 slices ({0} × S) ∪ (T × Z_{p_k}) ⊂ Z_{p_3} × Z_{p_k}
function famNGA() {
  const p3 = P[2], pk = P[k - 1];
  const symS = () => { const S = new Uint8Array(pk); S[0] = rnd() < 0.5 ? 1 : 0; for (let w = 1; 2 * w < pk; w++) if (rnd() < 0.5) S[w] = S[pk - w] = 1; return S; };
  const randT = () => { const T = new Uint8Array(p3); for (let y = 1; y < p3; y++) T[y] = rnd() < 0.4 ? 1 : 0; return T; };
  const sym = rnd() < 0.8, A = [];
  for (let D = 0; D < N[1]; D++) {
    const mode = pick(['nga', 'nga', 'nga', 'const', 'empty', 'T']);
    const S0 = sym ? symS() : Uint8Array.from({ length: pk }, () => (rnd() < 0.5 ? 1 : 0)), T0 = randT();
    for (let e = 0; e < P[1]; e++) {
      let S, T;
      if (mode === 'empty') { S = new Uint8Array(pk); T = new Uint8Array(p3); }
      else if (mode === 'const') { S = S0; T = T0; }
      else if (mode === 'T') { S = rnd() < 0.5 ? new Uint8Array(pk) : new Uint8Array(pk).fill(1); T = randT(); }
      else { S = rnd() < 0.6 ? (sym ? symS() : S0) : S0; T = rnd() < 0.5 ? randT() : T0; }
      for (let y3 = 0; y3 < p3; y3++) for (let y4 = 0; y4 < pk; y4++) {
        if (!(y3 === 0 ? S[y4] : T[y3])) continue;
        const v = new Array(k + 1).fill(0); v[0] = D % 2; v[1] = D % P[0]; v[2] = e; v[3] = y3; v[k] = y4;
        if (k > 4) for (let j = 4; j < k; j++) v[j] = 0; // (k > 4: extra coordinates fixed; not used on 2310)
        A.push(enc(v));
      }
    }
  }
  return { A: [...new Set(A)].sort((a, b) => a - b), sym };
}
// c' = t κ_C: on notes and blocks with y_3 = c ∈ C, y_k ↦ λ_c y_k + β_c (λ_c = ±1, −1 only if sym)
function ngaElement(sym) {
  const p3 = P[2], pk = P[k - 1], lam = [], bet = [];
  for (let c = 0; c < p3; c++) { const on = rnd() < 0.5; lam.push(on && sym && rnd() < 0.6 ? pk - 1 : 1); bet.push(on ? ri(pk) : 0); }
  // an odd number of −1 makes the signed shifts cancel over the N_3 / p_3 blocks: never regular
  if (lam.filter((x) => x !== 1).length % 2) { const j = lam.findIndex((x) => x !== 1); lam[j] = 1; }
  const kap = new Int32Array(n);
  for (let x = 0; x < n; x++) { const y3 = x % p3, y4 = x % pk; const nv = md(lam[y3] * y4 + bet[y3], pk); kap[x] = md(x + (nv - y4) * E[k], n); }
  return { c: compose(tt, pair(kap, kap)), lam, bet };
}

// ---------- classification (as in bci_2m_census.js) ----------
function rowsEquiv(L, r1, r2) {
  if (r1.length !== r2.length) return false;
  const m = M[L - 1]; if (r1.length === 0 || r1.length === m) return true;
  const mem = new Uint8Array(m); for (const v of r2) mem[v] = 1;
  const js = []; for (let j = L - 1; j < k; j++) js.push(j);
  const cand = [];
  for (const j of js) {
    const p = P[j], c1 = new Int32Array(p), c2 = new Int32Array(p); for (const v of r1) c1[v % p]++; for (const v of r2) c2[v % p]++;
    const cs = []; for (let a = 1; a < p; a++) for (let b = 0; b < p; b++) { let ok = true; for (let w = 0; w < p && ok; w++) if (c2[(a * w + b) % p] !== c1[w]) ok = false; if (ok) cs.push([a, b]); }
    if (!cs.length) return false; cand.push(cs);
  }
  const res = r1.map((v) => js.map((j) => v % P[j])), EE = js.map((j) => CE[L - 1][j]);
  const ch = new Array(js.length); let bud = 2e5;
  const rec = (t) => {
    if (bud-- < 0) return false;
    if (t === js.length) { for (const r of res) { let x = 0; for (let q = 0; q < js.length; q++) x += ((ch[q][0] * r[q] + ch[q][1]) % P[js[q]]) * EE[q]; if (!mem[x % m]) return false; } return true; }
    for (const c of cand[t]) { ch[t] = c; if (rec(t + 1)) return true; } return false;
  };
  return rec(0);
}
function classify(A) {
  const out = { rows: [], NS: [], triv: [], allNT: [], slices: [], g: [] };
  for (let L = 2; L <= k; L++) {
    const m = N[L - 1], mm = M[L - 1], p = P[L - 1], rows = []; for (let D = 0; D < m; D++) rows.push([]);
    for (const x of A) rows[x % m].push(x % mm);
    for (const r of rows) r.sort((a, b) => a - b);
    const NS = [], triv = [], allNT = [], slices = [];
    for (let D = 0; D < m; D++) {
      const sl = []; for (let s = 0; s < p; s++) sl.push([]);
      for (const v of rows[D]) sl[v % p].push(v % M[L]);
      const keys = sl.map((x) => x.sort((a, b) => a - b).join(','));
      if (keys.some((x) => x !== keys[0])) NS.push(D);
      triv.push(sl.some((x) => x.length === 0 || x.length === M[L]));
      allNT.push(sl.every((x) => x.length > 0 && x.length < M[L]));
      slices.push(sl);
    }
    let g = m; for (const D of NS) g = gcd(g, D - NS[0]);
    out.rows[L] = rows; out.NS[L] = NS; out.triv[L] = triv; out.allNT[L] = allNT; out.slices[L] = slices; out.g[L] = NS.length ? g : 0;
  }
  return out;
}
// Per(X) for X ⊂ Z_{M_L}: the coordinates j (prime P[j], j >= L) with X + e_j = X; canon reduces mod Per
function perOf(L, X) { const S = new Uint8Array(M[L]); for (const v of X) S[v] = 1; const J = []; for (let j = L; j < k; j++) { const e = CE[L][j]; if (X.every((v) => S[(v + e) % M[L]])) J.push(j); } return J; }
const canon = (L, J, v) => { let r = v; for (const j of J) r = md(r - (v % P[j]) * CE[L][j], M[L]); return r; };
const seesAt = (L, X, j) => !perOf(L, X).includes(j);

// ---------- tests ----------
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

function probeR(c, ind, ctx, L, st, rec) {
  const kc = ctx.kc, m = N[L - 1], p = P[L - 1], MM = M[L], NS = kc.NS[L]; if (!NS.length) return;
  const NSset = new Set(NS), key = 'R' + L + ' c' + (m / kc.g[L]);
  const z = power(c, m), rhoN = new Int32Array(m).fill(-1), rhoB = new Int32Array(m).fill(-1);
  let transl = true;
  for (let x = 0; x < n && transl; x++) for (const side of [0, 1]) {
    const X = side * n + x, Z = z[X] - side * n; if (Z % m !== x % m) { transl = false; break; }
    const arr = side ? rhoB : rhoN, d = x % m, r0 = md(Z % p - x % p, p);
    if (arr[d] < 0) arr[d] = r0; else if (arr[d] !== r0) { transl = false; break; }
  }
  const f = {}; f.tested = 1; f.translOK = transl;
  if (!transl) rec(key + ':notTransl', '');
  let ok62 = transl; if (transl) for (const D of NS) for (let d = 0; d < m; d++) if (rhoN[d] !== rhoB[(d + D) % m]) ok62 = false;
  f.L62 = ok62; if (!ok62) rec(key + ':L62', `ρN=${[...rhoN]} ρB=${[...rhoB]}`);
  const aff = affLevel(ind, L); let ok42 = !!aff;
  if (aff) for (const D of NS) for (let d = 0; d < m; d++) if (aff.sN[d][0] !== aff.sB[(d + D) % m][0]) ok42 = false;
  f.L42 = ok42; if (aff && !ok42) rec(key + ':L42', '');
  let okS = true; const fn = ind[L - 1].fn, fb = ind[L - 1].fb;
  for (let d = 0; d < m; d++) for (let D = 0; D < m; D++) { const D2 = md(fb[(d + D) % m] - fn[d], m); if (NSset.has(D) !== NSset.has(D2)) okS = false; }
  f.Nstab = okS; if (!okS) rec(key + ':Nstab', '');
  // (C_L)
  if (transl) {
    const IX = ctx.idx[L] || (ctx.idx[L] = (() => { const T = new Int32Array(m * p * MM); for (let x = 0; x < n; x++) T[((x % m) * p + (x % p)) * MM + (x % MM)] = x; return T; })());
    for (const D of NS) {
      if (!kc.allNT[L][D]) continue;
      const sl = kc.slices[L][D];
      let same = true; for (let e = 1; e < p && same; e++) if (!rowsEquiv(L + 1, sl[0], sl[e])) same = false;
      const seeTop = L + 1 < k && sl.some((X) => seesAt(L, X, k - 1));
      for (let d = 0; d < m; d++) for (let e = 0; e < p; e++) {
        const X = sl[e], e2 = md(e + rhoB[(d + D) % m] - rhoN[d], p), J = perOf(L, sl[e2]);
        let wd = true, cp = true, ref = null;
        for (let s = 0; s < p && wd; s++) {
          const fun = [];
          for (const xx of X) {
            let val = -1;
            for (let w = 0; w < MM; w++) {
              const xN = IX[(d * p + s) * MM + w], yB = IX[(((d + D) % m) * p + (s + e) % p) * MM + (w + xx) % MM];
              const dl = canon(L, J, md((z[n + yB] - n) % MM - z[xN] % MM, MM));
              if (val < 0) val = dl; else if (val !== dl) { wd = false; break; }
            }
            if (!wd) break; fun.push(val);
          }
          if (!wd) break;
          const fk = fun.join(','); if (ref === null) ref = fk; else if (ref !== fk) cp = false;
        }
        bump(st, key + ' C' + (same ? '' : ' mixedKind') + (seeTop ? ' seesTop' : ''), { inst: 1, welldef: wd, compat: wd && cp });
        if (!wd || !cp) rec(key + ':C', `D=${D} d=${d} e=${e} welldef=${wd}`);
      }
    }
  }
  bump(st, key, f);
}

function isAut(psi, ctx) { for (let x = 0; x < n; x++) { const px = psi[x]; for (const a of ctx.A) if (!ctx.ASb[md(psi[n + (x + a) % n] - n - px, n)]) return false; } return true; }
function onM(B, nc, bc, keep) {
  const psi = ident(), v = new Array(k + 1), seen = new Uint8Array(V);
  for (const side of [0, 1]) for (let x = 0; x < n; x++) {
    if (x % 2 !== (side ? bc : nc)) continue;
    const off = side * n, y = B[off + x] - off; if (y < 0 || y >= n) return null;
    v[0] = y % 2; v[1] = y % P[0]; for (let j = 2; j <= k; j++) v[j] = (keep >> (j - 2)) & 1 ? y % P[j - 1] : x % P[j - 1];
    psi[off + x] = off + enc(v);
  }
  for (let x = 0; x < V; x++) { if (seen[psi[x]]) return null; seen[psi[x]] = 1; }
  return psi;
}
const subsetsProd = (arr) => { const out = []; for (let m = 0; m < 1 << arr.length; m++) { let p = 1; for (let i = 0; i < arr.length; i++) if (m >> i & 1) p *= arr[i]; out.push(p); } return out; };
function probeG1(c, ind, ctx, st, rec) {
  const yN = yaff(ind[1].fn), yB = yaff(ind[1].fb); if (!yN || !yB) return;
  const m = yN[0], mp = yB[0]; if (m === 1 && mp === 1) return;
  const kc = ctx.kc, rows = kc.rows[2];
  const half = [0, 1].map((eta) => { const rs = DOF[eta].map((D) => rows[D].join(',')); if (rs.some((r) => r !== rs[0])) return 'NC'; const Y = rows[DOF[eta][0]]; return Y.length === 0 || Y.length === M[1] ? 'CT' : 'CN'; });
  const cs = half.includes('CT') ? 'a' : half[0] === 'NC' && half[1] === 'NC' ? 'c' : 'b';
  const f = { tested: 1 };
  if (cs !== 'b') { bump(st, 'G1 case ' + cs, f); return; }
  const etaP = half[0] === 'NC' ? 0 : 1, Y = rows[DOF[1 - etaP][0]], J = perOf(1, Y);
  const seen = []; for (let j = 1; j < k; j++) if (!J.includes(j)) seen.push(j + 1); // levels l (prime P[l−1])
  const comps = seen.map((l) => (kc.g[l] ? kc.g[l] : 0)), several = seen.some((l, q) => l >= 3 && comps[q] > 1);
  const D1 = compose(c, ttInv), iD = chain(D1); let route1 = true;
  const beta = (1 + etaP) % 2;
  if (iD) for (const l of seen) { const a = affLevel(iD, l); if (!a) { route1 = false; continue; } for (let u = 0; u < N[l - 1]; u++) { if (u % 2 === 1 && a.sN[u][0] !== 1) route1 = false; if (u % 2 === beta && a.sB[u][0] !== 1) route1 = false; } } else route1 = false;
  const key = `G1 case b seen=${seen.join('')} comps=${comps.join('/')}${several ? ' SEVERAL' : ''}`;
  f.route1 = route1;
  const o = lcm(ordMod(m, P[0]), ordMod(mp, P[0])), prods = subsetsProd(P.slice(1));
  const cand = [['D', () => D1]];
  for (const S of prods) if (S > 1) { let j = S; while (j % o !== 1 % o) j += S; cand.push(['Dj' + S, () => power(D1, j)]); }
  for (const S of prods) if (S > 1) cand.push(['DN' + S, () => compose(power(c, S), tpow(-S))]);
  for (const S of prods) { const u = N[1] * S; if (u >= n) continue; cand.push(['DPhi' + S, () => compose(D1, compose(tpow(u), power(c, -u)))]); cand.push(['PhiD' + S, () => compose(compose(tpow(u), power(c, -u)), D1)]); }
  let found = null;
  outer: for (const [nm, mk] of cand) { const B = mk(); for (const [nc, bc] of [[1, beta], [0, etaP]]) for (let keep = (1 << (k - 1)) - 1; keep >= 0; keep--) { const psi = onM(B, nc, bc, keep); if (psi && isAut(psi, ctx)) { found = nm + ':' + keep.toString(2); break outer; } } }
  f.found = !!found; if (found) f['via ' + found.split(':')[0].replace(/\d+$/, '')] = 1;
  if (!found) rec('G1:none', `${key} m=${m} m'=${mp} halves ${half} Per(Y)=${J.map((j) => P[j])} route1=${route1} conj=${ctx.curConj}`);
  bump(st, key, f);
}
function probeG2(c0, ctx, i, st, rec) {
  const kc = ctx.kc, m = N[i - 1], MI = M[i - 1];
  const ind0 = induced(c0, m); if (!ind0) return;
  const a = transl(ind0.fn, m), b = transl(ind0.fb, m); if (a === null || b === null || a !== b || gcd(a, m) !== 1) return;
  let u = 0; const ai = inv(a, m); while (u % m !== ai || u % MI !== 1 % MI) u++;
  const c = u === 1 ? c0 : power(c0, u), NS = kc.NS[i]; if (!NS.length) return;
  const g = kc.g[i], D0 = NS[0]; if (g === 1) { bump(st, 'G2_' + i + ' c=1', { tested: 1 }); return; }
  const sl = kc.slices[i], B = []; for (let D = 0; D < m; D++) if (md(D - D0, g) !== 0 && sl[D].some((X) => X.length > 0 && X.length < M[i])) B.push(D);
  const ntN = NS.some((D) => sl[D].some((X) => X.length > 0 && X.length < M[i]));
  if (!B.length || !ntN) { bump(st, `G2_${i} c=${g} ${B.length ? 'B, no NT N*' : 'B=0'}`, { tested: 1 }); return; }
  const Xs = B.map((D) => sl[D][0]), JB = Xs.map((X) => perOf(i, X));
  const seeHigh = JB.some((J) => { for (let j = i + 1; j < k; j++) if (!J.includes(j)) return true; return false; });
  // the levels l > i at which B-rows see, and the intersection of the projections of H_l to Z_m
  let lcmProj = 1; for (let l = i + 1; l <= k; l++) { if (!JB.some((J) => !J.includes(l - 1))) continue; const gl = kc.g[l] || N[l - 1]; lcmProj = lcm(lcmProj, gcd(gl, m)); }
  const key = `G2_${i} c=${g} B${seeHigh ? ' seesHigh' : ''}`;
  const reps = []; for (let r = 0; r < m; r++) { let up = 0; while (up % m !== r || up % MI !== 0) up++; reps.push([power(c, up), power(c, -up), up]); }
  for (let ra = 0; ra < m; ra++) for (let rb = 0; rb < m; rb++) {
    if (ra === rb) continue;
    const th = compose(compose(reps[ra][0], tpow(reps[rb][2] - reps[ra][2])), reps[rb][1]);
    const ind = chain(th); if (!ind) { rec('G2:notChain', ''); continue; }
    let fix = true; for (let d = 0; d < m; d++) if (ind[i - 1].fn[d] !== d || ind[i - 1].fb[d] !== d) fix = false;
    let mult1 = fix; for (let l = i + 1; l <= k && mult1; l++) { if (!JB.some((J) => !J.includes(l - 1))) continue; const af = affLevel(ind, l); if (!af) { mult1 = false; break; } if (af.sN.some((x) => x[0] !== 1) || af.sB.some((x) => x[0] !== 1)) mult1 = false; }
    const rule = md(rb - ra, lcmProj) === 0;
    const f = { pairs: 1, fixes: fix, mult1 };
    if (mult1) {
      let allConst = true, fibreConst = true;
      for (let q = 0; q < B.length; q++) { const D = B[q], J = JB[q]; for (let d = 0; d < m; d++) {
        let vN = -1, vB = -1, fc = true;
        for (let x = 0; x < n; x++) { if (x % m === d) { const v = canon(i, J, md(th[x] % M[i] - x % M[i], M[i])); if (vN < 0) vN = v; else if (vN !== v) fc = false; } if (x % m === (d + D) % m) { const v = canon(i, J, md((th[n + x] - n) % M[i] - x % M[i], M[i])); if (vB < 0) vB = v; else if (vB !== v) fc = false; } }
        if (!fc) fibreConst = false; if (!fc || vN !== vB) allConst = false;
      } }
      f.fibreConst = fibreConst; f.pairConst = allConst;
      if (!allConst) rec('G2:shift', `${key} a'=${reps[ra][2]} b'=${reps[rb][2]} rule=${rule} fibreConst=${fibreConst}`);
    }
    bump(st, key + (rule ? ' rule' : ' other'), f);
  }
}
function probeNGA(c, ctx, st, rec) {
  if (k < 4) return;
  const kc = ctx.kc, L = 2, m = N[1], p = P[1], p3 = P[2], pk = P[k - 1];
  const gk = kc.g[k]; const missing = gk && gk % p3 === 0;
  for (const D of kc.NS[L]) for (let e = 0; e < p; e++) {
    const X = kc.slices[L][D][e];
    // X ⊂ Z_{M_2}: y_3 = v % p3, y_k = v % pk; does it see y_k at exactly one y_3 value?
    const cnt = new Int32Array(p3); for (const v of X) cnt[v % p3]++;
    const tot = M[L] / p3, seenAt = []; for (let y = 0; y < p3; y++) if (cnt[y] > 0 && cnt[y] < tot) seenAt.push(y);
    if (seenAt.length !== 1) continue;
    const key = `NGA H${k}${missing ? ' noZ' + p3 : ' hasZ' + p3}`;
    for (const [nm, ex] of [['z' + N[2], N[2]], ['z' + 2 * N[2], 2 * N[2]], ['z' + N[3], N[3]]]) {
      const z = power(c, ex); const f = { inst: 1 };
      let affOK = true, constL = true, constB = true; const prof = [];
      for (let d = 0; d < m; d++) for (let s = 0; s < p; s++) for (const side of [0, 1]) {
        const pos3 = side ? sub(2, (d + D) % m, (s + e) % p) : sub(2, d, s); // 3-fibre position in Z_{N_2}
        const lam = [], bet = [];
        for (let y3 = 0; y3 < p3; y3++) {
          const img = new Int32Array(pk); let x0 = -1;
          for (let x = pos3; x < n; x += N[2]) if (x % p3 === y3) { const Z = z[side * n + x] - side * n; img[x % pk] = Z % pk; if (x0 < 0) x0 = x; }
          const af = affine(img, pk); if (!af) { affOK = false; lam.push(-1); bet.push(-1); continue; }
          // shift relative to the image 4-fibre: β = image of y_k = 0 (the map y ↦ λy + β)
          lam.push(af[0]); bet.push(af[1]);
        }
        if (lam.some((x) => x !== lam[0])) constL = false;
        if (bet.some((x) => x !== bet[0])) constB = false;
        if (prof.length < 2 && (lam.some((x) => x !== lam[0]) || bet.some((x) => x !== bet[0]))) prof.push(`${side ? 'block' : 'note'} (d=${side ? (d + D) % m : d},s=${side ? (s + e) % p : s}) λ(y3)=${lam} β(y3)=${bet}`);
      }
      f.affine = affOK; f.multConst = constL; f.shiftConst = constB;
      bump(st, key + ' ' + nm, f);
      if (missing && (!constL || !constB)) rec('NGA:' + nm, `D=${D} e=${e} seenAt y3=${seenAt[0]} c${k}=${gk} conj=${ctx.curConj} ${prof.join(' ; ')}`);
    }
    return; // one witness row per element is enough
  }
}

// ---------- web group (census code), for GAPS_GROUP ----------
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

// ---------- main ----------
const t0 = Date.now(), ST = {}, seenKeys = new Set(); let printed = 0;
console.log(`n=${n}=2·${P.join('·')} families ${FAMS.join(',')} seed ${seed}`);
function runChord(fam, A, elems, st) {
  const ASb = new Uint8Array(n); for (const x of A) ASb[x] = 1;
  const kc = classify(A), ctx = { A, ASb, cache: new Map(), kc, idx: [] }, once = new Set();
  st.chords = (st.chords || 0) + 1;
  const rec = (type, info) => {
    st.fails = st.fails || {}; st.fails[type] = (st.fails[type] || 0) + 1;
    if (once.has(type)) return; once.add(type);
    if (printed++ < 300) console.log('FAIL', type, fam, info, 'N*', kc.NS.slice(2).map((x) => x.length).join('/'), 'g', kc.g.slice(2).join('/'), 'chord', JSON.stringify(A));
  };
  for (const c of elems) {
    if (!regular(c)) { st.notRegular = (st.notRegular || 0) + 1; continue; }
    st.elems = (st.elems || 0) + 1;
    const cj = conjType(c, ctx); ctx.curConj = cj; bump(st, 'conj', { [cj]: 1 });
    if (cj === 'fail') { console.log('BCIFAIL', fam, 'chord', JSON.stringify(A)); }
    const ind = chain(c); if (!ind) { st.notChain = (st.notChain || 0) + 1; continue; }
    for (let L = 2; L <= k - 1; L++) probeR(c, ind, ctx, L, st, rec);
    probeG1(c, ind, ctx, st, rec);
    for (let i = 2; i <= k - 2; i++) probeG2(c, ctx, i, st, rec);
    probeNGA(c, ctx, st, rec);
  }
  if (fam === 'NGA' && process.env.GAPS_GROUP) {
    chordDeadline = Date.now() + 1000 * +(process.env.BCI_GROUP_S || 120);
    let G; try { G = autGroup(n, A); } catch (e) { bump(st, 'group', { skip: 1 }); return; }
    const L = G.levels, rest = L.slice(1), SAMP = +(process.env.GAPS_SAMPLES || 300);
    bump(st, 'group', { done: 1 }); console.log('GROUP', fam, '|G|=' + G.order, 'chord', JSON.stringify(A));
    const tally = {};
    for (let t = 0; t < SAMP && rest.length; t++) {
      let g = pick(rest[rest.length - 1]);
      for (let i = rest.length - 2; i >= 0; i--) { const u = pick(rest[i]); const h = new Int32Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
      const c = new Int32Array(V); for (let x = 0; x < V; x++) c[x] = tt[g[x]];
      if (!regular(c)) continue;
      const cj = conjType(c, ctx); tally[cj] = (tally[cj] || 0) + 1; ctx.curConj = cj + '(sampled)';
      if (cj === 'fail') console.log('BCIFAIL', fam, 'sampled chord', JSON.stringify(A));
      const ind = chain(c); if (!ind) { tally.notChain = (tally.notChain || 0) + 1; continue; }
      probeNGA(c, ctx, st.sampled = st.sampled || {}, rec);
    }
    bump(st, 'groupSamples', tally); console.log('GROUPSAMPLES', JSON.stringify(tally));
  }
}
for (const fam of FAMS) {
  const st = ST[fam] = {};
  for (let it = 0; it < COUNT && Date.now() - t0 < TL; it++) {
    if (fam === 'NGA') {
      for (let t = 0; t < 20; t++) {
        let { A, sym } = famNGA(); if (A.length < 3 || A.length > n - 3 || !aperiodic(A)) continue;
        const key = A.join(','); if (seenKeys.has(key)) continue; seenKeys.add(key);
        const elems = []; for (let r = 0; r < CHORDS; r++) { const { c } = ngaElement(sym); elems.push(c); }
        const base = elems.slice(); for (const c of base) for (let q = 0; q < NPOW; q++) elems.push(power(c, pick(units)));
        runChord(fam, A, elems, st); break;
      }
      continue;
    }
    const c = makeElement(fam); if (!c || !regular(c)) { st.noElement = (st.noElement || 0) + 1; continue; }
    const cls = diffClasses(c); bump(st, 'classes', { [cls.length < 4 ? 'few' : cls.length < 50 ? 'mid' : 'many']: 1 });
    if (cls.length < 4) continue;
    const elems = [c]; for (let q = 0; q < NPOW; q++) elems.push(power(c, pick(units)));
    for (const A of chordsFromClasses(cls, CHORDS)) { const key = A.join(','); if (seenKeys.has(key)) continue; seenKeys.add(key); runChord(fam, A, elems, st); if (Date.now() - t0 > TL) break; }
    console.log('PARTIAL ' + JSON.stringify({ wall: Math.round((Date.now() - t0) / 1000), ST }));
  }
}
console.log('SUMMARY ' + JSON.stringify({ n, wall: Math.round((Date.now() - t0) / 1000), ST }));
