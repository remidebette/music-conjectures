// A census of structured aperiodic chords on n = 2·p_1⋯p_k notes (p_1 < … < p_k odd primes, any
// k >= 1), testing by computer the lemmas of notes/problems/bci-2qrp-proof.md read at every level of
// the chain of block systems (read-only: nothing here is used by a proof). It generalises
// scripts/bci_2qrp_census.js (k = 3) and keeps its group code.
// Coordinates: a note x is (d, s_2, …, s_k), d = x mod 2p_1 = (ε, y), s_i = x mod p_i. With
// N_i = 2 p_1 ⋯ p_i and M_i = n / N_i, the level-i fibres (i = 1..k, prime p_i) are the classes of
// x mod N_{i−1} (M_{i−1} points each; level k: the p_k-fibres; level 1: the classes mod 2). A row of
// level i (i >= 2) is D ∈ Z_{N_{i−1}} with its table s_i ↦ A_{D,s} ⊂ Z_{M_i} (the slices); N*_i the
// non-constant rows; a slice is trivial when empty or all of Z_{M_i}.
// For each chord: its web group G (stabiliser chain), and
//   (1) the regular elements c' of the coset t·G_v, all of them when |G_v| <= ENUM, else SAMPLES,
//       each checked for
//   babai     its partner chord is an affine image of A: a failure is a BCI counterexample, printed
//             with the whole chord;
//   and, when c' keeps the whole chain (classes mod N_0, …, N_{k−1}):
//   trans_i   (i = 1..k−1; sections 6 and 8: trans_1 is sec6, trans_{k−1} the twist lemma) when c'
//             acts on Z_{N_i} by a translation on each side, the two translations are equal;
//   regm      (bottom, section 5) y-multipliers m_0 m_1 = 1 on notes and on blocks (when y-affine);
//   row_i     (Lemma 4.3, i = 2..k) the row carried from a pair of level-i fibres lies in the
//             ∏_{j >= i} AGL(1, p_j) orbit of the row;
//   mu_i      (Lemma 4.2) s_i-multipliers on note fibre d and block fibre d + D, D ∈ N*_i, agree
//             (when affine at every level >= i);
//   L44_i     (Lemma 4.4', multi-coordinate) on Δ = c' t^{-1}: for pairs (f, f + D), D ∈ N*_i, with
//             equal s_i-multipliers μ, the s_i-shift θ depends only on (D, D'', μ), unless no slice of
//             A_D is trivial and p_i | ord(λ_1/λ_2) for the multipliers λ of some coordinate j > i on
//             the fibres of the two pairs (counted as L44exc_i, not a failure);
//   (2) GSAMP uniform elements of G, each checked for L44 (tag G).
// Usage: node scripts/bci_2m_census.js P1,P2,…,Pk FAMILIES COUNT SAMPLES SEED TIMELIMIT_S [ENUM] [GSAMP]
//   node scripts/bci_2m_census.js P1,…,Pk list               families available, divisibilities
//   node scripts/bci_2m_census.js P1,…,Pk validate COUNT SEED group orders against bci_web_aut.js
//   node scripts/bci_2m_census.js merge FILE...              adds up SUMMARY (or last PARTIAL) lines
// Environment: BCI_BUDGET (search nodes per chord, default 4e4), BCI_GROUP_S (seconds for the group,
// default 90), BCI_CHORD_S (seconds per chord in all, default 150), BCI_CHORDS (JSON list of chords,
// family given), BCI_MAXDEG (skip chords with more than this many notes after complementing).
'use strict';
const path = require('path');
if (process.argv[2] === 'merge') { merge(process.argv.slice(3)); process.exit(0); }

const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const isPrime = (m) => { if (m < 2) return false; for (let d = 2; d * d <= m; d++) if (m % d === 0) return false; return true; };
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); if (m === 1) return 0; for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const lcm = (a, b) => a / gcd(a, b) * b;

const PR = process.argv[2].split(',').map(Number);
if (!PR.every((x) => isPrime(x) && x > 2) || new Set(PR).size < PR.length) throw new Error('primes: distinct odd primes, comma separated');
for (let i = 1; i < PR.length; i++) if (PR[i] < PR[i - 1]) throw new Error('primes in increasing order');

// ---------- random numbers ----------
let seed = 1;
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const pick = (a) => a[ri(a.length)];
const closeGrp = (gens, m) => { const S = new Set([1]); const q = [1]; for (let i = 0; i < q.length; i++) for (const g of gens) { const y = (q[i] * g) % m; if (!S.has(y)) { S.add(y); q.push(y); } } return [...S]; };

// ---------- a context: coordinates and chord families for one list of primes ----------
function makeCtx(P) {
  const k = P.length, N = [2], M = [];
  for (let i = 0; i < k; i++) N.push(N[i] * P[i]);
  const n = N[k];
  for (let i = 0; i <= k; i++) M.push(n / N[i]);
  // CRT basis of Z_{ab} (gcd(a, b) = 1): e1 ≡ 1 (a), ≡ 0 (b); e2 the other way
  const basis = (a, b) => [(b * inv(b % a, a)) % (a * b), (a * inv(a % b, b)) % (a * b)];
  // Z_{M_i} = Z_{p_{i}} × Z_{M_{i+1}} (0-indexed primes: coordinate j has prime P[j], j >= i)
  const SPL = []; for (let i = 0; i < k; i++) SPL.push(basis(P[i], M[i + 1]));
  const joinM = (i, s, v) => (s * SPL[i][0] + v * SPL[i][1]) % M[i]; // s ∈ Z_{P[i]}, v ∈ Z_{M[i+1]}
  // Z_n = Z_{N_L} × Z_{M_L}
  const NM = []; for (let L = 0; L <= k; L++) NM.push(basis(N[L], M[L]));
  const joinN = (L, u, v) => (u * NM[L][0] + v * NM[L][1]) % n;
  // Z_{N_L} = Z_{N_{L−1}} × Z_{P[L−1]}
  const SB = [null]; for (let L = 1; L <= k; L++) SB.push(basis(N[L - 1], P[L - 1]));
  const sub = (L, u, s) => (u * SB[L][0] + s * SB[L][1]) % N[L];
  const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
  const DIVP = []; for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) if ((P[j] - 1) % P[i] === 0) DIVP.push([i, j]);
  const ORD = P.map((p) => { const o = []; for (let a = 1; a < p; a++) o.push(ordMod(a, p)); return o; }); // ORD[j][a−1]
  const withOrd = (j, e) => { const L = []; for (let a = 1; a < P[j]; a++) if (e % ORD[j][a - 1] === 0) L.push(a); return L; };
  const ctx = { P, k, N, M, n, joinM, joinN, sub, units, DIVP };

  // a product affine map on Z_{M_i}: arrays a, b indexed by coordinate j >= i
  const applyMap = (i, S, a, b) => { const out = new Uint8Array(M[i]); for (let v = 0; v < M[i]; v++) if (S[v]) out[mapPt(i, v, a, b)] = 1; return out; };
  const mapPt = (i, v, a, b) => { let r = 0; for (let j = i; j < k; j++) { const w = md(a[j] * (v % P[j]) + b[j], P[j]); r += w * crtE(i, j); } return r % M[i]; };
  const CE = []; for (let i = 0; i <= k; i++) { CE.push([]); for (let j = i; j < k; j++) { const others = M[i] / P[j]; CE[i][j] = others === 1 ? 1 : (others * inv(others % P[j], P[j])) % M[i]; } }
  const crtE = (i, j) => CE[i][j];
  const powMap = (i, a, b, t) => { const A = new Array(k).fill(1), B = new Array(k).fill(0); for (let j = i; j < k; j++) { for (let r = 0; r < t; r++) { A[j] = (A[j] * a[j]) % P[j]; B[j] = md(a[j] * B[j] + b[j], P[j]); } } return [A, B]; };
  // a random map on coordinates >= i of order dividing e (multiplier λ of order | e about a centre)
  const mapOrd = (i, e, pTriv) => { const a = new Array(k).fill(1), b = new Array(k).fill(0); for (let j = i; j < k; j++) { if (rnd() < pTriv) continue; const c = withOrd(j, e); a[j] = pick(c); const z = ri(P[j]); b[j] = md(z - a[j] * z, P[j]); } return [a, b]; };
  const mapAny = (i) => { const a = new Array(k).fill(1), b = new Array(k).fill(0); for (let j = i; j < k; j++) { a[j] = rnd() < 0.4 ? 1 : 1 + ri(P[j] - 1); b[j] = ri(P[j]); } return [a, b]; };
  // the spiral map of level prime P[i0] on coordinates >= i (order P[i0] where P[i0] | P[j] − 1)
  const spiralMap = (i, i0) => { const a = new Array(k).fill(1), b = new Array(k).fill(0); let any = false; for (let j = i; j < k; j++) { if ((P[j] - 1) % P[i0] !== 0) continue; if (any && rnd() < 0.5) continue; a[j] = pick(withOrd(j, P[i0]).filter((x) => x !== 1)); const z = ri(P[j]); b[j] = md(z - a[j] * z, P[j]); any = true; } return any ? [a, b] : null; };
  const isNT = (S) => { let c = 0; for (const x of S) c += x; return c > 0 && c < S.length; };
  const full = (i) => new Uint8Array(M[i]).fill(1);
  // random structured subset of Z_{M_i} (nested tables, tied or spiral slices, at several levels)
  function randSet(i, depth = 0) {
    const m = M[i], S = new Uint8Array(m);
    if (i === k) { S[0] = rnd() < 0.5 ? 1 : 0; return S; }
    const mode = i === k - 1 || depth > 2 ? (rnd() < 0.7 ? 'rand' : 'agl') : pick(['rand', 'tab', 'tab', 'agl', 'agl']);
    if (mode === 'rand') { for (;;) { const rho = 0.15 + 0.7 * rnd(); for (let v = 0; v < m; v++) S[v] = rnd() < rho ? 1 : 0; if (isNT(S) || m < 2) return S; } }
    if (mode === 'tab') {
      const X = randSet(i + 1, depth + 1), pool = [new Uint8Array(M[i + 1]), full(i + 1), X, randSet(i + 1, depth + 1)];
      if (i + 1 < k) { const [a, b] = mapAny(i + 1); pool.push(applyMap(i + 1, X, a, b)); }
      for (let s = 0; s < P[i]; s++) { const T = pool[ri(pool.length)]; for (let v = 0; v < M[i + 1]; v++) if (T[v]) S[joinM(i, s, v)] = 1; }
      return S;
    }
    // 'agl': slices Φ^{κ s + off}(X): spiral when Φ has order P[i]
    let X = randSet(i + 1, depth + 1); if (i + 1 < k && !isNT(X)) X = randSet(i + 1, 3);
    if (i + 1 >= k) { for (let s = 0; s < P[i]; s++) for (let v = 0; v < M[i + 1]; v++) if (X[v]) S[joinM(i, s, v)] = 1; return S; }
    const sp = rnd() < 0.7 ? spiralMap(i + 1, i) : null, [a, b] = sp || mapAny(i + 1), kap = 1 + ri(P[i] - 1), off = ri(P[i]);
    let cur = X; const sl = []; for (let t = 0; t < P[i]; t++) { sl.push(cur); cur = applyMap(i + 1, cur, a, b); }
    for (let s = 0; s < P[i]; s++) { const T = sl[md(kap * s + off, P[i])]; for (let v = 0; v < M[i + 1]; v++) if (T[v]) S[joinM(i, s, v)] = 1; }
    return S;
  }
  // chord from a level-L table: u ∈ Z_{N_L} ↦ subset of Z_{M_L}
  const fromLevel = (L, f) => { const A = []; for (let u = 0; u < N[L]; u++) { const T = f(u); for (let v = 0; v < M[L]; v++) if (T[v]) A.push(joinN(L, u, v)); } return A; };
  const symmetrize = (A, gens) => { const S = new Set(A.map((x) => md(x, n))); const q = [...S]; for (let i = 0; i < q.length; i++) for (const u of gens) { const y = (u * q[i]) % n; if (!S.has(y)) { S.add(y); q.push(y); } } return [...S]; };
  const poolL = (L) => { const X = randSet(L), Y = randSet(L), pool = [new Uint8Array(M[L]), full(L), X, Y]; if (L < k) { let [a, b] = mapAny(L); pool.push(applyMap(L, X, a, b)); [a, b] = mapOrd(L, N[L], 0.3); pool.push(applyMap(L, X, a, b)); } return pool; };
  const divisors = (m) => { const D = []; for (let d = 1; d <= m; d++) if (m % d === 0) D.push(d); return D; };

  const fam = {};
  fam.random = () => { const A = new Set([0]); const kk = 3 + ri(Math.max(4, Math.floor(n / 3))); while (A.size < kk) A.add(ri(n)); return [...A]; };
  if (k >= 1) fam.nested = () => { const L = 1 + ri(Math.max(1, k - 1)), pool = poolL(L), w = pool.length; return fromLevel(L, () => pool[rnd() < 0.7 ? ri(4) : ri(w)]); };
  if (k >= 1) fam.deep = () => { const X = randSet(0); const A = []; for (let v = 0; v < M[0]; v++) if (X[v]) A.push(joinN(0, 0, v)); const Y = rnd() < 0.5 ? randSet(0) : X; for (let v = 0; v < M[0]; v++) if (Y[v]) A.push(joinN(0, 1, v)); return A; };
  fam.tied = () => { // A_{u+g} = Φ(A_u) on Z_{N_L}, Φ ∈ ∏ AGL of order dividing N_L / g
    const L = 1 + ri(Math.max(1, k - 1)), dv = divisors(N[L]).filter((g) => g < N[L]), g = pick(dv), [a, b] = mapOrd(L, N[L] / g, 0.3), pool = poolL(L), T = [];
    for (let u = 0; u < N[L]; u++) T.push(u < g ? pool[ri(pool.length)] : applyMap(L, T[u - g], a, b));
    return fromLevel(L, (u) => T[u]);
  };
  if (k >= 1) fam.wreath = () => { // A \ (K + x0) a union of level-b fibres, K = eZ_n ⊇ N_b Z_n
    const b = 1 + ri(Math.max(1, k - 1)), e = pick(divisors(N[b]).filter((x) => x > 1)), x0 = ri(N[b]), pf = 0.15 + 0.5 * rnd(), pool = poolL(b);
    return fromLevel(b, (u) => (md(u - x0, e) === 0 ? pool[rnd() < 0.8 ? 2 + ri(pool.length - 2) : ri(2)] : rnd() < pf ? full(b) : new Uint8Array(M[b])));
  };
  fam.orbit = () => { const gens = []; for (let i = 0; i < 1 + ri(2); i++) gens.push(pick(units)); const A = []; for (let i = 0; i < 1 + ri(6); i++) A.push(ri(n)); return symmetrize(A, gens); };
  if (DIVP.length) fam.spiral = () => { // level i0+1 rows D ∈ Z_{N_{i0}}, s ↦ F^{κ s + off}(X), F of order P[i0] on coordinates > i0
    const [i0] = pick(DIVP), L = i0 + 1, pool = poolL(L), F0 = spiralMap(L, i0), sameF = rnd() < 0.6, sameK = rnd() < 0.5, kap0 = 1 + ri(P[i0] - 1), T = new Array(N[L]);
    for (let D = 0; D < N[i0]; D++) {
      const t = rnd();
      if (t < 0.75) {
        let X = randSet(L); if (!isNT(X)) X = randSet(L, 3);
        const [a, b] = sameF ? F0 : spiralMap(L, i0), kap = sameK ? kap0 : 1 + ri(P[i0] - 1), off = ri(P[i0]);
        const sl = []; let cur = X; for (let r = 0; r < P[i0]; r++) { sl.push(cur); cur = applyMap(L, cur, a, b); }
        for (let s = 0; s < P[i0]; s++) T[sub(L, D, s)] = sl[md(kap * s + off, P[i0])];
      } else if (t < 0.92) { const C = pool[ri(pool.length)]; for (let s = 0; s < P[i0]; s++) T[sub(L, D, s)] = C; }
      else for (let s = 0; s < P[i0]; s++) T[sub(L, D, s)] = pool[ri(pool.length)];
    }
    return fromLevel(L, (u) => T[u]);
  };
  // rows of level i (i >= 2) invariant under a dilation group H of Z_{p_i}^× about one centre, on the
  // rows D ≡ D0 (mod g); other rows constant: automorphisms with s_i-multipliers of order | |H|
  if (k >= 2) fam.mul = () => {
    const L = 2 + ri(k - 1), p = P[L - 1], e = gcd(N[L - 1], p - 1), cands = []; for (let a = 2; a < p; a++) if (e % ordMod(a, p) === 0) cands.push(a);
    const pref = cands.filter((a) => P.slice(0, L - 1).some((q) => ordMod(a, p) === q)), gen = pref.length && rnd() < 0.7 ? pick(pref) : pick(cands);
    const H = closeGrp([gen], p), cen = ri(p), g = pick(divisors(N[L - 1])), D0 = ri(N[L - 1]), pool = poolL(L), T = new Array(N[L]);
    const orb = (s) => { const y = md(s - cen, p); if (y === 0) return 0; let best = y; for (const h of H) best = Math.min(best, (h * y) % p); return best; };
    for (let D = 0; D < N[L - 1]; D++) {
      if (md(D - D0, g) === 0 && (D === D0 || rnd() < 0.85)) { const val = new Map(); for (let s = 0; s < p; s++) { const o = orb(s); if (!val.has(o)) val.set(o, pool[ri(pool.length)]); T[sub(L, D, s)] = val.get(o); } }
      else { const C = pool[ri(rnd() < 0.5 ? 2 : pool.length)]; for (let s = 0; s < p; s++) T[sub(L, D, s)] = C; }
    }
    let A = fromLevel(L, (u) => T[u]);
    if (rnd() < 0.3) A = symmetrize(A, [pick(units)]);
    return A;
  };
  // rows of each half tied along y by Φ of order p_1 on coordinates > 1 (needs p_1 | p_j − 1)
  if (DIVP.some(([i]) => i === 0)) fam.ytie = () => {
    const pool = poolL(1), T = new Array(N[1]);
    for (let eps = 0; eps < 2; eps++) {
      const [a, b] = rnd() < 0.8 ? spiralMap(1, 0) : mapOrd(1, P[0], 0.5); let row = rnd() < 0.7 ? randSet(1) : pool[2 + ri(pool.length - 2)];
      const indep = eps === 1 && rnd() < 0.3;
      for (let y = 0; y < P[0]; y++) { const d = sub(1, eps, y); T[d] = indep ? pool[ri(pool.length)] : row; row = applyMap(1, row, a, b); }
    }
    return fromLevel(1, (u) => T[u]);
  };
  if (k >= 1) fam.mixed = () => { // one half: all rows equal; the other: not
    const eta = ri(2), Y = rnd() < 0.5 ? randSet(1) : poolL(1)[ri(4)], pool = poolL(1), T = new Array(N[1]);
    for (let y = 0; y < P[0]; y++) { T[sub(1, eta, y)] = Y; T[sub(1, 1 - eta, y)] = rnd() < 0.6 ? randSet(1) : pool[ri(pool.length)]; }
    return fromLevel(1, (u) => T[u]);
  };
  // lift of a chord A' of the quotient Z_{N_{k−1}} (families of k − 1 primes), coloured by subsets of Z_{p_k}
  if (k >= 2) fam.lift = () => {
    const sc = ctx.quot || (ctx.quot = makeCtx(P.slice(0, k - 1))), names = Object.keys(sc.fam).filter((f) => f !== 'symm' && f !== 'given');
    const Ap = new Set(sc.fam[pick(names)]().map((x) => md(x, sc.n))), p = P[k - 1];
    const X = new Uint8Array(p); for (;;) { for (let w = 0; w < p; w++) X[w] = rnd() < 0.5 ? 1 : 0; if (isNT(X)) break; }
    const cols = [full(k - 1), full(k - 1), X, X, applyMap(k - 1, X, [...new Array(k - 1).fill(1), 1], [...new Array(k - 1).fill(0), 1 + ri(p - 1)]), applyMap(k - 1, X, [...new Array(k - 1).fill(1), 2 + ri(p - 2)], [...new Array(k - 1).fill(0), ri(p)])];
    const cmode = ri(3); // 0 random colours, 1 colour by residue mod 2p_1, 2 one colour for all but one fibre
    const c1 = new Map(), special = [...Ap][0];
    return fromLevel(k - 1, (u) => { if (!Ap.has(u)) return new Uint8Array(p); if (cmode === 2) return u === special ? X : full(k - 1); if (cmode === 1) { const key = u % N[1]; if (!c1.has(key)) c1.set(key, pick(cols)); return c1.get(key); } return pick(cols); });
  };
  fam.symm = () => { const bases = Object.keys(fam).filter((f) => !['symm', 'given', 'random', 'orbit'].includes(f)); return symmetrize(fam[pick(bases)](), [pick(units)]); };
  fam.given = () => { const L = JSON.parse(process.env.BCI_CHORDS); return L[(fam.given.i = ((fam.given.i ?? -1) + 1)) % L.length]; };
  ctx.fam = fam;
  return ctx;
}

const C = makeCtx(PR);
const { k, N, M, n } = C, P = PR, V = 2 * n;
const FAMS = Object.keys(C.fam).filter((f) => f !== 'given' || process.env.BCI_CHORDS);
const divLine = `n=${n}=2·${P.join('·')}  divisibilities p_i|p_j-1: ${C.DIVP.map(([i, j]) => P[i] + '|' + (P[j] - 1)).join(' ') || 'none'}`;
if (process.argv[3] === 'list') { console.log(divLine); console.log(FAMS.join(' ')); process.exit(0); }

// ---------- the web group (as in bci_2qrp_census.js; permutations as Int32Array) ----------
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
    for (let t = 0; t < W; t++) {
      const i = idx[t];
      if (t === 0 || col[i] !== col[idx[t - 1]] || h1[i] !== h1[idx[t - 1]] || h2[i] !== h2[idx[t - 1]]) { id++; keys++; }
      if (i < Vn) { ca[i] = id; ha[id]++; } else { cb[i - Vn] = id; hb[id]++; }
    }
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

if (process.argv[3] === 'validate') {
  const { autGroup: autGroupRef } = require(path.join(__dirname, 'bci_web_aut.js'));
  let ok = 0, bad = 0; seed = +(process.argv[5] || 1);
  for (let i = 0; i < +process.argv[4]; i++) {
    const f = FAMS[i % FAMS.length]; const A = [...new Set(C.fam[f]().map((x) => md(x, n)))];
    if (A.length < 1) continue;
    let a, b; const t1 = Date.now(); try { a = autGroup(n, A).order; } catch (e) { a = 'budget'; } const t2 = Date.now();
    try { b = autGroupRef(n, A).order; } catch (e) { b = 'budget'; } const t3 = Date.now();
    if (String(a) === String(b)) ok++; else { bad++; console.log('MISMATCH', f, String(a), String(b), JSON.stringify(A)); }
    console.log(f, A.length, String(a), String(b), (t2 - t1) + 'ms', (t3 - t2) + 'ms');
  }
  console.log({ ok, bad }); process.exit(0);
}

// ---------- classification: rows at every level ----------
// rows[L][D] (L = 2..k, D ∈ Z_{N_{L−1}}): the row as a sorted list of v ∈ Z_{M_{L−1}}
function rowsEquiv(L, r1, r2) { // r2 = Φ(r1), Φ ∈ ∏_{j >= L−1} AGL(1, P[j]) (0-indexed coordinates)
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
  const res = r1.map((v) => js.map((j) => v % P[j])), E = js.map((j) => (M[L - 1] / P[j] === 1 ? 1 : ((M[L - 1] / P[j]) * inv((M[L - 1] / P[j]) % P[j], P[j])) % m));
  const ch = new Array(js.length);
  const rec = (t) => {
    if (t === js.length) { for (const r of res) { let x = 0; for (let q = 0; q < js.length; q++) x += ((ch[q][0] * r[q] + ch[q][1]) % P[js[q]]) * E[q]; if (!mem[x % m]) return false; } return true; }
    for (const c of cand[t]) { ch[t] = c; if (rec(t + 1)) return true; } return false;
  };
  return rec(0);
}
function classify(A) {
  const out = { rows: [], NS: [], triv: [], cls: [], ncls: [] };
  for (let L = 2; L <= k; L++) {
    const m = N[L - 1], mm = M[L - 1], p = P[L - 1], rows = []; for (let D = 0; D < m; D++) rows.push([]);
    for (const x of A) rows[x % m].push(x % mm);
    for (const r of rows) r.sort((a, b) => a - b);
    const NS = [], triv = [];
    for (let D = 0; D < m; D++) {
      const sl = []; for (let s = 0; s < p; s++) sl.push([]);
      for (const v of rows[D]) sl[v % p].push(v % M[L]);
      const keys = sl.map((x) => x.sort((a, b) => a - b).join(','));
      if (keys.some((x) => x !== keys[0])) NS.push(D);
      triv.push(sl.some((x) => x.length === 0 || x.length === M[L]));
    }
    const cls = new Array(m).fill(-1), reps = new Map(); let nc = 0;
    for (let D = 0; D < m; D++) {
      const inv0 = rows[D].length + '|' + P.slice(L - 1).map((q) => { const c = new Array(q).fill(0); for (const v of rows[D]) c[v % q]++; return c.sort((a, b) => a - b).join('.'); }).join('/');
      const bucket = reps.get(inv0) || []; reps.set(inv0, bucket);
      for (const E of bucket) if (rows[E].join() === rows[D].join() || rowsEquiv(L, rows[E], rows[D])) { cls[D] = E; break; }
      if (cls[D] < 0) { cls[D] = D; bucket.push(D); nc++; }
    }
    out.rows[L] = rows; out.NS[L] = NS; out.triv[L] = triv; out.cls[L] = cls; out.ncls[L] = nc;
  }
  return out;
}
function aperiodic(A) { const S = new Set(A); for (const p of [2, ...P]) if (A.every((a) => S.has((a + n / p) % n))) return false; return true; }

// ---------- maps ----------
const tt = new Int32Array(V); for (let x = 0; x < n; x++) { tt[x] = (x + 1) % n; tt[n + x] = n + (x + 1) % n; }
const ttInv = new Int32Array(V); for (let x = 0; x < n; x++) { ttInv[x] = (x + n - 1) % n; ttInv[n + x] = n + (x + n - 1) % n; }
const compose = (a, b) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; }; // a ∘ b
const ident = () => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = x; return r; };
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
// level-L s-maps (L = 2..k) on each fibre u ∈ Z_{N_{L−1}}, both sides, or null if not affine
function affLevel(ind, L) {
  const m = N[L - 1], p = P[L - 1], sN = [], sB = [], img = new Int32Array(p);
  for (const [arr, f] of [[sN, ind[L].fn], [sB, ind[L].fb]]) for (let u = 0; u < m; u++) {
    for (let s = 0; s < p; s++) img[s] = f[C.sub(L, u, s)] % p;
    const af = affine(img, p); if (!af) return null; arr.push(af);
  }
  return { sN, sB };
}
const DOF = [[], []]; for (let e = 0; e < 2; e++) for (let y = 0; y < P[0]; y++) DOF[e].push(C.sub(1, e, y));
const yaff = (f) => { const q = P[0], out = []; for (let e = 0; e < 2; e++) { const img = []; for (let y = 0; y < q; y++) { const F = f[DOF[e][y]]; if (F % 2 !== 1 - e) return null; img.push(F % q); } const a = img[0], m = md(img[1] - a, q); for (let y = 0; y < q; y++) if (img[y] !== md(m * y + a, q)) return null; out.push(m); } return out; };

// Lemma 4.4' at every level L = 2..k, accumulated in ctx.l44: key (L, D, D'', μ) -> θ and the inner multipliers
function lemma44(c, ind, ctx, st, rec, tag) {
  if (!ind) return;
  const aff = []; for (let L = k; L >= 2; L--) { aff[L] = affLevel(ind, L); if (!aff[L]) break; }
  const kc = ctx.k;
  for (let L = 2; L <= k; L++) {
    let ok = true; for (let j = L; j <= k; j++) if (!aff[j]) ok = false;
    if (!ok) continue;
    st.tests['L44' + tag + '_' + L] = (st.tests['L44' + tag + '_' + L] || 0) + 1;
    const m = N[L - 1], p = P[L - 1];
    for (const D of kc.NS[L]) for (let d = 0; d < m; d++) {
      const b = (d + D) % m, [mu, a0] = aff[L].sN[d], [mu2, a1] = aff[L].sB[b];
      if (mu !== mu2) continue;
      const D2 = md(ind[L - 1].fb[b] - ind[L - 1].fn[d], m), th = md(a1 - a0, p), key = L + ',' + D + ',' + D2 + ',' + mu;
      const prev = ctx.l44.get(key);
      const lamsOf = () => { const ls = []; for (let j = L + 1; j <= k; j++) { const S = new Set(), mj = N[j - 1]; for (let u = d; u < mj; u += m) S.add(aff[j].sN[u][0]); for (let u = b; u < mj; u += m) S.add(aff[j].sB[u][0]); ls.push([...S]); } return ls; };
      if (prev === undefined) ctx.l44.set(key, { th, lams: lamsOf() });
      else if (prev.th !== th) {
        const lams = lamsOf(); let sp = false; const ro = [];
        for (let q = 0; q < lams.length; q++) { const pj = P[L + q], os = new Set(); for (const l1 of lams[q]) for (const l2 of prev.lams[q]) os.add(ordMod((l1 * inv(l2, pj)) % pj, pj)); ro.push([...os]); if ([...os].some((o) => o % p === 0)) sp = true; }
        const triv = kc.triv[L][D];
        if (sp && !triv) st.tests['L44exc_' + L] = (st.tests['L44exc_' + L] || 0) + 1;
        else rec('L44_' + L, `${tag} D=${D} D''=${D2} μ=${mu} θ=${prev.th}/${th} λ=${JSON.stringify(prev.lams)}/${JSON.stringify(lams)} ratio-orders=${JSON.stringify(ro)} trivialSlice=${triv}`);
      }
    }
  }
}

function analyse(c, ctx, st, rec) {
  const T = (name) => { st.tests[name] = (st.tests[name] || 0) + 1; };
  // Babai
  const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]);
  const Bp = []; for (let i = 0; i < n; i++) if (ctx.ASb[r[i] - n]) Bp.push(i);
  const key = Bp.join(',');
  let ok = ctx.partnerCache.get(key);
  if (ok === undefined) {
    ok = false; const b0 = Bp[0];
    search: for (const u of C.units) { const ub0 = (u * b0) % n; for (const a of ctx.A) { const t = md(a - ub0, n); let good = true; for (const b of Bp) if (!ctx.ASb[(u * b + t) % n]) { good = false; break; } if (good) { ok = true; break search; } } }
    ctx.partnerCache.set(key, ok);
  }
  T('babai'); if (!ok) rec('babai', 'partner ' + JSON.stringify(Bp));
  const ind = chain(c);
  if (!ind) { st.notChain++; return; }
  st.chain++;
  const kc = ctx.k;
  for (let i = 1; i < k; i++) { const a = transl(ind[i].fn, N[i]), b = transl(ind[i].fb, N[i]); if (a !== null && b !== null) { T('trans_' + i); if (a !== b) rec('trans_' + i, `α=${a} β=${b} on Z_${N[i]}`); } }
  const yN = yaff(ind[1].fn), yB = yaff(ind[1].fb);
  if (yN && yB) { T('regm'); if ((yN[0] * yN[1]) % P[0] !== 1 || (yB[0] * yB[1]) % P[0] !== 1) rec('regm', `mN=${yN} mB=${yB}`); } else st.notAffineY++;
  for (let L = 2; L <= k; L++) {
    const m = N[L - 1], f = ind[L - 1], cl = kc.cls[L]; T('row_' + L);
    rowl: for (let d = 0; d < m; d++) for (let D = 0; D < m; D++) { const D2 = md(f.fb[(d + D) % m] - f.fn[d], m); if (cl[D] !== cl[D2]) { rec('row_' + L, `d=${d} D=${D}->${D2}`); break rowl; } }
  }
  const aff = []; for (let L = k; L >= 2; L--) { aff[L] = affLevel(ind, L); if (!aff[L]) break; }
  for (let L = 2; L <= k; L++) {
    if (!aff[L]) continue;
    let all = true; for (let j = L; j <= k; j++) if (!aff[j]) all = false;
    if (!all) continue;
    T('mu_' + L); const m = N[L - 1];
    mul: for (const D of kc.NS[L]) for (let d = 0; d < m; d++) if (aff[L].sN[d][0] !== aff[L].sB[(d + D) % m][0]) { rec('mu_' + L, `d=${d} D=${D}`); break mul; }
  }
  if (aff[2]) st.uniform++;
  const delta = compose(c, ttInv);
  lemma44(delta, chain(delta), ctx, st, rec, 'D');
}

// ---------- main ----------
const want = process.argv[3] === 'all' ? FAMS.filter((f) => f !== 'given') : process.argv[3].split(',');
for (const f of want) if (!C.fam[f]) throw new Error('unknown family ' + f + '; families: ' + FAMS.join(' '));
const CNT = +process.argv[4], SAMPLES = +process.argv[5]; seed = +(process.argv[6] || 1);
const TL = +(process.argv[7] || 840) * 1000, ENUM = +(process.argv[8] || 20000), GSAMP = +(process.argv[9] || 200);
const GROUP_MS = +(process.env.BCI_GROUP_S || 90) * 1000, CHORD_MS = +(process.env.BCI_CHORD_S || 150) * 1000, MAXDEG = +(process.env.BCI_MAXDEG || 1e9);
console.log(divLine, 'families', want.join(','));
const t0 = Date.now();
const newStats = () => ({ chords: 0, rejected: 0, budgetSkip: 0, timeSkip: 0, degSkip: 0, groupT: 0, exhaustive: 0, sampled: 0, elements: 0, truncated: 0, regular: 0, chain: 0, notChain: 0, notAffineY: 0, uniform: 0, gElems: 0,
  tests: {}, fails: {}, maxOrder: '0', secs: 0 });
const ST = {}; for (const f of want) ST[f] = newStats();
const seen = new Set(); let printed = 0;
outer: for (let it = 0; it < CNT * 50 * want.length; it++) {
  const f = want[it % want.length], st = ST[f];
  if (Date.now() - t0 > TL) break;
  if (want.every((g) => ST[g].chords >= CNT)) break;
  if (st.chords >= CNT) continue;
  let A = [...new Set(C.fam[f]().map((x) => md(x, n)))].sort((a, b) => a - b);
  if (A.length < 3 || A.length > n - 3) { st.rejected++; continue; }
  if (2 * A.length > n) { const S = new Set(A); A = []; for (let x = 0; x < n; x++) if (!S.has(x)) A.push(x); }
  const m0 = A[0]; A = A.map((x) => x - m0); const key = A.join(',');
  if (seen.has(key)) { st.rejected++; continue; } seen.add(key);
  if (!aperiodic(A)) { st.rejected++; continue; }
  if (A.length > MAXDEG) { st.degSkip++; continue; }
  const tc = Date.now(); chordDeadline = Math.min(tc + GROUP_MS, t0 + TL + 30000);
  if (process.env.BCI_TRACE) console.log('START', f, A.length, JSON.stringify(A));
  const kc = classify(A);
  let G; try { G = autGroup(n, A); } catch (e) { if (e.message === 'time') st.timeSkip++; else st.budgetSkip++; console.log('SKIP', f, e.message, Math.round((Date.now() - tc) / 1000) + 's', 'size', A.length, 'N*', kc.NS.slice(2).map((x) => x.length).join('/')); continue; }
  st.chords++;
  if (BigInt(st.maxOrder) < G.order) st.maxOrder = String(G.order);
  if (G.order === BigInt(n)) { st.groupT++; st.secs += (Date.now() - tc) / 1000; continue; }
  const ASb = new Uint8Array(n); for (const x of A) ASb[x] = 1;
  const ctx = { A, ASb, partnerCache: new Map(), k: kc, l44: new Map() };
  const failsHere = {};
  const rec = (type, info) => {
    st.fails[type] = (st.fails[type] || 0) + 1;
    if (type === 'babai' && !failsHere.babai) console.log('BCIFAIL', f, info, '|G|=' + G.order, 'chord', JSON.stringify(A));
    if (!failsHere[type]) { failsHere[type] = 1; if (printed++ < 60) console.log('FAIL', type, f, info, '|G|=' + G.order, 'N*', kc.NS.slice(2).map((x) => x.length).join('/'), 'chord', JSON.stringify(A)); }
  };
  const L = G.levels, rest = L.slice(1); let sub = 1n; for (const l of rest) sub *= BigInt(l.length);
  chordDeadline = Math.min(tc + CHORD_MS, t0 + TL + 60000);
  const check = (kk) => { st.elements++; const c = new Int32Array(V); for (let x = 0; x < V; x++) c[x] = tt[kk[x]]; if (!regular(c)) return; st.regular++; analyse(c, ctx, st, rec); };
  if (sub <= BigInt(ENUM)) {
    st.exhaustive++;
    let stop = false;
    const dfs = (i, Pm) => { if (stop) return; if (i === rest.length) { if (Date.now() > chordDeadline) { stop = true; st.truncated++; return; } check(Pm); return; } for (const u of rest[i]) { if (stop) return; const h = new Int32Array(V); for (let x = 0; x < V; x++) h[x] = Pm[u[x]]; dfs(i + 1, h); } };
    dfs(0, ident());
  } else {
    st.sampled++;
    for (let t = 0; t < SAMPLES; t++) {
      if (Date.now() > chordDeadline) { st.truncated++; break; }
      let g = pick(rest[rest.length - 1]);
      for (let i = rest.length - 2; i >= 0; i--) { const u = pick(rest[i]); const h = new Int32Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
      check(g);
    }
  }
  for (let t = 0; t < GSAMP && Date.now() < chordDeadline; t++) {
    let g = pick(L[L.length - 1]);
    for (let i = L.length - 2; i >= 0; i--) { const u = pick(L[i]); const h = new Int32Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
    st.gElems++; lemma44(g, chain(g), ctx, st, rec, 'G');
  }
  st.secs += (Date.now() - tc) / 1000;
  console.log('PARTIAL ' + JSON.stringify({ n, seed, wall: Math.round((Date.now() - t0) / 1000), fams: ST }));
  if (Date.now() - t0 > TL) break outer;
}
for (const f of want) ST[f].secs = Math.round(ST[f].secs);
console.log('SUMMARY ' + JSON.stringify({ n, seed: +process.argv[6], wall: Math.round((Date.now() - t0) / 1000), fams: ST }));

function merge(files) {
  const fs = require('fs'); const tot = {}; let wall = 0;
  const add = (a, b) => { for (const [kk, v] of Object.entries(b)) { if (typeof v === 'number') a[kk] = (a[kk] || 0) + v; else if (typeof v === 'string') a[kk] = (BigInt(a[kk] || '0') < BigInt(v) ? v : a[kk] || '0'); else { a[kk] = a[kk] || {}; add(a[kk], v); } } };
  for (const f of files) { const lines = fs.readFileSync(f, 'utf8').split('\n'); let use = lines.filter((l) => l.startsWith('SUMMARY ')); if (!use.length) use = lines.filter((l) => l.startsWith('PARTIAL ')).slice(-1); for (const line of use) { const o = JSON.parse(line.slice(line.indexOf('{'))); wall = Math.max(wall, o.wall); for (const [kk, v] of Object.entries(o.fams)) { tot[kk] = tot[kk] || {}; add(tot[kk], v); } } }
  const all = {}; for (const v of Object.values(tot)) add(all, v);
  for (const [kk, v] of Object.entries(tot)) console.log(kk, JSON.stringify(v));
  console.log('TOTAL', JSON.stringify(all)); console.log('max wall', wall, 's');
}
