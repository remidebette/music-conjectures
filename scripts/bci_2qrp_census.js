// A census of structured aperiodic chords on n = 2qrp notes (q, r, p distinct odd primes), testing the
// case split of notes/problems/bci-210-proof.md read at general q, r, p, by computer (read-only:
// nothing here is used by a proof). It merges scripts/bci_210_census.js, scripts/bci_330_census.js
// (spiral rows, r | p − 1) and scripts/bci_462_census.js (order-q middle multipliers, q | r − 1, and
// the level-r untwisting), and adds rows tied along y by an x-multiplier of order q (q | p − 1).
// Coordinates: a note x is (d, s, w) = (x mod 2q, x mod r, x mod p), d = (ε, y) = (x mod 2, x mod q);
// p-fibres are the classes of x mod 2qr, rp-fibres of x mod 2q, classes of x mod 2. A row D ∈ Z_2q of
// a chord A is the table s ↦ A_{D,s} = {w : (D, s, w) ∈ A} (slices); N* = the non-constant rows,
// c = gcd(N* − N*, 2q) the number of r-components; half η = the rows D ≡ η (mod 2).
// For each chord: its case, its web group G (stabiliser chain), and
//   (1) the regular elements c' of the coset t·G_v, all of them when |G_v| <= ENUM, else SAMPLES,
//       each checked for
//   babai     its partner chord is an affine image of A (c' conjugate to T in G): a failure is a
//             BCI counterexample, printed with the whole chord;
//   and, when c' keeps the classes, rp-fibres and p-fibres:
//   twist     (section 8) translations u + α', v + β' on Z_2qr have α' = β';
//   sec6      (section 6) translations d + α, d + β on Z_2q have α = β;
//   regm      (when affine in y) y-multipliers m_0 m_1 = 1 on notes and on blocks;
//   mixed     (Lemma 5.2, 2qp form) a half η with m_ε ≠ m'_{ε+η} is constant;
//   mixed210  (Lemma 5.2, 210 form) m_0 = m'_0;
//   row       (Lemma 4.3) the row carried from a pair of rp-fibres is in the AGL(1,r) × AGL(1,p) orbit;
//   lambda    (fibre lemma) x-multipliers agree across every non-trivial slice (when x-affine);
//   mu        (Lemma 4.2) s-multipliers agree across every row of N* (when s- and x-affine);
//   L62       (Lemma 6.2) when c'^{2q} fixes the rp-fibres by s-translations j, j is equal across N*;
//   L44p      (Lemma 4.4') on Δ = c' t^{-1}: for pairs (f, f + D), D ∈ N*, with equal s-multipliers μ,
//             the s-shift θ depends only on (D, D'', μ), unless A_D has only non-trivial slices and
//             r | ord(λ_1/λ_2) (the spiral exception, counted as L44spiral, not a failure);
//   tele, classR  (section 7, the c ∈ {2, q, 2q} untwisting of notes/problems/bci-462-middle.md) for c'
//             acting on Z_2q by one generator on both sides and affine in s, replaced by the power
//             c'^k acting as t: the product of the s-multipliers over u < c is 1, and Φ_0 = t^{u'}
//             c'^{-u'} on Γ_u (every choice of representatives u' ≡ u mod c), or its (d, s)-part,
//             followed by an x-translation τ on each piece, is searched for a web automorphism;
//   m1, caseC, levelQ  (section 5 of notes/problems/bci-2qrp-proof.md, general q) m = 1 iff m' = 1; two NC
//             halves only with m = 1; else some Ψ = Δ, Δ^j (j ≡ 0 mod r, ≡ 1 mod o = lcm(ord m, ord m')) or
//             Δ_r = c'^r t^{-r} on M = note class 1 ∪ block class 1 + η', with its s- and/or x-part
//             dropped or not, the identity elsewhere, is a web automorphism (CLSMAX per chord);
//   (2) GSAMP uniform elements of G, each checked for L44p (tag G).
// Usage: node scripts/bci_2qrp_census.js Q R P FAMILIES COUNT SAMPLES SEED TIMELIMIT_S [ENUM] [GSAMP] [CLSMAX]
//   node scripts/bci_2qrp_census.js Q R P list         the families available for these primes
//   node scripts/bci_2qrp_census.js Q R P validate COUNT SEED   group orders against bci_web_aut.js
//   node scripts/bci_2qrp_census.js merge FILE...      adds up SUMMARY (or last PARTIAL) lines
// Environment: BCI_BUDGET (search nodes per chord, default 4e4), BCI_GROUP_S (seconds for the group,
// default 90), BCI_CHORD_S (seconds per chord in all, default 150), BCI_CHORDS (JSON list, family given).
'use strict';
const path = require('path');
if (process.argv[2] === 'merge') { merge(process.argv.slice(3)); process.exit(0); }

const Q = +process.argv[2], R = +process.argv[3], P = +process.argv[4];
const isPrime = (m) => { if (m < 2) return false; for (let d = 2; d * d <= m; d++) if (m % d === 0) return false; return true; };
if (![Q, R, P].every((x) => isPrime(x) && x > 2) || new Set([Q, R, P]).size < 3 || P > 50) throw new Error('Q R P: distinct odd primes, P <= 50');
const Z = 2 * Q, NF = Z * R, n = NF * P, V = 2 * n;
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const DIV = { qr: (R - 1) % Q === 0, qp: (P - 1) % Q === 0, rp: (P - 1) % R === 0 };
const { autGroup: autGroupRef, haar } = require(path.join(__dirname, 'bci_web_aut.js'));

// ---------- masks of P bits as plain numbers (P may exceed 31) ----------
const POW = []; for (let w = 0; w <= P; w++) POW.push(2 ** w);
const FULL = POW[P] - 1;
const bitsOf = (m) => { const b = []; for (let w = 0; m > 0; w++) { if (m % 2) { b.push(w); m -= 1; } m /= 2; } return b; };
const hasBit = (m, w) => Math.floor(m / POW[w]) % 2 === 1;
const aglMask = (m, c, e) => { let r = 0; for (const w of bitsOf(m)) r += POW[md(c * w + e, P)]; return r; };
const nt = (m) => m !== 0 && m !== FULL;

// ---------- the web group (as in bci_330_census.js; permutations as Int32Array) ----------
const RS = 1 << 15, R1 = new Int32Array(RS), R2 = new Int32Array(RS);
{ let h = 0x9e3779b9; for (let i = 0; i < RS; i++) { h = Math.imul(h ^ (h >>> 15), 0x85ebca6b) ^ i; R1[i] = h; h = Math.imul(h ^ (h >>> 13), 0xc2b2ae35) + i; R2[i] = h; } }
let chordDeadline = Infinity;
// g = { deg, adj } with adj a flat Int32Array (the neighbours of x are adj[x·deg ..]); colours Int32Array
const flatHaar = (nn, A) => { const k = A.length, adj = new Int32Array(2 * nn * k); for (let x = 0; x < nn; x++) for (let i = 0; i < k; i++) { const b = (x + A[i]) % nn; adj[x * k + i] = nn + b; adj[(nn + b) * k + i] = x; } return { deg: k, adj, V: 2 * nn }; };
function refineF(g, ca, cb) {
  const Vn = g.V, k = g.deg, adj = g.adj, W = 2 * Vn;
  const col = new Int32Array(W), h1 = new Int32Array(W), h2 = new Int32Array(W), idx = new Int32Array(W);
  let before = 0; { const S = new Uint8Array(W + 2); for (let x = 0; x < Vn; x++) if (!S[ca[x]]) { S[ca[x]] = 1; before++; } }
  for (;;) {
    for (let side = 0; side < 2; side++) { const c = side ? cb : ca, o = side * Vn; for (let x = 0; x < Vn; x++) { let s1 = 0, s2 = 0; const b = x * k; for (let i = 0; i < k; i++) { const cy = c[adj[b + i]] & (RS - 1); s1 = (s1 + R1[cy]) | 0; s2 = (s2 + Math.imul(R2[cy], R2[cy] | 1)) | 0; } col[o + x] = c[x]; h1[o + x] = s1; h2[o + x] = s2; idx[o + x] = o + x; } }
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
    const k = g.deg, adj = g.adj, mark = new Int32Array(Vn).fill(-1);
    for (let x = 0; x < Vn; x++) { for (let i = 0; i < k; i++) mark[f[adj[x * k + i]]] = x; const fx = f[x]; for (let i = 0; i < k; i++) if (mark[adj[fx * k + i]] !== x) return null; }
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

// ---------- coordinates ----------
let seed = 1;
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const pick = (a) => a[ri(a.length)];
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const ENC = []; for (let d = 0; d < Z; d++) { ENC.push([]); for (let s = 0; s < R; s++) ENC[d].push(new Array(P)); }
for (let x = 0; x < n; x++) ENC[x % Z][x % R][x % P] = x;
const DOF = [[], []]; for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) { let d = 0; while (d % 2 !== e || d % Q !== y) d++; DOF[e].push(d); }
const UF = []; for (let d = 0; d < Z; d++) { UF.push([]); for (let s = 0; s < R; s++) UF[d].push(ENC[d][s][0] % NF); }
const unitOf = (uz, ur, up) => { for (const u of units) if (u % Z === md(uz, Z) && u % R === md(ur, R) && u % P === md(up, P)) return u; throw new Error('unit'); };
const orderDiv = (m, e) => { const L = []; for (let a = 1; a < m; a++) if (e % ordMod(a, m) === 0) L.push(a); return L; };
const LAMR = []; for (let a = 2; a < P; a++) if (ordMod(a, P) === R) LAMR.push(a); // spiral along s (r | p − 1)
const LAMQ = []; for (let a = 2; a < P; a++) if (ordMod(a, P) === Q) LAMQ.push(a); // tie along y (q | p − 1)
const MUQ = []; for (let a = 2; a < R; a++) if (ordMod(a, R) === Q) MUQ.push(a); // middle multipliers (q | r − 1)
const NONSQ = []; for (let a = 1; a < P; a++) { let sq = false; for (let b = 1; b < P; b++) if ((b * b) % P === a) sq = true; if (!sq) NONSQ.push(a); }
const closeGrp = (gens, m) => { const S = new Set([1]); const q = [1]; for (let i = 0; i < q.length; i++) for (const g of gens) { const y = (q[i] * g) % m; if (!S.has(y)) { S.add(y); q.push(y); } } return [...S]; };
const DILG = []; { const done = new Set(); for (let g = 2; g < R; g++) { const S = closeGrp([g], R).sort((a, b) => a - b); const k = S.join(); if (!done.has(k)) { done.add(k); DILG.push(S); } } }

// ---------- chords as tables: M[D][s] is the slice A_{D,s} as a P-bit mask ----------
const fromTable = (M) => { const A = []; for (let D = 0; D < Z; D++) for (let s = 0; s < R; s++) for (const w of bitsOf(M[D][s])) A.push(ENC[D][s][w]); return A; };
const toTable = (A) => { const M = []; for (let D = 0; D < Z; D++) M.push(new Array(R).fill(0)); for (const x of A) M[x % Z][x % R] += POW[x % P]; return M; };
function randNT() { for (;;) { const rho = 0.15 + 0.7 * rnd(); let m = 0; for (let w = 0; w < P; w++) if (rnd() < rho) m += POW[w]; if (nt(m)) return m; } }
function makePool() { const a = randNT(), b = randNT(); return [0, FULL, a, b, aglMask(a, 1, 1 + ri(P - 1)), aglMask(a, 2 + ri(P - 2), ri(P))]; }
const nontriv = (pool) => pool.filter(nt);
const constRow = (m) => new Array(R).fill(m);
const isConst = (r) => r.every((m) => m === r[0]);
const hasNT = (r) => r.some(nt);
const hasTriv = (r) => r.some((m) => !nt(m));
const dilOrbit = (o, grp) => { if (o === 0) return 0; let best = o; for (const g of grp) best = Math.min(best, md(g * o, R)); return best; };
const mapRow = (r, aS, bS, aX, bX) => { const q = new Array(R); for (let s = 0; s < R; s++) q[md(aS * s + bS, R)] = aglMask(r[s], aX, bX); return q; };
const powm = (a, k, m) => { let r = 1; for (let i = 0; i < k; i++) r = (r * a) % m; return r; };
const spiralMask = (m, l, z, j) => { const c = powm(l, md(j, P - 1), P); return aglMask(m, c, md(z - c * z, P)); }; // f^j, f(w) = l(w − z) + z
function spiralRow(l, X, z, k, off) { const r = new Array(R); for (let s = 0; s < R; s++) r[md(s + off, R)] = spiralMask(X, l, z, k * s); return r; }
const lam = () => (LAMR.length ? pick(LAMR) : 2 + ri(P - 2));
function randSpiral(l) { for (let t = 0; ; t++) { const r = spiralRow(l === undefined ? lam() : l, randNT(), ri(P), 1 + ri(R - 1), ri(R)); if (!isConst(r) || t > 20) return r; } }
function rowOfKind(kind, pool) {
  const Pn = nontriv(pool);
  if (kind === 'E') return constRow(0);
  if (kind === 'F') return constRow(FULL);
  if (kind === 'X') return constRow(pick(Pn));
  if (kind === 'S') { for (;;) { const r = []; for (let s = 0; s < R; s++) r.push(rnd() < 0.5 ? 0 : FULL); if (!isConst(r)) return r; } }
  if (kind === 'R' && LAMR.length) return randSpiral();
  for (;;) { // 'N': reflection-symmetric, dilation-symmetric, one special layer, or generic
    const ty = ri(4), c = ri(R), r = new Array(R), pk = () => pick(pool);
    if (ty === 0) { for (let s = 0; s < R; s++) { const t = md(c - s, R); r[s] = r[t] !== undefined ? r[t] : pk(); } }
    else if (ty === 3) { const grp = pick(DILG), val = new Map(); for (let s = 0; s < R; s++) { const k = dilOrbit(md(s - c, R), grp); if (!val.has(k)) val.set(k, pk()); r[s] = val.get(k); } }
    else if (ty === 1) { const a = pk(), b = pk(); for (let s = 0; s < R; s++) r[s] = s === c ? a : b; }
    else for (let s = 0; s < R; s++) r[s] = pk();
    if (!isConst(r) && hasNT(r)) return r;
  }
}
function symmetrize(A, gens) { const S = new Set(A.map((x) => md(x, n))); const q = [...S]; for (let i = 0; i < q.length; i++) for (const u of gens) { const y = (u * q[i]) % n; if (!S.has(y)) { S.add(y); q.push(y); } } return [...S]; }
const otherHalfNotConst = (M, eta) => new Set(DOF[1 - eta].map((D) => M[D].join(','))).size > 1;

// ---------- families ----------
const fam = {};
fam.random = () => { const A = new Set([0]); const k = 10 + ri(Math.floor(n / 3)); while (A.size < k) A.add(ri(n)); return [...A]; };
fam.nested = () => { const pool = makePool(), M = []; for (let d = 0; d < Z; d++) { M.push([]); for (let s = 0; s < R; s++) M[d].push(pool[ri(4)]); } return fromTable(M); };
fam.symc = () => { // rows symmetric about the common centre s = 0 under one dilation group
  const pool = makePool(), M = [], gen = rnd() < 0.5 ? ri(Z) : -1, grp = pick(DILG);
  for (let d = 0; d < Z; d++) {
    const ty = d === gen ? 3 : ri(3), f = new Array(R), pk = () => pick(pool);
    if (ty === 0) f.fill(pk()); else if (ty === 1) { const val = new Map(); for (let s = 0; s < R; s++) { const k = dilOrbit(s, grp); if (!val.has(k)) val.set(k, pk()); f[s] = val.get(k); } }
    else if (ty === 2) { const a = pk(), b = pk(); for (let s = 0; s < R; s++) f[s] = s === 0 ? a : b; } else for (let s = 0; s < R; s++) f[s] = pk();
    M.push(f);
  }
  return fromTable(M);
};
const CDIV = [1, 2, Q, Z];
function nsFor(c) { // rows D0 + ... with gcd of differences c
  const D0 = ri(Z); let Ns;
  if (c === Z) Ns = [D0];
  else if (c === Q) Ns = [D0, D0 + Q];
  else if (c === 2) { Ns = [D0, D0 + 2]; for (let k = 4; k < Z; k += 2) if (rnd() < 0.3) Ns.push(D0 + k); }
  else { const odd = []; for (let k = 1; k < Z; k++) if (gcd(k, Z) === 1) odd.push(k); Ns = [D0, D0 + pick(odd)]; for (let k = 0; k < Z; k++) if (rnd() < 0.3) Ns.push(D0 + k); }
  return { D0, NS: new Set(Ns.map((D) => md(D, Z))) };
}
function famC(c, spiral) {
  return () => {
    const pool = makePool(), { NS } = nsFor(c), M = [], l = lam();
    for (let D = 0; D < Z; D++) M.push(NS.has(D) ? (spiral && rnd() < 0.8 ? (rnd() < 0.6 ? randSpiral(l) : randSpiral()) : rowOfKind(rnd() < 0.75 ? 'N' : 'S', pool)) : rowOfKind(pick(['E', 'F', 'X', 'X']), pool));
    return fromTable(M);
  };
}
fam.c1 = famC(1); fam.c2 = famC(2); fam.cq = famC(Q); fam.c2q = famC(Z);
fam.gapA = () => { // wreath type: A = (B × Z_p) ∪ (A ∩ V), V the layer s = s0
  const pool = makePool(), s0 = ri(R), pf = 0.15 + 0.5 * rnd(), M = [];
  for (let D = 0; D < Z; D++) { const r = []; for (let s = 0; s < R; s++) r.push(s === s0 ? (rnd() < 0.7 ? pick(nontriv(pool)) : pool[ri(2)]) : rnd() < pf ? FULL : 0); M.push(r); }
  return fromTable(M);
};
fam.six = () => { // c = 2q, B non-empty; often symmetrized by a multiplier with a non-square x-part
  const pool = makePool(), D0 = ri(Z), Bd = md(D0 + 1 + ri(Z - 1), Z), M = [];
  for (let D = 0; D < Z; D++) M.push(D === D0 ? rowOfKind(LAMR.length && rnd() < 0.5 ? 'R' : 'N', pool) : D === Bd ? rowOfKind('X', pool) : rowOfKind(pick(['E', 'F', 'X']), pool));
  let A = fromTable(M);
  if (rnd() < 0.7) A = symmetrize(A, [unitOf(1, 1 + ri(R - 1), pick(NONSQ))]);
  return A;
};
fam.mixed = () => { // one half constant (rows equal), the other not
  const pool = makePool(), eta = ri(2), ks = ['E', 'F', 'X', 'S', 'N', 'N'].concat(LAMR.length ? ['R'] : []), Y = rowOfKind(pick(ks), pool), M = [];
  for (let t = 0; t < 50; t++) { for (let D = 0; D < Z; D++) M[D] = D % 2 === eta ? Y : rowOfKind(pick(ks), pool); if (otherHalfNotConst(M, eta)) break; }
  return fromTable(M);
};
fam.kindper = () => { // A_{D+k} = Φ(A_D), Φ ∈ AGL(1,r) × AGL(1,p) of order dividing 2q/k
  const pool = makePool(), k = pick([1, 2, Q]), e = Z / k;
  const aS = rnd() < 0.6 ? pick(orderDiv(R, e)) : 1, bS = aS === 1 ? 0 : ri(R), aX = rnd() < 0.7 ? pick(orderDiv(P, e)) : 1, bX = aX === 1 ? 0 : ri(P);
  const ks = ['E', 'F', 'X', 'S', 'N', 'N'].concat(LAMR.length ? ['R'] : []), M = [];
  for (let D = 0; D < k; D++) M[D] = rowOfKind(pick(ks), pool);
  for (let D = k; D < Z; D++) M[D] = mapRow(M[D - k], aS, bS, aX, bX);
  return fromTable(M);
};
fam.orbit = () => { const gens = []; for (let i = 0; i < 1 + ri(2); i++) gens.push(pick(units)); const A = []; for (let i = 0; i < 1 + ri(6); i++) A.push(ri(n)); return symmetrize(A, gens); };
// spiral rows (r | p − 1): A_{D,s} = f^{ks}(X), f(w) = λ(w − z) + z, λ of order r mod p
if (DIV.rp) {
  fam.sp1 = famC(1, true); fam.sp2 = famC(2, true); fam.spq = famC(Q, true); fam.sp2q = famC(Z, true);
  fam.gapAmul = () => { // Gap A with layer slices kept by w ↦ λ(w − z) + z: unions of <λ>-orbits about z
    const s0 = ri(R), pf = 0.15 + 0.5 * rnd(), M = [], z0 = ri(P), sameZ = rnd() < 0.5, H = closeGrp([LAMR[0]], P), cos = new Map();
    for (let y = 1; y < P; y++) { if (cos.has(y)) continue; const id = cos.size ? Math.max(...cos.values()) + 1 : 1; for (const h of H) cos.set((y * h) % P, id); }
    const nc = Math.max(...cos.values()) + 1;
    const orbitMask = (z, pickO) => { let m = 0; for (let w = 0; w < P; w++) { const y = md(w - z, P); const o = y === 0 ? 0 : cos.get(y); if (pickO[o]) m += POW[w]; } return m; };
    for (let D = 0; D < Z; D++) { const r = []; for (let s = 0; s < R; s++) { if (s === s0 && rnd() < 0.8) { const po = []; for (let o = 0; o < nc; o++) po.push(rnd() < 0.5); r.push(orbitMask(sameZ ? z0 : ri(P), po)); } else r.push(s === s0 ? pick([0, FULL]) : rnd() < pf ? FULL : 0); } M.push(r); }
    return fromTable(M);
  };
  fam.spmixed = () => { const l = lam(), eta = ri(2), Y = randSpiral(l), M = [], pool = makePool(); for (let t = 0; t < 50; t++) { for (let D = 0; D < Z; D++) M[D] = D % 2 === eta ? Y : (rnd() < 0.6 ? randSpiral(l) : rowOfKind(pick(['E', 'F', 'X', 'N']), pool)); if (otherHalfNotConst(M, eta)) break; } return fromTable(M); };
  fam.spB = () => { // the constant half has rows S_0 × Z_p, the other half spirals of one λ
    const l = lam(), eta = ri(2), Y = rowOfKind('S', makePool()), M = [], z = ri(P), sameZ = rnd() < 0.6;
    for (let t = 0; t < 50; t++) { for (let D = 0; D < Z; D++) M[D] = D % 2 === eta ? Y : (rnd() < 0.75 ? spiralRow(l, randNT(), sameZ ? z : ri(P), 1 + ri(R - 1), ri(R)) : rowOfKind(pick(['E', 'F', 'X']), makePool())); if (otherHalfNotConst(M, eta)) break; }
    return rnd() < 0.3 ? symmetrize(fromTable(M), [unitOf(1, 1, l)]) : fromTable(M);
  };
  fam.spBsym = () => { // spB with the other half symmetric under y ↦ −y (up to a spiral step)
    const l = lam(), eta = ri(2), etp = 1 - eta, Y = rowOfKind('S', makePool()), z = ri(P), M = new Array(Z);
    for (let D = 0; D < Z; D++) if (D % 2 === eta) M[D] = Y;
    M[DOF[etp][0]] = rnd() < 0.8 ? spiralRow(l, randNT(), z, 1 + ri(R - 1), ri(R)) : rowOfKind(pick(['E', 'F', 'X']), makePool());
    for (let y = 1; 2 * y < Q; y++) { const R1r = spiralRow(l, randNT(), rnd() < 0.6 ? z : ri(P), 1 + ri(R - 1), ri(R)); M[DOF[etp][y]] = R1r; M[DOF[etp][Q - y]] = rnd() < 0.6 ? R1r : mapRow(R1r, 1, ri(R), l, md(z - l * z, P)); }
    return fromTable(M);
  };
  fam.spall = () => { const l = lam(), z = ri(P), k = 1 + ri(R - 1), sameZ = rnd() < 0.6, sameK = rnd() < 0.6, M = []; for (let D = 0; D < Z; D++) M.push(spiralRow(l, rnd() < 0.15 ? pick([0, FULL]) : randNT(), sameZ ? z : ri(P), sameK ? k : 1 + ri(R - 1), ri(R))); return fromTable(M); };
  fam.sptie = () => { const l = lam(), M = [randSpiral(l)], aS = pick([1, 1].concat(orderDiv(R, R - 1))), bS = ri(R), aX = rnd() < 0.6 ? 1 + ri(P - 1) : l, bX = ri(P), step = pick([1, 2, Q]); for (let D = 1; D < Z; D++) M[D] = D % step === 0 ? mapRow(M[D - step], aS, bS, aX, bX) : (rnd() < 0.5 ? randSpiral(l) : rowOfKind(pick(['E', 'F', 'X']), makePool())); return fromTable(M); };
  fam.spsym = () => { const base = pick(['sp1', 'sp2', 'spq', 'sp2q', 'spall', 'spmixed', 'sptie']); const ord = []; for (let a = 1; a < P; a++) if (ordMod(a, P) % R === 0) ord.push(a); return symmetrize(fam[base](), [unitOf(pick([1, Z - 1]), 1 + ri(R - 1), pick(ord))]); };
}
// rows of a class tied along y by Φ = (s ↦ a(s − c) + c, w ↦ λ(w − z) + z), a, λ of order 1 or q
function famY(mode) {
  return () => {
    const M = new Array(Z), pool = makePool();
    for (let e = 0; e < 2; e++) {
      if (e === 1 && rnd() < 0.3) { for (let y = 0; y < Q; y++) M[DOF[1][y]] = rowOfKind(pick(['E', 'F', 'X', 'N', 'S']), pool); continue; }
      const aS = mode === 'mid' ? pick(MUQ) : DIV.qr && rnd() < 0.3 ? pick(MUQ) : 1, cS = ri(R), bS = md(cS - aS * cS, R);
      const aX = mode === 'sp' ? pick(LAMQ) : DIV.qp && rnd() < 0.3 ? pick(LAMQ) : 1, z = ri(P), bX = md(z - aX * z, P);
      let row = rowOfKind(pick(mode === 'sp' ? ['X', 'X', 'N', 'N', 'S'] : ['N', 'N', 'N', 'X']), pool);
      for (let y = 0; y < Q; y++) { M[DOF[e][y]] = row; row = mapRow(row, aS, bS, aX, bX); }
    }
    return fromTable(M);
  };
}
if (DIV.qp) fam.ysp = famY('sp');
if (DIV.qr) {
  fam.ymid = famY('mid');
  // chords carrying (d, s, x) ↦ (d + 1, μ_{d mod c} s + σ_d, x + 1), ∏ μ_u = 1, some ratio of order q
  const H2Q = orderDiv(R, Z);
  const muVec = (c) => { for (let t = 0; ; t++) { const mu = []; let pr = 1; for (let u = 0; u < c - 1; u++) { mu.push(pick(H2Q)); pr = (pr * mu[u]) % R; } mu.push(inv(pr, R)); let r = 1, ok = false; for (let u = 0; u < c; u++) { if (ordMod(r, R) % Q === 0) ok = true; r = (r * mu[u]) % R; } if (ok || t > 30) return mu; } };
  const invRow = (grp, pool, triv) => { for (;;) { const val = new Map(), r = new Array(R); for (let s = 0; s < R; s++) { const k = dilOrbit(s, grp); if (!val.has(k)) val.set(k, triv ? pick([0, FULL]) : pick(pool)); r[s] = val.get(k); } if (!isConst(r) && (triv || hasNT(r))) return r; } };
  const famMu = (c) => () => {
    const pool = makePool(), D0 = ri(Z), grp = closeGrp(muVec(c), R), M = [];
    for (let D = 0; D < Z; D++) {
      if (md(D - D0, c) === 0) M.push(D === D0 || rnd() < 0.85 ? invRow(grp, pool, false) : rowOfKind(pick(['E', 'F', 'X']), pool));
      else M.push(rowOfKind(pick(['E', 'F', 'X', 'X', 'X']), pool));
    }
    let A = fromTable(M);
    if (rnd() < 0.3) A = symmetrize(A, [pick(units)]);
    return A;
  };
  fam.mu2 = famMu(2); fam.muq = famMu(Q); fam.mu2q = famMu(Z);
  fam.muqb = () => { // c = q with q ∉ π(H_p): D0 non-trivial, D0 + q trivial slices only, B-rows of the parity of D0
    const pool = makePool(), D0 = ri(Z), grp = closeGrp(muVec(Q), R), M = new Array(Z);
    M[D0] = invRow(grp, pool, false); M[md(D0 + Q, Z)] = invRow(grp, pool, true);
    for (let k = 1; k < Z; k++) if (k !== Q) M[md(D0 + k, Z)] = k % 2 === 0 ? rowOfKind(rnd() < 0.8 ? 'X' : pick(['E', 'F']), pool) : rowOfKind(pick(['E', 'F']), pool);
    return fromTable(M);
  };
}
fam.symm = () => { const bases = ['c1', 'c2', 'cq', 'c2q', 'gapA', 'mixed', 'kindper', 'six'].concat(DIV.rp ? ['sp1', 'spall'] : [], DIV.qp ? ['ysp'] : [], DIV.qr ? ['muq', 'ymid'] : []); return symmetrize(fam[pick(bases)](), [pick(units)]); };
// aimed at level q: a structured chord closed under x ↦ ux, u ≡ m (mod q) with m ≠ 1, u ≡ 1 (mod 2rp), so
// that regular elements with y-multiplier m ≠ 1 occur (cases (a), (b) of section 5)
fam.ymul = () => { const bases = ['mixed', 'mixed', 'gapA', 'c1', 'kindper', 'nested'].concat(DIV.rp ? ['spB', 'spmixed'] : []); const m = 2 + ri(Q - 2); return symmetrize(fam[pick(bases)](), [unitOf(DOF[1][m], 1, 1)]); };
fam.given = () => { const L = JSON.parse(process.env.BCI_CHORDS); return L[(fam.given.i = ((fam.given.i ?? -1) + 1)) % L.length]; };
const FAMS = Object.keys(fam).filter((f) => f !== 'given' || process.env.BCI_CHORDS);
const divLine = `n=${n}=2·${Q}·${R}·${P}  q|r-1:${DIV.qr} q|p-1:${DIV.qp} r|p-1:${DIV.rp}`;
if (process.argv[5] === 'list') { console.log(divLine); console.log(FAMS.join(' ')); process.exit(0); }
if (process.argv[5] === 'validate') {
  let ok = 0, bad = 0; seed = +(process.argv[7] || 1);
  for (let i = 0; i < +process.argv[6]; i++) {
    const f = FAMS[i % FAMS.length]; const A = [...new Set(fam[f]().map((x) => md(x, n)))];
    let a, b; const t1 = Date.now(); try { a = autGroup(n, A).order; } catch (e) { a = 'budget'; } const t2 = Date.now();
    try { b = autGroupRef(n, A).order; } catch (e) { b = 'budget'; } const t3 = Date.now();
    if (String(a) === String(b)) ok++; else { bad++; console.log('MISMATCH', f, String(a), String(b), JSON.stringify(A)); }
    console.log(f, String(a), String(b), (t2 - t1) + 'ms', (t3 - t2) + 'ms');
  }
  console.log({ ok, bad }); process.exit(0);
}

// ---------- classification ----------
function rowsEquiv(r1, r2) { // is r2 = Φ(r1) for some Φ ∈ AGL(1,r) × AGL(1,p)?
  const pc1 = r1.map((m) => bitsOf(m).length), pc2 = r2.map((m) => bitsOf(m).length);
  if (pc1.slice().sort((a, b) => a - b).join() !== pc2.slice().sort((a, b) => a - b).join()) return false;
  const s0 = r1.findIndex(nt), B0 = s0 >= 0 ? bitsOf(r1[s0]) : null;
  for (let a = 1; a < R; a++) for (let b = 0; b < R; b++) {
    let ok = true; for (let s = 0; s < R && ok; s++) { const t = r2[(a * s + b) % R]; if (pc1[s] !== pc2[(a * s + b) % R] || (!nt(r1[s]) && r1[s] !== t)) ok = false; }
    if (!ok) continue;
    if (s0 < 0) return true;
    const m2 = r2[(a * s0 + b) % R];
    for (let cx = 1; cx < P; cx++) for (let e = 0; e < P; e++) {
      if (!B0.every((w) => hasBit(m2, (cx * w + e) % P))) continue;
      let all = true; for (let s = 0; s < R && all; s++) if (nt(r1[s]) && aglMask(r1[s], cx, e) !== r2[(a * s + b) % R]) all = false;
      if (all) return true;
    }
  }
  return false;
}
function spiralSym(r) { // a symmetry (s ↦ s + δ, w ↦ c w + e) with δ ≠ 0 and c ≠ 1
  const s0 = r.findIndex(nt); if (s0 < 0) return false; const B0 = bitsOf(r[s0]);
  for (let dl = 1; dl < R; dl++) { const m2 = r[(s0 + dl) % R]; if (!nt(m2)) continue; for (let c = 2; c < P; c++) for (let e = 0; e < P; e++) { if (!B0.every((w) => hasBit(m2, (c * w + e) % P))) continue; let ok = true; for (let s = 0; s < R && ok; s++) if (aglMask(r[s], c, e) !== r[(s + dl) % R]) ok = false; if (ok) return true; } }
  return false;
}
function minPeriod(pat) { for (let k = 1; k <= Z; k++) { if (Z % k) continue; let ok = true; for (let D = 0; D < Z; D++) if (pat[(D + k) % Z] !== pat[D]) ok = false; if (ok) return k; } }
function classify(A) {
  const M = toTable(A), Ns = [];
  for (let D = 0; D < Z; D++) if (!isConst(M[D])) Ns.push(D);
  let g = Z; for (const D of Ns) g = gcd(g, D - Ns[0]); const c = Ns.length ? g : 0;
  const pos = []; for (let D = 0; D < Z; D++) for (let s = 0; s < R; s++) if (nt(M[D][s])) pos.push(UF[D][s]);
  let gp = NF; for (const u of pos) gp = gcd(gp, u - pos[0]);
  const gapA = pos.length > 0 && gp % R === 0;
  const NS = new Set(Ns), spiralRows = DIV.rp ? Ns.filter((D) => spiralSym(M[D])) : [];
  const kinds = M.map((r, D) => NS.has(D) ? (spiralRows.includes(D) ? 'R' : hasNT(r) ? 'N' : 'S') : r[0] === 0 ? 'E' : r[0] === FULL ? 'F' : 'X');
  const Brows = c ? M.map((r, D) => D).filter((D) => md(D - Ns[0], c) !== 0 && hasNT(M[D])) : [];
  const half = [0, 1].map((eta) => { const rs = DOF[eta].map((D) => M[D]); const cst = rs.every((r) => r.join() === rs[0].join()); return !cst ? 'NC' : rs[0].every((m) => m === rs[0][0] && !nt(m)) ? 'CT' : 'CN'; });
  const cls = new Array(Z); let nc = 0; for (let D = 0; D < Z; D++) { cls[D] = -1; for (let E = 0; E < D && cls[D] < 0; E++) if (cls[E] === E && rowsEquiv(M[E], M[D])) cls[D] = E; if (cls[D] < 0) { cls[D] = D; nc++; } }
  return { M, Ns, c, gp, gapA, kinds: kinds.join(''), kindPer: minPeriod(kinds), cls, orbPer: minPeriod(cls.map(String)), spiral: spiralRows.length, B: Brows.length > 0, half: half.join('/'), pos };
}
const caseKey = (k) => `c=${k.c} gapA=${k.gapA ? 1 : 0} B=${k.B ? 1 : 0}` + (DIV.rp ? ` spiral=${k.spiral ? 1 : 0}` : '');
function aperiodic(A) { const S = new Set(A); for (const p of [n / 2, n / Q, n / R, n / P]) if (A.every((a) => S.has((a + p) % n))) return false; return true; }

// ---------- maps ----------
const tt = new Int32Array(V); for (let x = 0; x < n; x++) { tt[x] = (x + 1) % n; tt[n + x] = n + (x + 1) % n; }
const ttInv = new Int32Array(V); for (let x = 0; x < n; x++) { ttInv[x] = (x + n - 1) % n; ttInv[n + x] = n + (x + n - 1) % n; }
const compose = (a, b) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; }; // a ∘ b
const inverse = (a) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[a[x]] = x; return r; };
const ident = () => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = x; return r; };
function power(c, k) { let r = ident(), b = c; while (k > 0) { if (k & 1) r = compose(b, r); k >>= 1; if (k) b = compose(b, b); } return r; }
const tpow = (k) => { const r = new Int32Array(V); for (let x = 0; x < n; x++) { r[x] = md(x + k, n); r[n + x] = n + md(x + k, n); } return r; };
function regular(c) { let x = 0, k = 0; do { x = c[x]; k++; } while (x !== 0 && k <= n); if (k !== n) return false; x = n; k = 0; do { x = c[x]; k++; } while (x !== n && k <= n); return k === n; }
function induced(c, m) {
  const fn = new Array(m).fill(-1), fb = new Array(m).fill(-1);
  for (let x = 0; x < n; x++) {
    if (c[x] >= n) return null;
    const a = x % m, b = c[x] % m, e = (c[n + x] - n) % m;
    if (fn[a] < 0) fn[a] = b; else if (fn[a] !== b) return null;
    if (fb[a] < 0) fb[a] = e; else if (fb[a] !== e) return null;
  }
  return { fn, fb };
}
const transl = (f, m) => { const a = md(f[0], m); for (let u = 0; u < m; u++) if (f[u] !== md(u + a, m)) return null; return a; };
function affine(pairs, m) { const f = new Map(pairs); const g0 = f.get(0), mu = md(f.get(1) - g0, m); for (const [u, v] of pairs) if (v !== md(mu * u + g0, m)) return null; return [mu, g0]; }
function affData(c) { // s-maps on rp-fibres, x-maps on p-fibres of a fibre-keeping map
  const iZ = induced(c, Z), iF = iZ && induced(c, NF); if (!iZ || !iF) return null;
  const sN = [], sB = [];
  for (let d = 0; d < Z; d++) for (const [arr, side] of [[sN, 0], [sB, 1]]) {
    const pr = []; for (let ss = 0; ss < R; ss++) { const u = UF[d][ss]; pr.push([ss, (side ? iF.fb[u] : iF.fn[u]) % R]); }
    const af = affine(pr, R); if (!af) return { iZ, iF, sAff: false }; arr[d] = af;
  }
  const xN = new Array(NF), xB = new Array(NF);
  for (let F = 0; F < NF; F++) for (const [arr, off] of [[xN, 0], [xB, n]]) {
    const pr = []; for (let w = 0; w < P; w++) { const x = ENC[F % Z][F % R][w]; pr.push([w, (c[off + x] - off) % P]); }
    const af = affine(pr, P); if (!af) return { iZ, iF, sAff: true, sN, sB, xAff: false }; arr[F] = af;
  }
  return { iZ, iF, sAff: true, sN, sB, xAff: true, xN, xB };
}
// y-maps per class: (ε, y) ↦ (1 − ε, m_ε y + a_ε), or null if not affine in y
const yaff = (f) => { const out = []; for (let e = 0; e < 2; e++) { const img = []; for (let y = 0; y < Q; y++) { const F = f[DOF[e][y]]; if (F % 2 !== 1 - e) return null; img.push(F % Q); } const a = img[0], m = md(img[1] - a, Q); for (let y = 0; y < Q; y++) if (img[y] !== md(m * y + a, Q)) return null; out.push(m); } return out; };

// Lemma 4.4' on one automorphism, accumulated in ctx.l44: key (D, D'', μ) -> θ
function lemma44(c, ctx, st, rec, tag) {
  const a = affData(c); if (!a || !a.sAff || !a.xAff) return;
  st['t_L44' + tag]++;
  const k = ctx.k;
  for (const D of k.Ns) for (let d = 0; d < Z; d++) {
    const b = (d + D) % Z, [mu, a0] = a.sN[d], [mu2, a1] = a.sB[b];
    if (mu !== mu2) continue; // Lemma 4.2 is tested separately
    const D2 = md(a.iZ.fb[b] - a.iZ.fn[d], Z), th = md(a1 - a0, R), key = D + ',' + D2 + ',' + mu;
    const lams = new Set(); for (let s = 0; s < R; s++) { lams.add(a.xN[UF[d][s]][0]); lams.add(a.xB[UF[b][s]][0]); }
    const prev = ctx.l44.get(key);
    if (prev === undefined) ctx.l44.set(key, { th, lams: [...lams] });
    else if (prev.th !== th) {
      const ratios = new Set(); for (const l1 of lams) for (const l2 of prev.lams) ratios.add(ordMod((l1 * inv(l2, P)) % P, P));
      const sp = [...ratios].some((o) => o % R === 0), triv = hasTriv(k.M[D]);
      if (sp && !triv) st.L44spiral++;
      else rec('L44p', `${tag} D=${D} D''=${D2} μ=${mu} θ=${prev.th}/${th} λ=${prev.lams}/${[...lams]} ratio-orders=${[...ratios]} trivialSlice=${triv}`);
    }
  }
}

// section 7: Φ_0 = t^{u'} c'^{-u'} on Γ_u with an x-translation τ per piece, over representatives u'
const XT = []; { const iv = inv(NF % P, P); for (let tau = 0; tau < P; tau++) XT.push(NF * ((tau * iv) % P)); }
function classR(c1, ctx, st, rec, xAff) {
  const k = ctx.k, c = k.c, D0 = k.Ns[0];
  if (!(c === 2 || c === Q || c === Z)) return;
  const a1 = affData(c1); if (!a1 || !a1.sAff) return;
  const mu = []; for (let u = 0; u < c; u++) mu.push(a1.sN[u][0]);
  let prod = 1; for (const m of mu) prod = (prod * m) % R;
  st.t_tele++; if (prod !== 1) rec('tele', `mu=${mu}`);
  const ratios = []; let r = 1; for (let u = 0; u < c; u++) { ratios.push(r); r = (r * mu[u]) % R; }
  const oq = ratios.some((x) => ordMod(x, R) % Q === 0) ? 'oq' : 'other';
  const key = `c=${c} ${oq}`; const cs = st.classR[key] = st.classR[key] || { tested: 0, plain: 0, reps: 0, tau: 0, ds: 0, fail: 0, failXaff: 0 };
  if (ctx.clsDone >= ctx.CLSMAX || Date.now() > chordDeadline) return; ctx.clsDone++;
  cs.tested++;
  const ci = inverse(c1), Pw = [ident()]; for (let i = 1; i < Z; i++) Pw.push(compose(ci, Pw[i - 1])); // Pw[i] = c'^{-i}
  const comp = new Int32Array(V); for (let x = 0; x < n; x++) { comp[x] = md(x % Z, c); comp[n + x] = md(x % Z - D0, c); }
  const g6 = k.pos.length ? gcd(k.gp, Z) : 1, v0 = k.pos.length ? k.pos[0] % Z : 0, NPc = c * g6;
  const pc = new Int32Array(V); for (let x = 0; x < n; x++) { pc[x] = comp[x] * g6 + md(x % Z, g6); pc[n + x] = comp[n + x] * g6 + md(x % Z - v0, g6); }
  const AS = ctx.ASb, Al = ctx.A;
  const repChoices = [], per = Z / c;
  const rec2 = (u, cur) => { if (u === c) { repChoices.push(cur.slice()); return; } for (let j = 0; j < per; j++) { cur.push(u + c * j); rec2(u + 1, cur); cur.pop(); } };
  rec2(0, []);
  let best = null;
  for (const [reps, dsOnly] of repChoices.map((x) => [x, false]).concat(repChoices.map((x) => [x, true]))) {
    if (dsOnly && best) break;
    if (Date.now() > chordDeadline) break;
    const phi = new Int32Array(V);
    for (let x = 0; x < V; x++) { const up = reps[comp[x]]; const y = Pw[up][x]; phi[x] = y < n ? md(y + up, n) : n + md(y - n + up, n); }
    if (dsOnly) for (let x = 0; x < V; x++) { const side = x < n ? 0 : n, y = phi[x] - side, xx = x - side; phi[x] = side + ENC[y % Z][y % R][xx % P]; }
    let fixes = true; for (let x = 0; x < V && fixes; x++) { if ((x < n) !== (phi[x] < n)) fixes = false; else if ((phi[x] % n) % Z !== (x % n) % Z) fixes = false; }
    if (!fixes) { rec('phiFibre', `reps=${reps}`); continue; }
    const allow = new Uint8Array(NPc * NPc * P).fill(1), alive = new Int32Array(NPc * NPc).fill(P);
    let dead = false;
    for (let y = 0; y < n && !dead; y++) for (const a of Al) {
      const z = n + (y + a) % n, pr = pc[y] * NPc + pc[z];
      if (!alive[pr]) { dead = true; break; }
      const w = md(phi[z] - n - phi[y], n), base = pr * P;
      for (let dl = 0; dl < P; dl++) if (allow[base + dl] && !AS[(w + XT[dl]) % n]) { allow[base + dl] = 0; if (--alive[pr] === 0) { dead = true; break; } }
      if (dead) break;
    }
    if (dead) continue;
    let ok = true; for (let a = 0; a < NPc; a++) if (!allow[(a * NPc + a) * P]) ok = false;
    if (!ok) { rec('phiInner', `reps=${reps}`); continue; }
    const tau = new Array(NPc).fill(-1); tau[0] = 0; let bud = 2e5;
    const okPair = (a, b) => tau[a] < 0 || tau[b] < 0 || allow[(a * NPc + b) * P + md(tau[b] - tau[a], P)] === 1;
    const dfs = (u) => { if (u === NPc) return true; if (bud-- < 0) return false; for (let v = 0; v < P; v++) { tau[u] = v; let good = true; for (let w = 0; w <= u && good; w++) good = okPair(w, u) && okPair(u, w); if (good && dfs(u + 1)) return true; } tau[u] = -1; return false; };
    if (!dfs(1)) continue;
    const plainReps = reps.every((x, u) => x === u), zeroTau = tau.every((x) => x === 0);
    const grade = dsOnly ? 'ds' : plainReps && zeroTau ? 'plain' : plainReps ? 'tau' : 'reps';
    if (!best || grade === 'plain' || (grade === 'tau' && best === 'reps')) best = grade;
    if (best === 'plain') break;
  }
  if (best) cs[best]++; else { cs.fail++; if (xAff) cs.failXaff++; rec('classR', `c=${c} mu=${mu} xAff=${xAff}`); }
}

// section 5 (level q): with m = m_0 ≠ 1 the class is killed by Ψ = (parts of) Δ, Δ^j or Δ_r on M =
// note class 1 ∪ block class 1 + η' (η' the half that is not CT/CN), the identity elsewhere
function isAut(psi, ctx) { for (let x = 0; x < n; x++) for (const a of ctx.A) if (!ctx.ASb[md(psi[n + (x + a) % n] - n - psi[x], n)]) return false; return true; }
function onM(B, beta, keepS, keepX) {
  const psi = ident();
  for (let x = 0; x < n; x++) for (const side of [0, 1]) {
    if (x % 2 !== (side ? beta : 1)) continue;
    const off = side * n, y = B[off + x] - off;
    psi[off + x] = off + ENC[y % Z][keepS ? y % R : x % R][keepX ? y % P : x % P];
  }
  return psi;
}
function lcm(a, b) { return a / gcd(a, b) * b; }
function levelQ(c, ctx, st, rec, yN, yB) {
  const k = ctx.k, hk = k.half.split('/'), m = yN[0], mp = yB[0];
  if ((m === 1) !== (mp === 1)) { rec('m1', `m=${m} m'=${mp}`); return; }
  if (m === 1) { st.qTrivial++; return; }
  if (hk[0] === 'NC' && hk[1] === 'NC') { rec('caseC', `m=${m} m'=${mp} halves ${k.half}`); return; }
  if (ctx.qDone >= ctx.CLSMAX || Date.now() > chordDeadline) return; ctx.qDone++;
  const etaP = hk[0] === 'NC' ? 0 : hk[1] === 'NC' ? 1 : hk[0] === 'CT' ? 1 : 0; // the half that is not the constant one
  const cs = hk[etaP] === 'NC' ? (hk[1 - etaP] === 'CT' ? 'a' : 'b') : 'a';
  const beta = (1 + etaP) % 2, o = lcm(ordMod(m, Q), ordMod(mp, Q));
  let j = R; while (j % o !== 1 % o) j += R;
  const D1 = compose(c, ttInv), cand = [['D', D1], ['Dj', power(D1, j)], ['Dr', compose(power(c, R), tpow(-R))]];
  const key = `case ${cs} ${k.half} o=${o}`; const q = st.levelQ[key] = st.levelQ[key] || { tested: 0, fail: 0 };
  q.tested++;
  for (const [nm, B] of cand) for (const [ps, kS, kX] of [['full', 1, 1], ['yx', 0, 1], ['ys', 1, 0], ['y', 0, 0]]) {
    if (isAut(onM(B, beta, kS, kX), ctx)) { const w = nm + ':' + ps; q[w] = (q[w] || 0) + 1; return; }
  }
  q.fail++; rec('levelQ', `case ${cs} m=${m} m'=${mp} halves ${k.half}`);
}

function analyse(c, ctx, st, rec) {
  // Babai
  const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]);
  const Bp = []; for (let i = 0; i < n; i++) if (ctx.ASb[r[i] - n]) Bp.push(i);
  const key = Bp.join(',');
  let ok = ctx.partnerCache.get(key);
  if (ok === undefined) {
    ok = false; const b0 = Bp[0];
    search: for (const u of units) { const ub0 = (u * b0) % n; for (const a of ctx.A) { const t = md(a - ub0, n); let good = true; for (const b of Bp) if (!ctx.ASb[(u * b + t) % n]) { good = false; break; } if (good) { ok = true; break search; } } }
    ctx.partnerCache.set(key, ok);
  }
  if (!ok) rec('babai', 'partner ' + JSON.stringify(Bp));
  const i2 = induced(c, 2), iZ = induced(c, Z), iF = induced(c, NF);
  if (i2) st.keep2++; if (iZ) st.keepZ++; if (iF) st.keepF++;
  if (!(i2 && iZ && iF)) { st.notNormalForm++; return; }
  st.normalForm++;
  const k = ctx.k;
  const aF = transl(iF.fn, NF), bF = transl(iF.fb, NF);
  if (aF !== null && bF !== null) { st.t_twist++; if (aF !== bF) rec('twist', `α'=${aF} β'=${bF}`); } else st.nonTranslF++;
  const yN = yaff(iZ.fn), yB = yaff(iZ.fb);
  if (!yN || !yB) st.notAffineY++;
  else {
    st.t_regm++; if ((yN[0] * yN[1]) % Q !== 1 || (yB[0] * yB[1]) % Q !== 1) rec('regm', `mN=${yN} mB=${yB}`);
    for (let eta = 0; eta < 2; eta++) {
      if (yN[0] !== yB[eta] || yN[1] !== yB[(1 + eta) % 2]) { st.t_mixed++; if (k.half.split('/')[eta] === 'NC') rec('mixed', `half ${eta} mN=${yN} mB=${yB}`); }
    }
    st.t_mixed210++; if (yN[0] !== yB[0]) rec('mixed210', `m=${yN[0]} m'=${yB[0]}`);
    if (yN[0] !== 1) st.yMultNot1++;
    levelQ(c, ctx, st, rec, yN, yB);
  }
  const aZ = transl(iZ.fn, Z), bZ = transl(iZ.fb, Z);
  let ty;
  if (aZ !== null && bZ !== null) { st.t_sec6++; if (aZ !== bZ) { rec('sec6', `α=${aZ} β=${bZ}`); ty = 'U'; } else ty = 'T'; }
  else ty = yN && yN[0] !== 1 ? 'M' : 'A';
  st.zType[ty] = (st.zType[ty] || 0) + 1;
  st.t_row++;
  for (let d = 0; d < Z; d++) for (let D = 0; D < Z; D++) { const D2 = md(iZ.fb[(d + D) % Z] - iZ.fn[d], Z); if (k.cls[D] !== k.cls[D2]) { rec('row', `d=${d} D=${D}->${D2}`); d = Z; break; } }
  const a = affData(c);
  if (a && a.xAff) {
    st.t_lambda++; let bad = false;
    for (const dl of k.pos) for (let F = 0; F < NF && !bad; F++) if (a.xN[F][0] !== a.xB[(F + dl) % NF][0]) { rec('lambda', `F=${F} δ=${dl}`); bad = true; }
    if (a.xN.some((x) => ordMod(x[0], P) % R === 0)) st.xMultOrdR++;
    if (a.xN.some((x) => ordMod(x[0], P) % Q === 0)) st.xMultOrdQ++;
  }
  if (a && a.sAff) { st.sAff++; if (a.sN.some((x) => ordMod(x[0], R) % Q === 0)) st.sMultOrdQ++; }
  if (a && a.xAff && a.sAff) { st.t_mu++; let bad = false; for (const D of k.Ns) for (let d = 0; d < Z && !bad; d++) if (a.sN[d][0] !== a.sB[(d + D) % Z][0]) { rec('mu', `d=${d} D=${D}`); bad = true; } }
  // Lemma 6.2: c'^{2q}
  const cz = power(c, Z), az = affData(cz);
  if (az && az.sAff && az.iZ.fn.every((v, i) => v === i) && az.iZ.fb.every((v, i) => v === i) && az.sN.every((x) => x[0] === 1) && az.sB.every((x) => x[0] === 1)) {
    st.t_L62++; for (const D of k.Ns) for (let d = 0; d < Z; d++) if (az.sN[d][1] !== az.sB[(d + D) % Z][1]) { rec('L62', `d=${d} D=${D} j=${az.sN[d][1]} j'=${az.sB[(d + D) % Z][1]}`); d = Z; break; }
  }
  // Lemma 4.4' on Δ = c' t^{-1}
  lemma44(compose(c, ttInv), ctx, st, rec, 'D');
  // section 7: c' acting on Z_2q by one generator g; c'^k with k ≡ 1/g (mod 2q), k ≡ 1 (mod rp) acts as t
  if (ty === 'T' && a && a.sAff && gcd(aZ, Z) === 1) {
    let kk = 0; const gi = inv(aZ, Z); while (kk % Z !== gi || kk % (R * P) !== 1) kk++;
    classR(kk === 1 ? c : power(c, kk), ctx, st, rec, a.xAff);
  }
}

// ---------- main ----------
const want = process.argv[5] === 'all' ? FAMS.filter((f) => f !== 'given') : process.argv[5].split(',');
for (const f of want) if (!fam[f]) throw new Error('unknown family ' + f + '; families: ' + FAMS.join(' '));
const CNT = +process.argv[6], SAMPLES = +process.argv[7]; seed = +(process.argv[8] || 1);
const TL = +(process.argv[9] || 840) * 1000, ENUM = +(process.argv[10] || 20000), GSAMP = +(process.argv[11] || 200), CLSMAX = +(process.argv[12] || 20);
const GROUP_MS = +(process.env.BCI_GROUP_S || 90) * 1000, CHORD_MS = +(process.env.BCI_CHORD_S || 150) * 1000;
console.log(divLine, 'families', want.join(','));
const t0 = Date.now();
const newStats = () => ({ chords: 0, rejected: 0, budgetSkip: 0, timeSkip: 0, groupT: 0, exhaustive: 0, sampled: 0, elements: 0, truncated: 0, regular: 0, keep2: 0, keepZ: 0, keepF: 0, normalForm: 0, notNormalForm: 0, nonTranslF: 0, notAffineY: 0,
  t_twist: 0, t_regm: 0, t_mixed: 0, t_mixed210: 0, t_sec6: 0, t_row: 0, t_lambda: 0, t_mu: 0, t_L62: 0, t_L44D: 0, t_L44G: 0, L44spiral: 0, t_tele: 0, sAff: 0, sMultOrdQ: 0, xMultOrdR: 0, xMultOrdQ: 0, yMultNot1: 0, gElems: 0, qTrivial: 0,
  zType: {}, levelQ: {}, classR: {}, fails: {}, cases: {}, halves: {}, maxOrder: '0', secs: 0 });
const ST = {}; for (const f of want) ST[f] = newStats();
const seen = new Set(); let printed = 0;
outer: for (let it = 0; it < CNT * 50 * want.length; it++) {
  const f = want[it % want.length], st = ST[f];
  if (Date.now() - t0 > TL) break;
  if (want.every((g) => ST[g].chords >= CNT)) break;
  if (st.chords >= CNT) continue;
  let A = [...new Set(fam[f]().map((x) => md(x, n)))].sort((a, b) => a - b);
  if (A.length < 3 || A.length > n - 3) { st.rejected++; continue; }
  if (2 * A.length > n) { const S = new Set(A); A = []; for (let x = 0; x < n; x++) if (!S.has(x)) A.push(x); } // complement: same group, same BCI question
  const m0 = A[0]; A = A.map((x) => x - m0); const key = A.join(',');
  if (seen.has(key)) { st.rejected++; continue; } seen.add(key);
  if (!aperiodic(A)) { st.rejected++; continue; }
  const tc = Date.now(); chordDeadline = Math.min(tc + GROUP_MS, t0 + TL + 30000);
  if (process.env.BCI_TRACE) console.log('START', f, A.length, JSON.stringify(A));
  const k = classify(A);
  let G; try { G = autGroup(n, A); } catch (e) { if (e.message === 'time') st.timeSkip++; else st.budgetSkip++; console.log('SKIP', f, e.message, Math.round((Date.now() - tc) / 1000) + 's', caseKey(k), 'size', A.length); continue; }
  st.chords++;
  const ck = caseKey(k); st.cases[ck] = (st.cases[ck] || 0) + 1; st.halves[k.half] = (st.halves[k.half] || 0) + 1;
  if (BigInt(st.maxOrder) < G.order) st.maxOrder = String(G.order);
  if (G.order === BigInt(n)) { st.groupT++; st.secs += (Date.now() - tc) / 1000; continue; }
  const ASb = new Uint8Array(n); for (const x of A) ASb[x] = 1;
  const ctx = { A, ASb, partnerCache: new Map(), k, l44: new Map(), clsDone: 0, qDone: 0, CLSMAX };
  const failsHere = {};
  const rec = (type, info) => {
    st.fails[type] = (st.fails[type] || 0) + 1;
    if (type === 'babai' && !failsHere.babai) console.log('BCIFAIL', f, info, '|G|=' + G.order, 'chord', JSON.stringify(A));
    if (!failsHere[type]) { failsHere[type] = 1; if (printed++ < 60) console.log('FAIL', type, f, info, '|G|=' + G.order, ck, 'kinds', k.kinds, 'halves', k.half, 'chord', JSON.stringify(A)); }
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
  for (let t = 0; t < GSAMP && Date.now() < chordDeadline; t++) { // uniform elements of G for Lemma 4.4'
    let g = pick(L[L.length - 1]);
    for (let i = L.length - 2; i >= 0; i--) { const u = pick(L[i]); const h = new Int32Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
    st.gElems++; lemma44(g, ctx, st, rec, 'G');
  }
  st.secs += (Date.now() - tc) / 1000;
  console.log('PARTIAL ' + JSON.stringify({ n, seed, wall: Math.round((Date.now() - t0) / 1000), fams: ST }));
  if (Date.now() - t0 > TL) break outer;
}
for (const f of want) ST[f].secs = Math.round(ST[f].secs);
console.log('SUMMARY ' + JSON.stringify({ n, seed: +process.argv[8], wall: Math.round((Date.now() - t0) / 1000), fams: ST }));

function merge(files) {
  const fs = require('fs'); const tot = {}; let wall = 0;
  const add = (a, b) => { for (const [k, v] of Object.entries(b)) { if (typeof v === 'number') a[k] = (a[k] || 0) + v; else if (typeof v === 'string') a[k] = (BigInt(a[k] || '0') < BigInt(v) ? v : a[k] || '0'); else { a[k] = a[k] || {}; add(a[k], v); } } };
  for (const f of files) { const lines = fs.readFileSync(f, 'utf8').split('\n'); let use = lines.filter((l) => l.startsWith('SUMMARY ')); if (!use.length) use = lines.filter((l) => l.startsWith('PARTIAL ')).slice(-1); for (const line of use) { const o = JSON.parse(line.slice(line.indexOf('{'))); wall = Math.max(wall, o.wall); for (const [k, v] of Object.entries(o.fams)) { tot[k] = tot[k] || {}; add(tot[k], v); } } }
  const all = {}; for (const v of Object.values(tot)) add(all, v);
  for (const [k, v] of Object.entries(tot)) console.log(k, JSON.stringify(v));
  console.log('TOTAL', JSON.stringify(all)); console.log('max wall', wall, 's');
}
