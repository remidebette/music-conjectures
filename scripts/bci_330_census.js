// A census of structured aperiodic chords on 330 = 2·3·5·11 notes (q = 3, r = 5, p = 11), the first
// n = 2qrp with r | p − 1 (the "spiral case"), testing which steps of notes/problems/bci-210-proof.md
// survive (read-only: nothing here is used by a proof). Adapted from scripts/bci_210_census.js; with
// the environment variable BCI_P=7 it runs on 210 instead (a sanity check of the new tests).
// Coordinates as in that note: a note x is (d, s, w) = (x mod 6, x mod 5, x mod p), d = (x mod 2,
// x mod 3); p-fibres are the classes of x mod 30, rp-fibres of x mod 6, classes of x mod 2.
// A *spiral row* is a row A_{D,s} = f^{ks}(X) with f(x) = λ(x − z) + z, λ of order 5 in Z_11^×: it
// is kept by (e, y) ↦ (e + 1/k, f(y)), an element of AGL(1,5) × AGL(1,11) of order 5 with no power
// that is an s-translation, so the row is in N*. For p = 7 no such λ exists (5 ∤ 6).
// For each chord: its case, its web group G (stabiliser chain as in bci_210_census.js), and
//   (1) the regular elements c' of the coset t·G_v, all of them when |G_v| <= ENUM, else SAMPLES,
//       each checked for
//   babai   its partner chord is an affine image of A (c' conjugate to T in G);
//   twist   (section 8) translations u+α', v+β' on Z_30 have α' = β';
//   sec6    (section 6) translations d+α, d+β on Z_6 have α = β;
//   mixed   (Lemma 5.2) the y-multipliers on note and block classes agree;
//   row     (Lemma 4.3) the row carried from a pair of rp-fibres is in the AGL(1,5) × AGL(1,p) orbit;
//   lambda  (fibre lemma) x-multipliers agree across every non-trivial slice;
//   mu      (Lemma 4.2) s-multipliers agree across every row of N*;
//   L62     (Lemma 6.2) when c'^6 fixes the rp-fibres by s-translations j, j is equal across N*;
//   and Lemma 4.4 on Δ = c' t^{-1};
//   (2) GSAMP uniform elements g of G, each (when it keeps the fibres and is affine in s and x)
//       checked for
//   L44     (Lemma 4.4) for every pair of rp-fibres (f, f + D), D ∈ N*, with equal s-multipliers μ,
//           the s-shift θ = a' − a depends only on (D, D'' = image row, μ), over all g of the chord.
//       and recorded: the orders of x-multiplier ratios met in an L44 failure ("spiral" if 5 | it).
// Usage: node scripts/bci_330_census.js FAMILIES COUNT SAMPLES SEED TIMELIMIT_S [ENUM] [GSAMP]
//   node scripts/bci_330_census.js list | merge FILE...
'use strict';
const path = require('path');
const P = +(process.env.BCI_P || 11);
const n = 30 * P, V = 2 * n, FULL = (1 << P) - 1;
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const ordMod = (a, m) => { let k = 1, x = md(a, m); while (x !== 1) { x = (x * a) % m; k++; if (k > m) return 0; } return k; };

if (process.argv[2] === 'merge') { merge(process.argv.slice(3)); process.exit(0); }

const { haar } = require(path.join(__dirname, 'bci_web_aut.js'));

// ---------- the web group (as in bci_210_census.js) ----------
const R1 = new Int32Array(2048), R2 = new Int32Array(2048);
{ let h = 0x9e3779b9; for (let i = 0; i < 2048; i++) { h = Math.imul(h ^ (h >>> 15), 0x85ebca6b) ^ i; R1[i] = h; h = Math.imul(h ^ (h >>> 13), 0xc2b2ae35) + i; R2[i] = h; } }
function refineF(g, ca, cb) {
  const Vn = g.length;
  let before = new Set(ca).size;
  for (;;) {
    const id = new Map(), ka = new Array(Vn), kb = new Array(Vn);
    for (const [c, k] of [[ca, ka], [cb, kb]]) for (let x = 0; x < Vn; x++) { let h1 = 0, h2 = 0; for (const y of g[x]) { h1 = (h1 + R1[c[y]]) | 0; h2 = (h2 + Math.imul(R2[c[y]], R2[c[y]] | 1)) | 0; } k[x] = c[x] + ':' + h1 + ':' + h2; }
    const keys = [...new Set(ka.concat(kb))].sort(); keys.forEach((k, i) => id.set(k, i));
    const ha = new Int32Array(keys.length), hb = new Int32Array(keys.length);
    for (let x = 0; x < Vn; x++) { ca[x] = id.get(ka[x]); cb[x] = id.get(kb[x]); ha[ca[x]]++; hb[cb[x]]++; }
    for (let i = 0; i < keys.length; i++) if (ha[i] !== hb[i]) return false;
    if (keys.length === before) return true; before = keys.length;
  }
}
function searchF(g, ca, cb, budget) {
  if (budget.left-- <= 0) throw new Error('budget');
  if ((budget.left & 63) === 0 && Date.now() > chordDeadline) throw new Error('time');
  const Vn = g.length, size = new Map(); for (const x of ca) size.set(x, (size.get(x) || 0) + 1);
  let cell = -1, best = Infinity; for (const [col, s] of size) if (s > 1 && s < best) { best = s; cell = col; }
  if (cell < 0) {
    const pos = new Map(); for (let y = 0; y < Vn; y++) pos.set(cb[y], y); const f = ca.map((c) => pos.get(c));
    for (let x = 0; x < Vn; x++) { const img = new Set(g[x].map((y) => f[y])); if (g[f[x]].some((y) => !img.has(y))) return null; }
    return f;
  }
  const x = ca.indexOf(cell); let fresh = 0; for (const c of ca) if (c >= fresh) fresh = c + 1;
  for (let y = 0; y < Vn; y++) { if (cb[y] !== cell) continue; const na = ca.slice(), nb = cb.slice(); na[x] = fresh; nb[y] = fresh; if (!refineF(g, na, nb)) continue; const r = searchF(g, na, nb, budget); if (r) return r; }
  return null;
}
function autGroup(nn, A) {
  const g = haar(nn, A), Vn = 2 * nn; let c = []; for (let x = 0; x < Vn; x++) c.push(x < nn ? 0 : 1);
  refineF(g, c, c.slice());
  let order = 1n; const gens = [], levels = []; const idp = []; for (let x = 0; x < Vn; x++) idp.push(x);
  const budget = { left: 4e4 };
  for (;;) {
    const size = new Map(); for (const x of c) size.set(x, (size.get(x) || 0) + 1);
    let cell = -1, best = Infinity; for (const [col, s] of size) if (s > 1 && s < best) { best = s; cell = col; }
    if (cell < 0) break;
    const v = c.indexOf(cell); let fresh = 0; for (const x of c) if (x >= fresh) fresh = x + 1;
    const reps = new Map([[v, idp]]), lg = [];
    const close = () => { const q = [...reps.keys()]; for (let i = 0; i < q.length; i++) { const r = reps.get(q[i]); for (const h of lg) { const w = h[q[i]]; if (!reps.has(w)) { const m = new Array(Vn); for (let x = 0; x < Vn; x++) m[x] = h[r[x]]; reps.set(w, m); q.push(w); } } } };
    for (let w = 0; w < Vn; w++) {
      if (c[w] !== cell || reps.has(w)) continue;
      const na = c.slice(), nb = c.slice(); na[v] = fresh; nb[w] = fresh;
      if (!refineF(g, na, nb)) continue;
      const f = searchF(g, na, nb, budget); if (f) { gens.push(f); lg.push(f); close(); }
    }
    order *= BigInt(reps.size); levels.push([...reps.values()]);
    const nc = c.slice(); nc[v] = fresh; refineF(g, nc, nc.slice()); c = nc;
  }
  return { order, gens, levels };
}
let chordDeadline = Infinity; // per-chord time guard (90 s for the group, 120 s in all)
let seed = +(process.argv[5] || 1);
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const ENC = []; for (let d = 0; d < 6; d++) { ENC.push([]); for (let s = 0; s < 5; s++) ENC[d].push(new Array(P)); }
for (let x = 0; x < n; x++) ENC[x % 6][x % 5][x % P] = x;
const E4 = (e, y, z, w) => ENC[md(3 * md(e, 2) + 4 * md(y, 3), 6)][md(z, 5)][md(w, P)];
const U30 = []; for (let d = 0; d < 6; d++) { U30.push([]); for (let s = 0; s < 5; s++) U30[d].push(ENC[d][s][0] % 30); }
const unitOf = (u6, u5, uP) => { for (const u of units) if (u % 6 === u6 && u % 5 === u5 && u % P === uP) return u; throw new Error('unit'); };
const LAM5 = []; for (let a = 2; a < P; a++) if (ordMod(a, P) === 5) LAM5.push(a); // empty for p = 7
const MULTS = []; for (let a = 1; a < P; a++) MULTS.push(a);
const NONSQ = MULTS.filter((a) => { for (let b = 1; b < P; b++) if ((b * b) % P === a) return false; return true; });

// ---------- chords as tables: M[D][s] is the slice A_{D,s} as a P-bit mask ----------
const fromTable = (M) => { const A = []; for (let D = 0; D < 6; D++) for (let s = 0; s < 5; s++) for (let w = 0; w < P; w++) if (M[D][s] >> w & 1) A.push(ENC[D][s][w]); return A; };
const toTable = (A) => { const M = []; for (let D = 0; D < 6; D++) M.push([0, 0, 0, 0, 0]); for (const x of A) M[x % 6][x % 5] |= 1 << (x % P); return M; };
const aglMask = (m, c, e) => { let r = 0; for (let w = 0; w < P; w++) if (m >> w & 1) r |= 1 << md(c * w + e, P); return r; };
const randNT = () => 1 + ri(FULL - 1);
function makePool() { const a = randNT(), b = randNT(); return [0, FULL, a, b, aglMask(a, 1, 1 + ri(P - 1)), aglMask(a, MULTS[1 + ri(P - 2)], ri(P))]; }
const nontriv = (pool) => pool.filter((m) => m !== 0 && m !== FULL);
const constRow = (m) => [m, m, m, m, m];
const isConst = (r) => r.every((m) => m === r[0]);
const hasNT = (r) => r.some((m) => m !== 0 && m !== FULL);
const lam = () => (LAM5.length ? LAM5[ri(LAM5.length)] : MULTS[1 + ri(P - 2)]);
// f^j for f(x) = λ(x − z) + z, as a mask map
const spiralMask = (m, l, z, j) => { let c = 1; for (let i = 0; i < md(j, 5 * (P - 1)); i++) c = (c * l) % P; return aglMask(m, c, md(z - c * z, P)); };
function spiralRow(l, X, z, k, off) { const r = new Array(5); for (let s = 0; s < 5; s++) r[md(s + off, 5)] = spiralMask(X, l, z, k * s); return r; }
function randSpiral(l) { for (;;) { const r = spiralRow(l === undefined ? lam() : l, randNT(), ri(P), 1 + ri(4), ri(5)); if (!isConst(r)) return r; } }
function rowOfKind(kind, pool) {
  const Pn = nontriv(pool);
  if (kind === 'E') return constRow(0);
  if (kind === 'F') return constRow(FULL);
  if (kind === 'X') return constRow(Pn[ri(Pn.length)]);
  if (kind === 'S') { for (;;) { const r = []; for (let s = 0; s < 5; s++) r.push(rnd() < 0.5 ? 0 : FULL); if (!isConst(r)) return r; } }
  if (kind === 'R') return randSpiral();
  for (;;) {
    const ty = ri(3), c = ri(5), r = new Array(5), pick = () => pool[ri(pool.length)];
    if (ty === 0) { for (let s = 0; s < 5; s++) { const t = md(c - s, 5); r[s] = r[t] !== undefined ? r[t] : pick(); } }
    else if (ty === 1) { const a = pick(), b = pick(); for (let s = 0; s < 5; s++) r[s] = s === c ? a : b; }
    else for (let s = 0; s < 5; s++) r[s] = pick();
    if (!isConst(r) && hasNT(r)) return r;
  }
}
const pickKind = (ks) => ks[ri(ks.length)];
function symmetrize(A, gens) {
  const S = new Set(A.map((x) => md(x, n))); const q = [...S];
  for (let i = 0; i < q.length; i++) for (const u of gens) { const y = (u * q[i]) % n; if (!S.has(y)) { S.add(y); q.push(y); } }
  return [...S];
}
// map a whole row by Φ = (s ↦ a5 s + b5, x ↦ aP x + bP)
const mapRow = (r, a5, b5, aP, bP) => { const q = new Array(5); for (let s = 0; s < 5; s++) q[md(a5 * s + b5, 5)] = aglMask(r[s], aP, bP); return q; };

// ---------- families ----------
const fam = {};
fam.random = () => { const A = new Set([0]); const k = 10 + ri(150); while (A.size < k) A.add(ri(n)); return [...A]; };
fam.nested = () => { const pool = makePool(), M = []; for (let d = 0; d < 6; d++) { M.push([]); for (let s = 0; s < 5; s++) M[d].push(pool[ri(4)]); } return fromTable(M); };
function famC(c, spiral) {
  return () => {
    const pool = makePool(), D0 = ri(6); let Ns;
    if (c === 6) Ns = [D0];
    else if (c === 3) Ns = [D0, D0 + 3];
    else if (c === 2) Ns = rnd() < 0.5 ? [D0, D0 + 2] : [D0, D0 + 2, D0 + 4];
    else { Ns = [D0, D0 + [1, 5][ri(2)]]; for (let k = 0; k < 6; k++) if (rnd() < 0.3) Ns.push(D0 + k); }
    const NS = new Set(Ns.map((D) => md(D, 6))), M = [], l = lam();
    for (let D = 0; D < 6; D++) M.push(NS.has(D) ? (spiral && rnd() < 0.8 ? (rnd() < 0.6 ? randSpiral(l) : randSpiral()) : rowOfKind(rnd() < 0.75 ? 'N' : 'S', pool)) : rowOfKind(pickKind(['E', 'F', 'X', 'X']), pool));
    return fromTable(M);
  };
}
fam.c1 = famC(1); fam.c2 = famC(2); fam.c3 = famC(3); fam.c6 = famC(6);
fam.sp1 = famC(1, true); fam.sp2 = famC(2, true); fam.sp3 = famC(3, true); fam.sp6 = famC(6, true);
fam.gapA = () => {
  const pool = makePool(), s0 = ri(5), pf = 0.15 + 0.5 * rnd(), M = [];
  for (let D = 0; D < 6; D++) { const r = []; for (let s = 0; s < 5; s++) r.push(s === s0 ? (rnd() < 0.7 ? nontriv(pool)[ri(4)] : pool[ri(2)]) : rnd() < pf ? FULL : 0); M.push(r); }
  return fromTable(M);
};
// Gap A with layer slices kept by x ↦ λ(x − z) + z (λ of order 5): unions of {z}, z + squares, z + non-squares
fam.gapAmul = () => {
  const s0 = ri(5), pf = 0.15 + 0.5 * rnd(), M = [], z0 = ri(P), sameZ = rnd() < 0.5;
  const sq = new Set(); for (let b = 1; b < P; b++) sq.add((b * b) % P);
  const orbitMask = (z, bits) => { let m = 0; for (let w = 0; w < P; w++) { const y = md(w - z, P); const o = y === 0 ? 0 : sq.has(y) ? 1 : 2; if (bits >> o & 1) m |= 1 << w; } return m; };
  for (let D = 0; D < 6; D++) { const r = []; for (let s = 0; s < 5; s++) r.push(s === s0 ? (rnd() < 0.8 ? orbitMask(sameZ ? z0 : ri(P), 1 + ri(6)) : [0, FULL][ri(2)]) : rnd() < pf ? FULL : 0); M.push(r); }
  return fromTable(M);
};
fam.six = () => {
  const pool = makePool(), D0 = ri(6), Bd = md(D0 + 1 + ri(5), 6), M = [];
  for (let D = 0; D < 6; D++) M.push(D === D0 ? rowOfKind(rnd() < 0.6 ? 'R' : 'N', pool) : D === Bd ? rowOfKind('X', pool) : rowOfKind(pickKind(['E', 'F', 'X']), pool));
  let A = fromTable(M);
  if (rnd() < 0.7) A = symmetrize(A, [unitOf(1, 1 + ri(4), NONSQ[ri(NONSQ.length)])]);
  return A;
};
fam.mixed = () => {
  const pool = makePool(), eta = ri(2), Y = rowOfKind(pickKind(['E', 'F', 'X', 'S', 'N', 'R']), pool), M = [];
  for (;;) {
    for (let D = 0; D < 6; D++) M[D] = D % 2 === eta ? Y : rowOfKind(pickKind(['E', 'F', 'X', 'S', 'N', 'R']), pool);
    const o = [0, 2, 4].map((k) => M[md(1 - eta + k, 6)].join(','));
    if (new Set(o).size > 1) break;
  }
  return fromTable(M);
};
// case (b) aimed at the spiral: the constant half is a spiral row Y, the NC half spirals of the same λ
fam.spmixed = () => {
  const l = lam(), eta = ri(2), Y = randSpiral(l), M = [], pool = makePool();
  for (;;) {
    for (let D = 0; D < 6; D++) M[D] = D % 2 === eta ? Y : (rnd() < 0.6 ? randSpiral(l) : rowOfKind(pickKind(['E', 'F', 'X', 'N']), pool));
    const o = [0, 2, 4].map((k) => M[md(1 - eta + k, 6)].join(','));
    if (new Set(o).size > 1) break;
  }
  return fromTable(M);
};
// case (b), sub-case Y = S_0 × Z_p (the open one): the constant half has rows S_0 × Z_p, the NC half
// spirals of one λ (so N* has rows of both halves, one r-component, and at least two p-components)
fam.spB = () => {
  const l = lam(), eta = ri(2), Y = rowOfKind('S', makePool()), M = [], z = ri(P), sameZ = rnd() < 0.6;
  for (;;) {
    for (let D = 0; D < 6; D++) M[D] = D % 2 === eta ? Y : (rnd() < 0.75 ? spiralRow(l, randNT(), sameZ ? z : ri(P), 1 + ri(4), ri(5)) : rowOfKind(pickKind(['E', 'F', 'X']), makePool()));
    const o = [0, 2, 4].map((k) => M[md(1 - eta + k, 6)].join(','));
    if (new Set(o).size > 1) break;
  }
  return rnd() < 0.3 ? symmetrize(fromTable(M), [unitOf(1, 1, l)]) : fromTable(M);
};
// spB with the NC half symmetric under a reflection of w (so that y-multiplier -1 elements occur):
// rows (η', w) for w = 0, 1, 2 are R0, R1, Φ(R1), with Φ = identity or a spiral step
fam.spBsym = () => {
  const l = lam(), eta = ri(2), etp = 1 - eta, Y = rowOfKind('S', makePool()), z = ri(P), M = [];
  const R0 = rnd() < 0.8 ? spiralRow(l, randNT(), z, 1 + ri(4), ri(5)) : rowOfKind(pickKind(['E', 'F', 'X']), makePool());
  const R1 = spiralRow(l, randNT(), rnd() < 0.6 ? z : ri(P), 1 + ri(4), ri(5));
  const R2 = rnd() < 0.6 ? R1 : mapRow(R1, 1, ri(5), l, md(z - l * z, P));
  for (let D = 0; D < 6; D++) M[D] = D % 2 === eta ? Y : null;
  const Dof = (e, w) => md(3 * e + 4 * w, 6);
  M[Dof(etp, 0)] = R0; M[Dof(etp, 1)] = R1; M[Dof(etp, 2)] = R2;
  return fromTable(M);
};
// every row a spiral with one λ (same centre z or not, same speed k or not)
fam.spall = () => {
  const l = lam(), z = ri(P), k = 1 + ri(4), sameZ = rnd() < 0.6, sameK = rnd() < 0.6, M = [];
  for (let D = 0; D < 6; D++) { let r; do { r = spiralRow(l, rnd() < 0.15 ? [0, FULL][ri(2)] : randNT(), sameZ ? z : ri(P), sameK ? k : 1 + ri(4), ri(5)); } while (false); M.push(r); }
  return fromTable(M);
};
// rows tied along Z_6 by Φ ∈ AGL(1,5) × AGL(1,p), starting from a spiral, Φ's x-part often of order 5 or 10
fam.sptie = () => {
  const l = lam(), M = [randSpiral(l)], a5 = [1, 1, 2, 3, 4][ri(5)], b5 = ri(5), aP = rnd() < 0.6 ? MULTS[ri(P - 1)] : l, bP = ri(P), step = [1, 2, 3][ri(3)];
  for (let D = 1; D < 6; D++) M[D] = D % step === 0 ? mapRow(M[D - step], a5, b5, aP, bP) : (rnd() < 0.5 ? randSpiral(l) : rowOfKind(pickKind(['E', 'F', 'X']), makePool()));
  return fromTable(M);
};
// a spiral chord made symmetric under a multiplier of Z_n whose x-part has order 5 or 10
fam.spsym = () => {
  const base = ['sp1', 'sp2', 'sp3', 'sp6', 'spall', 'spmixed', 'sptie'][ri(7)];
  const ord = MULTS.filter((a) => ordMod(a, P) % 5 === 0 || rnd() < 0.2);
  return symmetrize(fam[base](), [unitOf([1, 5][ri(2)], 1 + ri(4), (ord.length ? ord : MULTS)[ri(ord.length || P - 1)])]);
};
fam.kindper = () => {
  const pool = makePool(), k = [1, 3][ri(2)];
  let a5 = 1, b5 = 0, aP = 1, bP = 0;
  if (k === 3) { if (rnd() < 0.6) { a5 = 4; b5 = ri(5); } if (rnd() < 0.6) { aP = P - 1; bP = ri(P); } }
  else { if (rnd() < 0.5) { a5 = 4; b5 = ri(5); } aP = MULTS[ri(P - 1)]; bP = aP === 1 ? 0 : ri(P); }
  const M = [];
  for (let D = 0; D < k; D++) M[D] = rowOfKind(pickKind(['E', 'F', 'X', 'S', 'N', 'N', 'R']), pool);
  for (let D = k; D < 6; D++) M[D] = mapRow(M[D - k], a5, b5, aP, bP);
  return fromTable(M);
};
fam.orbit = () => { const gens = []; for (let i = 0; i < 1 + ri(2); i++) gens.push(units[ri(units.length)]); const A = []; for (let i = 0; i < 1 + ri(6); i++) A.push(ri(n)); return symmetrize(A, gens); };
fam.symm = () => { const base = ['c1', 'c2', 'c3', 'c6', 'gapA', 'mixed', 'kindper', 'six'][ri(8)]; return symmetrize(fam[base](), [units[ri(units.length)]]); };
fam.fixed = () => JSON.parse(process.env.BCI_CHORD || '[0,1,3]'); // one given chord (BCI_CHORD='[...]'), COUNT 1
const FAMS = Object.keys(fam).filter((f) => f !== 'fixed' || process.env.BCI_CHORD);
if (process.argv[2] === 'list') { console.log(FAMS.join(' ')); process.exit(0); }

// ---------- classification ----------
const AGL5 = []; for (let a = 1; a < 5; a++) for (let b = 0; b < 5; b++) AGL5.push([a, b]);
const MASKMAP = []; for (let c = 1; c < P; c++) for (let e = 0; e < P; e++) { const t = new Int32Array(FULL + 1); for (let m = 0; m <= FULL; m++) t[m] = aglMask(m, c, e); MASKMAP.push(t); }
function rowClass(r) {
  let best = null;
  for (const [a, b] of AGL5) for (const t of MASKMAP) { const q = new Array(5); for (let s = 0; s < 5; s++) q[(a * s + b) % 5] = t[r[s]]; const k = q.join('.'); if (best === null || k < best) best = k; }
  return best;
}
// does the row have a symmetry (e ↦ e + δ, y ↦ λy + C) with δ ≠ 0 and λ ≠ 1? (a spiral symmetry)
function spiralSym(r) { for (let dl = 1; dl < 5; dl++) for (let c = 2; c < P; c++) for (let e = 0; e < P; e++) { const t = MASKMAP[(c - 1) * P + e]; let ok = true; for (let s = 0; s < 5 && ok; s++) if (t[r[s]] !== r[(s + dl) % 5]) ok = false; if (ok) return true; } return false; }
function minPeriod(pat) { for (const k of [1, 2, 3, 6]) { let ok = true; for (let D = 0; D < 6; D++) if (pat[(D + k) % 6] !== pat[D]) ok = false; if (ok) return k; } }
function classify(A) {
  const M = toTable(A), Ns = [];
  for (let D = 0; D < 6; D++) if (!isConst(M[D])) Ns.push(D);
  let g = 6; for (const D of Ns) g = gcd(g, D - Ns[0]); const c = Ns.length ? g : 0;
  const pos = []; for (let D = 0; D < 6; D++) for (let s = 0; s < 5; s++) if (M[D][s] !== 0 && M[D][s] !== FULL) pos.push(U30[D][s]);
  let gp = 30; for (const u of pos) gp = gcd(gp, u - pos[0]);
  const gapA = pos.length > 0 && gp % 5 === 0;
  const NS = new Set(Ns);
  const spiralRows = Ns.filter((D) => spiralSym(M[D]));
  const kinds = M.map((r, D) => NS.has(D) ? (spiralRows.includes(D) ? 'R' : hasNT(r) ? 'N' : 'S') : r[0] === 0 ? 'E' : r[0] === FULL ? 'F' : 'X');
  const Brows = c ? [0, 1, 2, 3, 4, 5].filter((D) => md(D - Ns[0], c) !== 0 && hasNT(M[D])) : [];
  const half = [0, 1].map((eta) => { const rs = [eta, eta + 2, eta + 4].map((D) => M[D]); const cst = rs.every((r) => r.join() === rs[0].join()); return !cst ? 'NC' : rs[0].every((m) => m === rs[0][0] && (m === 0 || m === FULL)) ? 'CT' : 'CN'; });
  const cls = M.map(rowClass);
  return { M, Ns, c, gp, gapA, kinds: kinds.join(''), spiral: spiralRows.length, cls, B: Brows.length > 0, half: half.join('/'), pos };
}
const caseKey = (k) => `c=${k.c} gapA=${k.gapA ? 1 : 0} B=${k.B ? 1 : 0} spiral=${k.spiral ? 1 : 0}`;
function aperiodic(A) { const S = new Set(A); for (const p of [n / 2, n / 3, n / 5, n / P]) if (A.every((a) => S.has((a + p) % n))) return false; return true; }

// ---------- maps ----------
const tt = []; for (let x = 0; x < n; x++) tt.push((x + 1) % n); for (let x = 0; x < n; x++) tt.push(n + (x + 1) % n);
const ttInv = []; for (let x = 0; x < n; x++) ttInv.push((x + n - 1) % n); for (let x = 0; x < n; x++) ttInv.push(n + (x + n - 1) % n);
const compose = (a, b) => { const r = new Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; }; // a ∘ b
function power(c, k) { let r = []; for (let x = 0; x < V; x++) r.push(x); for (let i = 0; i < k; i++) r = compose(c, r); return r; }
function regular(c) {
  let x = 0, k = 0; do { x = c[x]; k++; } while (x !== 0 && k <= n); if (k !== n) return false;
  x = n; k = 0; do { x = c[x]; k++; } while (x !== n && k <= n); return k === n;
}
function induced(c, m) {
  const fn = new Array(m).fill(-1), fb = new Array(m).fill(-1);
  for (let x = 0; x < n; x++) {
    const a = x % m, b = c[x] % m, e = (c[n + x] - n) % m;
    if (b < 0 || c[x] >= n) return null;
    if (fn[a] < 0) fn[a] = b; else if (fn[a] !== b) return null;
    if (fb[a] < 0) fb[a] = e; else if (fb[a] !== e) return null;
  }
  return { fn, fb };
}
const transl = (f, m) => { const a = md(f[0], m); for (let u = 0; u < m; u++) if (f[u] !== md(u + a, m)) return null; return a; };
function affine(pairs, m) { const f = new Map(pairs); const g0 = f.get(0), mu = md(f.get(1) - g0, m); for (const [u, v] of pairs) if (v !== md(mu * u + g0, m)) return null; return [mu, g0]; }
// the affine data of a fibre-keeping map: s-maps on rp-fibres, x-maps on p-fibres (or null)
function affData(c) {
  const i6 = induced(c, 6), i30 = induced(c, 30); if (!i6 || !i30) return null;
  const sN = [], sB = [];
  for (let d = 0; d < 6; d++) for (const [arr, side] of [[sN, 0], [sB, 1]]) {
    const pr = []; for (let ss = 0; ss < 5; ss++) { const u = U30[d][ss]; pr.push([ss, (side ? i30.fb[u] : i30.fn[u]) % 5]); }
    const af = affine(pr, 5); if (!af) return { i6, i30, sAff: false }; arr[d] = af;
  }
  const xN = new Array(30), xB = new Array(30);
  for (let F = 0; F < 30; F++) for (const [arr, off] of [[xN, 0], [xB, n]]) {
    const pr = []; for (let w = 0; w < P; w++) { const x = ENC[F % 6][F % 5][w]; pr.push([w, (c[off + x] - off) % P]); }
    const af = affine(pr, P); if (!af) return { i6, i30, sAff: true, sN, sB, xAff: false }; arr[F] = af;
  }
  return { i6, i30, sAff: true, sN, sB, xAff: true, xN, xB };
}
// Lemma 4.4 claims of one automorphism, accumulated in ctx.l44: key (D, D'', μ) -> θ
function lemma44(c, ctx, st, rec, tag) {
  const a = affData(c); if (!a || !a.sAff || !a.xAff) return;
  st['t_L44' + tag]++;
  const k = ctx.k;
  for (const D of k.Ns) for (let d = 0; d < 6; d++) {
    const b = (d + D) % 6, [mu, a0] = a.sN[d], [mu2, a1] = a.sB[b];
    if (mu !== mu2) continue; // Lemma 4.2 is tested separately
    const D2 = md(a.i6.fb[b] - a.i6.fn[d], 6), th = md(a1 - a0, 5), key = D + ',' + D2 + ',' + mu;
    // x-multipliers on the pair (one value when all slices are non-trivial)
    const lams = new Set(); for (let s = 0; s < 5; s++) { lams.add(a.xN[U30[d][s]][0]); lams.add(a.xB[U30[b][s]][0]); }
    const prev = ctx.l44.get(key);
    if (prev === undefined) ctx.l44.set(key, { th, lams: [...lams] });
    else if (prev.th !== th) {
      const ratios = new Set(); for (const l1 of lams) for (const l2 of prev.lams) { let inv = 1; while ((inv * l2) % P !== 1) inv++; ratios.add(ordMod((l1 * inv) % P, P)); }
      const sp = [...ratios].some((o) => o % 5 === 0);
      rec(sp ? 'L44spiral' : 'L44', `${tag} D=${D} D''=${D2} μ=${mu} θ=${prev.th}/${th} λ=${prev.lams}/${[...lams]} ratio-orders=${[...ratios]}`);
    }
  }
}

// y-multipliers of a class-keeping map on the two classes, from its action on Z_6 (d = (ε, y): 0=(0,0), 4=(0,1), 3=(1,0), 1=(1,1))
const ymul = (f) => [0, 1].map((e) => { const d0 = e === 0 ? 0 : 3, d1 = e === 0 ? 4 : 1; return md(f[d1] % 3 - f[d0] % 3, 3); });
function analyse(c, ctx, st, rec) {
  const s = [0]; for (let i = 1; i < n; i++) s.push(c[s[i - 1]]);
  const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]);
  const Bp = []; for (let i = 0; i < n; i++) if (ctx.AS.has(r[i] - n)) Bp.push(i);
  const key = Bp.join(',');
  let ok = ctx.partnerCache.get(key);
  if (ok === undefined) { ok = false; for (const u of units) { for (let t = 0; t < n && !ok; t++) ok = Bp.every((b) => ctx.AS.has((u * b + t) % n)); if (ok) break; } ctx.partnerCache.set(key, ok); }
  if (!ok) rec('babai', 'partner ' + JSON.stringify(Bp));
  const i2 = induced(c, 2), i6 = induced(c, 6), i30 = induced(c, 30);
  if (!(i2 && i6 && i30)) { st.notNormalForm++; return; }
  st.normalForm++;
  const k = ctx.k;
  const a30 = transl(i30.fn, 30), b30 = transl(i30.fb, 30);
  if (a30 !== null && b30 !== null) { st.t_twist++; if (a30 !== b30) rec('twist', `α'=${a30} β'=${b30}`); }
  const ym = ymul;
  const mN = ym(i6.fn), mB = ym(i6.fb);
  if (mN[0] !== mN[1] || mB[0] !== mB[1]) rec('regularity', `m=${mN} m'=${mB}`);
  st.t_mixed++; if (mN[0] !== mB[0]) rec('mixed', `m=${mN[0]} m'=${mB[0]}`);
  if (mN[0] === 2) { st.yMinus++; ctx.needKill = true; }
  const a6 = transl(i6.fn, 6), b6 = transl(i6.fb, 6);
  if (a6 !== null && b6 !== null) { st.t_sec6++; if (a6 !== b6) rec('sec6', `α=${a6} β=${b6}`); }
  st.t_row++;
  for (let d = 0; d < 6; d++) for (let D = 0; D < 6; D++) { const D2 = md(i6.fb[(d + D) % 6] - i6.fn[d], 6); if (k.cls[D] !== k.cls[D2]) { rec('row', `d=${d} D=${D}->${D2}`); d = 6; break; } }
  const a = affData(c);
  if (a && a.xAff) {
    st.t_lambda++; let bad = false;
    for (const dl of k.pos) for (let F = 0; F < 30 && !bad; F++) if (a.xN[F][0] !== a.xB[(F + dl) % 30][0]) { rec('lambda', `F=${F} δ=${dl}`); bad = true; }
    for (let F = 0; F < 30; F++) { const o = ordMod(a.xN[F][0], P); if (o % 5 === 0) { st.xMultOrd5++; break; } }
  }
  if (a && a.xAff && a.sAff) { st.t_mu++; let bad = false; for (const D of k.Ns) for (let d = 0; d < 6 && !bad; d++) if (a.sN[d][0] !== a.sB[(d + D) % 6][0]) { rec('mu', `d=${d} D=${D}`); bad = true; } }
  // Lemma 6.2: c'^6
  const c6 = power(c, 6), a6d = affData(c6);
  if (a6d && a6d.sAff && a6d.i6.fn.every((v, i) => v === i) && a6d.i6.fb.every((v, i) => v === i) && a6d.sN.every((x) => x[0] === 1) && a6d.sB.every((x) => x[0] === 1)) {
    st.t_L62++; for (const D of k.Ns) for (let d = 0; d < 6; d++) if (a6d.sN[d][1] !== a6d.sB[(d + D) % 6][1]) { rec('L62', `d=${d} D=${D} j=${a6d.sN[d][1]} j'=${a6d.sB[(d + D) % 6][1]}`); d = 6; break; }
  }
  // Lemma 4.4 on Δ = c' t^{-1}
  const Dl = compose(c, ttInv);
  lemma44(Dl, ctx, st, rec, 'D');
  // repair of section 5, case (b), sub-case Y = S_0 × Z_p: Ψ = Δ^5 on M (note class 1, block class η), identity elsewhere
  const eta = k.half === 'CN/NC' ? 0 : k.half === 'NC/CN' ? 1 : -1;
  if (eta >= 0 && k.kinds[eta] === 'S' && mN[0] === 2 && mB[0] === 2) {
    const ad = affData(Dl);
    const pre = ad && ad.sAff && ad.sN.every((x) => x[0] === 1) && ad.sB.every((x) => x[0] === 1) &&
      [0, 1].every((e) => [0, 2, 4].every((j) => ad.sN[(e + j) % 6][1] === ad.sN[e][1] && ad.sB[(e + j) % 6][1] === ad.sB[e][1]));
    const D5 = power(Dl, 5), Psi = new Array(V);
    for (let x = 0; x < n; x++) { Psi[x] = x % 2 === 1 ? D5[x] : x; Psi[n + x] = x % 2 === eta ? D5[n + x] : n + x; }
    let auto = true;
    for (let x = 0; x < n && auto; x++) for (const a of ctx.A) { const z = (x + a) % n; if (!ctx.AS.has(md(Psi[n + z] - n - Psi[x], n))) { auto = false; break; } }
    if (pre && ad.sN[1][1] !== ad.sN[0][1]) {
      st.psi5delta++; if (auto) st.psi5deltaOk++;
      // the 210 map: Δ on M with its s-part dropped class by class (notes of class 1: −σ_1, blocks of class η: −σ'_η)
      const sh = (y, sg) => ENC[y % 6][md(y % 5 - sg, 5)][y % P];
      const Q = new Array(V);
      for (let x = 0; x < n; x++) { Q[x] = x % 2 === 1 ? sh(Dl[x], ad.sN[1][1]) : x; Q[n + x] = x % 2 === eta ? n + sh(Dl[n + x] - n, ad.sB[eta][1]) : n + x; }
      let a2 = true;
      for (let x = 0; x < n && a2; x++) for (const a of ctx.A) { const z = (x + a) % n; if (!ctx.AS.has(md(Q[n + z] - n - Q[x], n))) { a2 = false; break; } }
      if (a2) st.psi210ok++; else { st.psi210fail++; rec('step210S', `σ_1=${ad.sN[1][1]} σ_0=${ad.sN[0][1]}; the 210 map fails, Δ^5 ${auto ? 'works' : 'fails'}`); }
    } // σ_1 ≠ σ_0: the case the 210 argument could not handle
    st[pre ? 't_psi5pre' : 't_psi5nopre']++; if (auto) st[pre ? 'psi5ok' : 'psi5okNoPre']++;
    if (pre && !auto) rec('psi5', 'Δ^5 on M is not an automorphism');
  }
}

// ---------- main ----------
const want = process.argv[2] === 'all' ? FAMS : process.argv[2].split(',');
for (const f of want) if (!fam[f]) throw new Error('unknown family ' + f + '; families: ' + FAMS.join(' '));
const CNT = +process.argv[3], SAMPLES = +process.argv[4], TL = +(process.argv[6] || 840) * 1000, ENUM = +(process.argv[7] || 20000), GSAMP = +(process.argv[8] || 300);
const t0 = Date.now();
const newStats = () => ({ chords: 0, rejected: 0, budgetSkip: 0, groupT: 0, exhaustive: 0, sampled: 0, elements: 0, truncated: 0, regular: 0, normalForm: 0, notNormalForm: 0,
  t_twist: 0, t_sec6: 0, t_mixed: 0, t_row: 0, t_lambda: 0, t_mu: 0, t_L62: 0, t_L44D: 0, t_L44G: 0, yMinus: 0, xMultOrd5: 0, t_qkill: 0, t_psi5pre: 0, t_psi5nopre: 0, psi5ok: 0, psi5okNoPre: 0, psi5delta: 0, psi5deltaOk: 0, psi210ok: 0, psi210fail: 0, gElems: 0, fails: {}, cases: {}, halves: {}, maxOrder: '0', secs: 0 });
const ST = {}; for (const f of want) ST[f] = newStats();
const seen = new Set(); let printed = 0;
outer: for (let it = 0; it < CNT * 50; it++) {
  const f = want[it % want.length], st = ST[f];
  if (Date.now() - t0 > TL) break;
  if (want.every((g) => ST[g].chords >= CNT)) break;
  if (st.chords >= CNT) continue;
  let A = [...new Set(fam[f]().map((x) => md(x, n)))].sort((a, b) => a - b);
  if (A.length < 3 || A.length > n - 3) { st.rejected++; continue; }
  const m0 = A[0]; A = A.map((x) => x - m0); const key = A.join(',');
  if (seen.has(key)) { st.rejected++; continue; } seen.add(key);
  if (!aperiodic(A)) { st.rejected++; continue; }
  const tc = Date.now(); chordDeadline = tc + 90000;
  const k = classify(A);
  let G; try { G = autGroup(n, A); } catch (e) { st.budgetSkip++; console.log('SKIP', f, e.message, JSON.stringify(A)); continue; }
  st.chords++;
  const ck = caseKey(k); st.cases[ck] = (st.cases[ck] || 0) + 1; st.halves[k.half] = (st.halves[k.half] || 0) + 1;
  if (BigInt(st.maxOrder) < G.order) st.maxOrder = String(G.order);
  if (G.order === BigInt(n)) { st.groupT++; st.secs += (Date.now() - tc) / 1000; continue; }
  const ctx = { A, AS: new Set(A), partnerCache: new Map(), k, l44: new Map() };
  const failsHere = {};
  const rec = (type, info) => { st.fails[type] = (st.fails[type] || 0) + 1; if (!failsHere[type]) { failsHere[type] = 1; if (printed++ < 60) console.log('FAIL', type, f, info, '|G|=' + G.order, ck, 'kinds', k.kinds, 'halves', k.half, 'chord', JSON.stringify(A)); } };
  const L = G.levels, rest = L.slice(1); let sub = 1n; for (const l of rest) sub *= BigInt(l.length);
  chordDeadline = tc + 120000;
  const check = (kk) => { if (Date.now() > chordDeadline) { st.truncated++; return; } st.elements++; const c = new Array(V); for (let x = 0; x < V; x++) c[x] = tt[kk[x]]; if (!regular(c)) return; st.regular++; analyse(c, ctx, st, rec); };
  if (sub <= BigInt(ENUM)) {
    st.exhaustive++;
    const idp = []; for (let x = 0; x < V; x++) idp.push(x);
    const dfs = (i, Pm) => { if (i === rest.length) { check(Pm); return; } for (const u of rest[i]) { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = Pm[u[x]]; dfs(i + 1, h); } };
    dfs(0, idp);
  } else {
    st.sampled++;
    for (let t = 0; t < SAMPLES; t++) {
      let g = rest[rest.length - 1][ri(rest[rest.length - 1].length)];
      for (let i = rest.length - 2; i >= 0; i--) { const u = rest[i][ri(rest[i].length)]; const h = new Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
      check(g);
    }
  }
  // uniform elements of G for Lemma 4.4
  for (let t = 0; t < GSAMP; t++) {
    let g = L[L.length - 1][ri(L[L.length - 1].length)];
    for (let i = L.length - 2; i >= 0; i--) { const u = L[i][ri(L[i].length)]; const h = new Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
    st.gElems++; lemma44(g, ctx, st, rec, 'G');
    if (ctx.needKill && !ctx.killed) { // section 5: a class-fixing element with y-multiplier products -1 on notes and on blocks
      const i2 = induced(g, 2), i6 = induced(g, 6);
      if (i2 && i6 && i2.fn[0] === 0 && i2.fb[0] === 0) { const yN = ymul(i6.fn), yB = ymul(i6.fb); if (yN[0] !== yN[1] && yB[0] !== yB[1]) ctx.killed = true; }
    }
  }
  if (ctx.needKill) { st.t_qkill++; if (!ctx.killed) rec('qkill?', 'no killing element among ' + GSAMP + ' samples'); }
  st.secs += (Date.now() - tc) / 1000;
  if (Date.now() - t0 > TL) break outer;
}
for (const f of want) ST[f].secs = Math.round(ST[f].secs);
console.log('SUMMARY ' + JSON.stringify({ P, seed: +process.argv[5], wall: Math.round((Date.now() - t0) / 1000), fams: ST }));

function merge(files) {
  const fs = require('fs'); const tot = {}; let wall = 0;
  const add = (a, b) => { for (const [k, v] of Object.entries(b)) { if (typeof v === 'number') a[k] = (a[k] || 0) + v; else if (typeof v === 'string') a[k] = (BigInt(a[k] || '0') < BigInt(v) ? v : a[k] || '0'); else { a[k] = a[k] || {}; add(a[k], v); } } };
  for (const f of files) for (const line of fs.readFileSync(f, 'utf8').split('\n')) if (line.startsWith('SUMMARY ')) { const o = JSON.parse(line.slice(8)); wall = Math.max(wall, o.wall); for (const [k, v] of Object.entries(o.fams)) { tot[k] = tot[k] || {}; add(tot[k], v); } }
  const all = {}; for (const v of Object.values(tot)) add(all, v);
  for (const [k, v] of Object.entries(tot)) console.log(k, JSON.stringify(v));
  console.log('TOTAL', JSON.stringify(all)); console.log('max wall', wall, 's');
}
