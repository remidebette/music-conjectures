// A census of structured aperiodic chords on 210 = 2·3·5·7 notes, testing the case split of
// notes/problems/bci-210-proof.md by computer (read-only: nothing here is used by a proof).
// Coordinates as in that note: a note x is (d, s, w) = (x mod 6, x mod 5, x mod 7), d = (x mod 2,
// x mod 3); p-fibres are the classes of x mod 30, rp-fibres of x mod 6, classes of x mod 2.
// For each chord: its case (c = number of r-components, Gap A, B = joining rows with a
// non-trivial slice, kinds of the rows, types of the halves), its web group G (bci_web_aut.js),
// and the regular elements c' of the coset t·G_v (v the first base point): every regular cyclic
// subgroup has exactly one generator there, so when |G_v| <= ENUM the coset is listed whole (an
// exhaustive check of the chord), and otherwise SAMPLES elements of it are drawn uniformly. Each
// regular c' is checked for
//   babai   its partner chord is an affine image of A (so c' is conjugate to T in G);
//   keep    whether it keeps the p-fibres, rp-fibres and classes (not required: the proof
//           conjugates first; counted only);
//   and, when it keeps them, the statements of the proof that do not depend on a normalisation:
//   twist   (section 8) translations u+α', v+β' on Z_30 have α' = β';
//   sec6    (section 6) translations d+α, d+β on Z_6 have α = β;
//   mixed   (Lemma 5.2) the y-multipliers on note and block classes agree;
//   row     (Lemma 4.3) the row carried from a pair of rp-fibres is in the orbit of the row under
//           AGL(1,5) × AGL(1,7);
//   lambda  (fibre lemma) when c' is affine in x on every p-fibre, the x-multipliers agree across
//           every non-trivial slice;
//   mu      (Lemma 4.2) when c' is affine in s and in x everywhere, the s-multipliers agree
//           across every row of N*.
// It also records the kind pattern of the rows over Z_6 (and its least period) and the regular
// c' whose action on Z_6 is twisted (not one translation on both sides, or multiplier -1).
// Usage: node scripts/bci_210_census.js FAMILIES COUNT SAMPLES SEED TIMELIMIT_S [ENUM]
//   FAMILIES comma-separated, or all; list them with `node scripts/bci_210_census.js list`.
//   node scripts/bci_210_census.js merge FILE...   adds up the SUMMARY lines of several runs.
'use strict';
const path = require('path');
const n = 210, V = 420;
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));

if (process.argv[2] === 'merge') { merge(process.argv.slice(3)); process.exit(0); }

const { autGroup: autGroupRef, haar } = require(path.join(__dirname, 'bci_web_aut.js'));

// ---------- the web group, faster: the stabilizer chain of bci_web_aut.js's autGroup, with
// hashed colour refinement and orbits closed under the elements already found (a point already
// in the orbit is not searched for). Same output shape: { order, gens, levels }. ----------
const R1 = new Int32Array(1024), R2 = new Int32Array(1024);
{ let h = 0x9e3779b9; for (let i = 0; i < 1024; i++) { h = Math.imul(h ^ (h >>> 15), 0x85ebca6b) ^ i; R1[i] = h; h = Math.imul(h ^ (h >>> 13), 0xc2b2ae35) + i; R2[i] = h; } }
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
let seed = +(process.argv[5] || 1);
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const ENC = []; for (let d = 0; d < 6; d++) { ENC.push([]); for (let s = 0; s < 5; s++) ENC[d].push(new Array(7)); }
for (let x = 0; x < n; x++) ENC[x % 6][x % 5][x % 7] = x;
const E4 = (e, y, z, w) => ENC[md(3 * md(e, 2) + 4 * md(y, 3), 6)][md(z, 5)][md(w, 7)]; // (x mod 2, x mod 3, x mod 5, x mod 7)
const U30 = []; for (let d = 0; d < 6; d++) { U30.push([]); for (let s = 0; s < 5; s++) U30[d].push(ENC[d][s][0] % 30); }
const unitOf = (u6, u5, u7) => { for (const u of units) if (u % 6 === u6 && u % 5 === u5 && u % 7 === u7) return u; throw new Error('unit'); };

// ---------- chords as tables: M[D][s] is the slice A_{D,s} as a 7-bit mask ----------
const FULL = 127;
const fromTable = (M) => { const A = []; for (let D = 0; D < 6; D++) for (let s = 0; s < 5; s++) for (let w = 0; w < 7; w++) if (M[D][s] >> w & 1) A.push(ENC[D][s][w]); return A; };
const toTable = (A) => { const M = []; for (let D = 0; D < 6; D++) M.push([0, 0, 0, 0, 0]); for (const x of A) M[x % 6][x % 5] |= 1 << (x % 7); return M; };
const aglMask = (m, c, e) => { let r = 0; for (let w = 0; w < 7; w++) if (m >> w & 1) r |= 1 << md(c * w + e, 7); return r; };
const randNT = () => 1 + ri(126);
function makePool() { const a = randNT(), b = randNT(); return [0, FULL, a, b, aglMask(a, 1, 1 + ri(6)), aglMask(a, [2, 3, 4, 5, 6][ri(5)], ri(7))]; }
const nontriv = (pool) => pool.filter((m) => m !== 0 && m !== FULL);
const constRow = (m) => [m, m, m, m, m];
const isConst = (r) => r.every((m) => m === r[0]);
const hasNT = (r) => r.some((m) => m !== 0 && m !== FULL);
function rowOfKind(kind, pool) {
  const P = nontriv(pool);
  if (kind === 'E') return constRow(0);
  if (kind === 'F') return constRow(FULL);
  if (kind === 'X') return constRow(P[ri(P.length)]);
  if (kind === 'S') { for (;;) { const r = []; for (let s = 0; s < 5; s++) r.push(rnd() < 0.5 ? 0 : FULL); if (!isConst(r)) return r; } }
  for (;;) { // 'N': non-constant with a non-trivial slice; reflection-symmetric, one special layer, or generic
    const ty = ri(3), c = ri(5), r = new Array(5), pick = () => pool[ri(pool.length)];
    if (ty === 0) { for (let s = 0; s < 5; s++) { const t = md(c - s, 5); r[s] = r[t] !== undefined ? r[t] : pick(); } }
    else if (ty === 1) { const a = pick(), b = pick(); for (let s = 0; s < 5; s++) r[s] = s === c ? a : b; }
    else for (let s = 0; s < 5; s++) r[s] = pick();
    if (!isConst(r) && hasNT(r)) return r;
  }
}
const pickKind = (ks) => ks[ri(ks.length)];
function symmetrize(A, gens) { // union of the orbits of A under the multipliers gens
  const S = new Set(A.map((x) => md(x, n))); const q = [...S];
  for (let i = 0; i < q.length; i++) for (const u of gens) { const y = (u * q[i]) % n; if (!S.has(y)) { S.add(y); q.push(y); } }
  return [...S];
}

// ---------- families ----------
const fam = {};
fam.random = () => { const A = new Set([0]); const k = 10 + ri(95); while (A.size < k) A.add(ri(n)); return [...A]; };
fam.nested = () => { // tied slices: X_δ for δ in Z_30 from a few options
  const pool = makePool(), A = [];
  for (let d = 0; d < 6; d++) for (let s = 0; s < 5; s++) { const m = pool[ri(4)]; for (let w = 0; w < 7; w++) if (m >> w & 1) A.push(ENC[d][s][w]); }
  return A;
};
fam.tw35 = () => { // rows over each class tied by x-multipliers 2 or 4
  const m7 = [2, 4][ri(2)], A = [];
  for (let e = 0; e < 2; e++) {
    const pool = makePool(); let Y = []; for (let z = 0; z < 5; z++) { const m = pool[ri(4)]; for (let w = 0; w < 7; w++) if (m >> w & 1) Y.push([z, w]); }
    const t7 = ri(7);
    for (let y = 0; y < 3; y++) { for (const [z, w] of Y) A.push(E4(e, y, z, w)); Y = Y.map(([z, w]) => [z, md(m7 * w + t7, 7)]); }
  }
  return A;
};
fam.tw5 = () => { // rows tied along Z_6 by an affine map of Z_5 × Z_7
  const m5 = [1, 4][ri(2)], m7 = [1, 2, 4][ri(3)], A = [];
  const pool = makePool(); let Y = []; for (let z = 0; z < 5; z++) { const m = pool[ri(4)]; for (let w = 0; w < 7; w++) if (m >> w & 1) Y.push([z, w]); }
  const t5 = ri(5), t7 = ri(7);
  for (let k = 0; k < 6; k++) { for (const [z, w] of Y) A.push(E4(k, k, z, w)); Y = Y.map(([z, w]) => [md(m5 * z + t5, 5), md(m7 * w + t7, 7)]); }
  return A;
};
fam.symc = () => { // rows symmetric about the common centre s = 0
  const pool = makePool(), M = [], gen = rnd() < 0.5 ? ri(6) : -1;
  for (let d = 0; d < 6; d++) {
    const ty = d === gen ? 3 : ri(3), f = new Array(5), pick = () => pool[ri(pool.length)];
    if (ty === 0) f.fill(pick()); else if (ty === 1) { for (let s = 0; s < 5; s++) { const t = md(-s, 5); f[s] = t < s ? f[t] : pick(); } }
    else if (ty === 2) { const a = pick(), b = pick(); for (let s = 0; s < 5; s++) f[s] = s === 0 ? a : b; } else for (let s = 0; s < 5; s++) f[s] = pick();
    M.push(f);
  }
  return fromTable(M);
};
function famC(c) { // N* chosen so that H = c Z_6 (c = 6 / |H| r-components)
  return () => {
    const pool = makePool(), D0 = ri(6); let Ns;
    if (c === 6) Ns = [D0];
    else if (c === 3) Ns = [D0, D0 + 3];
    else if (c === 2) Ns = rnd() < 0.5 ? [D0, D0 + 2] : [D0, D0 + 2, D0 + 4];
    else { Ns = [D0, D0 + [1, 5][ri(2)]]; for (let k = 0; k < 6; k++) if (rnd() < 0.3) Ns.push(D0 + k); }
    const NS = new Set(Ns.map((D) => md(D, 6))), M = [];
    for (let D = 0; D < 6; D++) M.push(NS.has(D) ? rowOfKind(rnd() < 0.75 ? 'N' : 'S', pool) : rowOfKind(pickKind(['E', 'F', 'X', 'X']), pool));
    return fromTable(M);
  };
}
fam.c1 = famC(1); fam.c2 = famC(2); fam.c3 = famC(3); fam.c6 = famC(6);
fam.gapA = () => { // wreath type: A = (B × Z_7) ∪ (A ∩ V), V the layer s = s0
  const pool = makePool(), s0 = ri(5), pf = 0.15 + 0.5 * rnd(), M = [];
  for (let D = 0; D < 6; D++) { const r = []; for (let s = 0; s < 5; s++) r.push(s === s0 ? (rnd() < 0.7 ? nontriv(pool)[ri(4)] : pool[ri(2)]) : rnd() < pf ? FULL : 0); M.push(r); }
  return fromTable(M);
};
fam.six = () => { // c = 6, B non-empty, D0 with a non-trivial slice; often symmetrized by a multiplier with a non-square x-part
  const pool = makePool(), D0 = ri(6), Bd = md(D0 + 1 + ri(5), 6), M = [];
  for (let D = 0; D < 6; D++) M.push(D === D0 ? rowOfKind('N', pool) : D === Bd ? rowOfKind('X', pool) : rowOfKind(pickKind(['E', 'F', 'X']), pool));
  let A = fromTable(M);
  if (rnd() < 0.7) A = symmetrize(A, [unitOf(1, 1 + ri(4), [3, 5, 6][ri(3)])]);
  return A;
};
fam.mixed = () => { // one half constant (rows equal), the other not
  const pool = makePool(), eta = ri(2), Y = rowOfKind(pickKind(['E', 'F', 'X', 'S', 'N']), pool), M = [];
  for (;;) {
    for (let D = 0; D < 6; D++) M[D] = D % 2 === eta ? Y : rowOfKind(pickKind(['E', 'F', 'X', 'S', 'N', 'N']), pool);
    const o = [0, 2, 4].map((k) => M[md(1 - eta + k, 6)].join(','));
    if (new Set(o).size > 1) break;
  }
  return fromTable(M);
};
fam.kindper = () => { // A_{D+k} = Φ(A_D), Φ ∈ AGL(1,5) × AGL(1,7) of order dividing 6/k: kind patterns periodic in Z_6
  const pool = makePool(), k = [1, 2, 3][ri(3)];
  let a5 = 1, b5 = 0, a7 = 1, b7 = 0;
  if (k === 3) { if (rnd() < 0.6) { a5 = 4; b5 = ri(5); } if (rnd() < 0.6) { a7 = 6; b7 = ri(7); } }
  else if (k === 2) { a7 = [1, 2, 4][ri(3)]; b7 = a7 === 1 ? 0 : ri(7); }
  else { if (rnd() < 0.5) { a5 = 4; b5 = ri(5); } a7 = 1 + ri(6); b7 = a7 === 1 ? 0 : ri(7); }
  const M = [];
  for (let D = 0; D < k; D++) M[D] = rowOfKind(pickKind(['E', 'F', 'X', 'S', 'N', 'N']), pool);
  for (let D = k; D < 6; D++) { const r = M[D - k], q = new Array(5); for (let s = 0; s < 5; s++) q[md(a5 * s + b5, 5)] = aglMask(r[s], a7, b7); M[D] = q; }
  return fromTable(M);
};
fam.orbit = () => { // unions of orbits of a multiplier subgroup
  const gens = []; for (let i = 0; i < 1 + ri(2); i++) gens.push(units[ri(units.length)]);
  const A = []; for (let i = 0; i < 1 + ri(5); i++) A.push(ri(n));
  return symmetrize(A, gens);
};
fam.symm = () => { // a structured chord made symmetric under one random multiplier
  const base = ['c1', 'c2', 'c3', 'c6', 'gapA', 'mixed', 'kindper', 'six'][ri(8)];
  return symmetrize(fam[base](), [units[ri(units.length)]]);
};
const FAMS = Object.keys(fam);
if (process.argv[2] === 'list') { console.log(FAMS.join(' ')); process.exit(0); }
if (process.argv[2] === 'validate') { // node scripts/bci_210_census.js validate COUNT _ SEED: group orders against bci_web_aut.js
  let ok = 0, bad = 0; seed = +(process.argv[5] || 1);
  for (let i = 0; i < +process.argv[3]; i++) {
    const f = FAMS[i % FAMS.length]; const A = [...new Set(fam[f]().map((x) => md(x, n)))];
    let a, b, t1 = Date.now(); try { a = autGroup(n, A).order; } catch (e) { a = 'budget'; } const t2 = Date.now();
    try { b = autGroupRef(n, A).order; } catch (e) { b = 'budget'; } const t3 = Date.now();
    if (String(a) === String(b)) ok++; else { bad++; console.log('MISMATCH', f, String(a), String(b), JSON.stringify(A)); }
    console.log(f, String(a), String(b), (t2 - t1) + 'ms', (t3 - t2) + 'ms');
  }
  console.log({ ok, bad }); process.exit(0);
}

// ---------- classification ----------
const AGL5 = []; for (let a = 1; a < 5; a++) for (let b = 0; b < 5; b++) AGL5.push([a, b]);
const MASKMAP = []; for (let c = 1; c < 7; c++) for (let e = 0; e < 7; e++) { const t = new Array(128); for (let m = 0; m < 128; m++) t[m] = aglMask(m, c, e); MASKMAP.push(t); }
function rowClass(r) { // canonical form of a row under AGL(1,5) × AGL(1,7)
  let best = null;
  for (const [a, b] of AGL5) for (const t of MASKMAP) { const q = new Array(5); for (let s = 0; s < 5; s++) q[(a * s + b) % 5] = t[r[s]]; const k = q.join('.'); if (best === null || k < best) best = k; }
  return best;
}
function minPeriod(pat) { for (const k of [1, 2, 3, 6]) { let ok = true; for (let D = 0; D < 6; D++) if (pat[(D + k) % 6] !== pat[D]) ok = false; if (ok) return k; } }
function classify(A) {
  const M = toTable(A), Ns = [];
  for (let D = 0; D < 6; D++) if (!isConst(M[D])) Ns.push(D);
  let g = 6; for (const D of Ns) g = gcd(g, D - Ns[0]); const c = Ns.length ? g : 0;
  const pos = []; for (let D = 0; D < 6; D++) for (let s = 0; s < 5; s++) if (M[D][s] !== 0 && M[D][s] !== FULL) pos.push(U30[D][s]);
  let gp = 30; for (const u of pos) gp = gcd(gp, u - pos[0]);
  const gapA = pos.length > 0 && gp % 5 === 0;
  const NS = new Set(Ns);
  const kinds = M.map((r, D) => NS.has(D) ? (hasNT(r) ? 'N' : 'S') : r[0] === 0 ? 'E' : r[0] === FULL ? 'F' : 'X');
  const Brows = c ? [0, 1, 2, 3, 4, 5].filter((D) => md(D - Ns[0], c) !== 0 && hasNT(M[D])) : [];
  const half = [0, 1].map((eta) => { const rs = [eta, eta + 2, eta + 4].map((D) => M[D]); const cst = rs.every((r) => r.join() === rs[0].join()); return !cst ? 'NC' : rs[0].every((m) => m === rs[0][0] && (m === 0 || m === FULL)) ? 'CT' : 'CN'; });
  const cls = M.map(rowClass); const ids = new Map(); const orb = cls.map((k) => { if (!ids.has(k)) ids.set(k, String.fromCharCode(97 + ids.size)); return ids.get(k); });
  return { M, Ns, c, gp, gapA, kinds: kinds.join(''), kindPer: minPeriod(kinds), orbits: orb.join(''), orbPer: minPeriod(orb), cls, B: Brows.length > 0, half: half.join('/'), pos };
}
const caseKey = (k) => `c=${k.c} gapA=${k.gapA ? 1 : 0} B=${k.B ? 1 : 0}`;
function aperiodic(A) { const S = new Set(A); for (const p of [105, 70, 42, 30]) if (A.every((a) => S.has((a + p) % n))) return false; return true; }

// ---------- checks on one regular element ----------
const tt = []; for (let x = 0; x < n; x++) tt.push((x + 1) % n); for (let x = 0; x < n; x++) tt.push(n + (x + 1) % n);
function regular(c) {
  let x = 0, k = 0; do { x = c[x]; k++; } while (x !== 0 && k <= n); if (k !== n) return false;
  x = n; k = 0; do { x = c[x]; k++; } while (x !== n && k <= n); return k === n;
}
function induced(c, m) { // the maps of c on residues mod m (notes, blocks), or null if c does not keep them
  const fn = new Array(m).fill(-1), fb = new Array(m).fill(-1);
  for (let x = 0; x < n; x++) {
    const a = x % m, b = c[x] % m, e = (c[n + x] - n) % m;
    if (fn[a] < 0) fn[a] = b; else if (fn[a] !== b) return null;
    if (fb[a] < 0) fb[a] = e; else if (fb[a] !== e) return null;
  }
  return { fn, fb };
}
const transl = (f, m) => { const a = md(f[0], m); for (let u = 0; u < m; u++) if (f[u] !== md(u + a, m)) return null; return a; };
function affine(pairs, m) { // pairs [u, f(u)] over Z_m; [mult, shift] or null
  const f = new Map(pairs); const g0 = f.get(0), mu = md(f.get(1) - g0, m);
  for (const [u, v] of pairs) if (v !== md(mu * u + g0, m)) return null; return [mu, g0];
}

function analyse(c, ctx, st, rec) {
  // Babai
  const s = [0]; for (let i = 1; i < n; i++) s.push(c[s[i - 1]]);
  const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]);
  const Bp = []; for (let i = 0; i < n; i++) if (ctx.AS.has(r[i] - n)) Bp.push(i);
  const key = Bp.join(',');
  let ok = ctx.partnerCache.get(key);
  if (ok === undefined) { ok = false; for (const u of units) { for (let t = 0; t < n && !ok; t++) ok = Bp.every((b) => ctx.AS.has((u * b + t) % n)); if (ok) break; } ctx.partnerCache.set(key, ok); }
  if (!ok) rec('babai', '');
  const i2 = induced(c, 2), i6 = induced(c, 6), i30 = induced(c, 30);
  if (i2) st.keep2++; if (i6) st.keep6++; if (i30) st.keep30++;
  if (!(i2 && i6 && i30)) { st.notNormalForm++; return; } // the analysis below needs all three systems kept
  const k = ctx.k;
  // Z_30 (twist lemma)
  const a30 = transl(i30.fn, 30), b30 = transl(i30.fb, 30);
  if (a30 !== null && b30 !== null) { st.t_twist++; if (a30 !== b30) rec('twist', `α'=${a30} β'=${b30}`); } else st.nonTransl30++;
  // Z_6: classes and y-multipliers
  const ym = (f) => [0, 1].map((e) => { const d0 = e === 0 ? 0 : 3, d1 = e === 0 ? 4 : 1; return md(f[d1] % 3 - f[d0] % 3, 3); }); // d=(e,y): (0,0)=0,(0,1)=4,(1,0)=3,(1,1)=1
  const mN = ym(i6.fn), mB = ym(i6.fb);
  if (mN[0] !== mN[1] || mB[0] !== mB[1]) rec('regularity', `m=${mN} m'=${mB}`);
  st.t_mixed++; if (mN[0] !== mB[0]) rec('mixed', `m=${mN[0]} m'=${mB[0]}`);
  const a6 = transl(i6.fn, 6), b6 = transl(i6.fb, 6);
  let ty;
  if (a6 !== null && b6 !== null) { st.t_sec6++; if (a6 !== b6) { rec('sec6', `α=${a6} β=${b6}`); ty = 'U'; } else ty = 'T'; }
  else ty = mN[0] === 2 ? 'M' : 'A'; // M: y-multiplier -1; A: multiplier 1 on y but not one translation
  st.z6type[ty] = (st.z6type[ty] || 0) + 1; if (ty !== 'T') ctx.twisted[ty] = (ctx.twisted[ty] || 0) + 1;
  // Lemma 4.3: rows carried to rows in their AGL orbit
  st.t_row++;
  for (let d = 0; d < 6; d++) for (let D = 0; D < 6; D++) { const D2 = md(i6.fb[(d + D) % 6] - i6.fn[d], 6); if (k.cls[D] !== k.cls[D2]) { rec('row', `d=${d} D=${D}->${D2}`); d = 6; break; } }
  // s-maps on rp-fibres and x-maps on p-fibres
  const muN = [], muB = []; let sAff = true;
  for (let d = 0; d < 6 && sAff; d++) for (const [mu, side] of [[muN, 0], [muB, 1]]) {
    const pr = []; for (let ss = 0; ss < 5; ss++) { const u = U30[d][ss]; pr.push([ss, (side ? i30.fb[u] : i30.fn[u]) % 5]); }
    const af = affine(pr, 5); if (!af) { sAff = false; break; } mu[d] = af[0];
  }
  const laN = new Array(30), laB = new Array(30); let xAff = true;
  for (let F = 0; F < 30 && xAff; F++) for (const [la, off] of [[laN, 0], [laB, n]]) {
    const pr = []; for (let w = 0; w < 7; w++) { const x = ENC[F % 6][F % 5][w]; pr.push([w, (c[off + x] - off) % 7]); }
    const af = affine(pr, 7); if (!af) { xAff = false; break; } la[F] = af[0];
  }
  if (xAff) { st.t_lambda++; let bad = false; for (const dl of k.pos) for (let F = 0; F < 30 && !bad; F++) if (laN[F] !== laB[(F + dl) % 30]) { rec('lambda', `F=${F} δ=${dl}`); bad = true; } }
  if (xAff && sAff) { st.t_mu++; let bad = false; for (const D of k.Ns) for (let d = 0; d < 6 && !bad; d++) if (muN[d] !== muB[(d + D) % 6]) { rec('mu', `d=${d} D=${D}`); bad = true; } }
  if (xAff) { const nsq = laN.some((l) => l === 3 || l === 5 || l === 6); if (nsq) st.nonSquareX++; }
}

// ---------- main ----------
const want = process.argv[2] === 'all' ? FAMS : process.argv[2].split(',');
for (const f of want) if (!fam[f]) throw new Error('unknown family ' + f + '; families: ' + FAMS.join(' '));
const CNT = +process.argv[3], SAMPLES = +process.argv[4], TL = +(process.argv[6] || 840) * 1000, ENUM = +(process.argv[7] || 20000);
const t0 = Date.now();
const newStats = () => ({ chords: 0, rejected: 0, budgetSkip: 0, groupT: 0, exhaustive: 0, sampled: 0, elements: 0, regular: 0, keep2: 0, keep6: 0, keep30: 0, notNormalForm: 0, nonTransl30: 0,
  t_twist: 0, t_sec6: 0, t_mixed: 0, t_row: 0, t_lambda: 0, t_mu: 0, nonSquareX: 0, z6type: {}, fails: {}, cases: {}, halves: {}, kindPer: {}, twistedChords: {}, maxOrder: '0', secs: 0 });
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
  const tc = Date.now();
  const k = classify(A);
  let G; try { G = autGroup(n, A); } catch (e) { st.budgetSkip++; console.log('SKIP', f, e.message, JSON.stringify(A)); continue; }
  st.chords++;
  const ck = caseKey(k); st.cases[ck] = (st.cases[ck] || 0) + 1; st.halves[k.half] = (st.halves[k.half] || 0) + 1;
  const pk = `kind${k.kindPer}/orb${k.orbPer}`; st.kindPer[pk] = (st.kindPer[pk] || 0) + 1;
  if (BigInt(st.maxOrder) < G.order) st.maxOrder = String(G.order);
  if (G.order === 210n) { st.groupT++; st.secs += (Date.now() - tc) / 1000; continue; }
  const ctx = { AS: new Set(A), partnerCache: new Map(), k, twisted: {} };
  const failsHere = {};
  const rec = (type, info) => { st.fails[type] = (st.fails[type] || 0) + 1; if (!failsHere[type]) { failsHere[type] = 1; if (printed++ < 40) console.log('FAIL', type, f, info, '|G|=' + G.order, ck, 'kinds', k.kinds, 'chord', JSON.stringify(A)); } };
  const L = G.levels, rest = L.slice(1); let sub = 1n; for (const l of rest) sub *= BigInt(l.length);
  const check = (kk) => { st.elements++; const c = new Array(V); for (let x = 0; x < V; x++) c[x] = tt[kk[x]]; if (!regular(c)) return; st.regular++; analyse(c, ctx, st, rec); };
  if (sub <= BigInt(ENUM)) {
    st.exhaustive++;
    const idp = []; for (let x = 0; x < V; x++) idp.push(x);
    const dfs = (i, P) => { if (i === rest.length) { check(P); return; } for (const u of rest[i]) { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = P[u[x]]; dfs(i + 1, h); } };
    dfs(0, idp);
  } else {
    st.sampled++;
    for (let t = 0; t < SAMPLES; t++) {
      let g = rest[rest.length - 1][ri(rest[rest.length - 1].length)];
      for (let i = rest.length - 2; i >= 0; i--) { const u = rest[i][ri(rest[i].length)]; const h = new Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
      check(g);
    }
  }
  const tw = Object.keys(ctx.twisted);
  if (tw.length) { const tk = `${tw.sort().join('')} kind${k.kindPer}/orb${k.orbPer}`; st.twistedChords[tk] = (st.twistedChords[tk] || 0) + 1; if (printed++ < 40) console.log('TWISTED', f, JSON.stringify(ctx.twisted), '|G|=' + G.order, ck, 'kinds', k.kinds, 'orbits', k.orbits, 'chord', JSON.stringify(A)); }
  st.secs += (Date.now() - tc) / 1000;
  if (Date.now() - t0 > TL) break outer;
}
for (const f of want) ST[f].secs = Math.round(ST[f].secs);
console.log('SUMMARY ' + JSON.stringify({ seed: +process.argv[5], wall: Math.round((Date.now() - t0) / 1000), fams: ST }));

function merge(files) {
  const fs = require('fs'); const tot = {}; let wall = 0;
  const add = (a, b) => { for (const [k, v] of Object.entries(b)) { if (typeof v === 'number') a[k] = (a[k] || 0) + v; else if (typeof v === 'string') a[k] = (BigInt(a[k] || '0') < BigInt(v) ? v : a[k] || '0'); else { a[k] = a[k] || {}; add(a[k], v); } } };
  for (const f of files) for (const line of fs.readFileSync(f, 'utf8').split('\n')) if (line.startsWith('SUMMARY ')) { const o = JSON.parse(line.slice(8)); wall = Math.max(wall, o.wall); for (const [k, v] of Object.entries(o.fams)) { tot[k] = tot[k] || {}; add(tot[k], v); } }
  const all = {}; for (const v of Object.values(tot)) add(all, v);
  for (const [k, v] of Object.entries(tot)) console.log(k, JSON.stringify(v));
  console.log('TOTAL', JSON.stringify(all)); console.log('max wall', wall, 's');
}
