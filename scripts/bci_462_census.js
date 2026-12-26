// A census of structured aperiodic chords on 462 = 2·3·7·11 notes, testing the case split of
// notes/problems/bci-210-proof.md read at q = 3, r = 7, p = 11 (where q | r − 1), by computer
// (read-only: nothing here is used by a proof). Adapted from scripts/bci_210_census.js.
// Coordinates: a note x is (d, s, w) = (x mod 6, x mod 7, x mod 11), d = (x mod 2, x mod 3);
// p-fibres are the classes of x mod 42, rp-fibres of x mod 6, classes of x mod 2.
// For each chord: its case (c = number of r-components, Gap A, B = joining rows with a
// non-trivial slice, kinds of the rows, types of the halves), its web group G (bci_web_aut.js),
// and the regular elements c' of the coset t·G_v (v the first base point): when |G_v| <= ENUM the
// coset is listed whole, otherwise SAMPLES elements are drawn uniformly. Each regular c' is checked for
//   babai   its partner chord is an affine image of A (so c' is conjugate to T in G);
//   twist   (section 8) translations u+α', v+β' on Z_42 have α' = β';
//   sec6    (section 6) translations d+α, d+β on Z_6 have α = β;
//   mixed   (Lemma 5.2) the y-multipliers on note and block classes agree;
//   row     (Lemma 4.3) rows carried to rows in their AGL(1,7) × AGL(1,11) orbit;
//   lambda  (fibre lemma) x-multipliers agree across every non-trivial slice (when x-affine);
//   mu      (Lemma 4.2) s-multipliers agree across every row of N* (when s- and x-affine);
//   tele    (Lemma 6.2) the product of the s-multipliers around the r-components is 1;
//   classR  (section 7, new at 462) for c' acting on Z_6 by one translation and affine in s, the
//           map Φ_0 = t^{u'} c'^{-u'} on the r-component Γ_u (u' ≡ u mod c, every choice of the
//           representatives), followed by an x-translation τ_u on Γ_u, is searched for a web
//           automorphism; it fixes every rp-fibre and has s-multiplier j_0/j_u on Γ_u, so it
//           kills the class of c' at level r whatever the multiplier group Q is. Counted by c and
//           by whether the ratios j_u/j_0 have order 3 (the case q | r − 1 brings in).
// Usage: node scripts/bci_462_census.js FAMILIES COUNT SAMPLES SEED TIMELIMIT_S [ENUM] [CLSMAX]
//   FAMILIES comma-separated, or all; list them with `node scripts/bci_462_census.js list`.
//   node scripts/bci_462_census.js merge FILE...   adds up the SUMMARY lines of several runs.
'use strict';
const path = require('path');
const n = 462, V = 924, NR = 7, NP = 11, NF = 42, FULL = 2047;
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));

if (process.argv[2] === 'merge') { merge(process.argv.slice(3)); process.exit(0); }

const { autGroup: autGroupRef, haar } = require(path.join(__dirname, 'bci_web_aut.js'));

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
  const budget = { left: +(process.env.BCI_BUDGET || 1e4) };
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
const ENC = []; for (let d = 0; d < 6; d++) { ENC.push([]); for (let s = 0; s < NR; s++) ENC[d].push(new Array(NP)); }
for (let x = 0; x < n; x++) ENC[x % 6][x % NR][x % NP] = x;
const E4 = (e, y, z, w) => ENC[md(3 * md(e, 2) + 4 * md(y, 3), 6)][md(z, NR)][md(w, NP)]; // (x mod 2, x mod 3, x mod 7, x mod 11)
const UF = []; for (let d = 0; d < 6; d++) { UF.push([]); for (let s = 0; s < NR; s++) UF[d].push(ENC[d][s][0] % NF); }
const unitOf = (u6, u7, u11) => { for (const u of units) if (u % 6 === u6 && u % NR === u7 && u % NP === u11) return u; throw new Error('unit'); };
const ord7 = (m) => { let k = 1, x = md(m, 7); while (x !== 1) { x = (x * m) % 7; k++; if (k > 7) return 0; } return k; };

// ---------- chords as tables: M[D][s] is the slice A_{D,s} as an 11-bit mask ----------
const fromTable = (M) => { const A = []; for (let D = 0; D < 6; D++) for (let s = 0; s < NR; s++) for (let w = 0; w < NP; w++) if (M[D][s] >> w & 1) A.push(ENC[D][s][w]); return A; };
const toTable = (A) => { const M = []; for (let D = 0; D < 6; D++) M.push(new Array(NR).fill(0)); for (const x of A) M[x % 6][x % NR] |= 1 << (x % NP); return M; };
const aglMask = (m, c, e) => { let r = 0; for (let w = 0; w < NP; w++) if (m >> w & 1) r |= 1 << md(c * w + e, NP); return r; };
const randNT = () => 1 + ri(FULL - 1);
function makePool() { const a = randNT(), b = randNT(); return [0, FULL, a, b, aglMask(a, 1, 1 + ri(NP - 1)), aglMask(a, 2 + ri(NP - 2), ri(NP))]; }
const nontriv = (pool) => pool.filter((m) => m !== 0 && m !== FULL);
const constRow = (m) => new Array(NR).fill(m);
const isConst = (r) => r.every((m) => m === r[0]);
const hasNT = (r) => r.some((m) => m !== 0 && m !== FULL);
const dilOrbit = (o, grp) => { if (o === 0) return 0; let best = o; for (const g of grp) best = Math.min(best, md(g * o, NR)); return best; };
function rowOfKind(kind, pool) {
  const P = nontriv(pool);
  if (kind === 'E') return constRow(0);
  if (kind === 'F') return constRow(FULL);
  if (kind === 'X') return constRow(P[ri(P.length)]);
  if (kind === 'S') { for (;;) { const r = []; for (let s = 0; s < NR; s++) r.push(rnd() < 0.5 ? 0 : FULL); if (!isConst(r)) return r; } }
  for (;;) { // 'N': non-constant with a non-trivial slice; reflection-symmetric, order-3 dilation-symmetric, one special layer, or generic
    const ty = ri(4), c = ri(NR), r = new Array(NR), pick = () => pool[ri(pool.length)];
    if (ty === 0) { for (let s = 0; s < NR; s++) { const t = md(c - s, NR); r[s] = r[t] !== undefined ? r[t] : pick(); } }
    else if (ty === 3) { const val = new Map(); for (let s = 0; s < NR; s++) { const k = dilOrbit(md(s - c, NR), [2, 4]); if (!val.has(k)) val.set(k, pick()); r[s] = val.get(k); } }
    else if (ty === 1) { const a = pick(), b = pick(); for (let s = 0; s < NR; s++) r[s] = s === c ? a : b; }
    else for (let s = 0; s < NR; s++) r[s] = pick();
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
fam.given = () => { const L = JSON.parse(process.env.BCI_CHORDS); return L[(fam.given.i = ((fam.given.i ?? -1) + 1)) % L.length]; }; // chords from the environment
fam.random = () => { const A = new Set([0]); const k = 10 + ri(200); while (A.size < k) A.add(ri(n)); return [...A]; };
fam.nested = () => { // tied slices: X_δ for δ in Z_42 from a few options
  const pool = makePool(), A = [];
  for (let d = 0; d < 6; d++) for (let s = 0; s < NR; s++) { const m = pool[ri(4)]; for (let w = 0; w < NP; w++) if (m >> w & 1) A.push(ENC[d][s][w]); }
  return A;
};
fam.tw3s = () => { // new at 462: rows over each class tied along y by s -> μ s + t, μ of order 3 mod 7
  const A = [];
  for (let e = 0; e < 2; e++) {
    const m7 = [2, 4][ri(2)], t7 = ri(NR), pool = makePool();
    let Y = []; for (let z = 0; z < NR; z++) { const m = pool[ri(4)]; for (let w = 0; w < NP; w++) if (m >> w & 1) Y.push([z, w]); }
    if (e === 1 && rnd() < 0.3) { for (let y = 0; y < 3; y++) { const pl = makePool(); for (let z = 0; z < NR; z++) { const m = pl[ri(6)]; for (let w = 0; w < NP; w++) if (m >> w & 1) A.push(E4(e, y, z, w)); } } continue; }
    for (let y = 0; y < 3; y++) { for (const [z, w] of Y) A.push(E4(e, y, z, w)); Y = Y.map(([z, w]) => [md(m7 * z + t7, NR), w]); }
  }
  return A;
};
fam.tw7 = () => { // rows tied along Z_6 by an affine map of Z_7 × Z_11
  const m7 = 1 + ri(6), m11 = [1, 10][ri(2)], A = [];
  const pool = makePool(); let Y = []; for (let z = 0; z < NR; z++) { const m = pool[ri(4)]; for (let w = 0; w < NP; w++) if (m >> w & 1) Y.push([z, w]); }
  const t7 = ri(NR), t11 = ri(NP);
  for (let k = 0; k < 6; k++) { for (const [z, w] of Y) A.push(E4(k, k, z, w)); Y = Y.map(([z, w]) => [md(m7 * z + t7, NR), md(m11 * w + t11, NP)]); }
  return A;
};
fam.symc = () => { // rows symmetric about the common centre s = 0 (reflection or order-3 dilation)
  const pool = makePool(), M = [], gen = rnd() < 0.5 ? ri(6) : -1, grp = rnd() < 0.5 ? [6] : [2, 4];
  for (let d = 0; d < 6; d++) {
    const ty = d === gen ? 3 : ri(3), f = new Array(NR), pick = () => pool[ri(pool.length)];
    if (ty === 0) f.fill(pick()); else if (ty === 1) { const val = new Map(); for (let s = 0; s < NR; s++) { const k = dilOrbit(s, grp); if (!val.has(k)) val.set(k, pick()); f[s] = val.get(k); } }
    else if (ty === 2) { const a = pick(), b = pick(); for (let s = 0; s < NR; s++) f[s] = s === 0 ? a : b; } else for (let s = 0; s < NR; s++) f[s] = pick();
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
// new at 462: chords carrying a regular automorphism c'_0 : (d, s, x) -> (d+1, μ_{d mod c} s + σ_d, x+1) on
// notes, the same with μ_{(b − D0) mod c} on blocks, with ∏ μ_u = 1 and ratios of order 3 or 6. The rows of
// D0 + cZ_6 are invariant under s -> μ_u s (so they may be non-constant); the others are constant in s.
const MUV = {
  2: [[2, 4], [4, 2], [3, 5], [5, 3], [6, 6]],
  3: [[2, 2, 2], [4, 4, 4], [1, 2, 4], [1, 4, 2], [2, 1, 4], [2, 4, 1], [4, 1, 2], [4, 2, 1], [3, 3, 4], [5, 5, 2], [3, 5, 1], [6, 6, 1]],
  6: [[2, 2, 2, 2, 2, 2], [1, 2, 4, 1, 2, 4], [2, 1, 1, 4, 1, 1], [3, 1, 1, 1, 1, 5], [2, 4, 2, 4, 2, 4], [1, 1, 2, 1, 1, 4]],
};
function famMu(c) {
  return () => {
    const pool = makePool(), D0 = ri(6), mu = MUV[c][ri(MUV[c].length)], grp = [...new Set(mu)], M = [];
    const mustNT = () => { for (;;) { const val = new Map(), r = new Array(NR); for (let s = 0; s < NR; s++) { const k = dilOrbit(s, grp); if (!val.has(k)) val.set(k, pool[ri(pool.length)]); r[s] = val.get(k); } if (!isConst(r)) return r; } };
    for (let D = 0; D < 6; D++) {
      if (md(D - D0, c) === 0) M.push(D === D0 || rnd() < 0.85 ? mustNT() : rowOfKind(pickKind(['E', 'F', 'X']), pool));
      else M.push(rowOfKind(pickKind(['E', 'F', 'X', 'X', 'X']), pool));
    }
    let A = fromTable(M);
    if (rnd() < 0.3) A = symmetrize(A, [units[ri(units.length)]]);
    return A;
  };
}
fam.mu2 = famMu(2); fam.mu3 = famMu(3); fam.mu6 = famMu(6);
fam.mu3b = () => { // c = 3 with 3 ∉ π(H_p): D0 non-trivial, D0+3 with trivial slices only, B-rows of the parity of D0
  const pool = makePool(), D0 = ri(6), mu = MUV[3][ri(8)], grp = [...new Set(mu)], M = new Array(6);
  const inv = (triv) => { for (;;) { const val = new Map(), r = new Array(NR); for (let s = 0; s < NR; s++) { const k = dilOrbit(s, grp); if (!val.has(k)) val.set(k, triv ? [0, FULL][ri(2)] : pool[ri(pool.length)]); r[s] = val.get(k); } if (!isConst(r) && (triv || hasNT(r))) return r; } };
  M[D0] = inv(false); M[md(D0 + 3, 6)] = inv(true);
  for (const k of [2, 4]) M[md(D0 + k, 6)] = rowOfKind(rnd() < 0.8 ? 'X' : pickKind(['E', 'F']), pool);
  for (const k of [1, 5]) M[md(D0 + k, 6)] = rowOfKind(pickKind(['E', 'F']), pool);
  return fromTable(M);
};
fam.gapA = () => { // wreath type: A = (B × Z_11) ∪ (A ∩ V), V the layer s = s0
  const pool = makePool(), s0 = ri(NR), pf = 0.15 + 0.5 * rnd(), M = [];
  for (let D = 0; D < 6; D++) { const r = []; for (let s = 0; s < NR; s++) r.push(s === s0 ? (rnd() < 0.7 ? nontriv(pool)[ri(4)] : pool[ri(2)]) : rnd() < pf ? FULL : 0); M.push(r); }
  return fromTable(M);
};
fam.six = () => { // c = 6, B non-empty, D0 with a non-trivial slice; often symmetrized by a multiplier with a non-square x-part
  const pool = makePool(), D0 = ri(6), Bd = md(D0 + 1 + ri(5), 6), M = [];
  for (let D = 0; D < 6; D++) M.push(D === D0 ? rowOfKind('N', pool) : D === Bd ? rowOfKind('X', pool) : rowOfKind(pickKind(['E', 'F', 'X']), pool));
  let A = fromTable(M);
  if (rnd() < 0.7) A = symmetrize(A, [unitOf(1, 1 + ri(6), [2, 6, 7, 8, 10][ri(5)])]);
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
fam.kindper = () => { // A_{D+k} = Φ(A_D), Φ ∈ AGL(1,7) × AGL(1,11) of order dividing 6/k (k = 2: s-multiplier of order 3)
  const pool = makePool(), k = [1, 2, 2, 3][ri(4)];
  let a7 = 1, b7 = 0, a11 = 1, b11 = 0;
  if (k === 3) { if (rnd() < 0.6) { a7 = 6; b7 = ri(NR); } if (rnd() < 0.6) { a11 = 10; b11 = ri(NP); } }
  else if (k === 2) { a7 = [1, 2, 4][ri(3)]; b7 = a7 === 1 ? 0 : ri(NR); }
  else { a7 = 1 + ri(6); b7 = a7 === 1 ? 0 : ri(NR); if (rnd() < 0.5) { a11 = 10; b11 = ri(NP); } }
  const M = [];
  for (let D = 0; D < k; D++) M[D] = rowOfKind(pickKind(['E', 'F', 'X', 'S', 'N', 'N']), pool);
  for (let D = k; D < 6; D++) { const r = M[D - k], q = new Array(NR); for (let s = 0; s < NR; s++) q[md(a7 * s + b7, NR)] = aglMask(r[s], a11, b11); M[D] = q; }
  return fromTable(M);
};
fam.orbit = () => { // unions of orbits of a multiplier subgroup (often one with an order-3 part mod 7)
  const gens = []; for (let i = 0; i < 1 + ri(2); i++) gens.push(rnd() < 0.5 ? unitOf([1, 5][ri(2)], [2, 4][ri(2)], 1 + ri(10)) : units[ri(units.length)]);
  const A = []; for (let i = 0; i < 1 + ri(6); i++) A.push(ri(n));
  return symmetrize(A, gens);
};
fam.symm = () => { // a structured chord made symmetric under one random multiplier
  const base = ['c1', 'c2', 'c3', 'c6', 'gapA', 'mixed', 'kindper', 'six', 'mu3', 'tw3s'][ri(10)];
  return symmetrize(fam[base](), [units[ri(units.length)]]);
};
const FAMS = Object.keys(fam);
if (process.argv[2] === 'list') { console.log(FAMS.join(' ')); process.exit(0); }
if (process.argv[2] === 'validate') { // group orders against bci_web_aut.js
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
const AGL7 = []; for (let a = 1; a < NR; a++) for (let b = 0; b < NR; b++) AGL7.push([a, b]);
const MASKMAP = []; for (let c = 1; c < NP; c++) for (let e = 0; e < NP; e++) { const t = new Int32Array(FULL + 1); for (let m = 0; m <= FULL; m++) t[m] = aglMask(m, c, e); MASKMAP.push(t); }
function rowClass(r) { // canonical form of a row under AGL(1,7) × AGL(1,11)
  let best = null;
  for (const [a, b] of AGL7) for (const t of MASKMAP) { const q = new Array(NR); for (let s = 0; s < NR; s++) q[(a * s + b) % NR] = t[r[s]]; const k = q.join('.'); if (best === null || k < best) best = k; }
  return best;
}
function minPeriod(pat) { for (const k of [1, 2, 3, 6]) { let ok = true; for (let D = 0; D < 6; D++) if (pat[(D + k) % 6] !== pat[D]) ok = false; if (ok) return k; } }
function classify(A) {
  const M = toTable(A), Ns = [];
  for (let D = 0; D < 6; D++) if (!isConst(M[D])) Ns.push(D);
  let g = 6; for (const D of Ns) g = gcd(g, D - Ns[0]); const c = Ns.length ? g : 0;
  const pos = []; for (let D = 0; D < 6; D++) for (let s = 0; s < NR; s++) if (M[D][s] !== 0 && M[D][s] !== FULL) pos.push(UF[D][s]);
  let gp = NF; for (const u of pos) gp = gcd(gp, u - pos[0]);
  const gapA = pos.length > 0 && gp % NR === 0;
  const NS = new Set(Ns);
  const kinds = M.map((r, D) => NS.has(D) ? (hasNT(r) ? 'N' : 'S') : r[0] === 0 ? 'E' : r[0] === FULL ? 'F' : 'X');
  const Brows = c ? [0, 1, 2, 3, 4, 5].filter((D) => md(D - Ns[0], c) !== 0 && hasNT(M[D])) : [];
  const half = [0, 1].map((eta) => { const rs = [eta, eta + 2, eta + 4].map((D) => M[D]); const cst = rs.every((r) => r.join() === rs[0].join()); return !cst ? 'NC' : rs[0].every((m) => m === rs[0][0] && (m === 0 || m === FULL)) ? 'CT' : 'CN'; });
  const cls = M.map(rowClass); const ids = new Map(); const orb = cls.map((k) => { if (!ids.has(k)) ids.set(k, String.fromCharCode(97 + ids.size)); return ids.get(k); });
  return { M, Ns, c, gp, gapA, kinds: kinds.join(''), kindPer: minPeriod(kinds), orbits: orb.join(''), orbPer: minPeriod(orb), cls, B: Brows.length > 0, half: half.join('/'), pos };
}
const caseKey = (k) => `c=${k.c} gapA=${k.gapA ? 1 : 0} B=${k.B ? 1 : 0}`;
function aperiodic(A) { const S = new Set(A); for (const p of [231, 154, 66, 42]) if (A.every((a) => S.has((a + p) % n))) return false; return true; }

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
const compose = (a, b) => { const r = new Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; }; // a after b
const inverse = (a) => { const r = new Array(V); for (let x = 0; x < V; x++) r[a[x]] = x; return r; };
const tpow = (k) => { const r = new Array(V); for (let x = 0; x < n; x++) { r[x] = md(x + k, n); r[n + x] = n + md(x + k, n); } return r; };
const XT = []; for (let tau = 0; tau < NP; tau++) XT.push(NF * md(5 * tau, NP)); // 42·k ≡ τ (mod 11), ≡ 0 (mod 42)
function sMults(c) { // s-multipliers of c on the note and block rp-fibres, or null if not affine in s
  const i42 = induced(c, NF); if (!i42) return null;
  const mN = [], mB = [];
  for (let d = 0; d < 6; d++) for (const [mu, side] of [[mN, 0], [mB, 1]]) {
    const pr = []; for (let ss = 0; ss < NR; ss++) { const u = UF[d][ss]; pr.push([ss, (side ? i42.fb[u] : i42.fn[u]) % NR]); }
    const af = affine(pr, NR); if (!af) return null; mu[d] = af[0];
  }
  return { mN, mB };
}
// Section 7's Φ_0 = t^{u'} c'^{-u'} on Γ_u with an x-translation τ_u, searched over representatives u' and τ.
function classR(c1, ctx, st, rec, xAff) {
  const k = ctx.k, c = k.c, D0 = k.Ns[0];
  if (!(c === 2 || c === 3 || c === 6)) return;
  const sm = sMults(c1); if (!sm) return;
  const mu = []; for (let u = 0; u < c; u++) mu.push(sm.mN[u]);
  let prod = 1; for (const m of mu) prod = (prod * m) % NR;
  if (prod !== 1) rec('tele', `mu=${mu}`);
  const ratios = []; let r = 1; for (let u = 0; u < c; u++) { ratios.push(r); r = (r * mu[u]) % NR; }
  const o3 = ratios.some((x) => ord7(x) % 3 === 0) ? 'o3' : 'o12';
  const key = `c=${c} ${o3}`; const cs = st.classR[key] = st.classR[key] || { tested: 0, plain: 0, reps: 0, tau: 0, ds: 0, fail: 0, failXaff: 0 };
  if (ctx.clsDone >= ctx.CLSMAX) return; ctx.clsDone++;
  cs.tested++;
  const inv = inverse(c1), P = [tpow(0)]; for (let i = 1; i < 6; i++) P.push(compose(inv, P[i - 1])); // P[i] = c'^{-i}
  const comp = new Array(V); for (let x = 0; x < n; x++) { comp[x] = md(x % 6, c); comp[n + x] = md(x % 6 - D0, c); }
  // pieces: an r-component cut by the shadows (cosets of pi(H_p) in Z_6) of the p-components
  const g6 = k.pos.length ? gcd(k.gp, 6) : 1, v0 = k.pos.length ? k.pos[0] % 6 : 0, NPc = c * g6;
  const pc = new Array(V); for (let x = 0; x < n; x++) { pc[x] = comp[x] * g6 + md(x % 6, g6); pc[n + x] = comp[n + x] * g6 + md(x % 6 - v0, g6); }
  const AS = ctx.AS, Al = ctx.A;
  const repChoices = []; const per = 6 / c;
  const rec2 = (u, cur) => { if (u === c) { repChoices.push(cur.slice()); return; } for (let j = 0; j < per; j++) { cur.push(u + c * j); rec2(u + 1, cur); cur.pop(); } };
  rec2(0, []);
  let best = null;
  for (const [reps, dsOnly] of repChoices.map((r) => [r, false]).concat(repChoices.map((r) => [r, true]))) {
    if (dsOnly && best) break;
    const phi = new Array(V);
    for (let x = 0; x < V; x++) { const up = reps[comp[x]]; const y = P[up][x]; phi[x] = y < n ? md(y + up, n) : n + md(y - n + up, n); }
    if (dsOnly) for (let x = 0; x < V; x++) { const side = x < n ? 0 : n, y = phi[x] - side, xx = x - side; phi[x] = side + ENC[y % 6][y % NR][xx % NP]; } // the (d, s)-part, x unchanged
    // sanity: fixes every rp-fibre
    let fixes = true; for (let x = 0; x < V && fixes; x++) if (phi[x] % 6 !== x % 6 && (phi[x] - n) % 6 !== x % 6) fixes = false;
    if (!fixes) { rec('phiFibre', `reps=${reps}`); continue; }
    // allowed δ = τ_b − τ_a for each ordered pair (a note component, b block component)
    const allow = []; for (let a = 0; a < NPc; a++) { allow.push([]); for (let b = 0; b < NPc; b++) allow[a].push(FULL); }
    let dead = false;
    for (let y = 0; y < n && !dead; y++) for (const a of Al) {
      const z = n + (y + a) % n, ca = pc[y], cb = pc[z];
      let m = allow[ca][cb]; if (!m) continue;
      const w = md(phi[z] - n - phi[y], n);
      for (let dl = 0; dl < NP; dl++) if (m >> dl & 1) { if (!AS.has((w + XT[dl]) % n)) m &= ~(1 << dl); }
      allow[ca][cb] = m; if (!m) { dead = true; break; }
    }
    if (dead) continue;
    // solve τ (τ_0 = 0) by search
    const tau = new Array(NPc).fill(-1); tau[0] = 0; let bud = 2e5;
    const okPair = (a, b) => tau[a] < 0 || tau[b] < 0 || (allow[a][b] >> md(tau[b] - tau[a], NP) & 1);
    const dfs = (u) => { if (u === NPc) return true; if (bud-- < 0) return false; for (let v = 0; v < NP; v++) { tau[u] = v; let ok = true; for (let w = 0; w <= u && ok; w++) ok = okPair(w, u) && okPair(u, w); if (ok && dfs(u + 1)) return true; } tau[u] = -1; return false; };
    let ok = true; for (let a = 0; a < NPc; a++) if (!(allow[a][a] & 1)) ok = false;
    if (!ok) { rec('phiInner', `reps=${reps}`); continue; }
    if (!dfs(1)) continue;
    const plainReps = reps.every((x, u) => x === u), zeroTau = tau.every((x) => x === 0);
    const grade = dsOnly ? 'ds' : plainReps && zeroTau ? 'plain' : plainReps ? 'tau' : 'reps';
    if (!best || grade === 'plain' || (grade === 'tau' && best === 'reps')) best = grade;
    if (best === 'plain') break;
  }
  if (best) cs[best]++; else { cs.fail++; if (xAff) cs.failXaff++; rec('classR', `c=${c} mu=${mu} xAff=${xAff}`); }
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
  const i2 = induced(c, 2), i6 = induced(c, 6), iF = induced(c, NF);
  if (i2) st.keep2++; if (i6) st.keep6++; if (iF) st.keep42++;
  if (!(i2 && i6 && iF)) { st.notNormalForm++; return; }
  const k = ctx.k;
  const aF = transl(iF.fn, NF), bF = transl(iF.fb, NF);
  if (aF !== null && bF !== null) { st.t_twist++; if (aF !== bF) rec('twist', `α'=${aF} β'=${bF}`); } else st.nonTranslF++;
  const ym = (f) => [0, 1].map((e) => { const d0 = e === 0 ? 0 : 3, d1 = e === 0 ? 4 : 1; return md(f[d1] % 3 - f[d0] % 3, 3); });
  const mN = ym(i6.fn), mB = ym(i6.fb);
  if (mN[0] !== mN[1] || mB[0] !== mB[1]) rec('regularity', `m=${mN} m'=${mB}`);
  st.t_mixed++; if (mN[0] !== mB[0]) rec('mixed', `m=${mN[0]} m'=${mB[0]}`);
  const a6 = transl(i6.fn, 6), b6 = transl(i6.fb, 6);
  let ty;
  if (a6 !== null && b6 !== null) { st.t_sec6++; if (a6 !== b6) { rec('sec6', `α=${a6} β=${b6}`); ty = 'U'; } else ty = 'T'; }
  else ty = mN[0] === 2 ? 'M' : 'A';
  st.z6type[ty] = (st.z6type[ty] || 0) + 1; if (ty !== 'T') ctx.twisted[ty] = (ctx.twisted[ty] || 0) + 1;
  st.t_row++;
  for (let d = 0; d < 6; d++) for (let D = 0; D < 6; D++) { const D2 = md(i6.fb[(d + D) % 6] - i6.fn[d], 6); if (k.cls[D] !== k.cls[D2]) { rec('row', `d=${d} D=${D}->${D2}`); d = 6; break; } }
  const sm = sMults(c), sAff = !!sm;
  const laN = new Array(NF), laB = new Array(NF); let xAff = true;
  for (let F = 0; F < NF && xAff; F++) for (const [la, off] of [[laN, 0], [laB, n]]) {
    const pr = []; for (let w = 0; w < NP; w++) { const x = ENC[F % 6][F % NR][w]; pr.push([w, (c[off + x] - off) % NP]); }
    const af = affine(pr, NP); if (!af) { xAff = false; break; } la[F] = af[0];
  }
  if (xAff) { st.t_lambda++; let bad = false; for (const dl of k.pos) for (let F = 0; F < NF && !bad; F++) if (laN[F] !== laB[(F + dl) % NF]) { rec('lambda', `F=${F} δ=${dl}`); bad = true; } }
  if (sAff) { st.sAff++; if (sm.mN.some((m) => m === 2 || m === 4)) st.mu3++; if (sm.mN.some((m) => ord7(m) % 3 === 0) && new Set(sm.mN).size > 1) st.mu3var++; }
  if (xAff && sAff) { st.t_mu++; let bad = false; for (const D of k.Ns) for (let d = 0; d < 6 && !bad; d++) if (sm.mN[d] !== sm.mB[(d + D) % 6]) { rec('mu', `d=${d} D=${D}`); bad = true; } }
  if (xAff) { const nsq = laN.some((l) => [2, 6, 7, 8, 10].includes(l)); if (nsq) st.nonSquareX++; }
  // section 7: c' acting on Z_6 by one generator on both sides; replace by the power acting as t
  if (ty === 'T' && sAff && (a6 === 1 || a6 === 5)) {
    let c1 = c; if (a6 === 5) { c1 = c; for (let i = 1; i < 5; i++) c1 = compose(c, c1); } // c'^5 acts by +25 = +1
    classR(c1, ctx, st, rec, xAff);
  }
}

// ---------- main ----------
const want = process.argv[2] === 'all' ? FAMS : process.argv[2].split(',');
for (const f of want) if (!fam[f]) throw new Error('unknown family ' + f + '; families: ' + FAMS.join(' '));
const CNT = +process.argv[3], SAMPLES = +process.argv[4], TL = +(process.argv[6] || 840) * 1000, ENUM = +(process.argv[7] || 20000), CLSMAX = +(process.argv[8] || 40);
const t0 = Date.now();
const newStats = () => ({ chords: 0, rejected: 0, budgetSkip: 0, groupT: 0, exhaustive: 0, sampled: 0, elements: 0, regular: 0, keep2: 0, keep6: 0, keep42: 0, notNormalForm: 0, nonTranslF: 0,
  t_twist: 0, t_sec6: 0, t_mixed: 0, t_row: 0, t_lambda: 0, t_mu: 0, sAff: 0, mu3: 0, mu3var: 0, nonSquareX: 0, z6type: {}, classR: {}, fails: {}, cases: {}, halves: {}, kindPer: {}, twistedChords: {}, maxOrder: '0', secs: 0 });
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
  if (G.order === 462n) { st.groupT++; st.secs += (Date.now() - tc) / 1000; continue; }
  const ctx = { AS: new Set(A), A, partnerCache: new Map(), k, twisted: {}, clsDone: 0, CLSMAX };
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
    for (let t = 0; t < SAMPLES && Date.now() - t0 < TL + 60000; t++) {
      let g = rest[rest.length - 1][ri(rest[rest.length - 1].length)];
      for (let i = rest.length - 2; i >= 0; i--) { const u = rest[i][ri(rest[i].length)]; const h = new Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
      check(g);
    }
  }
  const tw = Object.keys(ctx.twisted);
  if (tw.length) { const tk = `${tw.sort().join('')} kind${k.kindPer}/orb${k.orbPer}`; st.twistedChords[tk] = (st.twistedChords[tk] || 0) + 1; }
  st.secs += (Date.now() - tc) / 1000;
  console.log('PARTIAL ' + JSON.stringify({ seed: +process.argv[5], wall: Math.round((Date.now() - t0) / 1000), fams: ST }));
  if (Date.now() - t0 > TL) break outer;
}
for (const f of want) ST[f].secs = Math.round(ST[f].secs);
console.log('SUMMARY ' + JSON.stringify({ seed: +process.argv[5], wall: Math.round((Date.now() - t0) / 1000), fams: ST }));

function merge(files) {
  const fs = require('fs'); const tot = {}; let wall = 0;
  const add = (a, b) => { for (const [k, v] of Object.entries(b)) { if (typeof v === 'number') a[k] = (a[k] || 0) + v; else if (typeof v === 'string') a[k] = (BigInt(a[k] || '0') < BigInt(v) ? v : a[k] || '0'); else { a[k] = a[k] || {}; add(a[k], v); } } };
  for (const f of files) { const lines = fs.readFileSync(f, 'utf8').split('\n'); let use = lines.filter((l) => l.startsWith('SUMMARY ')); if (!use.length) use = lines.filter((l) => l.startsWith('PARTIAL ')).slice(-1); for (const line of use) { const o = JSON.parse(line.slice(8)); wall = Math.max(wall, o.wall); for (const [k, v] of Object.entries(o.fams)) { tot[k] = tot[k] || {}; add(tot[k], v); } } }
  const all = {}; for (const v of Object.values(tot)) add(all, v);
  for (const [k, v] of Object.entries(tot)) console.log(k, JSON.stringify(v));
  console.log('TOTAL', JSON.stringify(all)); console.log('max wall', wall, 's');
}
