// Spiral rows on n = 2qp (q < p odd primes, q | p − 1), tested against the 2qp proof of
// notes/problems/bci-2qp-draft.md (read-only: nothing here is used by a proof).
// Coordinates: a note x is (ε, y, w) = (x mod 2, x mod q, x mod p); p-fibres are the classes of
// x mod 2q, a fibre is (ε, y). Half η of a chord A is A ∩ (η + 2Z); its slices are
// X_{η,y} = {a mod p : a ∈ A, a ≡ η mod 2, a ≡ y mod q} ⊂ Z_p (the slice between note fibre (ε, y0)
// and block fibre (ε + η, y0 + y)). A *spiral half* has X_{η,y} = f^{k y}(X), f(w) = λ(w − z) + z
// with λ of order q in Z_p^× (it exists exactly when q | p − 1), X non-trivial and not f-invariant.
// For each chord: aperiodicity, the web group G (stabiliser chain, code of bci_330_census.js), then
// every regular element of the coset t·G_0 (all of them when |G_0| <= ENUM, else SAMPLES random
// ones); each regular c' is checked for
//   babai     its partner chord is an affine image of A (Babai: c' conjugate to T in G);
// and, when c' keeps the p-fibres and is affine on them in y and in w (the proof's normal form):
//   twist     translations u + α, v + β on Z_{2q} have α = β (twist lemma);
//   lambda    w-multipliers agree across every non-trivial slice (fibre lemma, K' affine);
//   twist2    the product of w-multipliers along c' from a p-component back to it is 1 (twist step 2);
//   regm      m_0 m_1 = 1 and m'_0 m'_1 = 1 (class step, step 1);
//   mixed     a mixed half (m_ε ≠ m'_{ε+η}) is constant (class step, step 2);
//   caseC     two non-constant halves give m = +1 (class step, case (c) excludes m = −1);
// and counts regular elements whose w-multipliers have order divisible by q ("spiral multipliers").
// Usage: node scripts/bci_2qp_spiral.js Q P FAMILIES COUNT SAMPLES SEED TIMELIMIT_S [ENUM]
//   FAMILIES: comma list or 'all' (spiral, tied, orbit, symm, mixed, kinds, random)
'use strict';
const path = require('path');
const { haar } = require(path.join(__dirname, 'bci_web_aut.js'));
const Q = +process.argv[2], P = +process.argv[3], n = 2 * Q * P, V = 2 * n, FULL = 2 ** P - 1;
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const bit = (m, w) => Math.floor(m / 2 ** w) % 2; // masks up to 31 bits, kept as plain numbers
const setb = (m, w) => (bit(m, w) ? m : m + 2 ** w);

// ---------- the web group (as in bci_330_census.js) ----------
const R1 = new Int32Array(4096), R2 = new Int32Array(4096);
{ let h = 0x9e3779b9; for (let i = 0; i < 4096; i++) { h = Math.imul(h ^ (h >>> 15), 0x85ebca6b) ^ i; R1[i] = h; h = Math.imul(h ^ (h >>> 13), 0xc2b2ae35) + i; R2[i] = h; } }
let chordDeadline = Infinity;
function refineF(g, ca, cb) {
  const Vn = g.length; let before = new Set(ca).size;
  for (;;) {
    const id = new Map(), ka = new Array(Vn), kb = new Array(Vn);
    for (const [c, k] of [[ca, ka], [cb, kb]]) for (let x = 0; x < Vn; x++) { let h1 = 0, h2 = 0; for (const y of g[x]) { h1 = (h1 + R1[c[y] & 4095]) | 0; h2 = (h2 + Math.imul(R2[c[y] & 4095], R2[c[y] & 4095] | 1)) | 0; } k[x] = c[x] + ':' + h1 + ':' + h2; }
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
  let order = 1n; const levels = [], bases = []; const idp = []; for (let x = 0; x < Vn; x++) idp.push(x);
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
      const f = searchF(g, na, nb, budget); if (f) { lg.push(f); close(); }
    }
    order *= BigInt(reps.size); levels.push([...reps.values()]); bases.push(v);
    const nc = c.slice(); nc[v] = fresh; refineF(g, nc, nc.slice()); c = nc;
  }
  return { order, levels, bases };
}

// ---------- coordinates ----------
let seed = +(process.argv[7] || 1);
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
const ENC = [[], []]; for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) ENC[e].push(new Array(P));
for (let x = 0; x < n; x++) ENC[x % 2][x % Q][x % P] = x;
const FIB = [[], []]; for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) FIB[e].push(ENC[e][y][0] % (2 * Q));
const LAMQ = []; for (let a = 2; a < P; a++) if (ordMod(a, P) === Q) LAMQ.push(a);
if (!LAMQ.length) console.log('note: q does not divide p − 1, no spiral multiplier; families fall back to random multipliers');
const lam = () => (LAMQ.length ? LAMQ[ri(LAMQ.length)] : 2 + ri(P - 2));
const aglMask = (m, c, e) => { let r = 0; for (let w = 0; w < P; w++) if (bit(m, w)) r = setb(r, md(c * w + e, P)); return r; };
const randNT = () => 1 + ri(FULL - 1);
const powm = (a, k) => { let r = 1; for (let i = 0; i < md(k, P - 1); i++) r = (r * a) % P; return r; };
const fpow = (m, l, z, j) => { const c = powm(l, j); return aglMask(m, c, md(z - c * z, P)); }; // f^j, f(w) = l(w − z) + z
// f-invariant mask: a union of <l>-orbits about z
function symMask(l, z) { for (;;) { let r = 0; if (rnd() < 0.5) r = setb(r, z); const seenO = new Set(); for (let d = 1; d < P; d++) { if (seenO.has(d)) continue; const take = rnd() < 0.4; let e = d; do { seenO.add(e); if (take) r = setb(r, md(z + e, P)); e = (e * l) % P; } while (e !== d); } if (r !== 0 && r !== FULL) return r; } }
const isConst = (h) => h.every((m) => m === h[0]);
const nt = (m) => m !== 0 && m !== FULL;
// halves: arrays of Q masks, index y
function half(kind, l, z) {
  if (l === undefined) l = lam(); if (z === undefined) z = ri(P);
  const h = new Array(Q);
  switch (kind) {
    case 'E': h.fill(0); return h;
    case 'F': h.fill(FULL); return h;
    case 'C': h.fill(randNT()); return h;
    case 'Csym': h.fill(symMask(l, z)); return h;
    case 'K': for (;;) { for (let y = 0; y < Q; y++) h[y] = rnd() < 0.5 ? 0 : FULL; if (!isConst(h)) return h; }
    case 'Sp': { // spiral X_y = f^{k y}(X), possibly rotated in y
      for (;;) { const X = randNT(), k = 1 + ri(Q - 1), o = ri(Q); for (let y = 0; y < Q; y++) h[md(y + o, Q)] = fpow(X, l, z, k * y); if (!isConst(h)) return h; } }
    case 'SpTr': { // λ-tied with extra translations: X_y = λ^{k y} X + τ_y (no spiral symmetry in general)
      const X = randNT(), k = 1 + ri(Q - 1); for (let y = 0; y < Q; y++) h[y] = aglMask(X, powm(l, k * y), ri(P)); return h; }
    case 'SpPart': { // spiral on some y, trivial on the others
      for (;;) { const X = randNT(), k = 1 + ri(Q - 1); for (let y = 0; y < Q; y++) h[y] = rnd() < 0.6 ? fpow(X, l, z, k * y) : rnd() < 0.5 ? 0 : FULL; if (!isConst(h)) return h; } }
    case 'SpRefl': { // spiral with a reflection: X_{-y} = X_y (y ↦ −y with w unchanged)
      for (;;) { const X = symMask(l === 2 ? 2 : l, z), Y = randNT(); for (let y = 0; y < Q; y++) { const yy = Math.min(y, md(-y, Q)); h[y] = yy === 0 ? X : fpow(Y, l, z, yy); } if (!isConst(h)) return h; } }
    case 'R': for (let y = 0; y < Q; y++) h[y] = rnd() < 0.15 ? (rnd() < 0.5 ? 0 : FULL) : randNT(); return h;
    default: throw new Error(kind);
  }
}
const fromHalves = (H) => { const A = []; for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) for (let w = 0; w < P; w++) if (bit(H[e][y], w)) A.push(ENC[e][y][w]); return A; };
const toHalves = (A) => { const H = [new Array(Q).fill(0), new Array(Q).fill(0)]; for (const x of A) H[x % 2][x % Q] = setb(H[x % 2][x % Q], x % P); return H; };
const pick = (a) => a[ri(a.length)];
const NC = ['Sp', 'Sp', 'SpTr', 'SpPart', 'SpRefl', 'R', 'K'];
const fam = {
  spiral() { const l = lam(), z = ri(P); return fromHalves([half('Sp', l, z), half(pick(['Sp', 'Sp', 'C', 'Csym', 'E', 'F', 'K', 'R', 'SpPart']), rnd() < 0.5 ? l : lam(), rnd() < 0.5 ? z : ri(P))]).map((x) => x); },
  tied() { // half 1 = image of half 0 under (y ↦ a y + b, w ↦ μ w + c), μ a power of λ
    const l = lam(), z = ri(P), h0 = half(pick(['Sp', 'Sp', 'SpTr', 'R', 'SpPart']), l, z), a = 1 + ri(Q - 1), b = ri(Q), mu = powm(l, ri(Q)), c = ri(P), h1 = new Array(Q);
    for (let y = 0; y < Q; y++) h1[md(a * y + b, Q)] = aglMask(h0[y], mu, c); return fromHalves(rnd() < 0.5 ? [h0, h1] : [h1, h0]); },
  orbit() { // unions of orbits of <u> (and maybe −1), u ≡ λ mod p, about a centre
    const l = lam(), um = 1 + ri(Q - 1); const u = units.find((v) => v % P === l && v % Q === um && v % 2 === 1); const neg = rnd() < 0.4; const S = new Set(); const z = ri(n);
    for (let k = 0; k < 1 + ri(4); k++) { let x = ri(n); for (let i = 0; i < 4 * n; i++) { S.add(md(x + z, n)); if (neg) S.add(md(-x + z, n)); x = (x * u) % n; } }
    if (rnd() < 0.3) S.add(ri(n)); return [...S]; },
  symm() { // a spiral chord closed under a multiplier u (w-part a power of λ, y-part random), about a centre
    const l = lam(), z = ri(P); let A = fromHalves([half('Sp', l, z), half(pick(['Sp', 'C', 'Csym', 'K', 'R']), l, z)]);
    const uw = powm(l, 1 + ri(Q - 1)), uy = 1 + ri(Q - 1); const u = units.find((v) => v % P === uw && v % Q === uy); const c = ENC[0][0][z]; const S = new Set();
    for (const a of A) { let x = md(a - c, n); for (let i = 0; i < 2 * n; i++) { S.add(md(x + c, n)); x = (x * u) % n; } } return [...S]; },
  mixed() { const l = lam(), z = ri(P); return fromHalves([half(pick(['C', 'Csym']), l, z), half(pick(NC), l, z)]); },
  kinds() { const l = lam(), z = ri(P); return fromHalves([half(pick(['E', 'F', 'K']), l, z), half(pick(['Sp', 'SpPart', 'SpRefl', 'Csym']), l, z)]); },
  random() { const A = []; const k = 3 + ri(n / 2 - 2); const S = new Set(); while (S.size < k) S.add(ri(n)); return [...S]; },
};
const FAMS = Object.keys(fam);
function aperiodic(A) { const S = new Set(A); for (const s of [n / 2, n / Q, n / P]) if (A.every((a) => S.has((a + s) % n))) return false; return true; }
function halfKind(h) { if (isConst(h)) return nt(h[0]) ? 'CN' : 'CT'; return h.some(nt) ? 'NC' : 'NCk'; }

// ---------- analysis of one regular element ----------
const tt = []; for (let x = 0; x < n; x++) tt.push((x + 1) % n); for (let x = 0; x < n; x++) tt.push(n + (x + 1) % n);
function regular(c) {
  let x = 0, k = 0; do { x = c[x]; k++; } while (x !== 0 && k <= n); if (k !== n) return false;
  x = n; k = 0; do { x = c[x]; k++; } while (x !== n && k <= n); return k === n;
}
function induced(c, m) {
  const fn = new Array(m).fill(-1), fb = new Array(m).fill(-1);
  for (let x = 0; x < n; x++) {
    const a = x % m, b = c[x] % m, e = (c[n + x] - n) % m;
    if (fn[a] < 0) fn[a] = b; else if (fn[a] !== b) return null;
    if (fb[a] < 0) fb[a] = e; else if (fb[a] !== e) return null;
  }
  return { fn, fb };
}
const transl = (f, m) => { const a = md(f[0], m); for (let u = 0; u < m; u++) if (f[u] !== md(u + a, m)) return null; return a; };
function analyse(c, ctx, st, rec) {
  // Babai
  const s = [0]; for (let i = 1; i < n; i++) s.push(c[s[i - 1]]);
  const r = [n]; for (let i = 1; i < n; i++) r.push(c[r[i - 1]]);
  const Bp = []; for (let i = 0; i < n; i++) if (ctx.AS.has(r[i] - n)) Bp.push(i);
  const key = Bp.join(',');
  let ok = ctx.partnerCache.get(key);
  if (ok === undefined) { ok = false; for (const u of units) { for (let t = 0; t < n && !ok; t++) ok = Bp.every((b) => ctx.AS.has((u * b + t) % n)); if (ok) break; } ctx.partnerCache.set(key, ok); }
  if (!ok) rec('babai', 'partner ' + JSON.stringify(Bp));
  // normal form
  const i2q = induced(c, 2 * Q); if (!i2q) { st.noFibres++; return; }
  const ta = transl(i2q.fn, 2 * Q), tb = transl(i2q.fb, 2 * Q);
  if (ta !== null && tb !== null) { st.t_twist++; if (ta !== tb) rec('twist', `α=${ta} β=${tb}`); }
  // y-maps per class: (ε, y) ↦ (ε + 1, m_ε y + a_ε)
  const yaff = (f) => { const out = []; for (let e = 0; e < 2; e++) { const img = []; for (let y = 0; y < Q; y++) { const F = f[FIB[e][y]]; if (F % 2 !== 1 - e) return null; img.push(F % Q); } const a = img[0], m = md(img[1] - a, Q); for (let y = 0; y < Q; y++) if (img[y] !== md(m * y + a, Q)) return null; out.push([m, a]); } return out; };
  const yN = yaff(i2q.fn), yB = yaff(i2q.fb);
  if (!yN || !yB) { st.notAffineY++; return; }
  // w-maps on each fibre
  const lamN = [[], []], lamB = [[], []];
  for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) for (const [arr, off] of [[lamN, 0], [lamB, n]]) {
    const im = []; for (let w = 0; w < P; w++) im.push((c[off + ENC[e][y][w]] - off) % P);
    const g0 = im[0], mu = md(im[1] - g0, P); for (let w = 0; w < P; w++) if (im[w] !== md(mu * w + g0, P)) { st.notAffineW++; return; }
    arr[e][y] = mu;
  }
  st.normalForm++;
  const H = ctx.H;
  // regularity: m_0 m_1 = 1 on notes and blocks
  st.t_regm++; if ((yN[0][0] * yN[1][0]) % Q !== 1 || (yB[0][0] * yB[1][0]) % Q !== 1) rec('regm', `mN=${yN.map((v) => v[0])} mB=${yB.map((v) => v[0])}`);
  // lambda: equal multipliers across non-trivial slices; union-find of p-components on 4q fibres
  const par = []; for (let i = 0; i < 4 * Q; i++) par.push(i); const find = (i) => (par[i] === i ? i : (par[i] = find(par[i])));
  const nid = (e, y) => e * Q + y, bid = (e, y) => 2 * Q + e * Q + y;
  st.t_lambda++;
  for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) for (let eta = 0; eta < 2; eta++) for (let w = 0; w < Q; w++) {
    if (!nt(H[eta][w])) continue; const e2 = (e + eta) % 2, y2 = md(y + w, Q);
    par[find(nid(e, y))] = find(bid(e2, y2));
    if (lamN[e][y] !== lamB[e2][y2]) rec('lambda', `fibres (${e},${y}) (${e2},${y2})`);
  }
  // spiral multipliers
  let maxOrd = 1; for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) maxOrd = Math.max(maxOrd, ordMod(lamN[e][y], P));
  const ords = new Set(); for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) ords.add(ordMod(lamN[e][y], P));
  if ([...ords].some((o) => o % Q === 0)) st.spiralMult++;
  if ([...ords].some((o) => o !== 1)) st.nonUnitMult++;
  // twist step 2: from a note fibre, follow c' until the fibre is back in its component; product of multipliers = 1
  st.t_twist2++;
  for (let e = 0; e < 2; e++) for (let y = 0; y < Q; y++) {
    const root = find(nid(e, y)); let ce = e, cy = y, prod = 1;
    for (let k = 0; k < 2 * Q; k++) { prod = (prod * lamN[ce][cy]) % P; const F = i2q.fn[FIB[ce][cy]]; ce = F % 2; cy = F % Q; if (find(nid(ce, cy)) === root) break; }
    if (prod !== 1) { rec('twist2', `from (${e},${y}) product ${prod}`); break; }
  }
  // mixed halves: half η is mixed for note class ε when m_ε ≠ m'_{ε+η}
  const kinds = ctx.kinds; let anyMixed = false;
  for (let eta = 0; eta < 2; eta++) {
    const mixed = yN[0][0] !== yB[eta][0] || yN[1][0] !== yB[(1 + eta) % 2][0];
    if (mixed) { anyMixed = true; st.t_mixed++; if (!isConst(H[eta])) rec('mixed', `half ${eta} kind ${kinds[eta]} mN=${yN.map((v) => v[0])} mB=${yB.map((v) => v[0])}`); }
  }
  if (anyMixed) st.mixedElems++;
  if (!isConst(H[0]) && !isConst(H[1])) { st.t_caseC++; if (yN[0][0] !== 1) rec('caseC', `m=${yN[0][0]}`); }
  if (yN[0][0] !== 1 || yB[0][0] !== 1) st.yMultNot1++;
}

// ---------- main ----------
const want = process.argv[4] === 'all' ? FAMS : process.argv[4].split(',');
for (const f of want) if (!fam[f]) throw new Error('unknown family ' + f + '; families: ' + FAMS.join(' '));
const CNT = +process.argv[5], SAMPLES = +process.argv[6], TL = +(process.argv[8] || 840) * 1000, ENUM = +(process.argv[9] || 100000);
const t0 = Date.now();
const newStats = () => ({ chords: 0, rejected: 0, budgetSkip: 0, groupT: 0, exhaustive: 0, sampled: 0, elements: 0, truncated: 0, regular: 0,
  noFibres: 0, notAffineY: 0, notAffineW: 0, normalForm: 0, spiralMult: 0, nonUnitMult: 0, mixedElems: 0, yMultNot1: 0,
  t_twist: 0, t_regm: 0, t_lambda: 0, t_twist2: 0, t_mixed: 0, t_caseC: 0, fails: {}, halves: {}, maxOrder: '0', secs: 0 });
const ST = {}; for (const f of want) ST[f] = newStats();
const seen = new Set(); let printed = 0;
for (let it = 0; it < CNT * 200; it++) {
  const f = want[it % want.length], st = ST[f];
  if (Date.now() - t0 > TL) break;
  if (want.every((g) => ST[g].chords >= CNT)) break;
  if (st.chords >= CNT) continue;
  let A = [...new Set(fam[f]().map((x) => md(x, n)))].sort((a, b) => a - b);
  if (A.length < 3 || A.length > n - 3) { st.rejected++; continue; }
  if (2 * A.length > n) { const S = new Set(A); A = []; for (let x = 0; x < n; x++) if (!S.has(x)) A.push(x); } // complement: same group
  const m0 = A[0]; A = A.map((x) => x - m0); const key = A.join(',');
  if (seen.has(key)) { st.rejected++; continue; } seen.add(key);
  if (!aperiodic(A)) { st.rejected++; continue; }
  const tc = Date.now(); chordDeadline = tc + 60000;
  const H = toHalves(A), kinds = [halfKind(H[0]), halfKind(H[1])];
  let G; try { G = autGroup(n, A); } catch (e) { st.budgetSkip++; console.log('SKIP', f, e.message, JSON.stringify(A)); continue; }
  if (G.bases[0] !== 0) throw new Error('first base point is not note 0');
  st.chords++;
  const hk = kinds.slice().sort().join('+'); st.halves[hk] = (st.halves[hk] || 0) + 1;
  if (BigInt(st.maxOrder) < G.order) st.maxOrder = String(G.order);
  if (G.order === BigInt(n)) { st.groupT++; st.secs += (Date.now() - tc) / 1000; continue; }
  const ctx = { A, AS: new Set(A), partnerCache: new Map(), H, kinds };
  const failsHere = {};
  const rec = (type, info) => { st.fails[type] = (st.fails[type] || 0) + 1; if (!failsHere[type]) { failsHere[type] = 1; if (printed++ < 60) console.log('FAIL', type, f, info, '|G|=' + G.order, 'halves', kinds, 'chord', JSON.stringify(A)); } };
  const rest = G.levels.slice(1); let sub = 1n; for (const l of rest) sub *= BigInt(l.length);
  chordDeadline = tc + 120000;
  const check = (kk) => { st.elements++; const c = new Array(V); for (let x = 0; x < V; x++) c[x] = tt[kk[x]]; if (!regular(c)) return; st.regular++; analyse(c, ctx, st, rec); };
  if (sub <= BigInt(ENUM)) {
    st.exhaustive++;
    const idp = []; for (let x = 0; x < V; x++) idp.push(x);
    let stop = false;
    const dfs = (i, Pm) => { if (stop) return; if (i === rest.length) { if ((st.elements & 1023) === 0 && Date.now() > chordDeadline) { stop = true; st.truncated++; return; } check(Pm); return; } for (const u of rest[i]) { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = Pm[u[x]]; dfs(i + 1, h); } };
    dfs(0, idp);
  } else {
    st.sampled++;
    for (let t = 0; t < SAMPLES; t++) {
      if (Date.now() > chordDeadline) { st.truncated++; break; }
      let g = rest[rest.length - 1][ri(rest[rest.length - 1].length)];
      for (let i = rest.length - 2; i >= 0; i--) { const u = rest[i][ri(rest[i].length)]; const h = new Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
      check(g);
    }
  }
  st.secs += (Date.now() - tc) / 1000;
}
for (const f of want) ST[f].secs = Math.round(ST[f].secs);
const tot = { chords: 0, groupT: 0, exhaustive: 0, sampled: 0, regular: 0, normalForm: 0, spiralMult: 0, fails: {} };
for (const v of Object.values(ST)) { for (const k of Object.keys(tot)) if (k !== 'fails') tot[k] += v[k]; for (const [k, x] of Object.entries(v.fails)) tot.fails[k] = (tot.fails[k] || 0) + x; }
console.log('SUMMARY ' + JSON.stringify({ n, Q, P, seed: +process.argv[7], wall: Math.round((Date.now() - t0) / 1000), total: tot, fams: ST }));
