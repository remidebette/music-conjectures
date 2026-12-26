// Probe of the configuration (O4) of notes/problems/bci-2m-o123.md, section 4, k = 4 (read-only:
// nothing here is used by a proof), and of the construction of notes/problems/bci-2m-o4.md.
// Helpers are copied from scripts/bci_2m_mixed.js (which copies scripts/bci_2m_gaps.js); that
// script runs its own main on load, so it is not required here.
// Shape (2310 unless other primes are given): Z_{2q} positions, H_2 = 0 (2q components, one per
// 2-fibre), the cluster is everything. Row 0 is the inside row, not constant in y2; rows 1..2q−1
// are B-rows of shape T (closed under y2- and y4-translations), nested (closed under
// y2-translations, and under y4-translations at every y3-difference d ≠ 0, so that y4 is seen only
// at d = 0), empty or full. Family (case of bci-2m-o4.md, section 2):
//   C    row 0 nested (sees y3 and y4), B-rows T and nested: 4 in L_in and in L_B (main case)
//   B    row 0 of shape T in each slice (sees y3 only), B-rows T and nested: 4 in L_B only
//   A    row 0 nested, B-rows of shape T only: 4 in L_in only
// c' = π t π^{-1}, π uniform: y2 ↦ r2(y1) y2 (r2 = 1, 2 alternately on Z_{2q}, so the class at
// level 2 is not trivial), y3 ↦ y3 + b3, y4 ↦ r4(y1 mod q, y3) y4 + b4, r4 random in {±1} or of
// order p2 (when p2 | p4 − 1), so that c' has level-4 multipliers r4(P + 1)/r4(P) that vary with
// y3 inside a 3-fibre (the (O4) difficulty; recorded as varY3 for θ_{a,u}).
// The chord A is a union of <t, c'>-orbits of differences with these closures, kept when it is
// aperiodic and has the (O4) shape: every slice that sees y4 sees it only at d = 0, some slice sees
// y4, H_2 = 0; it is tagged MIXED when a B-row misses a level of Lc (bci-2m-k4-rest.md 2a item 6).
// Tests, for c' and for random unit powers of it, normalised to act as t on Z_{2q}:
//   psi     the construction Ψ = Φ_0 ∘ M_u^{-1} on Γ_u (bci-2m-o4.md, section 1): M_u fixes y2,
//           has the y3-shift of θ_{a3,u} (one base for the cluster) and the y4-map of θ_{a4(u),u}
//           (a4(u) the base of the 4-class of u); checked to be a web automorphism, uniform (affine
//           at levels 2, 3, 4), with the y2-part of Φ_0. Controls: y4 from the single base a3
//           (ctl1), and y4 identity (ctl0); both are expected to fail in families C and B.
//   theta   Lemma Theta at levels 3 and 4 on the classes used; θ_{a,u}'s (y3, y4)-part on a fibre
//           independent of y2; the level-4 multiplier of θ_{a3,u} varying with y3 (varY3).
//   babai   conjType of each element (fail = a BCI counterexample, printed).
//   lambda  also c'' = c' λ, λ a y4-translation constant on the 4-components of A (a web automorphism
//           in (O4)), when regular: elements whose θ need not be trivial on the B-pairs.
//   group   (first O4_GROUPS chords): the full automorphism group (partition backtrack, O4_GROUP_S
//           seconds); Babai on sampled regular elements of t·G_v, and the construction on those
//           samples that are uniform ("sampled" keys).
// Usage: node scripts/bci_2m_o4.js P1,P2,P3,P4 FAMILIES COUNT CHORDS SEED TIMELIMIT_S
//   COUNT elements per family, CHORDS chords per element; O4_POW extra unit powers (default 2);
//   O4_LAMBDA elements c' λ per chord (default 3); O4_RHO scales the row densities; O4_DEBUG prints
//   rejections and θ on the B-pairs; O4_GROUPS (default 0), O4_GROUP_S (seconds per group, default
//   120), O4_SAMPLES (default 200).
'use strict';
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const ordMod = (a, m) => { a = md(a, m); if (gcd(a, m) !== 1) return 0; let k = 1, x = a; while (x !== 1) { x = (x * a) % m; k++; } return k; };
const inv = (a, m) => { a = md(a, m); if (m === 1) return 0; for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv'); };
const P = (process.argv[2] || '3,5,7,11').split(',').map(Number);
const FAMS = (process.argv[3] || 'C,B,A').split(',');
const COUNT = +(process.argv[4] || 10), CHORDS = +(process.argv[5] || 3);
let seed = +(process.argv[6] || 1);
const TL = +(process.argv[7] || 280) * 1000, NPOW = +(process.env.O4_POW ?? 2);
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

// ---------- chords ----------
function diffClasses(c) {
  const par = new Int32Array(n); for (let a = 0; a < n; a++) par[a] = a;
  const find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let x = 0; x < n; x++) { const fx = c[x]; for (let a = 0; a < n; a++) { const d = md(c[n + (x + a) % n] - n - fx, n); const r1 = find(a), r2 = find(d); if (r1 !== r2) par[r1] = r2; } }
  const cl = new Map(); for (let a = 0; a < n; a++) { const r = find(a); if (!cl.has(r)) cl.set(r, []); cl.get(r).push(a); }
  return [...cl.values()];
}
function aperiodic(A) { const S = new Set(A); for (const p of MODS) if (A.every((a) => S.has((a + n / p) % n))) return false; return true; }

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


// ---------- the (O4) element ----------
const r2of = (pos) => (pos % 2 ? 2 : 1);
function makeO4() {
  // key: the 4-components the element is built for; level-4 multiplier and shift of π are functions of it
  // key y0y1y3: multipliers ±1 depending also on the parity y0, as the y2-multipliers r2 do, so that the slices of
  // the inside row are not forced to be symmetric; shifts then depend on (y1 mod q, y3) only
  const key = pick(['y1y3', 'y1y3', 'y3', 'y3', 'y0y1y3']), y0 = key === 'y0y1y3';
  const nk = key === 'y3' ? P3 : Q * P3, kOf = (pos) => (key === 'y3' ? pos % P3 : (pos % Q) * P3 + (pos % P3));
  const rk = (pos) => (y0 ? (pos % 2) * nk + kOf(pos) : kOf(pos));
  const U = { a: [null, [1, 1]], b: [null, [0, 0]] }, mode = y0 ? 'pm' : pick(['pm', 'pm', 'ord']);
  const ordP2 = (P4 - 1) % P2 === 0 ? withOrd(3, P2) : withOrd(3, 2);
  const r4t = Array.from({ length: nk }, () => (mode === 'pm' ? (rnd() < 0.5 ? P4 - 1 : 1) : pick(ordP2)));
  if (y0) for (let i = 0; i < nk; i++) r4t.push(md(-r4t[i], P4)); // r4(1, k) = −r4(0, k): c' gets an extra sign −1 at level 4
  const b4t = Array.from({ length: nk }, () => ri(P4)), m4 = pick(['const', 'key', 'key']), b40 = [0, rnd() < 0.3 ? 1 + ri(P4 - 1) : 0]; // b40: a y4-shift of π by parity
  const b2 = rnd() < 0.5 ? ri(P2) : 0, m3 = pick(['const', 'const', 'fib']), B3 = Array.from({ length: M2Q }, () => ri(P3));
  U.a.push(Array.from({ length: N[1] }, (_, pos) => r2of(pos))); U.b.push(new Array(N[1]).fill(b2));
  U.a.push(new Array(N[2]).fill(1)); U.b.push(Array.from({ length: N[2] }, (_, pos) => B3[m3 === 'const' ? 0 : pos % M2Q]));
  U.a.push(Array.from({ length: N[3] }, (_, pos) => r4t[rk(pos)])); U.b.push(Array.from({ length: N[3] }, (_, pos) => md((m4 === 'const' ? b4t[0] : b4t[kOf(pos)]) + b40[pos % 2], P4)));
  // κ: y4 ↦ y4 + g(key), so that c' = π t κ π^{-1} has y4-shifts that do not cancel in θ (layer map, bci-2m-nga.md section 1)
  // (plus a part g1(y0) depending on the parity, which does not cancel along a B-row of odd D)
  const useK = rnd() < 0.75, g = Array.from({ length: nk }, () => (useK ? ri(P4) : 0)), g1 = [0, useK && rnd() < 0.6 ? 1 + ri(P4 - 1) : 0], kap = new Int32Array(n);
  for (let x = 0; x < n; x++) kap[x] = enc([x % 2, x % Q, x % P2, x % P3, md(x + g[kOf(x % N[3])] + g1[x % 2], P4)]);
  const pN = uniformPerm(U), iN = permInv(pN), f = new Int32Array(n);
  for (let x = 0; x < n; x++) f[x] = pN[(kap[iN[x]] + 1) % n];
  return { c: pair(f, f), key, info: `O4 key=${key} r4=${mode}:${r4t.join('')} b3=${m3} b4=${m4}${b40[1] ? 'p' : ''} kappa=${useK ? 1 : 0}${g1[1] ? 'p' : ''}` };
}

// ---------- (O4) chords ----------
// closures: list of [coordinate, onlyWhenD3nonzero]
const CL = { Nn: [[4, true]], Tin: [[4, false]], T: [[2, false], [4, false]], Sn: [[2, false], [4, true]], E: [], F: [] };
function o4Plan(fam, key) {
  const role = new Array(M2Q); role[0] = fam === 'B' ? 'Tin' : 'Nn';
  const pool = fam === 'A' ? ['T', 'T', 'E', 'F'] : ['T', 'Sn', 'Sn', 'E', 'F'];
  // nested B-rows only where both ends lie in one 4-component of the element (D = 0 mod q for key y1y3)
  const okSn = (D) => key === 'y3' || D % Q === 0;
  for (let D = 1; D < M2Q; D++) { role[D] = pick(pool); if (role[D] === 'Sn' && !okSn(D)) role[D] = 'T'; }
  const Bs = Array.from({ length: M2Q - 1 }, (_, i) => i + 1);
  if (fam !== 'A' && !Bs.some((D) => role[D] === 'Sn')) role[pick(Bs.filter(okSn))] = 'Sn';
  if (!Bs.some((D) => role[D] === 'T')) { const o = Bs.filter((D) => role[D] !== 'Sn' || Bs.filter((x) => role[x] === 'Sn').length > 1); role[pick(o.length ? o : Bs)] = 'T'; }
  const sc = +(process.env.O4_RHO || 1);
  return { role, rho: Array.from({ length: M2Q }, () => sc * (0.2 + 0.5 * rnd())) };
}
function makeChordO4(cls, idx, plan) {
  const par = cls.map((_, i) => i), find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let ci = 0; ci < cls.length; ci++) {
    const C = cls[ci], D = C[0] % M2Q;
    for (const [j, only] of CL[plan.role[D]]) for (const a of C) { if (only && a % P3 === 0) continue; const r1 = find(ci), r2 = find(idx[(a + E[j]) % n]); if (r1 !== r2) par[r1] = r2; }
  }
  const groups = new Map(); cls.forEach((C, i) => { const r = find(i); if (!groups.has(r)) groups.set(r, []); groups.get(r).push(...C); });
  let A = [];
  for (const G of groups.values()) { const rl = plan.role[G[0] % M2Q]; if (rl === 'E') continue; if (rl === 'F' || rnd() < plan.rho[G[0] % M2Q]) A.push(...G); }
  if (A.length < 3 || A.length > n - 3) return null;
  A.sort((a, b) => a - b); return aperiodic(A) ? A : null;
}
// (O4) shape: every slice row at d != 0 is empty or full, some row at d = 0 is not; H_2 = 0.
function o4Shape(kc) {
  if (kc.NS[2].join() !== '0') return 'H2';
  let seen4 = false;
  for (let D = 0; D < M2Q; D++) for (const X of kc.slices[2][D]) {
    const cnt = new Array(P3).fill(0); for (const v of X) cnt[v % P3]++;
    for (let d = 1; d < P3; d++) if (cnt[d] !== 0 && cnt[d] !== P4) return 'notNested';
    if (cnt[0] !== 0 && cnt[0] !== P4) seen4 = true;
  }
  if (!seen4) return 'no4';
  if (kc.g[4] % P3 !== 0) return 'H4hasZp3';
  return null;
}

// ---------- the construction and its checks ----------
const isAut = (psi, ctx) => { for (let x = 0; x < n; x++) { const px = psi[x]; if (px >= n) return false; for (const a of ctx.A) { const pb = psi[n + (x + a) % n]; if (pb < n || !ctx.ASb[md(pb - n - px, n)]) return false; } } return true; };
const uniformOK = (psi) => { const ind = chain(psi); if (!ind) return false; for (let L = 2; L <= k; L++) if (!affLevel(ind, L)) return false; return true; };
function runO4(c0, ctx, an, st, rec, info, pre = '') {
  const m = M2Q, MI = M[1];
  const ind0 = induced(c0, m); if (!ind0) { bump(st, 'skip', { noInd: 1 }); return; }
  const a = transl(ind0.fn, m), b = transl(ind0.fb, m); if (a === null || b === null || a !== b || gcd(a, m) !== 1) { bump(st, 'skip', { notTransl: 1 }); return; }
  let uu = 0; const ai = inv(a, m); while (uu % m !== ai || uu % MI !== 1 % MI) uu++;
  const c = uu === 1 ? c0 : power(c0, uu), g2 = an.g2;
  const up = new Map(); const U_ = (lab) => { if (!up.has(lab)) { let x = 0; while (x % m !== lab || x % MI !== 0) x++; up.set(lab, { x, p: power(c, x), q: power(c, -x) }); } return up.get(lab); };
  const thC = new Map(); const theta = (la, lb) => { const key = la * 100 + lb; if (!thC.has(key)) { const A_ = U_(la), B_ = U_(lb); thC.set(key, compose(compose(A_.p, tpow(B_.x - A_.x)), B_.q)); } return thC.get(key); };
  const comp = (side, h) => (side ? md(h - an.D0, g2) : h % g2);
  const cs = []; for (let u = 0; u < g2; u++) cs.push(u);
  const a3 = 0;
  // 4-classes: components joined by B-rows that see y4
  const par = cs.slice(), find = (x) => { while (par[x] !== x) x = par[x]; return x; };
  for (const D of an.B) if (an.seen[D].has(4)) for (let f = 0; f < m; f++) { const r1 = find(comp(0, f)), r2 = find(comp(1, (f + D) % m)); if (r1 !== r2) par[Math.max(r1, r2)] = Math.min(r1, r2); }
  const a4 = (u) => find(u);
  // Lemma Theta and the (y3, y4)-part of θ on each fibre, independent of y2
  const parts = (th, side, h, need4) => { // y3-shift and y4-maps (per layer x) of th on fibre h, or null if they depend on y2 / are not of this form
    const off = side * n, y3s = new Array(P3), lam = []; let beta = null;
    for (let s = 0; s < P2; s++) for (let x = 0; x < P3; x++) {
      const img0 = th[off + enc([h % 2, h % Q, s, x, 0])] - off, img1 = th[off + enc([h % 2, h % Q, s, x, 1])] - off;
      const bx = md(img0 % P3 - x, P3); if (beta === null) beta = bx; else if (beta !== bx) return null;
      const mu = md(img1 % P4 - img0 % P4, P4), c0_ = img0 % P4;
      if (!need4) continue;
      if (s === 0) lam[x] = [mu, c0_]; else if (lam[x][0] !== mu || lam[x][1] !== c0_) return null;
      for (let z = 2; z < P4; z += 4) { const iz = th[off + enc([h % 2, h % Q, s, x, z])] - off; if (iz % P4 !== md(mu * z + c0_, P4) || md(iz % P3 - x, P3) !== beta) return null; }
    }
    return { beta, lam };
  };
  const multOne = (th, l) => { const ind = chain(th); if (!ind) return null; const af = affLevel(ind, l); if (!af) return null; return af.sN.every((x) => x[0] === 1) && af.sB.every((x) => x[0] === 1); };
  let varY3 = false;
  for (const u of cs) {
    const t3 = theta(a3, u), t4 = theta(a4(u), u);
    const m3 = multOne(t3, 3), m4 = multOne(t4, 4);
    bump(st, 'theta', { L3mult1: m3, L4mult1onClass: an.Lin.has(4) ? m4 : true, pairs: 1 });
    if (!m3) rec('LemmaTheta3', `u=${u} ${info}`); if (an.Lin.has(4) && !m4) rec('LemmaTheta4class', `u=${u} a4=${a4(u)} ${info}`);
    const ind = chain(t3), af = ind && affLevel(ind, 4);
    if (af) for (let pos = 0; pos < N[3]; pos++) if (af.sN[pos][0] !== af.sN[sub(3, pos % N[2], 0)][0]) varY3 = true;
  }
  bump(st, pre + 'varY3', { [varY3 ? 'yes' : 'no']: 1 });
  let thetaTriv = true;
  for (const D of an.B) for (let f = 0; f < m && thetaTriv; f++) { const g = (f + D) % m, pr = parts(theta(comp(0, f), comp(1, g)), 1, g, an.seen[D].has(4)); if (!pr || pr.beta !== 0 || (an.seen[D].has(4) && pr.lam.some((l) => l[0] !== 1 || l[1] !== 0))) thetaTriv = false; }
  bump(st, pre + 'thetaTrivialOnBpairs', { [thetaTriv ? 'yes' : 'no']: 1 });
  if (process.env.O4_DEBUG) for (const D of an.B) if (an.seen[D].has(4)) { const f = 0, g = D % m, u = comp(0, f), bb = comp(1, g), pr = parts(theta(u, bb), 1, g, true); console.log('DEBUG D', D, 'u', u, 'b', bb, 'theta_ub on g', pr && JSON.stringify(pr)); }
  // M_u on every fibre (built from the data of global elements), Ψ = Φ_0 ∘ M^{-1}, Φ_0 = t^{u'} c'^{-u'} on Γ_u
  const phi0C = new Map(); const phi0 = (u) => { if (!phi0C.has(u)) phi0C.set(u, compose(tpow(U_(u).x), U_(u).q)); return phi0C.get(u); };
  const build = (y4src) => {
    const Mi = new Int32Array(V); let ok = true;
    for (const side of [0, 1]) for (let h = 0; h < m && ok; h++) {
      const u = comp(side, h), P3d = parts(theta(a3, u), side, h, false); if (!P3d) { ok = false; rec('partsDependOnY2', `y3 u=${u} ${info}`); break; }
      let lam = null; if (y4src !== 'id') { const src = y4src === 'class' ? a4(u) : a3, d4 = parts(theta(src, u), side, h, true); if (!d4) { ok = false; if (y4src === 'class') rec('partsDependOnY2', `y4 u=${u} ${info}`); break; } lam = d4.lam; }
      const off = side * n;
      for (let s = 0; s < P2; s++) for (let x = 0; x < P3; x++) for (let z = 0; z < P4; z++) {
        const x2 = md(x + P3d.beta, P3), z2 = lam ? md(lam[x][0] * z + lam[x][1], P4) : z;
        Mi[off + enc([h % 2, h % Q, s, x2, z2])] = off + enc([h % 2, h % Q, s, x, z]);
      }
    }
    if (!ok) return null;
    const psi = new Int32Array(V);
    for (let y = 0; y < V; y++) { const side = y >= n ? 1 : 0, h = (y - side * n) % m; psi[y] = phi0(comp(side, h))[Mi[y]]; }
    return psi;
  };
  const res = {};
  for (const [name, src] of [['psi', 'class'], ['ctl1', 'base'], ['ctl0', 'id']]) {
    const psi = build(src); if (!psi) { res[name] = 'noParts'; continue; }
    const aut = isAut(psi, ctx), uni = aut && uniformOK(psi);
    res[name] = aut && uni ? 'ok' : aut ? 'notUniform' : 'notAut';
  }
  // the y2-multipliers of Φ_0 (the class to kill) are not all 1
  let nontriv = false; for (const u of cs) { const ind = chain(phi0(u)), af = ind && affLevel(ind, 2); if (af) for (let f = 0; f < m; f++) if (comp(0, f) === u && af.sN[f][0] !== 1) nontriv = true; }
  bump(st, pre + 'psi ' + an.tag.split(' ')[0], { inst: 1, ok: res.psi === 'ok', ctl1ok: res.ctl1 === 'ok', ctl0ok: res.ctl0 === 'ok', classNontrivial: nontriv, ['psi=' + res.psi]: 1 });
  if (res.psi !== 'ok') rec(pre + 'PSI ' + res.psi, `${an.tag} varY3=${varY3} ${info}`);
  return { target: (() => { const t = []; for (const side of [0, 1]) for (let h = 0; h < m; h++) { const ind = chain(phi0(comp(side, h))), af = affLevel(ind, 2); t.push((side ? af.sB : af.sN)[h][0]); } return t; })() };
}

// ---------- the full group (as rstarGroup in bci_2m_mixed.js, target = y2-multipliers of Φ_0) ----------
function o4Group(ctx, st, info, target, an, rec) {
  chordDeadline = Date.now() + 1000 * +(process.env.O4_GROUP_S || 120);
  let G; try { G = autGroup(n, ctx.A); } catch (e) { bump(st, 'group', { skip: 1 }); console.log('GROUP skipped', e.message); return; }
  console.log('GROUP |G|=' + G.order, 'levels', G.levels.length);
  bump(st, 'group', { done: 1 });
  void target; // the class-step Ψ itself is built and checked in runO4; here only Babai and the construction on samples
  const rest = G.levels.slice(1), SAMP = +(process.env.O4_SAMPLES || 200), tally = {};
  for (let t = 0; t < SAMP && rest.length; t++) {
    let g = pick(rest[rest.length - 1]);
    for (let i = rest.length - 2; i >= 0; i--) { const u = pick(rest[i]); const h = new Int32Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
    const cc = new Int32Array(V); for (let x = 0; x < V; x++) cc[x] = tt[g[x]];
    if (!regular(cc)) continue;
    const cj = conjType(cc, ctx); tally[cj] = (tally[cj] || 0) + 1;
    if (cj === 'fail') console.log('BCIFAIL sampled', info, 'chord size', ctx.A.length);
    if (uniformOK(cc)) { tally.uniform = (tally.uniform || 0) + 1; runO4(cc, ctx, an, st, rec, info + ' sampled', 'sampled '); }
  }
  console.log('GROUPSAMPLES', JSON.stringify(tally)); bump(st, 'groupSamples', tally);
}

// ---------- main ----------
const t0 = Date.now(), ST = {}, seenKeys = new Set(); let printed = 0, groupsDone = 0;
const NGROUPS = +(process.env.O4_GROUPS || 0), NLAM = +(process.env.O4_LAMBDA ?? 3);
console.log(`n=${n}=2·${P.join('·')} families ${FAMS.join(',')} seed ${seed}`);
for (const fam of FAMS) {
  const st = ST[fam] = {};
  for (let it = 0; it < COUNT && Date.now() - t0 < TL; it++) {
    const el = makeO4(); if (!regular(el.c)) { bump(st, 'skip', { noElement: 1 }); continue; }
    const c0 = el.c, cls = diffClasses(c0), idx = new Int32Array(n); cls.forEach((C, i) => { for (const a of C) idx[a] = i; });
    if (cls.some((C) => C.some((a) => a % M2Q !== C[0] % M2Q))) { bump(st, 'skip', { classAcrossRows: 1 }); continue; }
    let made = 0;
    for (let t = 0; t < CHORDS * 15 && made < CHORDS && Date.now() - t0 < TL; t++) {
      const plan = o4Plan(fam, el.key), A = makeChordO4(cls, idx, plan); if (!A) { bump(st, 'chordGen', { none: 1 }); continue; }
      const key = A.join(','); if (seenKeys.has(key)) continue; seenKeys.add(key);
      const kc = classify(A), why = o4Shape(kc); if (why) { bump(st, 'chordGen', { [why]: 1 }); if (process.env.O4_DEBUG) console.log('DEBUG reject', why, el.info); continue; }
      const an = analyse(kc); if (an.why) { bump(st, 'chordGen', { [an.why]: 1 }); if (process.env.O4_DEBUG) console.log('DEBUG reject', an.why, el.info); continue; }
      const famOK = fam === 'C' ? an.Lin.has(4) && an.LB.has(4) : fam === 'B' ? !an.Lin.has(4) && an.LB.has(4) : an.Lin.has(4) && !an.LB.has(4);
      if (!famOK || an.clusters.length !== 1) { bump(st, 'chordGen', { notFamily: 1 }); if (process.env.O4_DEBUG) console.log('DEBUG reject family', an.tag, el.info); continue; }
      made++;
      bump(st, 'config', { [an.tag]: 1 });
      const ctx = { A, ASb: new Uint8Array(n), cache: new Map(), kc }; for (const x of A) ctx.ASb[x] = 1;
      const once = new Set();
      const rec = (type, inf) => { st.fails = st.fails || {}; st.fails[type] = (st.fails[type] || 0) + 1; if (once.has(type)) return; once.add(type); if (printed++ < 60) console.log('FAIL', type, fam, inf, 'chord size', A.length); };
      const elems = [c0]; for (let q = 0; q < NPOW; q++) elems.push(power(c0, pick(units)));
      // c'' = c' λ, λ a y4-translation constant on the 4-components of A (a web automorphism in (O4)):
      // regular elements whose θ have y4-shifts that need not cancel
      const g4 = kc.g[4], N0 = kc.NS[4][0];
      for (let q = 0; q < NLAM; q++) {
        const gam = Array.from({ length: g4 }, () => ri(P4)), lam = new Int32Array(V);
        for (let x = 0; x < n; x++) { const P = x % N[3]; lam[x] = enc([x % 2, x % Q, x % P2, x % P3, md(x + gam[P % g4], P4)]); lam[n + x] = n + enc([x % 2, x % Q, x % P2, x % P3, md(x + gam[md(P - N0, g4)], P4)]); }
        if (!isAut(lam, ctx)) { bump(st, 'lambda', { notAut: 1 }); continue; }
        const c2 = compose(c0, lam); if (regular(c2)) { elems.push(c2); bump(st, 'lambda', { regular: 1 }); } else bump(st, 'lambda', { notRegular: 1 });
      }
      let target = null;
      for (const c of elems) {
        if (!regular(c)) continue;
        const cj = conjType(c, ctx); bump(st, 'babai', { [cj]: 1 });
        if (cj === 'fail') console.log('BCIFAIL', fam, el.info, 'chord', JSON.stringify(A));
        const r = runO4(c, ctx, an, st, rec, el.info); if (r && !target) target = r.target;
      }
      if (groupsDone < NGROUPS && target) { groupsDone++; console.log('O4 chord', fam, an.tag, el.info, 'size', A.length); o4Group(ctx, st, el.info, target, an, rec); }
    }
    console.log('PARTIAL ' + JSON.stringify({ wall: Math.round((Date.now() - t0) / 1000), fam, it }));
  }
}
console.log('SUMMARY ' + JSON.stringify({ n, wall: Math.round((Date.now() - t0) / 1000), ST }));
