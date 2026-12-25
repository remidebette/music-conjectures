// Test of Lemma Tr (transfer) and Lemma Q of notes/problems/bci-2m-class-step-uniform.md with odd ℓ
// (read-only: nothing here is used by a proof). Written for the referee reading of that note, then
// tidied; the logic is unchanged.
// n = 2·P1·P2·P3·P4 (default 10374 = 2·3·7·13·19), level i = 2: positions Z_{2·P1}, prime p_2 = P2.
// For each prime ℓ of P2 − 1 (for 7: ℓ = 2 and ℓ = 3, both dividing c = 6 when H_2 = 0), in random
// order: Lemma Tr (a) when ℓ ∤ c, else Lemma Tr (b) and then the map Ψ_ℓ of Lemma Q (on the piece
// P_r: the ℓ-part ξ_r of Φ_{x_r} at y_2 and at L_in^P \ L_B^P, the identity elsewhere).
// Elements: c' = π (t κ) π^{-1}, π uniform (multipliers and shifts at each level functions of the
// coarser coordinates, sometimes random by position), κ the identity or a y4-shift by a function of
// y3. Chords: unions of difference classes of <t, c'>, closed under the coordinate translations
// that each row's role asks for (within rows, between rows, empty rows), aperiodic.
// Per step it records: Lemma Q's map (Q) is a bijection, a web automorphism fixing every 2-fibre,
// uniform (sampled), and makes the ℓ-part of ρ constant; the probe trivLc (ξ_r is the identity at
// the levels of L_c^P); controls y2 (ξ_r at y_2 only) and full (ξ_r at every level on P_r); tags:
// mixed (L_c^P and L_in^P \ L_B^P both non-empty), with ξ_r moving a within-only level and a
// non-trivial class, LcAboveLw (a level of L_c^P finer than a within-only level), H2nonzero,
// LBnotInLin. At the end of each instance: ρ constant (finalConst). No Babai check.
// usage: node scripts/bci_2m_lemma_q.js [P1,P2,P3,P4] [COUNT] [SEED] [SECONDS]
//   e.g. node scripts/bci_2m_lemma_q.js 3,7,13,19 60 11 280   (SECONDS is capped at 290)
'use strict';
const md = (x, m) => ((x % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const inv = (a, m) => { a = md(a, m); for (let b = 1; b < m; b++) if ((a * b) % m === 1) return b; throw new Error('inv ' + a + ' ' + m); };
const P = (process.argv[2] || '3,7,13,19').split(',').map(Number);
const COUNT = +(process.argv[3] || 20); let seed = +(process.argv[4] || 1);
const TL = Math.min(+(process.argv[5] || 250), 290) * 1000; // each run stays under 5 minutes
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k), pick = (a) => a[ri(a.length)];
const k = P.length, MODS = [2, ...P];
const N = [2]; for (let i = 0; i < k; i++) N.push(N[i] * P[i]);
const n = N[k], V = 2 * n;
const E = MODS.map((m) => { const o = n / m; return (o * inv(o % m, m)) % n; });
const enc = (v) => { let x = 0; for (let j = 0; j <= k; j++) x += v[j] * E[j]; return x % n; };
const dec = (x) => MODS.map((m) => x % m);
const compose = (a, b) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; };
const ident = () => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[x] = x; return r; };
const inverse = (a) => { const r = new Int32Array(V); for (let x = 0; x < V; x++) r[a[x]] = x; return r; };
const power = (c, e) => { if (e < 0) { c = inverse(c); e = -e; } let r = ident(), b = c; while (e > 0) { if (e & 1) r = compose(b, r); e = Math.floor(e / 2); if (e) b = compose(b, b); } return r; };
const tpow = (e) => { const r = new Int32Array(V); for (let x = 0; x < n; x++) { r[x] = md(x + e, n); r[n + x] = n + md(x + e, n); } return r; };
const conj = (g, c) => compose(compose(g, c), inverse(g));
function permOrder(c) { const seen = new Uint8Array(V); let o = 1n; const bg = (a, b) => (b ? bg(b, a % b) : a); for (let x = 0; x < V; x++) if (!seen[x]) { let y = x, len = 0; while (!seen[y]) { seen[y] = 1; y = c[y]; len++; } const L = BigInt(len); o = (o / bg(o, L)) * L; } return o; }
function primePart(th, ell) {
  const o = permOrder(th), bl = BigInt(ell); let ov = 1n, rest = o;
  while (rest % bl === 0n) { rest /= bl; ov *= bl; }
  if (ov === 1n) return ident();
  const modinv = (a, m) => { let [r0, r1, s0, s1] = [a % m, m, 1n, 0n]; while (r1) { const q = r0 / r1; [r0, r1] = [r1, r0 - q * r1]; [s0, s1] = [s1, s0 - q * s1]; } return ((s0 % m) + m) % m; };
  const e = rest === 1n ? 1n : (rest * modinv(rest % ov, ov)) % o;
  return power(th, Number(e));
}
const I = 2, m2 = N[I - 1], p2 = P[I - 1]; // level 2: positions Z_{m2}, prime p2
const Mhi = n / m2; // Z_{M_{>=2}}
// ---- uniform π (same on notes and blocks) and κ ----
const gen = (p, ordWanted) => { for (let g = 2; g < p; g++) { let x = 1, o = 0; do { x = (x * g) % p; o++; } while (x !== 1); if (o === ordWanted) return g; } return 1; };
let FAMILY = null;
function makeElement() {
  const lb = pick([3, 4]), lw = 7 - lb; FAMILY = { lb, lw };
  const A = [null, () => 1], B = [null, () => 0], opts = [`lb=${lb}`];
  const pw = (g, e, p) => { let x = 1; for (let j = 0; j < e; j++) x = (x * g) % p; return x; };
  const memo = (keyf, valf) => { const t = new Map(); return (v) => { const kk = keyf(v); if (!t.has(kk)) t.set(kk, valf()); return t.get(kk); }; };
  // y2
  { const p = P[1], g3 = gen(p, 3), mode = pick(['pos3', 'pos6r']); opts.push('y2:' + mode); const tb = Array.from({ length: 6 }, () => 1 + ri(p - 1));
    A.push(mode === 'pos3' ? (v) => pw(g3, v[1], p) : (v) => tb[v[0] * 3 + v[1]]); const bc = ri(p); B.push(() => bc); }
  for (let l = 3; l <= k; l++) {
    const p = P[l - 1], g3 = gen(p, 3);
    if (l === lb) { const mode = pick(['one', 'par']), bm = pick(['c', 'prev']); opts.push(`${l}:${mode}/${bm}`); A.push(mode === 'one' ? () => 1 : (v) => (v[0] ? p - 1 : 1));
      B.push(bm === 'c' ? (() => { const bc = ri(p); return () => bc; })() : memo((v) => (l > 3 ? v[3] : 0), () => ri(p))); }
    else { const mode = pick(['pos3', 'pos3prev', 'pos3x']), bm = pick(['c', 'prev', 'pos']); opts.push(`${l}:${mode}/${bm}`);
      A.push(mode === 'pos3' ? (v) => pw(g3, v[1], p) : mode === 'pos3prev' ? (v) => pw(g3, (v[1] + (l > 3 ? v[3] : 0)) % 3, p) : memo((v) => v[0] + ',' + v[1] + ',' + (l > 3 ? v[3] : ''), () => pw(g3, ri(3), p) * (rnd() < 0.3 ? p - 1 : 1) % p));
      B.push(bm === 'c' ? (() => { const bc = ri(p); return () => bc; })() : bm === 'pos' ? (v) => (v[0] * 3 + v[1]) % p : memo((v) => (l > 3 ? v[3] : 0) + ',' + v[1], () => ri(p))); }
  }
  const pi = new Int32Array(n);
  for (let x = 0; x < n; x++) { const v = dec(x), w = v.slice(); for (let l = 2; l <= k; l++) w[l] = md(A[l](v) * v[l] + B[l](v), P[l - 1]); pi[x] = enc(w); }
  const kind = pick(['none', 'none', 'y4y3']);
  const g = Array.from({ length: 30 }, () => ri(100));
  const kap = new Int32Array(n);
  for (let x = 0; x < n; x++) { const v = dec(x); if (kind === 'y4y3') v[4] = md(v[4] + g[v[3]], P[3]); kap[x] = enc(v); }
  const ip = new Int32Array(n); for (let x = 0; x < n; x++) ip[pi[x]] = x;
  const f = new Int32Array(n); for (let x = 0; x < n; x++) f[x] = pi[(kap[ip[x]] + 1) % n];
  const c = new Int32Array(V); for (let x = 0; x < n; x++) { c[x] = f[x]; c[n + x] = n + f[x]; }
  return { c, info: opts.join(' ') + ' kappa=' + kind };
}
function diffClasses(c) {
  const par = new Int32Array(n); for (let a = 0; a < n; a++) par[a] = a;
  const find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let x = 0; x < n; x++) { const fx = c[x]; for (let a = 0; a < n; a++) { const d = md(c[n + (x + a) % n] - n - fx, n); const r1 = find(a), r2 = find(d); if (r1 !== r2) par[r1] = r2; } }
  const idx = new Int32Array(n); const cl = new Map(); for (let a = 0; a < n; a++) { const r = find(a); if (!cl.has(r)) cl.set(r, cl.size); idx[a] = cl.get(r); }
  const cls = Array.from({ length: cl.size }, () => []); for (let a = 0; a < n; a++) cls[idx[a]].push(a);
  return { cls, idx };
}
function aperiodic(A) { const S = new Set(A); for (const p of MODS) if (A.every((a) => S.has((a + n / p) % n))) return false; return true; }
// chord: per row D of level 2 a role = set of levels made constant (closure under +E[j])
function makeChord(cls, idx) {
  const role = []; for (let D = 0; D < m2; D++) {
    const { lb, lw } = FAMILY;
    if (D === 0) role.push(pick([[], [], [lb]]));
    else if (D === 3) role.push(pick([[2], [2, lw], [2, lb], [], [2]]));
    else role.push(rnd() < 0.15 ? 'E' : pick([[2, lw], [2, lw], [2]]));
  }
  const par = cls.map((_, i) => i), find = (a) => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let ci = 0; ci < cls.length; ci++) { const D = cls[ci][0] % m2; if (role[D] === 'E') continue; for (const j of role[D]) for (const a of cls[ci]) { const r1 = find(ci), r2 = find(idx[(a + E[j]) % n]); if (r1 !== r2) par[r1] = r2; } }
  const groups = new Map(); cls.forEach((C, i) => { const r = find(i); if (!groups.has(r)) groups.set(r, []); groups.get(r).push(...C); });
  const dens = 0.15 + 0.4 * rnd(); let A = [];
  for (const G of groups.values()) { if (new Set(G.map((a) => a % m2)).size > 1) { if (rnd() < 0.05) A.push(...G); continue; } const D = G[0] % m2; if (role[D] === 'E') continue; if (rnd() < dens) A.push(...G); }
  if (A.length < 3 || A.length > 6000) return null;
  return aperiodic(A) ? A.sort((a, b) => a - b) : null;
}
// ---- analysis at level 2 ----
const unitE = (j) => { const o = Mhi / P[j - 1]; return (o * inv(o % P[j - 1], P[j - 1])) % Mhi; }; // unit of level j in Z_{Mhi}
function seenBy(X, lev) { // X ⊂ Z_{Mhi} restricted to a slice: X given as a set of residues mod Mhi; levels > lev seen
  const S = new Set(X), out = []; for (let j = lev + 1; j <= k; j++) { const e = unitE(j); if (![...S].every((v) => S.has((v + e) % Mhi))) out.push(j); } return out; }
function analyse(A) {
  const rows = Array.from({ length: m2 }, () => []); for (const a of A) rows[a % m2].push(a % Mhi);
  const NS = [], Nt = [], seen = {};
  const sliceFull = Mhi / p2;
  for (let D = 0; D < m2; D++) {
    const sl = Array.from({ length: p2 }, () => []); for (const z of rows[D]) sl[z % p2].push(z);
    // compare slices as subsets of Z_{Mhi/p2}: represent each slice by its points translated to y2 = 0
    const e2 = unitE(2); const norm = sl.map((X, s) => X.map((z) => md(z - s * e2, Mhi)).sort((a, b) => a - b).join(','));
    if (norm.some((x) => x !== norm[0])) NS.push(D);
    const lv = new Set();
    let nt = false; for (const X of sl) { if (X.length && X.length < sliceFull) { nt = true; for (const l of seenBy(X, 2)) lv.add(l); } }
    if (nt) Nt.push(D); seen[D] = lv;
  }
  if (!NS.length) return null;
  let g = m2; for (const D of NS) g = gcd(g, D - NS[0]); // H_2 = g Z_{m2}
  return { NS, Nt, seen, H: g, c: g, e0: NS[0] };
}
// ρ: y2-translation of c^{m2} on each 2-fibre [side][D]
function rhoOf(c) {
  const z = power(c, m2), r = [[], []];
  for (const side of [0, 1]) for (let D = 0; D < m2; D++) {
    let val = null;
    for (let t = 0; t < 30; t++) { let x = D + m2 * ri(n / m2); const y = z[side * n + x] - side * n; const vx = dec(x), vy = dec(y); for (let j = 0; j < I; j++) if (vx[j] !== vy[j]) return null; const d = md(vy[I] - vx[I], p2); if (val === null) val = d; else if (val !== d) return null; }
    r[side].push(val);
  }
  return r;
}
const pwm = (x, e, p) => { let r = 1; for (let j = 0; j < e; j++) r = (r * x) % p; return r; };
const lpart = (z, ell) => { let la = 1; while ((p2 - 1) % (la * ell) === 0) la *= ell; const rest = (p2 - 1) / la; let e = 0; while (!(e % la === 1 % la && e % rest === 0)) e++; return pwm(z, e, p2); };
const coordOf = (x, ell) => x % ell; // Z_ell-coordinate of a position (ell | m2)
function Phi(c, X) { return compose(tpow(X), power(c, -X)); }
function isAut(psi, ASb, A) { for (let x = 0; x < n; x++) { const px = psi[x]; if (px >= n) return false; for (const a of A) { const pb = psi[n + (x + a) % n]; if (pb < n || !ASb[md(pb - n - px, n)]) return false; } } return true; }
function fixesFibres(psi) { for (let x = 0; x < V; x++) if (psi[x] % m2 !== x % m2 || (psi[x] >= n) !== (x >= n)) return false; return true; }
function uniformCheck(psi) { // each coordinate l of the image depends only on coords < l (sampled) and is affine in y_l
  for (let t = 0; t < 200; t++) { const side = ri(2), x = ri(n), v = dec(x); const l = 2 + ri(k - 1); const lo = v.slice(); lo[l] = (lo[l] + 1) % MODS[l];
    // changing y_l must not change image coords < l
    const a = dec(psi[side * n + x] - side * n), b = dec(psi[side * n + enc(lo)] - side * n); for (let j = 0; j < l; j++) if (a[j] !== b[j]) return false;
    // affine in y_l: image_l(y+2)-image_l(y+1) == image_l(y+1)-image_l(y)
    const lo2 = lo.slice(); lo2[l] = (lo2[l] + 1) % MODS[l]; const cc = dec(psi[side * n + enc(lo2)] - side * n); if (md(cc[l] - b[l], MODS[l]) !== md(b[l] - a[l], MODS[l])) return false; }
  return true;
}
const st = {}; const bump = (k_, v = 1) => { st[k_] = (st[k_] || 0) + v; };
const t0 = Date.now(); let inst = 0;
while (inst < COUNT && Date.now() - t0 < TL) {
  const { c, info } = makeElement();
  const { cls, idx } = diffClasses(c);
  let tries = 0, A = null, an = null;
  while (tries++ < 40) { A = makeChord(cls, idx); if (!A) continue; an = analyse(A); if (!an) { A = null; continue; } break; }
  if (!A) { bump('noChord'); continue; }
  const ASb = new Uint8Array(n); for (const a of A) ASb[a] = 1;
  if (!isAut(c, ASb, A)) { bump('cNotAut'); continue; }
  let cur = c, rho = rhoOf(cur); if (!rho) { bump('noRho'); continue; }
  const ells = []; for (let l = 2; l <= p2 - 1; l++) if ((p2 - 1) % l === 0 && [...Array(l).keys()].slice(2).every((d) => l % d)) ells.push(l);
  const order = rnd() < 0.5 ? ells : ells.slice().reverse();
  const tag = []; let ok = true;
  for (const ell of order) {
    let la = 1; while ((p2 - 1) % (la * ell) === 0) la *= ell; const rest = (p2 - 1) / la;
    const cc = an.c;
    if (cc % ell !== 0) { // Lemma T (a)
      let b = 0; while (!(((b * cc) % la) === 1 % la && b % rest === 0)) b++;
      let Pi = ident(); for (let x = 0; x < cc; x++) Pi = compose(Pi, Phi(cur, x));
      cur = conj(power(Pi, b), cur); rho = rhoOf(cur);
      const allEq = rho && [...rho[0], ...rho[1]].every((z) => lpart(z, ell) === lpart(rho[0][0], ell));
      if (!allEq) { bump('T(a)fail ell=' + ell); ok = false; break; }
      tag.push('a' + ell); continue;
    }
    // Lemma T (b)
    let a = 0; while (!(((a * cc / ell) % la) === 1 % la && a % rest === 0)) a++;
    let Pi = ident(); for (let x = 0; x < cc; x += ell) Pi = compose(Pi, Phi(cur, x));
    cur = conj(power(Pi, a), cur); rho = rhoOf(cur);
    const rF = (side, D) => md(coordOf(D, ell) - (side ? coordOf(an.e0, ell) : 0), ell);
    const f = new Map(); let fn = true;
    for (const side of [0, 1]) for (let D = 0; D < m2; D++) { const r = rF(side, D), v = lpart(rho[side][D], ell); if (f.has(r) && f.get(r) !== v) fn = false; f.set(r, v); }
    if (!fn) { bump('T(b)fail ell=' + ell); ok = false; break; }
    // Lemma Q
    const within = (D) => md(coordOf(D, ell) - coordOf(an.e0, ell), ell) === 0;
    const Lin = new Set(), LB = new Set(); for (const D of an.Nt) for (const l of an.seen[D]) (within(D) ? Lin : LB).add(l);
    const Lc = [...Lin].filter((l) => LB.has(l)), Lw = [...Lin].filter((l) => !LB.has(l));
    const ei = MODS.indexOf(ell);
    const xis = [ident()]; for (let r = 1; r < ell; r++) xis.push(primePart(Phi(cur, (r * E[ei]) % n), ell));
    // probe: ξ_r identity at Lc on P_r
    let trivLc = true, nontrivLw = false;
    const build = (mode) => { const psi = new Int32Array(V);
      for (const side of [0, 1]) for (let x = 0; x < n; x++) { const D = x % m2, r = rF(side, D); const Q = side * n + x; if (r === 0) { psi[Q] = Q; continue; }
        const y = xis[r][Q] - side * n, v = dec(x), w = dec(y), out = v.slice();
        out[I] = w[I]; for (let l = I + 1; l <= k; l++) if (mode === 'full' || (mode === 'Q' && Lw.includes(l))) out[l] = w[l];
        if (mode === 'Q') { for (const l of Lc) if (w[l] !== v[l]) trivLc = false; for (const l of Lw) if (w[l] !== v[l]) nontrivLw = true; }
        psi[Q] = side * n + enc(out); }
      return psi; };
    const res = {}; const curQ = cur;
    for (const mode of ['Q', 'y2', 'full']) {
      const psi = build(mode); const seen = new Uint8Array(V); let bij = true; for (let y = 0; y < V; y++) { if (seen[psi[y]]) { bij = false; break; } seen[psi[y]] = 1; }
      if (!bij) { res[mode] = 'notBij'; continue; }
      const aut = isAut(psi, ASb, A) && fixesFibres(psi), uni = aut && uniformCheck(psi);
      let killed = false; if (aut) { const c2 = conj(psi, curQ), r2 = rhoOf(c2); killed = !!r2 && [...r2[0], ...r2[1]].every((z) => lpart(z, ell) === lpart(r2[0][0], ell)); if (mode === 'Q' && killed) cur = c2; }
      res[mode] = aut && uni && killed ? 'ok' : aut && uni ? 'notKilled' : aut ? 'notUni' : 'notAut';
    }
    const nontrivClass = [...f.values()].some((v) => v !== f.get(0));
    tag.push(`b${ell}[Lin=${[...Lin].sort().join('')} LB=${[...LB].sort().join('')} Lc=${Lc.sort().join('') || '-'} Q=${res.Q} y2=${res.y2} full=${res.full} trivLc=${trivLc} xiMovesLw=${nontrivLw} cls=${nontrivClass}]`);
    bump(`ell=${ell} Q=${res.Q}`); bump(`ell=${ell} y2ctl=${res.y2}`); bump(`ell=${ell} fullctl=${res.full}`); if (!trivLc) bump(`ell=${ell} trivLcFAIL`);
    if ([...LB].some((l) => !Lin.has(l))) bump(`ell=${ell} LBnotInLin fullctl=${res.full}`);
    if (Lc.length && Lw.length) bump(`ell=${ell} mixed(Lc&Lw)`); if (Lc.length && Lw.length && nontrivLw && nontrivClass) bump(`ell=${ell} mixed+xiMovesLw+class`);
    if (Lc.some((a) => Lw.some((b) => a > b)) && nontrivLw) bump(`ell=${ell} LcAboveLw+xiMoves res=${res.Q} y2=${res.y2}`);
    if (Lc.some((a) => Lw.some((b) => a < b)) && nontrivLw) bump(`ell=${ell} LcBelowLw+xiMoves res=${res.Q} y2=${res.y2}`);
    if (an.H !== m2) bump(`H2nonzero ell=${ell} c=${an.c} res=${res.Q}`);
    if (res.Q !== 'ok') { ok = false; console.log('Q-FAIL', info, JSON.stringify(an), tag.join(' ')); break; }
  }
  if (ok) { rho = rhoOf(cur); const fin = rho && [...rho[0], ...rho[1]].every((z) => z === rho[0][0]); bump(fin ? 'finalConst' : 'finalNOTconst'); }
  inst++; bump('instances');
  console.log(`inst ${inst} |A|=${A.length} NS=${an.NS} H=${an.H} c=${an.c} Nt=${an.Nt} ${info} :: ${tag.join(' ')}`);
}
console.log('SUMMARY', JSON.stringify(st, null, 1), 'secs', Math.round((Date.now() - t0) / 1000));
