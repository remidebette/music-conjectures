// Computer test of the constructions in notes/problems/bci-210-proof.md (every chord on 210 notes
// is BCI). For chords on 210 = 2*3*5*7 built so that each case of the proof is met, it samples
// elements g of the web group G (stabiliser chain from bci_web_aut.js), keeps those that keep the
// p-fibres, rp-fibres and classes and are affine in s on rp-fibres and in x on p-fibres (the
// normal form of section 4), forms regular cyclic elements c' = g t^k g^-1, and then BUILDS the
// proof's maps (Delta = c' t^-1, Delta_k, the Psi of cases (a), (b) at level q, Delta_1 and
// Delta_3 on one r-component for c = 2, Phi_0 = t^u c'^-u, theta_{a,b} = c'^a t^{b-a} c'^-b,
// tau and Phi_0 o tr_{-tau_u} for c = 6) and checks that they are web automorphisms with the
// properties the proof claims (Lemmas 4.2-4.5, 5.1-5.2, 6.2-6.3, F1, F2, the twist lemma,...).
// It does not do the conjugations of the proof: it tests c' that are already in the normal form
// of a level (filtering, and taking powers c'^i with i prime to 210).
// Coordinates: a point v of Z_210 is (d, s, x) = (v mod 6, v mod 5, v mod 7), d = (eps, y) =
// (v mod 2, v mod 3); p-fibre f = v mod 30. Notes are 0..209, blocks 210..419; note v lies in
// block w iff w - v is in A.
// Usage: node scripts/bci_210_construct.js FAMILY CHORDS SAMPLES SEED [SECONDS]
//   FAMILY: qa qb qbgap r1 r2 r3 r6 gapA all.  Prints a JSON tally of every claim.
'use strict';
const { autGroup } = require(require('path').join(__dirname, 'bci_web_aut.js'));
const n = 210, V = 420;
const fam0 = process.argv[2] || 'all', CH = +(process.argv[3] || 5), S = +(process.argv[4] || 20);
let seed = +(process.argv[5] || 1); const LIMIT = 1000 * +(process.argv[6] || 840);
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const ri = (k) => Math.floor(rnd() * k);
const md = (a, m) => ((a % m) + m) % m;
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
const lcm = (a, b) => (a / gcd(a, b)) * b;
const INV5 = [0, 1, 3, 2, 4];
const ENC = new Int32Array(210); for (let v = 0; v < n; v++) ENC[(v % 30) * 7 + (v % 7)] = v;
const F65 = new Int32Array(30); for (let f = 0; f < 30; f++) F65[(f % 6) * 5 + (f % 5)] = f;
const pos = (D, s) => F65[md(D, 6) * 5 + md(s, 5)];
const enc = (D, s, x) => ENC[pos(D, s) * 7 + md(x, 7)];
const D6 = (e, y) => { for (let d = 0; d < 6; d++) if (d % 2 === md(e, 2) && d % 3 === md(y, 3)) return d; };
const UNITS = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) UNITS.push(u);
const NONSQ7 = new Set([3, 5, 6]);

// ---------- permutations ----------
const ID = Int32Array.from({ length: V }, (_, i) => i);
function comp(P, Q) { const r = new Int32Array(V); for (let i = 0; i < V; i++) r[i] = P[Q[i]]; return r; } // P after Q
function inv(P) { const r = new Int32Array(V); for (let i = 0; i < V; i++) r[P[i]] = i; return r; }
function pw(P, k) { if (k < 0) { P = inv(P); k = -k; } let r = ID, b = P; while (k) { if (k & 1) r = comp(r, b); b = comp(b, b); k >>= 1; } return r; }
const TC = new Map();
function TP(k) { k = md(k, n); if (TC.has(k)) return TC.get(k); const r = new Int32Array(V); for (let i = 0; i < V; i++) { const sd = i >= n ? 1 : 0, v = i - sd * n; r[i] = sd * n + ((v + k) % n); } TC.set(k, r); return r; }
const conj = (P, C) => comp(comp(P, C), inv(P)); // P C P^-1
function regular(P) { for (const st of [0, n]) { let x = st, k = 0; do { x = P[x]; k++; } while (x !== st && k <= n); if (k !== n) return false; } return true; }

// ---------- tallies ----------
const T = {}; const COV = {};
function rec(name, ok, info) {
  const e = T[name] || (T[name] = { tested: 0, fail: 0, ex: [] }); e.tested++;
  if (!ok) { e.fail++; if (e.ex.length < 3) e.ex.push({ A: CUR.A.join(' '), fam: CUR.fam, seed: CUR.seed, sample: CUR.sample, info: info || '' }); }
}
const cov = (k) => { COV[k] = (COV[k] || 0) + 1; };
let CUR = {};

// ---------- the web ----------
function isAut(P, ch) {
  for (let v = 0; v < n; v++) { if (P[v] >= n || P[n + v] < n) return false; }
  for (let v = 0; v < n; v++) { const pv = P[v]; for (const a of ch.A) { const w = P[n + ((v + a) % n)] - n; if (!ch.AS[md(w - pv, n)]) return false; } }
  return true;
}
// fibred normal form: null unless P keeps p-fibres, rp-fibres, classes and is affine in s and x
function fib(P) {
  const R = { fm: [], xl: [], xg: [], dm: [], smu: [], ssig: [], ym: [], ya: [], cm: [] };
  for (let sd = 0; sd < 2; sd++) {
    const off = sd * n, fm = new Int32Array(30), xl = new Int32Array(30), xg = new Int32Array(30);
    for (let f = 0; f < 30; f++) {
      let f2 = -1; const xs = [];
      for (let x = 0; x < 7; x++) { const w = P[off + ENC[f * 7 + x]] - off; if (w < 0 || w >= n) return null; const g = w % 30; if (f2 < 0) f2 = g; else if (g !== f2) return null; xs.push(w % 7); }
      const g0 = xs[0], l = md(xs[1] - g0, 7); for (let x = 2; x < 7; x++) if (xs[x] !== md(l * x + g0, 7)) return null;
      fm[f] = f2; xl[f] = l; xg[f] = g0;
    }
    const dm = new Int32Array(6).fill(-1), smu = new Int32Array(6), ssig = new Int32Array(6);
    for (let d = 0; d < 6; d++) {
      const ss = [];
      for (let s = 0; s < 5; s++) { const f2 = fm[pos(d, s)]; if (dm[d] < 0) dm[d] = f2 % 6; else if (dm[d] !== f2 % 6) return null; ss.push(f2 % 5); }
      const mu = md(ss[1] - ss[0], 5); for (let s = 2; s < 5; s++) if (ss[s] !== md(mu * s + ss[0], 5)) return null;
      smu[d] = mu; ssig[d] = ss[0];
    }
    const cm = [-1, -1], ym = [0, 0], ya = [0, 0];
    for (let e = 0; e < 2; e++) {
      const im = [0, 1, 2].map((y) => dm[D6(e, y)]);
      if (im.some((d2) => d2 % 2 !== im[0] % 2)) return null;
      cm[e] = im[0] % 2; const y0 = im[0] % 3, y1 = im[1] % 3; ym[e] = md(y1 - y0, 3) === 1 ? 1 : -1; ya[e] = y0;
    }
    R.fm.push(fm); R.xl.push(xl); R.xg.push(xg); R.dm.push(dm); R.smu.push(smu); R.ssig.push(ssig); R.ym.push(ym); R.ya.push(ya); R.cm.push(cm);
  }
  return R;
}
// replace by the identity the s- and/or x-part of an affine-fibred map on a set of points
function parts(fP, inSet, keepS, keepX) {
  const r = new Int32Array(V);
  for (let p = 0; p < V; p++) {
    if (!inSet(p)) { r[p] = p; continue; }
    const sd = p >= n ? 1 : 0, v = p - sd * n, f = v % 30, d = f % 6, s = f % 5, x = v % 7;
    const s2 = keepS ? md(fP.smu[sd][d] * s + fP.ssig[sd][d], 5) : s;
    const x2 = keepX ? md(fP.xl[sd][f] * x + fP.xg[sd][f], 7) : x;
    r[p] = sd * n + enc(fP.dm[sd][d], s2, x2);
  }
  return r;
}
const piecewise = (choose) => { const r = new Int32Array(V); for (let p = 0; p < V; p++) r[p] = choose(p)[p]; return r; };
const sideOf = (p) => (p >= n ? 1 : 0), vOf = (p) => (p >= n ? p - n : p);

// ---------- chords ----------
const triv = (m) => m === 0 || m === 127;
const popc = (m) => { let c = 0; while (m) { c += m & 1; m >>= 1; } return c; };
const mask = (l) => l.reduce((m, x) => m | (1 << x), 0);
const XAFF = []; for (let m = 0; m < 128; m++) { const row = []; for (let l = 1; l < 7; l++) for (let g = 0; g < 7; g++) { let r = 0; for (let x = 0; x < 7; x++) if (m >> x & 1) r |= 1 << md(l * x + g, 7); row.push(r); } XAFF.push(row); }
function analyse(A) {
  const AS = new Uint8Array(n); for (const a of A) AS[a] = 1;
  const rows = []; for (let D = 0; D < 6; D++) { rows.push([]); for (let s = 0; s < 5; s++) { let m = 0; for (let x = 0; x < 7; x++) if (AS[enc(D, s, x)]) m |= 1 << x; rows[D].push(m); } }
  const key = rows.map((r) => r.join(','));
  const inN = rows.map((r) => r.some((m) => m !== r[0])), hasNT = rows.map((r) => r.some((m) => !triv(m)));
  const Nstar = []; for (let D = 0; D < 6; D++) if (inN[D]) Nstar.push(D);
  const ntPos = []; for (let D = 0; D < 6; D++) for (let s = 0; s < 5; s++) if (!triv(rows[D][s])) ntPos.push(pos(D, s));
  let gH = 6; for (const D of Nstar) gH = gcd(gH, D - Nstar[0]);
  let gHp = 30; for (const f of ntPos) gHp = gcd(gHp, f - ntPos[0]);
  const gs = new Set(ntPos.map((f) => f % 5)); const gap = gs.size === 1 ? [...gs][0] : -1;
  const half = [0, 1].map((e) => { const ks = [0, 1, 2].map((w) => key[D6(e, w)]); const cst = ks.every((k) => k === ks[0]); const r0 = rows[D6(e, 0)]; const trow = r0.every((m) => m === 0) || r0.every((m) => m === 127); return cst ? (trow ? 'CT' : 'CN') : 'NC'; });
  const rel = []; for (let D = 0; D < 6; D++) { rel.push([]); for (let E = 0; E < 6; E++) { let ok = false; for (let a = 1; a < 5 && !ok; a++) for (let b = 0; b < 5 && !ok; b++) for (let k = 0; k < 42 && !ok; k++) { let g = true; for (let s = 0; s < 5 && g; s++) if (XAFF[rows[D][s]][k] !== rows[E][md(a * s + b, 5)]) g = false; ok = g; } rel[D].push(ok); } }
  const Dref = Nstar[0], dref = ntPos[0];
  return { A, AS, rows, key, inN, hasNT, Nstar, ntPos, gH, gHp, gap, half, rel, Dref, dref,
    rcN: (d) => md(d, 6) % gH, rcB: (b) => md(b - Dref, 6) % gH, pcN: (f) => md(f, 30) % gHp, pcB: (f) => md(f - dref, 30) % gHp };
}
function aperiodic(AS) { for (const e of [105, 70, 42, 30]) { let per = true; for (let a = 0; a < n && per; a++) if (AS[a] && !AS[(a + e) % n]) per = false; if (per) return false; } return true; }

// slice and row pools (symmetric slices give the x-multiplier -1, a non-square mod 7)
const P_SYM = [[1, 6], [2, 5], [3, 4], [0, 1, 6], [0, 2, 5], [0, 3, 4], [1, 2, 5, 6], [1, 3, 4, 6], [2, 3, 4, 5], [0, 1, 2, 5, 6]].map(mask);
const P_M2 = [[1, 2, 4], [3, 5, 6], [0, 1, 2, 4], [0, 3, 5, 6]].map(mask);
function pickNT() { const r = rnd(); if (r < 0.55) return P_SYM[ri(P_SYM.length)]; if (r < 0.75) return P_M2[ri(P_M2.length)]; let m; do m = ri(128); while (popc(m) < 2 || popc(m) > 5); return m; }
const pickT = () => (ri(2) ? 0 : 127);
const pickAny = () => (rnd() < 0.35 ? pickT() : pickNT());
function row(kind) {
  for (let it = 0; it < 50; it++) {
    let r;
    switch (kind) {
      case 'const': { const X = pickNT(); r = [X, X, X, X, X]; break; }
      case 'constT': { const X = pickT(); r = [X, X, X, X, X]; break; }
      case 'sym': { const a = pickAny(), b = pickAny(), c = pickAny(); r = [a, b, c, c, b]; break; }
      case 'symT': { const a = pickT(), b = pickT(), c = pickT(); r = [a, b, c, c, b]; break; }
      case 'gen': { r = [0, 1, 2, 3, 4].map(pickAny); break; }
      case 'gapA': { const t1 = pickT(), t2 = pickT(); r = [pickNT(), t1, t2, t2, t1]; break; }
      default: throw new Error(kind);
    }
    const nonconst = r.some((m) => m !== r[0]);
    if ((kind === 'const' || kind === 'constT') === !nonconst) return r;
  }
  return null;
}
const choice = (l) => l[ri(l.length)];
function family(f) {
  const R = new Array(6).fill(null);
  if (f === 'qa') { const ect = ri(2), X = row('constT'); for (let w = 0; w < 3; w++) R[D6(ect, w)] = X; const r0 = row(choice(['sym', 'const', 'symT', 'gen'])), r1 = row(choice(['sym', 'const', 'symT'])); R[D6(1 - ect, 0)] = r0; R[D6(1 - ect, 1)] = r1; R[D6(1 - ect, 2)] = r1; }
  else if (f === 'qb' || f === 'qbgap') {
    const gp = f === 'qbgap', ecn = ri(2);
    const Y = row(gp ? choice(['gapA', 'symT']) : choice(['sym', 'symT', 'const'])); for (let w = 0; w < 3; w++) R[D6(ecn, w)] = Y;
    const ks = gp ? ['gapA', 'symT', 'constT'] : ['sym', 'const', 'symT', 'gen', 'constT'];
    const r0 = row(choice(ks)), r1 = row(choice(ks)); R[D6(1 - ecn, 0)] = r0; R[D6(1 - ecn, 1)] = r1; R[D6(1 - ecn, 2)] = r1;
  } else if (f === 'r2') {
    const P = ri(2), inner = rnd() < 0.3 ? 'symT' : 'sym', bEmpty = rnd() < 0.35; const ev = [0, 2, 4].map((k) => md(k + P, 6));
    const k = 2 + ri(2); const ch = ev.slice().sort(() => rnd() - 0.5).slice(0, k);
    for (const D of ev) R[D] = ch.includes(D) ? row(inner) : row(inner === 'symT' ? 'constT' : choice(['const', 'constT']));
    for (let D = 0; D < 6; D++) if (R[D] === null) R[D] = row(bEmpty ? 'constT' : choice(['const', 'const', 'constT']));
  } else if (f === 'r3') {
    const D = ri(6), kd = choice(['sym', 'symT']), bEmpty = rnd() < 0.3; R[D] = row(kd); R[(D + 3) % 6] = row(kd);
    for (let E = 0; E < 6; E++) if (R[E] === null) R[E] = row(bEmpty ? 'constT' : choice(['const', 'constT']));
  } else if (f === 'r6') {
    const D0 = ri(6), kd = choice(['sym', 'sym', 'symT', 'gen']), bEmpty = rnd() < 0.3; R[D0] = row(kd);
    for (let E = 0; E < 6; E++) if (R[E] === null) R[E] = row(bEmpty ? 'constT' : choice(['const', 'const', 'constT']));
  } else if (f === 'r1') { for (let D = 0; D < 6; D++) R[D] = row(choice(['sym', 'const', 'constT', 'symT'])); }
  else if (f === 'gapA') { for (let D = 0; D < 6; D++) R[D] = row(choice(['gapA', 'gapA', 'symT', 'constT'])); }
  if (R.some((r) => !r)) return null;
  const A = []; for (let D = 0; D < 6; D++) for (let s = 0; s < 5; s++) for (let x = 0; x < 7; x++) if (R[D][s] >> x & 1) A.push(enc(D, s, x));
  return A.sort((a, b) => a - b);
}

// ---------- tests on any affine-fibred automorphism zeta ----------
let L44; // per chord: key(row D, row D'', mu) -> theta
function zetaTests(P, fP, ch, tag) {
  for (let sd = 0; sd < 2; sd++) for (let f = 0; f < 30; f++) if (NONSQ7.has(fP.xl[sd][f])) { cov('nonsquare x-multiplier seen (' + tag + ')'); sd = 2; break; }
  for (const D of ch.Nstar) for (let d = 0; d < 6; d++) {
    const b = (d + D) % 6, ok = fP.smu[0][d] === fP.smu[1][b];
    rec('L4.2 s-multiplier equal across a row of N*', ok, tag + ' d=' + d + ' D=' + D);
    if (!ok) continue;
    const D2 = md(fP.dm[1][b] - fP.dm[0][d], 6); const k = ch.key[D] + '|' + ch.key[D2] + '|' + fP.smu[0][d]; const th = md(fP.ssig[1][b] - fP.ssig[0][d], 5);
    if (L44.has(k)) rec('L4.4 one s-shift between two rows', L44.get(k) === th, tag + ' D=' + D + ' D2=' + D2); else L44.set(k, th);
  }
  for (let D = 0; D < 6; D++) for (let d = 0; d < 6; d++) {
    const D2 = md(fP.dm[1][(d + D) % 6] - fP.dm[0][d], 6);
    rec('L4.3 image row = Phi(row), Phi in AGL(1,5)xAGL(1,7)', ch.rel[D][D2], tag + ' D=' + D + ' D2=' + D2);
    if (!ch.inN[D]) rec('L4.3 D not in N* => D\' not in N*', !ch.inN[D2], tag);
  }
  // Lemma 4.5 on class-fixing maps
  if (fP.cm[0][0] === 0 && fP.cm[1][0] === 0) {
    for (let c0 = 0; c0 < ch.gHp; c0++) {
      let m1 = true; for (let f = 0; f < 30; f++) { if (ch.pcN(f) === c0 && fP.xl[0][f] !== 1) m1 = false; if (ch.pcB(f) === c0 && fP.xl[1][f] !== 1) m1 = false; }
      if (!m1) continue;
      const hyp = new Map(); let ok = true;
      for (let F = 0; F < 30 && ok; F++) { if (ch.pcN(F) !== c0) continue; for (const dl of ch.ntPos) { const F2 = (F + dl) % 30, c = md(fP.xg[1][F2] - fP.xg[0][F], 7), k = dl + ':' + (F % 2); if (hyp.has(k) && hyp.get(k) !== c) { ok = false; break; } hyp.set(k, c); } }
      if (!ok) { cov('L4.5 hypothesis fails (not tested)'); continue; }
      let concl = true; const cn = [new Map(), new Map()];
      for (let F = 0; F < 30; F++) for (let sd = 0; sd < 2; sd++) { if ((sd ? ch.pcB(F) : ch.pcN(F)) !== c0) continue; const k = F % 2; const mp = cn[sd]; if (mp.has(k) && mp.get(k) !== fP.xg[sd][F]) concl = false; mp.set(k, fP.xg[sd][F]); }
      rec('L4.5 one x-shift per class on a p-component', concl, tag);
    }
  }
  // F1: maps fixing every rp-fibre, x-multiplier 1: shifts on a row outside N* with a non-trivial slice
  let fixRP = true; for (let d = 0; d < 6; d++) if (fP.dm[0][d] !== d || fP.dm[1][d] !== d) fixRP = false;
  let allX1 = true; for (let sd = 0; sd < 2; sd++) for (let f = 0; f < 30; f++) if (fP.xl[sd][f] !== 1) allX1 = false;
  if (fixRP && allX1) for (let D = 0; D < 6; D++) { if (ch.inN[D] || !ch.hasNT[D]) continue; for (let d = 0; d < 6; d++) { const vals = new Set(); for (let s = 0; s < 5; s++) { vals.add(fP.xg[0][pos(d, s)]); vals.add(fP.xg[1][pos(d + D, s)]); } rec('F1 x-shifts constant on a pair joined by a row outside N*', vals.size === 1, tag + ' D=' + D + ' d=' + d); } }
  // centres (fibre lemma): an affine element of K_1 has one multiplier per p-component; if it is not 1, equal note shifts
  let fixP = true; for (let sd = 0; sd < 2; sd++) for (let f = 0; f < 30; f++) if (fP.fm[sd][f] !== f) fixP = false;
  if (fixP) for (let c0 = 0; c0 < ch.gHp; c0++) {
    const ls = new Set(), gs = new Set(); for (let f = 0; f < 30; f++) { if (ch.pcN(f) === c0) { ls.add(fP.xl[0][f]); gs.add(fP.xg[0][f]); } if (ch.pcB(f) === c0) ls.add(fP.xl[1][f]); }
    rec('fibre lemma: K\' has one x-multiplier per p-component', ls.size === 1, tag);
    if (ls.size === 1 && !ls.has(1)) { cov('fibre lemma: multiplier !=1 in K_1'); rec('fibre lemma: multiplier !=1 => equal note shifts on the component', gs.size === 1, tag); }
  }
}
// F2 on the rows themselves
function F2rows(ch) {
  for (const D of ch.Nstar) { if (!ch.hasNT[D]) continue; const r = ch.rows[D];
    for (let a = 1; a < 5; a++) for (let b = 0; b < 5; b++) for (let f = 0; f < 7; f++) {
      let sym = true; for (let s = 0; s < 5 && sym; s++) if (XAFF[r[s]][f] !== r[md(a * s + b, 5)]) sym = false; // XAFF index k = (l-1)*7+g, l=1: k=g
      if (sym) rec('F2 symmetry (a, xi+f) of an N*-row: f=0 and a not a non-zero translation', f === 0 && !(a === 1 && b !== 0), 'D=' + D + ' a=' + a + 's+' + b + ' f=' + f);
    } }
}

// ---------- the levels ----------
function prodMult(fc, ch, level) { // product of multipliers of c around each orbit of components (Lemma 6.2, twist step 2)
  if (level === 'r') { for (let d0 = 0; d0 < 6; d0++) { let d = d0, pr = 1, k = 0; do { pr = (pr * fc.smu[0][d]) % 5; d = fc.dm[0][d]; k++; } while (ch.rcN(d) !== ch.rcN(d0)); rec('L6.2 product of s-multipliers around an orbit of r-components = 1', pr === 1, 'd0=' + d0 + ' len=' + k); } }
  else { for (let f0 = 0; f0 < 30; f0++) { let f = f0, pr = 1; do { pr = (pr * fc.xl[0][f]) % 7; f = fc.fm[0][f]; } while (ch.pcN(f) !== ch.pcN(f0)); rec('L6.2/twist step 2: product of x-multipliers around an orbit of p-components = 1', pr === 1, 'f0=' + f0); } }
}
function lemma62(c, fc, ch) {
  prodMult(fc, ch, 'r'); prodMult(fc, ch, 'p');
  const f6 = fib(pw(c, 6)); let ok = !!f6; const jN = [], jB = [];
  if (f6) for (let d = 0; d < 6; d++) { if (f6.dm[0][d] !== d || f6.dm[1][d] !== d || f6.smu[0][d] !== 1 || f6.smu[1][d] !== 1 || f6.ssig[0][d] === 0 || f6.ssig[1][d] === 0) ok = false; jN.push(f6.ssig[0][d]); jB.push(f6.ssig[1][d]); }
  rec('L6.2 c\'^6 is a non-zero s-translation on every rp-fibre', ok);
  if (ok) { for (let d = 0; d < 6; d++) { rec('L6.2 j constant on an r-component (notes and blocks)', jN[d] === jN[ch.rcN(d)] && jB[(d + ch.Dref) % 6] === jN[d]); rec('L6.2 j_{c\'Gamma} = mu_Gamma j_Gamma', jN[fc.dm[0][d]] === md(fc.smu[0][d] * jN[d], 5)); } }
  const f30 = fib(pw(c, 30)); let ok2 = !!f30; const rho = [[], []];
  if (f30) for (let sd = 0; sd < 2; sd++) for (let f = 0; f < 30; f++) { if (f30.fm[sd][f] !== f || f30.xl[sd][f] !== 1 || f30.xg[sd][f] === 0) ok2 = false; rho[sd].push(f30.xg[sd][f]); }
  rec('L6.2 c\'^30 is a non-zero x-translation on every p-fibre', ok2);
  if (ok2) for (let f = 0; f < 30; f++) rec('L6.2 rho constant on a p-component', rho[0][f] === rho[0][ch.pcN(f)] && rho[1][(f + ch.dref) % 30] === rho[0][f]);
}
function levelQ(c, fc, ch) {
  const m = fc.ym[0], mb = fc.ym[1];
  rec('q regularity: m_0 = m_1 (notes and blocks)', m[0] === m[1] && mb[0] === mb[1]);
  rec('q L5.2: no mixed half (m = m\')', m[0] === mb[0]);
  if (!(m[0] === -1 && m[1] === -1 && mb[0] === -1 && mb[1] === -1)) return;
  const Dl = comp(c, TP(-1)), fD = fib(Dl); const h = ch.half;
  cov('q m=-1 halves ' + h.join('/') + (ch.gap >= 0 ? ' gapA' : ''));
  // c'^2 row moves and Gap A c'^10 (section 5, case (c) set-up; tested on every m = -1 element)
  { const c2 = fib(pw(c, 2)); const da = md(c2.dm[0][D6(0, 0)] % 3 - 0, 3); const db = [0, 1].map((e) => md(c2.dm[1][D6(e, 0)] % 3, 3)); const mv = [0, 1].map((e) => md(db[e] - da, 3));
    rec('q c\'^2 moves the rows of exactly one half', (mv[0] === 0) !== (mv[1] === 0), 'moves ' + mv);
    const kap = mv[0] ? 0 : 1, u = mv[kap];
    if (ch.gap >= 0) { const c10 = fib(pw(c, 10)); const mv10 = md(c10.dm[1][D6(kap, 0)] % 3 - c10.dm[0][D6(0, 0)] % 3, 3); rec('q Gap A: c\'^10 shifts w on half kappa by a generator', mv10 !== 0 && mv10 === md(5 * u, 3));
      const kr = [0, 1, 2].map((w) => ch.rows[D6(kap, w)][ch.gap]); if (kr.every((x) => !triv(x))) { cov('q Gap A, all X_w of kappa non-trivial (outside case (c))');
        let fp = true; for (let y = 0; y < 3; y++) { const d = D6(0, y); if (c2.smu[0][d] !== 1 || c2.ssig[0][d] === 0) fp = false; }
        rec('q Gap A: layer map of c\'^2 a fixed-point-free translation (outside case (c))', fp);
        let x1 = true, lay = true; for (let y = 0; y < 3; y++) for (const [sd, e] of [[0, 0], [1, kap]]) { const d = D6(e, y); if (c10.smu[sd][d] !== 1 || c10.ssig[sd][d] !== 0) lay = false; for (let s = 0; s < 5; s++) if (c10.xl[sd][pos(d, s)] !== 1) x1 = false; }
        rec('q Gap A: c\'^10 fixes every layer (outside case (c))', lay); rec('q Gap A: c\'^10 x-multiplier 1 on the piece (outside case (c))', x1); } } }
  const finish = (Psi, inM, label) => {
    cov('q case ' + label);
    rec('q ' + label + ': Psi is a web automorphism', isAut(Psi, ch));
    const fP = fib(Psi); let ok = !!fP;
    if (fP) for (let sd = 0; sd < 2; sd++) for (let e = 0; e < 2; e++) { const moved = inM(sd, e); if (fP.cm[sd][e] !== e || fP.ym[sd][e] !== (moved ? -1 : 1)) ok = false; }
    rec('q ' + label + ': Psi fixes classes, y-multiplier -1 exactly on M', ok);
    const fc2 = fib(conj(Psi, c)); rec('q ' + label + ': Psi c\' Psi^-1 has y-multipliers +1 (class killed)', !!fc2 && fc2.ym[0].concat(fc2.ym[1]).every((x) => x === 1));
  };
  if (h.includes('CT')) { const ect = h.indexOf('CT'), eo = 1 - ect; const inM = (sd, e) => (sd === 0 ? e === 1 : e === (1 + eo) % 2);
    const Psi = piecewise((p) => (inM(sideOf(p), vOf(p) % 2) ? Dl : ID)); finish(Psi, inM, '(a)'); return; }
  if (h.includes('CN')) {
    const ecn = h.indexOf('CN'), enc_ = 1 - ecn; const inM = (sd, e) => (sd === 0 ? e === 1 : e === ecn); const inMp = (p) => inM(sideOf(p), vOf(p) % 2);
    const Y = ch.rows[D6(ecn, 0)], YD = D6(ecn, 0); const yt = ch.inN[YD] ? (ch.hasNT[YD] ? 'T1' : 'T2') : 'T3';
    const ncRows = [0, 1, 2].map((w) => D6(enc_, w)); const ncN = ncRows.some((D) => ch.inN[D]), ncNT = ncRows.some((D) => ch.hasNT[D]);
    // sub-claims (S), (X), (M)
    if (ch.inN[YD]) { let ok = true; for (const [sd, e] of [[0, 0], [0, 1], [1, 0], [1, 1]]) { const ds = [0, 1, 2].map((y) => D6(e, y)); if (ds.some((d) => fD.smu[sd][d] !== fD.smu[sd][ds[0]] || fD.ssig[sd][d] !== fD.ssig[sd][ds[0]])) ok = false; } rec('q (b)(S): s-map of Delta one value per class', ok, yt); }
    const mFib = []; for (let f = 0; f < 30; f++) { if (inM(0, f % 2)) mFib.push([0, f]); if (inM(1, f % 2)) mFib.push([1, f]); }
    const sOne = () => { const vs = new Set(); for (let d = 0; d < 6; d++) { if (inM(0, d % 2)) vs.add(fD.smu[0][d] + ':' + fD.ssig[0][d]); if (inM(1, d % 2)) vs.add(fD.smu[1][d] + ':' + fD.ssig[1][d]); } return vs.size === 1 && [...vs][0].startsWith('1:'); };
    const xOne = () => { const vs = new Set(mFib.map(([sd, f]) => fD.xl[sd][f] + ':' + fD.xg[sd][f])); return vs.size === 1 && [...vs][0].startsWith('1:'); };
    if (ch.gH === 1) { let ok = true; for (let sd = 0; sd < 2; sd++) for (let d = 0; d < 6; d++) if (fD.smu[sd][d] !== 1) ok = false; rec('q (b)(M): one r-component => Delta s-multiplier 1', ok); }
    if (ch.gHp === 1) { let ok = true; for (let sd = 0; sd < 2; sd++) for (let f = 0; f < 30; f++) if (fD.xl[sd][f] !== 1) ok = false; rec('q (b)(M): one p-component => Delta x-multiplier 1', ok); }
    let keepS = false, keepX = false, label;
    if (ch.gap < 0 || yt !== 'T1') {
      if (yt === 'T1') { label = '(b) Per(Y)=0'; if (ncN) rec('q (b) Per0: s-part of Delta one translation on M', sOne()); if (ncNT) rec('q (b) Per0: x-part of Delta one translation on M', xOne()); }
      else if (yt === 'T2') { label = '(b) Y=S0xZ7' + (ch.gap >= 0 ? ' gapA' : ''); keepX = true; if (ncN) rec('q (b) S0xZ7: s-part of Delta one translation on M', sOne()); }
      else { label = '(b) Y=Z5xX'; keepS = true; if (ncNT) rec('q (b) Z5xX: x-part of Delta one translation on M', xOne()); }
      finish(parts(fD, inMp, keepS, keepX), inM, label); return;
    }
    const ncV = ncRows.some((D) => !triv(ch.rows[D][ch.gap]));
    if (!ncV) { finish(parts(fD, inMp, false, false), inM, '(b) gapA, NC rows trivial on V'); return; }
    // Gap A, Y and an NC row non-trivial on V: Delta_5 and the Delta_5^2 equalisation
    const D5 = comp(pw(c, 5), TP(-5)), f5 = fib(D5);
    let ok = true; for (let sd = 0; sd < 2; sd++) { for (let d = 0; d < 6; d++) if (f5.smu[sd][d] !== 1 || f5.ssig[sd][d] !== 0) ok = false; for (let e = 0; e < 2; e++) if (f5.cm[sd][e] !== e || f5.ym[sd][e] !== -1) ok = false; for (let f = 0; f < 30; f++) if (f5.xl[sd][f] !== 1) ok = false; }
    rec('q (b) gapA: Delta_5 fixes s and classes, y-mult -1, x-mult 1', ok);
    for (let s = 0; s < 5; s++) { const vs = new Set(mFib.filter(([, f]) => f % 5 === s).map(([sd, f]) => f5.xg[sd][f])); rec('q (b) gapA: xi = xi\' (Delta_5 x-shift one value on M in each layer)', vs.size === 1, 'layer ' + s); }
    finish(parts(f5, inMp, false, false), inM, '(b) gapA Delta_5'); return;
  }
  cov('q case (c) with m=-1'); rec('q case (c) (both halves NC) does not occur with m=-1', false);
}
function levelSix(c, fc, ch) {
  const al = md(fc.dm[0][0] - 0, 6), be = md(fc.dm[1][0], 6);
  for (let d = 0; d < 6; d++) if (fc.dm[0][d] !== (d + al) % 6 || fc.dm[1][d] !== (d + be) % 6) return null;
  rec('section 6: alpha = beta', al === be, 'alpha=' + al + ' beta=' + be);
  rec('section 6: beta - alpha in H', md(be - al, 6) % ch.gH === 0);
  const R = lcm(ch.gH, ch.gHp); const fh = fib(pw(c, R)); let ok = !!fh;
  if (fh) { for (let d = 0; d < 6; d++) if (ch.rcN(fh.dm[0][d]) !== ch.rcN(d) || fh.smu[0][d] !== 1 || fh.smu[1][d] !== 1) ok = false; for (let f = 0; f < 30; f++) if (ch.pcN(fh.fm[0][f]) !== ch.pcN(f) || fh.xl[0][f] !== 1 || fh.xl[1][f] !== 1) ok = false; }
  rec('L6.3 h = c\'^R keeps every component, multipliers 1', ok);
  if (ok) for (let g0 = 0; g0 < ch.gH; g0++) { const kN = new Set(), kB = new Set(); for (let d = 0; d < 6; d++) { if (ch.rcN(d) === g0) kN.add(fh.ssig[0][d]); if (ch.rcB(d) === g0) kB.add(fh.ssig[1][d]); } rec('L6.3 kappa constant on note fibres, kappa+theta on block fibres of an r-component', kN.size === 1 && kB.size === 1); }
  return al === be ? al : null;
}
function levelR(c, ch) { // c acts on rp-fibres as t
  const fc = fib(c); const f6 = fib(pw(c, 6)); const j = [0, 1, 2, 3, 4, 5].map((d) => f6.ssig[0][d]);
  for (let d = 0; d < 6; d++) rec('r: j_{d+1} = mu_d j_d', j[(d + 1) % 6] === md(fc.smu[0][d] * j[d], 5));
  const cc = ch.gH; const mu = (d) => fc.smu[0][d];
  const killed = (Psi, both) => { const a = fib(conj(Psi, c)), b = both ? fib(conj(inv(Psi), c)) : null; const one = (f) => !!f && [0, 1].every((sd) => [0, 1, 2, 3, 4, 5].every((d) => f.smu[sd][d] === 1)); return one(a) || (both && one(b)); };
  if (cc === 1) { cov('r c=1'); rec('r c=1: mu = 1', [0, 1, 2, 3, 4, 5].every((d) => mu(d) === 1)); return; }
  if (cc === 3) { cov('r c=3'); rec('r c=3: mu_G mu_G+1 mu_G+2 = 1', [0, 1, 2, 3, 4, 5].every((d) => (mu(d) * mu(d + 1 > 5 ? d - 5 : d + 1) * mu((d + 2) % 6)) % 5 === 1)); return; }
  const inC0 = (p) => (sideOf(p) ? ch.rcB(vOf(p) % 6) : ch.rcN(vOf(p) % 6)) === 0;
  const nontrivMu = [0, 1, 2, 3, 4, 5].some((d) => mu(d) !== 1);
  if (cc === 2) {
    const B = [0, 1, 2, 3, 4, 5].filter((D) => md(D - ch.Dref, 6) % 2 === 1 && ch.hasNT[D]);
    const innerNT = [0, 1, 2, 3, 4, 5].some((D) => md(D - ch.Dref, 6) % 2 === 0 && ch.hasNT[D]);
    let Psi, label;
    const D1 = comp(c, TP(-1)), fD1 = fib(D1);
    if (!B.length) { label = 'c=2 (1) B empty'; Psi = piecewise((p) => (inC0(p) ? D1 : ID)); }
    else if (!innerNT) { label = 'c=2 (2) inner trivial'; Psi = parts(fD1, inC0, true, false); }
    else {
      label = 'c=2 (3) Delta_3'; const D3 = comp(pw(c, 3), TP(-3)), f3 = fib(D3);
      let x1 = true; for (let sd = 0; sd < 2; sd++) for (let f = 0; f < 30; f++) if (f3.xl[sd][f] !== 1) x1 = false;
      rec('r c=2(iii): Delta_3 has x-multiplier 1', x1);
      for (const D of B) for (let d = 0; d < 6; d++) { const vs = new Set(); for (let s = 0; s < 5; s++) { vs.add(f3.xg[0][pos(d, s)]); vs.add(f3.xg[1][pos(d + D, s)]); } rec('r c=2(iii) F1: Delta_3 x-shift one constant on each B-pair', vs.size === 1); }
      for (const D of [0, 1, 2, 3, 4, 5]) { if (md(D - ch.Dref, 6) % 2 || !ch.hasNT[D]) continue; for (let d = 0; d < 6; d++) for (let s = 0; s < 5; s++) for (let s2 = 0; s2 < 5; s2++) { if (triv(ch.rows[D][md(s2 - s, 5)])) continue; rec('r c=2(iii) F2: Delta_3 shift difference 0 across an inner non-trivial slice', f3.xg[0][pos(d, s)] === f3.xg[1][pos(d + D, s2)]); } }
      Psi = parts(f3, inC0, true, false);
    }
    cov('r ' + label + (nontrivMu ? ' (mu!=1)' : ' (mu=1)'));
    rec('r ' + label + ': Psi is a web automorphism', isAut(Psi, ch));
    rec('r ' + label + ': Psi (or its inverse) conjugates c\' to s-multipliers 1', killed(Psi, true));
    return;
  }
  // c = 6
  const D0 = ch.Nstar[0]; const Pu = [0, 1, 2, 3, 4, 5].map((u) => comp(TP(u), pw(c, -u)));
  const compOf = (p) => (sideOf(p) ? md(vOf(p) % 6 - D0, 6) : vOf(p) % 6);
  const Phi0 = piecewise((p) => Pu[compOf(p)]); const fPhi = fib(Phi0);
  let ok = !!fPhi; if (fPhi) for (let u = 0; u < 6; u++) { if (fPhi.dm[0][u] !== u || fPhi.dm[1][(u + D0) % 6] !== (u + D0) % 6) ok = false; const want = md(j[0] * INV5[j[u]], 5); if (fPhi.smu[0][u] !== want || fPhi.smu[1][(u + D0) % 6] !== want) ok = false; }
  rec('r c=6: Phi_0 fixes every rp-fibre, s-multiplier j_0/j_u on Gamma_u', ok);
  const B = [0, 1, 2, 3, 4, 5].filter((D) => D !== D0 && ch.hasNT[D]);
  const d0NT = ch.hasNT[D0];
  let Psi, label;
  if (!B.length || !d0NT) { label = !B.length ? 'c=6 (1) B empty' : 'c=6 (1) D_0 trivial slices'; Psi = !B.length ? Phi0 : parts(fPhi, () => true, true, false); }
  else {
    label = 'c=6 (2) theta/tau';
    let gH6 = 6; for (const D of B) gH6 = gcd(gH6, D - D0);
    rec('r c=6: H_6 = pi(H_p)', gH6 === gcd(ch.gHp, 6), 'gH6=' + gH6 + ' gHp=' + ch.gHp);
    const joins = []; for (let a = 0; a < 6; a++) for (const D of B) { const b = md(a + D - D0, 6); if (b !== a) joins.push([a, b]); }
    const eps = new Map();
    const th = (a, b) => comp(comp(pw(c, a), TP(b - a)), pw(c, -b));
    const clusterFibres = (a) => { const fs = []; for (let u = 0; u < 6; u++) if (md(u - a, 6) % gH6 === 0) for (let s = 0; s < 5; s++) { fs.push([0, pos(u, s)]); fs.push([1, pos(u + D0, s)]); } return fs; };
    for (const [a, b] of joins.concat(joins.map(([a, b]) => [b, a]))) {
      const k = a + ',' + b; if (eps.has(k)) continue; const ft = fib(th(a, b));
      let fx = !!ft, x1 = !!ft; if (ft) for (let sd = 0; sd < 2; sd++) for (let d = 0; d < 6; d++) { if (ft.dm[sd][d] !== d) fx = false; } if (ft) for (let sd = 0; sd < 2; sd++) for (let f = 0; f < 30; f++) if (ft.xl[sd][f] !== 1) x1 = false;
      rec('r c=6: theta_{a,b} fixes every rp-fibre', fx); rec('r c=6: theta_{a,b} has x-multiplier 1', x1);
      const vs = ft ? new Set(clusterFibres(a).map(([sd, f]) => ft.xg[sd][f])) : new Set([0, 1]);
      rec('r c=6: theta_{a,b} x-shift one constant on the cluster', vs.size === 1);
      eps.set(k, vs.size === 1 ? [...vs][0] : NaN);
    }
    for (const [a, b] of joins) rec('r c=6: eps_{b,a} = -eps_{a,b}', md(eps.get(b + ',' + a) + eps.get(a + ',' + b), 7) === 0);
    // tau by BFS, then every join (every cycle) must agree
    const tau = new Array(6).fill(null); for (let u0 = 0; u0 < 6; u0++) { if (tau[u0] !== null) continue; tau[u0] = 0; const q = [u0]; while (q.length) { const a = q.shift(); for (const [x, y] of joins) { if (x === a && tau[y] === null) { tau[y] = md(tau[a] + eps.get(x + ',' + y), 7); q.push(y); } if (y === a && tau[x] === null) { tau[x] = md(tau[a] - eps.get(x + ',' + y), 7); q.push(x); } } } }
    for (const [a, b] of joins) rec('r c=6: cocycle: eps_{a,b} = tau_b - tau_a for every join (cycle sums 0)', eps.get(a + ',' + b) === md(tau[b] - tau[a], 7));
    const tr = new Int32Array(V); for (let p = 0; p < V; p++) { const sd = sideOf(p), v = vOf(p); tr[p] = sd * n + enc(v % 6, v % 5, v % 7 - tau[compOf(p)]); }
    Psi = comp(Phi0, tr);
    const fPs = fib(Psi); let same = !!fPs; if (fPs) for (let sd = 0; sd < 2; sd++) for (let d = 0; d < 6; d++) if (fPs.smu[sd][d] !== fPhi.smu[sd][d]) same = false;
    rec('r c=6: Psi has the s-multipliers of Phi_0', same);
  }
  cov('r ' + label + (nontrivMu ? ' (mu!=1)' : ' (mu=1)'));
  rec('r ' + label + ': Psi is a web automorphism', isAut(Psi, ch));
  rec('r ' + label + ': Psi c\' Psi^-1 has s-multipliers 1', killed(Psi, false));
}
function levelP(c, fc, ch) {
  const a = fc.fm[0][0], b = fc.fm[1][0];
  for (let f = 0; f < 30; f++) if (fc.fm[0][f] !== (f + a) % 30 || fc.fm[1][f] !== (f + b) % 30) return;
  cov('p pair of translations on Z_30');
  rec('twist lemma: alpha\' = beta\'', a === b, a + ' ' + b);
}

// ---------- main ----------
const FAMS = fam0 === 'all' ? ['qa', 'qb', 'qbgap', 'r1', 'r2', 'r3', 'r6', 'gapA'] : fam0.split(',');
const t0 = Date.now(); let chords = 0, samples = 0, affine = 0;
const seen = new Set();
outer: for (let it = 0; chords < CH * FAMS.length && it < CH * FAMS.length * 60; it++) {
  if (Date.now() - t0 > LIMIT) break;
  const fam = FAMS[it % FAMS.length]; const s0 = seed; const A = family(fam); if (!A || A.length < 3 || A.length > n - 3) continue;
  const k0 = A.join(','); if (seen.has(k0)) continue; seen.add(k0);
  const ch = analyse(A); if (!aperiodic(ch.AS) || !ch.Nstar.length) continue;
  let res; try { res = autGroup(n, A); } catch (e) { cov('autGroup budget exceeded'); continue; }
  if (res.order <= 210n) { cov('group = T only (skipped)'); continue; }
  chords++; cov('chords ' + fam); cov('chords c=' + ch.gH); if (ch.gap >= 0) cov('chords gapA');
  CUR = { A, fam, seed: s0, sample: -1 }; L44 = new Map(); F2rows(ch);
  zetaTests(ID, fib(ID), ch, 'id');
  const lv = res.levels; const pool = [];
  for (let sm = 0; sm < S; sm++) {
    if (Date.now() - t0 > LIMIT) break outer;
    CUR.sample = sm; samples++;
    let g = lv[lv.length - 1][ri(lv[lv.length - 1].length)]; g = Int32Array.from(g);
    for (let i = lv.length - 2; i >= 0; i--) { const u = lv[i][ri(lv[i].length)]; const h = new Int32Array(V); for (let x = 0; x < V; x++) h[x] = u[g[x]]; g = h; }
    const fg = fib(g); if (!fg) continue; affine++; pool.push(g);
    zetaTests(g, fg, ch, 'g'); pipeline(g, ch, 'c');
  }
  // products g_i g_j^-1 of samples with the same action on the rp-fibres lie in the kernel K_2:
  // their conjugates of t act on the rp-fibres as t does (level-r normal form) with varied multipliers
  const bk = new Map(); for (const g of pool) { const f = fib(g); const k = Array.from(f.dm[0]).concat(Array.from(f.dm[1])).join(','); if (!bk.has(k)) bk.set(k, []); bk.get(k).push(g); }
  let np = 0; for (const [, l] of bk) for (let i = 0; i < l.length && np < S; i++) for (let j = i + 1; j < l.length && np < S; j++) {
    if (Date.now() - t0 > LIMIT) break outer;
    CUR.sample = 'pair' + np; np++; const h = comp(l[i], inv(l[j])); zetaTests(h, fib(h), ch, 'h'); pipeline(h, ch, 'cK2');
  }
}
function pipeline(g, ch, tag) {
  const k = UNITS[ri(UNITS.length)]; const c = conj(g, TP(k)); const fc = fib(c);
  cov('pipeline ' + tag);
  rec('sanity: c\' regular, affine-fibred automorphism', regular(c) && !!fc && isAut(c, ch));
  zetaTests(c, fc, ch, tag);
  levelQ(c, fc, ch);
  lemma62(c, fc, ch);
  levelP(c, fc, ch);
  const al = levelSix(c, fc, ch);
  if (al !== null) { const c1 = al === 1 ? c : pw(c, 11);
    for (let kk = 1; kk <= 5; kk++) { const Dk = comp(pw(c1, kk), TP(-kk)); zetaTests(Dk, fib(Dk), ch, 'Delta_' + kk); }
    levelR(c1, ch); }
}
console.log(JSON.stringify({ family: fam0, seed: +process.argv[5] || 1, chords, samples, affineSamples: affine, seconds: Math.round((Date.now() - t0) / 1000), coverage: COV, claims: T }, null, 1));
