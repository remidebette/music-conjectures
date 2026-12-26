// The flip of notes/problems/bci-4m.md, section 9 (Lemma M is false; M* holds): for a chord A on n = 4m
// (m odd squarefree) and a regular element c' of its web group G acting on the classes mod 4 by +r on
// notes and +(r + 2) on blocks ("mixed"), build
//   g = t^{-r E_0} c'^{E_0}      (notes: classes kept; blocks: classes moved by 2),
//   o = the order of the map g induces on the note classes modulo P_ev + P_odd (P_ev, P_odd: the even
//       translations keeping A_ev = A ∩ 2Z_n, A_odd = A ∩ (1 + 2Z_n)), h = g^o,
//   f = identity on even blocks, h on odd blocks, and on notes the unique point with
//       even notes: f(x) ≡ x (mod P_ev), f(x) ≡ h(x) (mod P_odd);
//       odd notes:  f(x) ≡ h(x) (mod P_ev), f(x) ≡ x (mod P_odd);
// and check: o is odd; h(x) − x ∈ P_ev + P_odd on every note (condition (1)); f is a web automorphism,
// keeps the note classes and maps block class y to −y (a flip); f keeps every fibre system of the
// chain (coordinates Z_4 × Z_p1 × … in increasing order) and is affine at every odd level; f c' f^{-1}
// acts by +r on both sides. For uniform c' it also checks the claim used (Proposition 3.2): w = c'^{E_0}
// has multiplier 1 at every odd level seen by rows of both parities.
// Instances:
//   fam:   a mixed c' of the form (s, v) -> (s+1, φ(v) + a_s) on notes, (s+3, φ(v) + b_s) on blocks,
//          φ = −1 at a random set of odd levels; the chord a random union of difference classes of ⟨t, c'⟩;
//   group: every mixed regular element of G (listed when |G| <= CAP) for the chords of fam, uniform or not.
// usage: node scripts/bci_4m_flip.js N fam|group [COUNT] [SEED]      (each run under 5 minutes)
//   e.g. node scripts/bci_4m_flip.js 60 fam 300 1 ;  node scripts/bci_4m_flip.js 84 group 20 2
'use strict';
const path = require('path');
const { autGroup } = require(path.join(__dirname, 'bci_web_aut.js'));
const n = +process.argv[2], mode = process.argv[3] || 'fam', COUNT = +(process.argv[4] || 100);
let seed = +(process.argv[5] || 1);
const CAP = +(process.env.CAP || 300000), TL = 270e3, T0 = Date.now();
const rnd = () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
const md = (x, k) => ((x % k) + k) % k, gcd = (a, b) => (b ? gcd(b, a % b) : a), V = 2 * n, m = n / 4;
if (n % 4 || m % 2 === 0) throw Error('n = 4m with m odd');
const primes = []; { let r = m; for (let p = 3; p <= r; p += 2) if (r % p === 0) { primes.push(p); r /= p; if (r % p === 0) throw Error('m not squarefree'); } }
const E0 = [...Array(n).keys()].find((x) => x % 4 === 1 && x % m === 0);
const enc = (s, v) => [...Array(n).keys()].find((x) => x % 4 === s && x % m === v); // slow, tabulated below
const ENC = []; for (let s = 0; s < 4; s++) { ENC.push(new Array(m)); } for (let x = 0; x < n; x++) ENC[x % 4][x % m] = x;
const coordV = (v) => primes.map((p) => v % p);
const fromCoords = (cs) => { for (let v = 0; v < m; v++) if (primes.every((p, i) => v % p === cs[i])) return v; };
const VC = []; for (let v = 0; v < m; v++) VC.push(coordV(v));
const VI = new Map(); for (let v = 0; v < m; v++) VI.set(VC[v].join(','), v);
const comp = (a, b) => { const r = new Array(V); for (let x = 0; x < V; x++) r[x] = a[b[x]]; return r; };
const pw = (a, e) => { let r = [...Array(V).keys()], b = a; while (e > 0) { if (e & 1) r = comp(b, r); b = comp(b, b); e >>= 1; } return r; };
const invp = (a) => { const r = new Array(V); for (let x = 0; x < V; x++) r[a[x]] = x; return r; };
const shift = (k) => { const r = new Array(V); for (let x = 0; x < n; x++) { r[x] = md(x + k, n); r[n + x] = n + md(x + k, n); } return r; };
function isAut(S, c) { for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) if (S[md(y - x, n)] !== S[md(c[n + y] - n - c[x], n)]) return false; return true; }
function isRegular(c) { for (const o of [0, n]) { let y = o, k = 0; do { y = c[y]; k++; } while (y !== o); if (k !== n) return false; } return true; }
function classShift(c, o) { const r = md(c[o] - o, 4); for (let x = 0; x < n; x++) if (md(c[o + x] - o - x, 4) !== r) return -1; return r; }
function stab(Apart) { const S = new Set(Apart), P = []; for (let e = 0; e < n; e += 2) if (Apart.every((a) => S.has(md(a + e, n)))) P.push(e); return P; }
// does the permutation keep every fibre system and act affinely at each odd level? (both sides)
function uniform(c) {
  for (const o of [0, n]) for (let i = 0; i < primes.length; i++) {
    const p = primes[i], key = (x) => x % 4 + ':' + VC[x % m].slice(0, i).join(','), img = new Map();
    for (let x = 0; x < n; x++) { const y = c[o + x] - o, k = key(x), ky = key(y); if (img.has(k) && img.get(k) !== ky) return false; img.set(k, ky); }
    // affine at level i: on each i-fibre, y_i(c x) = μ x_i + β with μ, β depending on the fibre only
    const coef = new Map();
    for (let x = 0; x < n; x++) { const k = key(x), y = c[o + x] - o; const xi = VC[x % m][i], yi = VC[y % m][i];
      if (!coef.has(k)) coef.set(k, new Map()); const f = coef.get(k); if (f.has(xi) && f.get(xi) !== yi) return false; f.set(xi, yi); }
    for (const f of coef.values()) { const b = f.get(0), mu = md(f.get(1) - b, p); if (!mu) return false; for (const [a, y] of f) if (md(mu * a + b - y, p)) return false; }
  }
  return true;
}
// multiplier of a uniform map at level i on the fibre of the point x (side o)
function mult(c, o, x, i) { const p = primes[i]; const base = VC[x % m].slice(); base[i] = 0; const x0 = ENC[x % 4][VI.get(base.join(','))]; base[i] = 1; const x1 = ENC[x % 4][VI.get(base.join(','))];
  const y0 = c[o + x0] - o, y1 = c[o + x1] - o; return md(VC[y1 % m][i] - VC[y0 % m][i], p); }
const stats = { instances: 0, uniform: 0, oddOrder: 0, cond1: 0, flip: 0, conjOK: 0, prop32: 0, prop32tested: 0, failures: 0, kinds: {} };
function test(A, c, label) {
  const S = new Array(n).fill(false); for (const a of A) S[a] = true;
  const rN = classShift(c, 0), rB = classShift(c, n);
  if (!(rN % 2 === 1 && rB === md(rN + 2, 4))) return;
  stats.instances++;
  const Aev = A.filter((a) => a % 2 === 0), Aodd = A.filter((a) => a % 2 === 1);
  const Pev = new Set(stab(Aev)), Podd = new Set(stab(Aodd));
  if ([...Pev].some((e) => e && Podd.has(e))) throw Error('P_ev ∩ P_odd ≠ 0 for an aperiodic chord?');
  const Q = new Set(); for (const a of Pev) for (const b of Podd) Q.add(md(a + b, n));
  // level kinds
  const kinds = primes.map((p, i) => { const C = n / p, ev = !Pev.has(C), od = !Podd.has(C); return ev && od ? 'B' : ev ? 'E' : od ? 'O' : '-'; });
  const kk = kinds.join(''); stats.kinds[kk] = (stats.kinds[kk] || 0) + 1;
  const uni = uniform(c); if (uni) stats.uniform++;
  const w = pw(c, E0), g = comp(shift(-rN * E0), w);
  if (uni) { // Proposition 3.2's claim: multiplier 1 of w at the levels of kind B
    stats.prop32tested++; let ok = true;
    for (let i = 0; i < primes.length; i++) if (kinds[i] === 'B') for (const o of [0, n]) for (let x = 0; x < n; x++) if (mult(w, o, x, i) !== 1) ok = false;
    if (ok) stats.prop32++; else { stats.failures++; console.log('PROP3.2 FAILS', label, JSON.stringify(A)); }
  }
  // order of g on note classes modulo Q
  const cls = (x) => { let best = x; for (const e of Q) best = Math.min(best, md(x + e, n)); return best; };
  const CL = []; for (let x = 0; x < n; x++) CL.push(cls(x));
  const gb = new Map(); let welldef = true; for (let x = 0; x < n; x++) { const k = CL[x], im = CL[g[x]]; if (gb.has(k) && gb.get(k) !== im) welldef = false; gb.set(k, im); }
  if (!welldef) { stats.failures++; console.log('NOT WELL DEFINED', label); return; }
  let o = 1; for (const k of gb.keys()) { let y = gb.get(k), l = 1; while (y !== k) { y = gb.get(y); l++; } o = o * l / gcd(o, l); }
  if (o % 2 === 1) stats.oddOrder++;
  const h = pw(g, o % 2 ? o : o); // with o even the checks below fail and are reported
  let c1 = true; for (let x = 0; x < n; x++) if (!Q.has(md(h[x] - x, n))) c1 = false;
  if (c1) stats.cond1++;
  // build f
  const f = new Array(V);
  for (let y = 0; y < n; y++) f[n + y] = y % 2 === 0 ? n + y : h[n + y];
  let built = c1;
  if (c1) for (let x = 0; x < n; x++) {
    const [Pa, Pb] = x % 2 === 0 ? [Pev, Podd] : [Podd, Pev]; // f ≡ x mod Pa, f ≡ h(x) mod Pb
    let z = -1; for (const e of Pa) if (Pb.has(md(x + e - h[x], n))) { z = md(x + e, n); break; }
    if (z < 0) { built = false; break; } f[x] = z;
  }
  let ok = built && new Set(f).size === V && isAut(S, f);
  if (ok) { for (let x = 0; x < n; x++) if (md(f[x] - x, 4) !== 0 || md(f[n + x] - n + x, 4) !== 0) ok = false; }
  if (ok && !uniform(f) && uni) ok = false;
  if (ok) stats.flip++;
  if (ok) { const cc = comp(f, comp(c, invp(f))); if (classShift(cc, 0) === rN && classShift(cc, n) === rN && isRegular(cc)) stats.conjOK++; else ok = false; }
  if (!ok && (uni || o % 2 === 1)) { stats.failures++; console.log('FAIL', label, 'uniform', uni, 'o', o, 'cond1', c1, 'built', built, JSON.stringify(A)); }
}
// fam: a mixed c' of the form (s, v) -> (s+1, φ(v) + a_s) on notes, (s+3, φ(v) + b_s) on blocks, with
// φ = −1 at the levels of a random set X and the identity elsewhere, a_s, b_s depending on the parity
// of s; the chord is a random union of the classes of differences of ⟨t, c'⟩ (so c' is in G).
function famInstance() {
  const X = primes.map(() => rnd() < 0.6); if (!X.some((x) => x)) X[Math.floor(rnd() * primes.length)] = true;
  const phi = (v) => VI.get(VC[v].map((y, i) => (X[i] ? md(-y, primes[i]) : y)).join(','));
  const rv = () => Math.floor(rnd() * m);
  const as = [rv(), rv()], bs = [rv(), rv()];
  const c = new Array(V);
  for (let x = 0; x < n; x++) { const s = x % 4, v = x % m; c[x] = ENC[(s + 1) % 4][(phi(v) + as[s % 2]) % m]; c[n + x] = n + ENC[(s + 3) % 4][(phi(v) + bs[s % 2]) % m]; }
  if (!isRegular(c)) return null;
  const par = [...Array(n).keys()], find = (x) => (par[x] === x ? x : (par[x] = find(par[x])));
  for (let x = 0; x < n; x++) for (let d = 0; d < n; d++) { const e = md(c[n + md(x + d, n)] - n - c[x], n); par[find(d)] = find(e); }
  const pick = new Map(), A = [];
  for (let d = 0; d < n; d++) { const r = find(d); if (!pick.has(r)) pick.set(r, rnd() < 0.5); if (pick.get(r)) A.push(d); }
  return { A, c };
}
const aperiodic = (A) => { const S = new Set(A); for (let e = 1; e < n; e++) if (n % e === 0 && A.every((a) => S.has((a + e) % n))) return false; return true; };
const connected = (A) => { let g0 = 0; for (const a of A) g0 = gcd(g0, md(a - A[0], n)); return gcd(g0, n) === 1; };
const key = (f) => String.fromCharCode(...f);
function elements(gens) { const id = [...Array(V).keys()]; const seen = new Map([[key(id), id]]); const q = [id]; for (let i = 0; i < q.length; i++) { const f = q[i]; for (const g of gens) { const h = new Array(V); for (let x = 0; x < V; x++) h[x] = g[f[x]]; const k = key(h); if (!seen.has(k)) { if (seen.size >= CAP) return null; seen.set(k, h); q.push(h); } } } return q; }
let chords = 0, tries = 0, groupsListed = 0, groupsTooBig = 0;
const seenA = new Set();
while (chords < COUNT && tries < 200 * COUNT && Date.now() - T0 < TL) {
  tries++;
  const inst = famInstance(); if (!inst) continue; const { A, c } = inst;
  if (A.length < 2 || A.length > n - 2 || !aperiodic(A)) continue;
  const S = new Array(n).fill(false); for (const a of A) S[a] = true;
  const Ac = [...Array(n).keys()].filter((x) => !S[x]);
  if (!connected(A) || !connected(Ac)) continue;
  if (!isAut(S, c) || !isRegular(c)) { stats.failures++; console.log('generator error', JSON.stringify(A)); continue; }
  if (seenA.has(A.join())) continue; seenA.add(A.join()); chords++;
  if (mode !== 'group') test(A, c, mode);
  else { const { gens } = autGroup(n, A); const G = elements(gens); if (!G) { groupsTooBig++; continue; } groupsListed++;
    for (const e of G) if (isRegular(e)) test(A, e, 'group'); }
}
console.log(JSON.stringify({ n, mode, chords, groupsListed, groupsTooBig, ...stats, secs: (Date.now() - T0) / 1000 }));
