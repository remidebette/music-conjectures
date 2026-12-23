// The two-fibre form of the conjugacy statement (notes/problems/bci-2qp-draft.md, "The wreath
// case"). A two-fibre circulant structure on n is a colouring of the pairs of 2n points (notes
// 0..n-1, blocks n..2n-1) invariant under adding 1 on both sides: cN(y - x) on note pairs, cB(z - w)
// on block pairs, cH(z - y) from note y to block z (and its own colours from block to note). Its
// automorphism group K (keeping notes and blocks) is 2-closed and contains the adding maps T. The
// statement: every cyclic subgroup of K regular on notes and on blocks is conjugate in K to T.
// By the Babai-type argument used here, C = <c> is conjugate to T iff the structure seen from c
// (note k = c^k(0), block k = c^k(n)) is the original one under some y -> u y + a, z -> u z + b.
// The group is computed by refinement and individualisation, with a stabilizer chain; regular
// elements are drawn uniformly from it (SAMPLE draws), or all elements are listed when the group
// has at most CAP elements.
// Usage: node scripts/bci_twofibre.js n MODE [count] [seed]
//   MODE chord:[a,b,...]        the web of a chord (cH = membership in A, cN = cB = 0)
//   MODE random                  count random structures with few colours
//   MODE quotient:[chord]:l      the 2-closure of the image of the web group of the chord on the
//                                cosets of the subgroup of order l (when they are blocks)
'use strict';
const n = +process.argv[2], MODE = process.argv[3], COUNT = +(process.argv[4] || 20); let seed = +(process.argv[5] || 1);
const SAMPLE = +(process.env.SAMPLE || 20000), CAP = +(process.env.CAP || 20000);
const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const comp = (f, g) => { const h = new Array(f.length); for (let x = 0; x < f.length; x++) h[x] = f[g[x]]; return h; };
// automorphism group of a coloured complete digraph M on V points with initial vertex colours c0:
// returns order (BigInt), levels (transversals of a stabilizer chain, identity first), generators
function autGroup(M, V, c0) {
  const refine = (ca, cb) => { for (;;) { const sig = (col, x) => { const a = new Array(V); for (let y = 0; y < V; y++) a[y] = M[x * V + y] * 65536 + col[y]; a.sort((p, q) => p - q); return col[x] + ':' + a.join(','); };
    const sa = [], sb = []; for (let x = 0; x < V; x++) { sa.push(sig(ca, x)); sb.push(sig(cb, x)); } const keys = [...new Set(sa.concat(sb))].sort(); const id = new Map(keys.map((s, i) => [s, i]));
    const ha = new Array(keys.length).fill(0), hb = new Array(keys.length).fill(0); const before = new Set(ca).size;
    for (let x = 0; x < V; x++) { ca[x] = id.get(sa[x]); cb[x] = id.get(sb[x]); ha[ca[x]]++; hb[cb[x]]++; } for (let i = 0; i < keys.length; i++) if (ha[i] !== hb[i]) return false; if (keys.length === before) return true; } };
  const search = (ca, cb, budget) => { if (budget.left-- <= 0) throw new Error('budget'); const size = new Map(); for (const x of ca) size.set(x, (size.get(x) || 0) + 1); let cell = -1, best = Infinity; for (const [c, s] of size) if (s > 1 && s < best) { best = s; cell = c; }
    if (cell < 0) { const pos = new Map(); for (let y = 0; y < V; y++) pos.set(cb[y], y); const f = ca.map((c) => pos.get(c)); for (let x = 0; x < V; x++) for (let y = 0; y < V; y++) if (M[x * V + y] !== M[f[x] * V + f[y]]) return null; return f; }
    const x = ca.indexOf(cell), fresh = Math.max(...ca, ...cb) + 1; for (let y = 0; y < V; y++) { if (cb[y] !== cell) continue; const na = ca.slice(), nb = cb.slice(); na[x] = fresh; nb[y] = fresh; if (!refine(na, nb)) continue; const r = search(na, nb, budget); if (r) return r; } return null; };
  let c = c0.slice(); refine(c, c.slice()); let order = 1n; const levels = [], gens = []; const id = [...Array(V).keys()];
  for (;;) { const size = new Map(); for (const x of c) size.set(x, (size.get(x) || 0) + 1); let cell = -1, best = Infinity; for (const [col, s] of size) if (s > 1 && s < best) { best = s; cell = col; }
    if (cell < 0) break; const v = c.indexOf(cell), fresh = Math.max(...c) + 1; const level = [];
    for (let w = 0; w < V; w++) { if (c[w] !== cell) continue; if (w === v) { level.push(id); continue; } const na = c.slice(), nb = c.slice(); na[v] = fresh; nb[w] = fresh; if (!refine(na, nb)) continue; const f = search(na, nb, { left: 2e5 }); if (f) { level.push(f); gens.push(f); } }
    order *= BigInt(level.length); levels.push(level); const nc = c.slice(); nc[v] = fresh; refine(nc, nc.slice()); c = nc; }
  return { order, levels, gens };
}
if (require.main !== module) { module.exports = { autGroup, comp }; return; }
// the structure as colour functions, and its matrix
function matrix(S) { const V = 2 * n, M = new Array(V * V); const md = (x) => ((x % n) + n) % n;
  for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) { M[x * V + y] = S.cN[md(y - x)]; M[(n + x) * V + n + y] = 1000 + S.cB[md(y - x)]; M[x * V + n + y] = 2000 + S.cH[md(y - x)]; M[(n + y) * V + x] = 3000 + S.cH[md(y - x)]; }
  return M; }
const units = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
function check(S, label) {
  const V = 2 * n, M = matrix(S); const c0 = []; for (let x = 0; x < V; x++) c0.push(x < n ? 0 : 1);
  let K; try { K = autGroup(M, V, c0); } catch (e) { return { label, skipped: 'budget' }; }
  const md = (x) => ((x % n) + n) % n;
  const seen = new Set(); let regular = 0, fails = 0, witness = null;
  const test = (g) => { // regular on notes and on blocks?
    const nk = [0]; for (let i = 1; i < n; i++) nk.push(g[nk[i - 1]]); if (new Set(nk).size < n || g[nk[n - 1]] !== 0) return;
    const bk = [n]; for (let i = 1; i < n; i++) bk.push(g[bk[i - 1]]); if (new Set(bk).size < n) return;
    const key = nk.join() + '|' + bk.join(); if (seen.has(key)) return; seen.add(key); regular++;
    // structure seen from g
    const cN2 = [], cB2 = [], cH2 = []; for (let k = 0; k < n; k++) { cN2.push(M[nk[0] * V + nk[k]]); cB2.push(M[bk[0] * V + bk[k]] - 1000); cH2.push(M[nk[0] * V + bk[k]] - 2000); }
    let ok = false;
    for (const u of units) { let good = true; for (let k = 0; k < n && good; k++) good = cN2[k] === S.cN[md(u * k)] && cB2[k] === S.cB[md(u * k)]; if (!good) continue;
      for (let s = 0; s < n && !ok; s++) { let h = true; for (let k = 0; k < n && h; k++) h = cH2[k] === S.cH[md(u * k + s)]; if (h) ok = true; } if (ok) break; }
    if (!ok) { fails++; if (!witness) witness = g; } };
  if (K.order <= BigInt(CAP)) { // list
    let cur = [[...Array(V).keys()]]; for (let i = K.levels.length - 1; i >= 0; i--) { const next = []; for (const t of K.levels[i]) for (const g of cur) next.push(comp(t, g)); cur = next; } for (const g of cur) test(g);
  } else for (let s = 0; s < SAMPLE; s++) { let g = [...Array(V).keys()]; for (const L of K.levels) g = comp(g, L[Math.floor(rnd() * L.length)]); test(g); }
  const per = []; for (let p = 1; p < n; p++) if (n % p === 0 && S.cH.every((v, x) => v === S.cH[(x + p) % n])) per.push(p);
  // faithful on notes / blocks: no generator-built element fixes one side pointwise and moves the
  // other; tested on the stabilizer chain: the pointwise stabilizer of the notes is trivial iff the
  // levels after individualising all notes are trivial (computed directly)
  const fixSide = (side) => { const c1 = c0.slice(); const off = side ? n : 0; for (let x = 0; x < n; x++) c1[off + x] = 2 + x; return autGroup(M, V, c1).order; };
  const faithful = [String(fixSide(0)) === '1', String(fixSide(1)) === '1'];
  return { label, faithful, order: String(K.order), listed: K.order <= BigInt(CAP), regular, fails, couplingPeriods: per };
}
// order of the group generated by gens on V points (Schreier-Sims, deterministic)
function groupOrder(gens, V) {
  const id = [...Array(V).keys()]; const inv = (f) => { const h = new Array(V); for (let x = 0; x < V; x++) h[f[x]] = x; return h; };
  const base = [], levels = []; // levels[i]: {orbit Map point -> transversal element}, strong gens
  const sift = (g) => { for (let i = 0; i < base.length; i++) { const b = g[base[i]]; const t = levels[i].tr.get(b); if (!t) return [g, i]; g = comp(inv(t), g); } return [g, base.length]; };
  const isId = (g) => g.every((v, x) => v === x);
  const addGen = (g, from) => { for (;;) { const [h, j] = sift(g); if (isId(h)) return; if (j === base.length) { const b = h.findIndex((v, x) => v !== x); base.push(b); levels.push({ gens: [], tr: new Map([[b, id]]) }); }
      for (let i = from; i <= j; i++) levels[i].gens.push(h);
      // recompute orbits and Schreier generators of levels from..j
      for (let i = j; i >= from; i--) { const L = levels[i]; const tr = new Map([[base[i], id]]); const q = [base[i]]; for (let a = 0; a < q.length; a++) for (const s of L.gens) { const y = s[q[a]]; if (!tr.has(y)) { tr.set(y, comp(s, tr.get(q[a]))); q.push(y); } } L.tr = tr;
        for (const [x, t] of tr) for (const s of L.gens) { const st = comp(s, t); const u = tr.get(st[base[i]]); const sch = comp(inv(u), st); if (!isId(sch)) { const [h2, j2] = sift(sch); if (!isId(h2)) { return addGen(sch, i + 1), addGen(g, from); } } } }
      return; } };
  for (const g of gens) addGen(g, 0);
  let o = 1n; for (const L of levels) o *= BigInt(L.tr.size); return o; }
function quotientInfo(S) {
  const V = 2 * n, M = matrix(S); const c0 = []; for (let x = 0; x < V; x++) c0.push(x < n ? 0 : 1);
  const K = autGroup(M, V, c0); const out = { order: String(K.order) };
  const divs = []; for (let l = 2; l < n; l++) if (n % l === 0) divs.push(l);
  const blocksOn = (off, l) => { const q = n / l; return K.gens.every((g) => { for (let x = 0; x < n; x++) if ((g[off + x] - off) % q !== (g[off + (x % q)] - off) % q) return false; return true; }); };
  out.notes = divs.filter((l) => blocksOn(0, l)); out.blocks = divs.filter((l) => blocksOn(n, l));
  const common = out.notes.filter((l) => out.blocks.includes(l)); if (!common.length) return out;
  const l = Math.max(...common), k = n / l; out.l = l; out.k = k; // fewest blocks
  const img = K.gens.map((g) => { const f = new Array(2 * k); for (let x = 0; x < k; x++) { f[x] = g[x] % k; f[k + x] = k + ((g[n + x] - n) % k); } return f; });
  out.quotientOrder = String(groupOrder(img, 2 * k));
  out.onNoteCosets = String(groupOrder(img.map((f) => f.slice(0, k)), k));
  out.onBlockCosets = String(groupOrder(img.map((f) => f.slice(k).map((v) => v - k)), k));
  return out; }
const chordS = (A) => { const S = new Set(A); return { cN: new Array(n).fill(0), cB: new Array(n).fill(0), cH: [...Array(n).keys()].map((x) => (S.has(x) ? 1 : 0)) }; };
const out = [];
if (MODE.startsWith('chord:')) out.push(check(chordS(JSON.parse(MODE.slice(6))), MODE));
else if (MODE === 'random') {
  for (let i = 0; i < COUNT; i++) { const k = 2 + Math.floor(rnd() * 2); const col = () => { const f = [...Array(n)].map(() => Math.floor(rnd() * k)); return f; };
    // keep note and block colourings sparse: often constant, so that the coupling matters
    const S = { cN: rnd() < 0.5 ? new Array(n).fill(0) : col(), cB: rnd() < 0.5 ? new Array(n).fill(0) : col(), cH: col() };
    out.push(check(S, 'random ' + i)); }
} else if (MODE === 'structured') {
  // colour functions built from periodic pieces: f(x) = (g1(x mod q1), g2(x mod q2)) for divisors
  // q1, q2 of n and random g1, g2 with few values, sometimes made invariant under a multiplier
  const divs = []; for (let q = 1; q <= n; q++) if (n % q === 0) divs.push(q);
  const piece = () => { const q1 = divs[Math.floor(rnd() * divs.length)], q2 = divs[Math.floor(rnd() * divs.length)];
    const g1 = [...Array(q1)].map(() => (rnd() < 0.6 ? 0 : 1)), g2 = [...Array(q2)].map(() => (rnd() < 0.7 ? 0 : 1));
    let f = [...Array(n).keys()].map((x) => g1[x % q1] * 2 + g2[x % q2]);
    if (rnd() < 0.4) { const u = units[Math.floor(rnd() * units.length)]; const g = f.slice(); for (let x = 0; x < n; x++) { let y = x, m = g[x]; for (let i = 0; i < n; i++) { y = (y * u) % n; m = Math.max(m, g[y]); } f[x] = m; } }
    return f; };
  // APERIODIC=1 keeps only structures whose coupling cH has no period (no twin points)
  const aper = (f) => { for (let p = 1; p < n; p++) if (n % p === 0 && f.every((v, x) => v === f[(x + p) % n])) return false; return true; };
  let made = 0, tries = 0;
  while (made < COUNT && tries < 100 * COUNT) { tries++; const S = { cN: rnd() < 0.5 ? new Array(n).fill(0) : piece(), cB: rnd() < 0.5 ? new Array(n).fill(0) : piece(), cH: piece() };
    if (process.env.APERIODIC && !aper(S.cH)) continue; made++; out.push(check(S, 'structured ' + made + ' ' + JSON.stringify(S))); }
} else if (MODE.startsWith('quotient:')) {
  // the web group of the chord, its image on the cosets of the subgroup of order l, and the 2-closure
  // of that image: a two-fibre structure on n' = n / l (colours = orbitals of the image)
  const [, chord, ls] = MODE.split(':'); const A = JSON.parse(chord), l = +ls; const N0 = n; // n is the chord's note clock
  const K = autGroup(matrix(chordS(A)), 2 * N0, [...Array(2 * N0)].map((_, x) => (x < N0 ? 0 : 1)));
  const q = N0 / l; const img = K.gens.map((g) => { const f = new Array(2 * q).fill(-1); for (let x = 0; x < N0; x++) { f[x % q] = g[x] % q; f[q + (x % q)] = q + ((g[N0 + x] - N0) % q); } return f; });
  // check blocks
  let blocks = true; for (const g of K.gens) for (let x = 0; x < N0; x++) { if (g[x] % q !== g[x % q] % q) blocks = false; if ((g[N0 + x] - N0) % q !== (g[N0 + (x % q)] - N0) % q) blocks = false; }
  if (!blocks) { console.log(JSON.stringify({ mode: MODE, note: 'cosets are not blocks on both sides' })); process.exit(0); }
  // orbitals of the image on the 2q points (with T invariance, each orbital is a colour)
  const V = 2 * q; const id = new Int32Array(V * V).fill(-1); let kk = 0;
  for (let s = 0; s < V * V; s++) { if (id[s] >= 0) continue; const qq = [s]; id[s] = kk; for (let i = 0; i < qq.length; i++) { const x = (qq[i] / V) | 0, y = qq[i] % V; for (const g of img) { const t = g[x] * V + g[y]; if (id[t] < 0) { id[t] = kk; qq.push(t); } } } kk++; }
  const S = { cN: [], cB: [], cH: [] }; for (let k = 0; k < q; k++) { S.cN.push(id[k]); S.cB.push(id[q * V + q + k]); S.cH.push(id[q + k]); }
  // run the check on n' = q: re-enter with n = q
  const { execFileSync } = require('child_process');
  console.log(execFileSync(process.execPath, [__filename, String(q), 'struct:' + JSON.stringify(S)]).toString().trim()); process.exit(0);
} else if (MODE.startsWith('blocks')) {
  // BLOCKS: the quotient on the system with fewest blocks, for chords (blocks:file) or structured
  const list = [];
  if (MODE.startsWith('blocks:')) for (const line of require('fs').readFileSync(MODE.slice(7), 'utf8').trim().split('\n').slice(0, COUNT)) { const v = JSON.parse(line); list.push(Array.isArray(v) ? chordS(v) : v); }
  else { const aper = (f) => { for (let p = 1; p < n; p++) if (n % p === 0 && f.every((v, x) => v === f[(x + p) % n])) return false; return true; };
    const divs = []; for (let q = 1; q <= n; q++) if (n % q === 0) divs.push(q);
    const piece = () => { const q1 = divs[Math.floor(rnd() * divs.length)], q2 = divs[Math.floor(rnd() * divs.length)]; const g1 = [...Array(q1)].map(() => (rnd() < 0.6 ? 0 : 1)), g2 = [...Array(q2)].map(() => (rnd() < 0.7 ? 0 : 1)); return [...Array(n).keys()].map((x) => g1[x % q1] * 2 + g2[x % q2]); };
    while (list.length < COUNT) { const S = { cN: rnd() < 0.5 ? new Array(n).fill(0) : piece(), cB: rnd() < 0.5 ? new Array(n).fill(0) : piece(), cH: piece() }; if (aper(S.cH)) list.push(S); } }
  const tally = {};
  for (const S of list) { let r; try { r = quotientInfo(S); } catch (e) { continue; } const per = (f) => { for (let p = 1; p < n; p++) if (n % p === 0 && f.every((v, x) => v === f[(x + p) % n])) return true; return false; };
    if (per(S.cH)) continue;
    let key; if (!r.k) key = 'no common block system (notes ' + r.notes + ', blocks ' + r.blocks + ')'; else { const kk = BigInt(r.k), qo = BigInt(r.quotientOrder);
      const prime = [...Array(r.k).keys()].slice(2).every((d) => r.k % d); key = 'k ' + r.k + (prime ? ' prime' : ' composite') + ': ' + (qo === kk ? 'quotient = C_k' : (prime ? (qo % (kk * kk) === 0n ? 'k^2 divides' : 'C_k Sylow') : 'quotient ' + r.quotientOrder + ' on sides ' + r.onNoteCosets + ',' + r.onBlockCosets)); }
    if (process.env.RESTRICT && key.includes('quotient = C_k') && n / r.k > 1) {
      // lemma 1: the structure on note coset 0 and block coset 0 (the multiples of k), on n / k
      // RESTRICT=all: also note coset 0 with block coset d, for every d (coupling cH(d + k x))
      const k = r.k, m = n / k; const ds = process.env.RESTRICT === 'all' ? [...Array(k).keys()] : [0]; const parts = []; let o = null;
      for (const d of ds) { const R = { cN: [], cB: [], cH: [] }; for (let x = 0; x < m; x++) { R.cN.push(S.cN[k * x]); R.cB.push(S.cB[k * x]); R.cH.push(S.cH[(d + k * x) % n]); }
        const res = require('child_process').execFileSync(process.execPath, [__filename, String(m), 'struct:' + JSON.stringify(R)], { env: { ...process.env, VERBOSE: '1' } }).toString().trim().split('\n')[0];
        const od = JSON.parse(res); if (d === 0) o = od; parts.push('d' + d + (od.fails ? ' FAILS' : ' ok') + (od.faithful[0] && od.faithful[1] ? ' faithful' : '')); }
      key += ' | restricted on ' + m + ': ' + (ds.length > 1 ? parts.map((x) => x.replace(/d[0-9]+/, 'd')).sort().join(', ') + (parts.some((x) => !x.includes('FAILS')) ? ' (some d ok)' : ' (NO d ok)') : 'faithful ' + o.faithful + ', ' + (o.fails ? 'FAILS' : 'conjugate'));
      if (o.fails && !tally[key]) console.log('  example', JSON.stringify(S)); }
    tally[key] = (tally[key] || 0) + 1; if (process.env.VERBOSE) console.log(key, JSON.stringify(S.cH)); }
  console.log(n, tally); process.exit(0);
} else if (MODE.startsWith('struct:')) out.push(check(JSON.parse(MODE.slice(7)), 'structure'));
for (const r of out) if (r.fails || process.env.VERBOSE) console.log(JSON.stringify(r));
const f = out.filter((r) => r.fails); console.log(n, 'structures', out.length, 'with a non-conjugate regular subgroup:', f.length);
