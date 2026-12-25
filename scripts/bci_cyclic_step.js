// The cyclic step (M_n) and the dihedral step on two sides, by computer
// (notes/problems/bci-4m-dihedral-step.md).
//
// (M_n): for regular cyclic groups C = <c>, C' of degree n, some h in <C, C'> makes the orbits of the
// subgroup of order l of C and of h C' h^-1 the same, l the largest prime of n. It is enough to search
// <C, C'> (any group holding both holds it). The search is breadth first on the orbit of the partition
// Orb(C'_l) under <c, c'>, which is small (a partition of n points into blocks of size l).
//
// Usage:
//   node scripts/bci_cyclic_step.js small            (M_n) for every n-cycle c', n = 4..10 (exhaustive)
//   node scripts/bci_cyclic_step.js w12               (M_12) for every regular cyclic C' in the stabiliser
//                                                     S_4 wr S_3 of the orbits of C_4 (exhaustive)
//   node scripts/bci_cyclic_step.js pgl               PGL(2,11) on 12 points: its cyclic subgroups of
//                                                     order 12 are regular and form one conjugacy class
//   node scripts/bci_cyclic_step.js pgammal28         PGammaL(2,8) on 9 points: its regular cyclic
//                                                     subgroups form two conjugacy classes
//   node scripts/bci_cyclic_step.js sample N K [seed] (M_N) for K random N-cycles c'
//   node scripts/bci_cyclic_step.js wreath N K [seed] [aff|sym]
//                                                     (M_N) for N-cycles c' keeping the orbits of
//                                                     C_{N/l} (the case W of the note)
//   node scripts/bci_cyclic_step.js dihedral N K [seed] [blocky]
//       DihedralStep(N) by the two-sided argument: a witness g is built in two searches (side 0 in the
//       side-keeping group, then side 1 in the stabiliser of the partition of side 0) and checked on
//       all 2N points. K second groups E^-1 <r, s> E, E = (a, b), half block-like, half random
//       (with `blocky`, a block-like always: random a give huge groups whose searches are capped).
'use strict';
const CAP = 40000;
let seed = 1;
const rnd = (k) => { seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff; return (seed >>> 8) % k; };
const id = (n) => Array.from({ length: n }, (_, i) => i);
const inv = (f) => { const g = Array(f.length); f.forEach((y, x) => { g[y] = x; }); return g; };
const comp = (f, g) => g.map((x) => f[x]); // f after g
const conj = (h, c) => comp(h, comp(c, inv(h))); // h c h^-1
const shuffle = (a) => { for (let i = a.length - 1; i > 0; i--) { const j = rnd(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const largestPrime = (n) => { let m = n, p = 1; for (let d = 2; d <= m; d++) while (m % d === 0) { p = d; m /= d; } return p; };
const power = (f, k) => { let r = id(f.length); for (let i = 0; i < k; i++) r = comp(f, r); return r; };
// orbits of a permutation, as canonical labels on the points `pts`
function orbitLabels(f, pts) {
  const lab = new Map(); let next = 0;
  for (const x of pts) { if (lab.has(x)) continue; let y = x; do { lab.set(y, next); y = f[y]; } while (y !== x); next++; }
  return lab;
}
const canon = (arr) => { const m = new Map(); return arr.map((l) => { if (!m.has(l)) m.set(l, m.size); return m.get(l); }); };
const key = (arr) => arr.join(',');
// image of the partition `lab` (labels on pts) under g: the label of y is the label of g^-1 y
const image = (lab, gi, pts) => canon(pts.map((y) => lab[pts.indexOf(gi[y])]));
// breadth-first search for h in <gens> with h(start) = target; returns h or null ('capped' if too big)
function findConj(gens, start, target, pts, wantTree) {
  const pos = new Map(pts.map((x, i) => [x, i]));
  const img = (lab, gi) => canon(pts.map((y) => lab[pos.get(gi[y])]));
  const ginv = gens.map(inv), n = gens[0].length;
  const seen = new Map([[key(start), { lab: start, u: id(n) }]]), queue = [start];
  const kt = key(target);
  for (let q = 0; q < queue.length; q++) {
    const cur = seen.get(key(queue[q]));
    if (key(queue[q]) === kt && !wantTree) return { h: cur.u, seen };
    for (let i = 0; i < gens.length; i++) {
      const nx = img(queue[q], ginv[i]), kx = key(nx);
      if (!seen.has(kx)) { seen.set(kx, { lab: nx, u: comp(gens[i], cur.u) }); queue.push(nx); }
    }
    if (seen.size > CAP) return { capped: true };
  }
  return seen.has(kt) ? { h: seen.get(kt).u, seen } : { h: null, seen };
}
// (M_n) for c the n-cycle +1 and a second n-cycle c2
function cyclicStep(n, c, c2) {
  const l = largestPrime(n), k = n / l, pts = id(n);
  const lab = (f) => { const L = orbitLabels(power(f, k), pts); return canon(pts.map((x) => L.get(x))); };
  const res = findConj([c, c2], lab(c2), lab(c), pts);
  if (res.capped) return 'capped';
  if (!res.h) return 'FAIL';
  // check the witness
  const h = res.h; const ok = key(lab(conj(h, c2))) === key(lab(c));
  return ok ? 'ok' : 'BADWITNESS';
}
const add = (t, r) => { t[r] = (t[r] || 0) + 1; };
const shift = (n) => id(n).map((x) => (x + 1) % n);
function* perms(a, k = 0) {
  if (k === a.length) { yield a; return; }
  for (let i = k; i < a.length; i++) { [a[k], a[i]] = [a[i], a[k]]; yield* perms(a, k + 1); [a[k], a[i]] = [a[i], a[k]]; }
}
const mode = process.argv[2];
if (mode === 'small') {
  for (let n = 4; n <= 10; n++) {
    const c = shift(n), t = {};
    // every n-cycle: 0 -> a_1 -> ... -> a_{n-1} -> 0 with (a_1..a_{n-1}) a permutation of 1..n-1
    for (const a of perms(id(n - 1).map((x) => x + 1))) {
      const cyc = [0, ...a], c2 = Array(n); for (let i = 0; i < n; i++) c2[cyc[i]] = cyc[(i + 1) % n];
      add(t, cyclicStep(n, c, c2));
    }
    console.log('(M_' + n + '), l = ' + largestPrime(n) + ', every ' + n + '-cycle:', t);
  }
} else if (mode === 'w12') {
  // points y = 3j + i: block i of the orbits of c^3 (y mod 3 = i), position j in 0..3
  const n = 12, c = shift(n), t = {};
  const S4 = []; for (const p of perms(id(4))) S4.push(p.slice());
  // c2 maps block i to block pi(i), position j to f_i(j); it is an n-cycle iff pi is a 3-cycle and
  // the product of the f_i around the cycle is a 4-cycle
  const seenGroups = new Set(); let count = 0;
  for (const pi of [[1, 2, 0], [2, 0, 1]]) for (const f0 of S4) for (const f1 of S4) for (const f2 of S4) {
    const f = [f0, f1, f2];
    const c2 = Array(n); for (let i = 0; i < 3; i++) for (let j = 0; j < 4; j++) c2[3 * j + i] = 3 * f[i][j] + pi[i];
    // n-cycle?
    let y = 0, k = 0; do { y = c2[y]; k++; } while (y !== 0); if (k !== n) continue;
    // the group <c2>, keyed by its generator set
    const gens = []; let g = c2; for (let e = 1; e <= n; e++) { if (gcd(e, n) === 1) gens.push(key(g)); g = comp(c2, g); }
    const gk = gens.sort()[0]; if (seenGroups.has(gk)) continue; seenGroups.add(gk); count++;
    add(t, cyclicStep(n, c, c2));
  }
  console.log('(M_12) in S_4 wr S_3 (blocks = orbits of C_4): regular cyclic subgroups C\' =', count, t);
} else if (mode === 'pgl') {
  // PGL(2,11) on the projective line {0..10, inf = 11}
  const q = 11, P = 12;
  const invm = (a) => { for (let b = 1; b < q; b++) if ((a * b) % q === 1) return b; return null; };
  const act = (a, b, cc, d) => id(P).map((x) => {
    if (x === 11) return cc === 0 ? 11 : (a * invm(cc)) % q;
    const num = (a * x + b) % q, den = (cc * x + d) % q;
    return den === 0 ? 11 : (num * invm(den)) % q;
  });
  const elts = new Map();
  for (let a = 0; a < q; a++) for (let b = 0; b < q; b++) for (let cc = 0; cc < q; cc++) for (let d = 0; d < q; d++) {
    if (((a * d - b * cc) % q + q) % q === 0) continue;
    const f = act(a, b, cc, d); elts.set(key(f), f);
  }
  const G = [...elts.values()];
  const order = (f) => { let g = f, k = 1; while (key(g) !== key(id(P))) { g = comp(f, g); k++; } return k; };
  const twelve = G.filter((f) => order(f) === 12);
  const regular = twelve.every((f) => { let y = 0, k = 0; do { y = f[y]; k++; } while (y !== 0); return k === 12; });
  const subKey = (f) => { const ks = []; let g = f; for (let e = 1; e <= 12; e++) { if (gcd(e, 12) === 1) ks.push(key(g)); g = comp(f, g); } return ks.sort()[0]; };
  const subs = new Set(twelve.map(subKey));
  const c0 = twelve[0], cls = new Set(G.map((h) => subKey(conj(h, c0))));
  console.log('PGL(2,11): order', G.length, '| elements of order 12:', twelve.length, '| all 12-cycles:', regular,
    '| cyclic subgroups of order 12:', subs.size, '| conjugates of one of them:', cls.size);
} else if (mode === 'pgammal28') {
  // F_8 = F_2[x]/(x^3 + x + 1), elements as 3-bit numbers; the projective line is {0..7, inf = 8}
  const mulF = (a, b) => { let r = 0; for (; b; b >>= 1) { if (b & 1) r ^= a; a <<= 1; if (a & 8) a ^= 11; } return r; };
  const invF = (a) => { for (let b = 1; b < 8; b++) if (mulF(a, b) === 1) return b; return null; };
  const G = new Map();
  for (let a = 0; a < 8; a++) for (let b = 0; b < 8; b++) for (let cc = 0; cc < 8; cc++) for (let d = 0; d < 8; d++) {
    if ((mulF(a, d) ^ mulF(b, cc)) === 0) continue;
    for (let e = 0; e < 3; e++) {
      const f = id(9).map((x) => {
        if (x === 8) return cc ? mulF(a, invF(cc)) : 8;
        for (let i = 0; i < e; i++) x = mulF(x, x);
        const den = mulF(cc, x) ^ d; return den ? mulF(mulF(a, x) ^ b, invF(den)) : 8;
      });
      G.set(key(f), f);
    }
  }
  const nine = (f) => { let y = 0, k = 0; do { y = f[y]; k++; } while (y !== 0); return k === 9; };
  const subKey = (f) => { const ks = []; let g = f; for (let e = 1; e < 9; e++) { if (e % 3) ks.push(key(g)); g = comp(f, g); } return ks.sort()[0]; };
  const left = new Map([...G.values()].filter(nine).map((f) => [subKey(f), f])), total = left.size, sizes = [];
  while (left.size) {
    const f = left.values().next().value, cls = new Set([...G.values()].map((h) => subKey(conj(h, f))));
    cls.forEach((k) => left.delete(k)); sizes.push(cls.size);
  }
  console.log('PGammaL(2,8): order', G.size, '| regular cyclic subgroups:', total, '| conjugacy classes of sizes:', sizes);
} else if (mode === 'sample') {
  const n = +process.argv[3], K = +process.argv[4]; seed = +(process.argv[5] || 1);
  const c = shift(n), t = {};
  for (let i = 0; i < K; i++) {
    const cyc = shuffle(id(n)), c2 = Array(n); for (let j = 0; j < n; j++) c2[cyc[j]] = cyc[(j + 1) % n];
    add(t, cyclicStep(n, c, c2));
  }
  console.log('(M_' + n + '), ' + K + ' random ' + n + '-cycles:', t);
} else if (mode === 'wreath') {
  // (M_n) for C' inside the stabiliser Sym(m) wr Sym(l) of the orbits of C_m, m = n/l: point l j + i
  // is position j of block i; c' maps block i to block pi(i) by f_i. `aff`: f_i affine on Z_m (small
  // groups); `sym`: f_i any bijection.
  const n = +process.argv[3], K = +process.argv[4]; seed = +(process.argv[5] || 1);
  const sub = process.argv[6] || 'aff', l = largestPrime(n), m = n / l, c = shift(n), t = {};
  const um = id(m).filter((v) => gcd(v, m) === 1);
  for (let it = 0; it < K; it++) {
    let c2;
    for (;;) {
      const cyc = [0, ...shuffle(id(l - 1).map((x) => x + 1))], pi = Array(l);
      for (let i = 0; i < l; i++) pi[cyc[i]] = cyc[(i + 1) % l];
      const f = id(l).map(() => {
        if (sub === 'sym') return shuffle(id(m));
        const u = um[rnd(um.length)], b = rnd(m); return id(m).map((j) => (u * j + b) % m);
      });
      c2 = Array(n); for (let i = 0; i < l; i++) for (let j = 0; j < m; j++) c2[l * j + i] = l * f[i][j] + pi[i];
      let y = 0, k = 0; do { y = c2[y]; k++; } while (y !== 0); if (k === n) break;
    }
    add(t, cyclicStep(n, c, c2));
  }
  console.log('(M_' + n + ') in Sym(' + m + ') wr Sym(' + l + '), f_i ' + sub + ', ' + K + ' samples:', t);
} else if (mode === 'dihedral') {
  const N = +process.argv[3], K = +process.argv[4]; seed = +(process.argv[5] || 1);
  const onlyBlocky = process.argv[6] === 'blocky';
  const l = largestPrime(N), k = N / l, X0 = id(N), X1 = id(N).map((x) => x + N), X = id(2 * N);
  const r = X.map((x) => (x < N ? (x + 1) % N : N + ((x - N + 1) % N)));
  const s = X.map((x) => (x < N ? N + ((N - x) % N) : (2 * N - x) % N));
  const divs = id(N).filter((d) => d > 1 && N % d === 0);
  const units = id(N).filter((v) => gcd(v, N) === 1);
  // a permutation of Z_N keeping or permuting the classes modulo d (few symmetries are generated)
  const blocky = () => {
    let f = id(N);
    for (let tt = 0; tt < 1 + rnd(3); tt++) {
      const d = divs[rnd(divs.length)], qq = N / d;
      if (rnd(2)) { const pi = shuffle(id(d)); f = f.map((x) => pi[x % d] + d * Math.floor(x / d)); } else { const cc = id(d).map(() => rnd(qq)); f = f.map((x) => (x + d * cc[x % d]) % N); }
      if (rnd(2)) { const v = units[rnd(units.length)]; f = f.map((x) => (v * x) % N); }
    }
    return f;
  };
  const partOn = (f, pts) => { const L = orbitLabels(power(f, k), pts); return canon(pts.map((x) => L.get(x))); };
  const t = {};
  for (let it = 0; it < K; it++) {
    const a = onlyBlocky || rnd(2) ? blocky() : shuffle(id(N)), b = rnd(3) ? blocky() : id(N);
    const E = X.map((x) => (x < N ? a[x] : N + b[x - N])), Ei = inv(E);
    const r2 = comp(Ei, comp(r, E)), s2 = comp(Ei, comp(s, E));
    // generators of the side-keeping subgroup G_0 of <r, s, r2, s2> (Schreier, transversal {1, s})
    const G0 = [r, r2, comp(s, comp(r2, s)), comp(s, s2), comp(s2, s)];
    // side 0
    const st0 = findConj(G0, partOn(r2, X0), partOn(r, X0), X0, true);
    if (st0.capped) { add(t, 'capped side 0'); continue; }
    if (!st0.h) { add(t, 'FAIL side 0'); continue; }
    const h0 = st0.h, r3 = conj(h0, r2);
    // the stabiliser of the partition P0 of side 0: Schreier generators u_{x p}^-1 x u_p of the
    // stabiliser of the start partition (a random selection), conjugated by h0
    const nodes = [...st0.seen.values()], pos = new Map(X0.map((x, i) => [x, i]));
    const img = (lab, gi) => canon(X0.map((y) => lab[pos.get(gi[y])]));
    const H = [r, r3];
    for (let j = 0; j < 60; j++) {
      const nd = nodes[rnd(nodes.length)], x = G0[rnd(G0.length)];
      const im = st0.seen.get(key(img(nd.lab, inv(x))));
      H.push(conj(h0, comp(inv(im.u), comp(x, nd.u))));
    }
    const st1 = findConj(H, partOn(r3, X1), partOn(r, X1), X1, false);
    if (st1.capped) { add(t, 'capped side 1'); continue; }
    if (!st1.h) { add(t, 'not found side 1 (subgroup too small?)'); continue; }
    const g = comp(st1.h, h0);
    // check on all 2N points: orbits of r^k and of (g r2 g^-1)^k
    const ok = key(partOn(r, X)) === key(partOn(conj(g, r2), X));
    add(t, ok ? 'ok' : 'BADWITNESS');
  }
  console.log('DihedralStep(' + N + '), l = ' + l + ', ' + K + ' samples:', t);
} else {
  console.log('modes: small | w12 | pgl | pgammal28 | sample N K [seed] | wreath N K [seed] [aff|sym] | dihedral N K [seed] [blocky]');
}
