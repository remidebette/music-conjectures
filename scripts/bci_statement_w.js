// Statement W of notes/problems/bci-4m-dihedral-step.md, tested by building the conjugator.
//
// k = l m' points, l the largest prime, m' > l prime to l. c = +1; c' is a random k-cycle keeping the
// l blocks of size m' (the orbits of C_{m'}). H = <c, c'>. The script builds h with
// Orb(h C'_l h^-1) = Orb(C_l) as in the case D = T^l of the proof: first a word w that matches the
// actions on the blocks, then a map a keeping every block that carries one l-element to the other.
// a w need not lie in H: random elements of the kernel on the blocks are tried until it does.
// Membership in H is decided by a stabiliser chain (randomised Schreier-Sims: a "yes" is certain),
// so "witness in H" proves the conclusion of (M_k) for that pair; "not found" would decide nothing.
//
// It does not check the hypotheses of Statement W: some of the groups met may have other block systems.
// With uniformly random bijections between the blocks the block group is almost always Alt(m') or
// Sym(m'); `proj` draws the bijections from a projective group instead.
//
// Usage: node scripts/bci_statement_w.js M L SECONDS [seed] [diag] [proj]
//   M = m', L = l; `diag`: c' acts on the positions the same way in every block, so H lies in
//   Sym(m') x Sym(l) and D is a diagonal copy of T.
//   `proj` (M = 6, 8, 10, 12): the block group lies in PGL(2,5), PGL(2,7), PGammaL(2,9), PGL(2,11).
'use strict';
let seed = +(process.argv[5] || 1);
const rnd = (k) => { seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff; return (seed >>> 8) % k; };
const id = (n) => Array.from({ length: n }, (_, i) => i);
const shuffle = (a) => { for (let i = a.length - 1; i > 0; i--) { const j = rnd(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const mul = (a, b) => b.map((x) => a[x]); // a after b
const inv = (a) => { const r = Array(a.length); a.forEach((y, x) => { r[y] = x; }); return r; };
const conj = (h, g) => mul(h, mul(g, inv(h)));
const pow = (a, k) => { let r = id(a.length); while (k--) r = mul(a, r); return r; };
const orbits = (f) => { const m = Array(f.length).fill(-1); f.forEach((_, i) => { if (m[i] < 0) { let y = i; do { m[y] = i; y = f[y]; } while (y !== i); } }); return m.join(); };
class Chain { // stabiliser chain of <gens> on n points
  constructor(gens, n) {
    this.n = n; this.g = id(n).map(() => []); this.t = id(n).map((i) => new Map([[i, id(n)]]));
    const pool = []; for (let i = 0; i < 6; i++) pool.push(...gens);
    gens.forEach((g) => this.add(g));
    for (let ok = 0; ok < 25;) {
      const i = rnd(pool.length), j = rnd(pool.length); if (i === j) continue;
      pool[i] = rnd(2) ? mul(pool[i], pool[j]) : mul(pool[j], pool[i]);
      if (this.add(pool[i])) ok = 0; else ok++;
    }
  }
  sift(g) {
    for (let i = 0; i < this.n; i++) { const r = this.t[i].get(g[i]); if (!r) return [i, g]; g = mul(inv(r), g); }
    return [-1, g];
  }
  add(g) {
    const [i, r] = this.sift(g); if (i < 0) return false;
    this.g[i].push(r); // r fixes 0, ..., i-1
    for (let l = i; l >= 0; l--) {
      const G = this.g.slice(l).flat(), t = new Map([[l, id(this.n)]]), q = [l];
      for (const p of q) for (const x of G) if (!t.has(x[p])) { t.set(x[p], mul(x, t.get(p))); q.push(x[p]); }
      this.t[l] = t;
    }
    return true;
  }
  has(g) { return this.sift(g)[0] < 0; }
  order() { return this.t.reduce((o, t) => o * BigInt(t.size), 1n); }
}
const m = +process.argv[2], l = +process.argv[3], secs = +process.argv[4], opts = process.argv.slice(6), diag = opts.includes('diag'), proj = opts.includes('proj');
if (!m || !l || !secs || m % l === 0 || (proj && ![6, 8, 10, 12].includes(m))) {
  console.log('usage: node scripts/bci_statement_w.js M L SECONDS [seed] [diag] [proj]'); process.exit(1);
}
// All of PGL(2,q), q = m' - 1 prime, or PGammaL(2,9), on the positions, labelled so that j -> j + 1 is in it.
function projective() {
  const q = m - 1, inf = q;
  // F_9 = F_3[i], a + 3b for a + b i
  const add = q === 9 ? (a, b) => (a + b) % 3 + 3 * ((Math.floor(a / 3) + Math.floor(b / 3)) % 3) : (a, b) => (a + b) % q;
  const times = q === 9 ? (a, b) => { const a1 = Math.floor(a / 3), b1 = Math.floor(b / 3), a0 = a % 3, b0 = b % 3;
    return (a0 * b0 + 2 * a1 * b1) % 3 + 3 * ((a0 * b1 + a1 * b0) % 3); } : (a, b) => a * b % q;
  const F = id(q), units = F.slice(1), fin = (f) => id(m).map((x) => (x === inf ? inf : f(x)));
  const gens = units.flatMap((b) => [fin((x) => add(x, b)), fin((x) => times(x, b))]);
  gens.push(id(m).map((x) => (x === inf ? 0 : x === 0 ? inf : units.find((y) => times(x, y) === 1))));
  if (q === 9) gens.push(fin((x) => times(x, times(x, x))));
  const all = new Map([[id(m).join(), id(m)]]);
  for (const h of all.values()) for (const g of gens) { const y = mul(g, h), k = y.join(); if (!all.has(k)) all.set(k, y); }
  const els = [...all.values()], cyc = els.find((h) => new Set(orbits(h).split(',')).size === 1);
  const lab = [0]; while (lab.length < m) lab.push(cyc[lab[lab.length - 1]]);
  const pos = inv(lab); return els.map((h) => id(m).map((j) => pos[h[lab[j]]]));
}
const P = proj ? projective() : null, bij = () => (P ? P[rnd(P.length)] : shuffle(id(m)));
if (P) console.log('block group inside a group of order ' + P.length);
const n = m * l, c = id(n).map((x) => (x + 1) % n), u = pow(c, m), stats = {}, end = Date.now() + secs * 1000;
const blk = (g) => id(l).map((i) => g[i] % l).join(); // the block of x is x mod l
// position j of block i: the x with x = i mod l, x = j mod m (so c adds 1 to both coordinates)
const at = id(l).map(() => Array(m)); for (let x = 0; x < n; x++) at[x % l][x % m] = x;
let total = 0;
while (Date.now() < end) {
  let c2;
  do {
    const cyc = [0, ...shuffle(id(l - 1).map((x) => x + 1))], pi = Array(l), f0 = bij();
    for (let i = 0; i < l; i++) pi[cyc[i]] = cyc[(i + 1) % l];
    const f = id(l).map(() => (diag ? f0 : bij())); c2 = Array(n);
    for (let i = 0; i < l; i++) for (let j = 0; j < m; j++) c2[at[i][j]] = at[pi[i]][f[i][j]];
  } while (new Set(orbits(c2).split(',')).size > 1);
  const H = new Chain([c, c2], n), up = pow(c2, m);
  // one element of H for each action on the blocks
  const reps = new Map([[blk(id(n)), id(n)]]), q = [id(n)];
  for (const g of q) for (const s of [c, c2]) { const y = mul(s, g), k = blk(y); if (!reps.has(k)) { reps.set(k, y); q.push(y); } }
  let w = null, x0 = null;
  for (const g of q) {
    const x = conj(g, up);
    for (let e = 1; e < l && !w; e++) { const y = pow(x, e); if (blk(y) === blk(u)) { w = g; x0 = y; } }
    if (w) break;
  }
  let res = 'no match on the blocks (would contradict Sylow)';
  if (w) {
    const ker = [id(n)]; // elements of the kernel on the blocks (Schreier generators)
    for (let i = 0; i < 40; i++) { const y = mul(rnd(2) ? c : c2, q[rnd(q.length)]); ker.push(mul(inv(reps.get(blk(y))), y)); }
    res = 'not found';
    for (let t = 0; t < 200 && res === 'not found'; t++) {
      let k = id(n); if (t) for (let i = 0; i < 3; i++) k = mul(k, ker[rnd(ker.length)]);
      const x = conj(k, x0), a = Array(n);
      for (const p of at[0]) { let y = p, z = p; for (let i = 0; i < l; i++) { a[y] = z; y = x[y]; z = u[z]; } }
      const h = mul(a, mul(k, w));
      if (H.has(h)) res = orbits(pow(conj(h, c2), m)) === orbits(u) ? 'witness in H' : 'BAD WITNESS';
    }
  }
  total++; const key = '|H| = ' + H.order() + ', ' + res; stats[key] = (stats[key] || 0) + 1;
}
console.log("m' = " + m + ', l = ' + l + (diag ? ', diag' : '') + (proj ? ', proj' : '') + ': ' + total + ' samples');
for (const k of Object.keys(stats).sort()) console.log('  ' + k + ': ' + stats[k]);
