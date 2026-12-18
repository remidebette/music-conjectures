// Which note clocks are BCI: for every chord S on ZMod n, does the shared-note web of its
// transpositions (the cyclic Haar graph Haar(n, S): (0, g) ~ (1, g + s) for s in S) fix the chord
// up to an affine map x -> u x + t with u a unit?
//
// Usage: node scripts/bci_note_clocks.js FROM TO [KMAX]
//   every note clock n from FROM to TO (at most 30), chords of at most min(KMAX, n/2) notes.
//
// Method.
// 1. Affine classes of chords. A chord and its complement give complementary Haar graphs, so S is
//    BCI exactly when its complement is (Sattari, Arezoomand, Iranmanesh, "On BCI-groups and
//    CI-groups", arXiv:2003.06624, Lemma 2, p. 6): only chords of at most n/2 notes are listed.
//    The representative of a class is the smallest bit mask among the images u S + t.
// 2. Invariants of the Haar graph: the multisets of |S ∩ (S + d)| (common neighbours of two
//    notes), of |S ∩ (S + d) ∩ (S + e)| (of three notes) and of |Ŝ(k)|² (the singular values of
//    the circulant matrix). Classes are bucketed by size and invariants.
// 3. Inside a bucket, exact isomorphism of the bipartite graphs with their two sides kept apart, by
//    individualisation and refinement. Keeping the sides apart changes nothing: (i, g) ->
//    (i + 1, -g) is an automorphism of every cyclic Haar graph (T. Dobson, G. Robson, "On the BCI
//    problem", arXiv:2411.07652, p. 5), and can be applied component by component.
// The note clock is BCI (for the sizes listed) when every isomorphism class of Haar graphs holds
// one affine class. An enumeration, not a proof.
'use strict';
const [FROM, TO, KMAX] = process.argv.slice(2).map(Number);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const popcount = (x) => { let c = 0; while (x) { x &= x - 1; c++; } return c; };

function clock(n) {
  const full = n >= 32 ? 0xffffffff : ((1 << n) - 1) >>> 0;
  const units = [];
  for (let u = 1; u < n; u++) if (gcd(u, n) === 1) units.push(u);
  const rot = (m, t) => (t === 0 ? m : (((m << t) | (m >>> (n - t))) & full) >>> 0);
  // multiplication by a unit, by tables on bytes
  const nb = Math.ceil(n / 8);
  const tabs = units.map((u) => {
    const t = [];
    for (let b = 0; b < nb; b++) {
      const row = new Uint32Array(256);
      for (let x = 0; x < 256; x++) {
        let r = 0;
        for (let i = 0; i < 8; i++) if ((x >> i) & 1 && 8 * b + i < n) r |= 1 << (((8 * b + i) * u) % n);
        row[x] = r >>> 0;
      }
      t.push(row);
    }
    return t;
  });
  const mul = (m, ui) => {
    const t = tabs[ui];
    let r = 0;
    for (let b = 0; b < nb; b++) r |= t[b][(m >>> (8 * b)) & 255];
    return r >>> 0;
  };
  const elems = (m) => { const e = []; for (let i = 0; i < n; i++) if ((m >>> i) & 1) e.push(i); return e; };
  return { n, full, units, rot, mul, elems };
}

// is m the smallest mask of its affine class?
function isRep(c, m) {
  for (let t = 1; t < c.n; t++) if (c.rot(m, t) < m) return false;
  for (let ui = 1; ui < c.units.length; ui++) {
    const v = c.mul(m, ui);
    for (let t = 0; t < c.n; t++) if (c.rot(v, t) < m) return false;
  }
  return true;
}

function invariants(c, m) {
  const n = c.n;
  const two = [];
  for (let d = 0; d < n; d++) two.push(popcount(m & c.rot(m, d)));
  two.sort((a, b) => a - b);
  const three = [];
  for (let d = 1; d < n; d++) {
    const md = m & c.rot(m, d);
    for (let e = d + 1; e < n; e++) three.push(popcount(md & c.rot(m, e)));
  }
  three.sort((a, b) => a - b);
  const el = c.elems(m);
  const spec = [];
  for (let k = 0; k < n; k++) {
    let re = 0, im = 0;
    for (const s of el) { const a = (2 * Math.PI * ((k * s) % n)) / n; re += Math.cos(a); im += Math.sin(a); }
    spec.push(Math.round((re * re + im * im) * 1e6));
  }
  spec.sort((a, b) => a - b);
  // a 52-bit hash of the three lists keeps memory small on 30 notes; a collision only puts two
  // buckets together, and the exact test below still separates them
  const all = two.concat([-1], three, [-1], spec);
  let h1 = 0x811c9dc5, h2 = 0x01000193;
  for (const x of all) {
    h1 = Math.imul(h1 ^ (x & 0xffff), 16777619) >>> 0;
    h1 = Math.imul(h1 ^ (x >>> 16), 16777619) >>> 0;
    h2 = Math.imul(h2 + x, 2654435761) >>> 0;
  }
  return h1 * 1048576 + (h2 & 0xfffff);
}

// The Haar graph on 2n vertices: 0..n-1 the transpositions (side 0), n..2n-1 the notes (side 1).
function haar(c, m) {
  const n = c.n;
  const adj = [];
  for (let v = 0; v < 2 * n; v++) adj.push([]);
  for (let g = 0; g < n; g++) for (const s of c.elems(c.rot(m, g))) { adj[g].push(n + s); adj[n + s].push(g); }
  return adj;
}

// Refine the colourings of both graphs together; false when their colour counts differ.
function refine(ga, gb, ca, cb) {
  const V = ga.length;
  for (;;) {
    const sig = (g, col, x) => {
      const nb = g[x].map((y) => col[y]).sort((p, q) => p - q);
      return col[x] + ':' + nb.join(',');
    };
    const sa = [], sb = [];
    for (let x = 0; x < V; x++) { sa.push(sig(ga, ca, x)); sb.push(sig(gb, cb, x)); }
    const keys = [...new Set(sa.concat(sb))].sort();
    const id = new Map(keys.map((k, i) => [k, i]));
    const ha = new Array(keys.length).fill(0), hb = new Array(keys.length).fill(0);
    const before = new Set(ca).size;
    for (let x = 0; x < V; x++) { ca[x] = id.get(sa[x]); cb[x] = id.get(sb[x]); ha[ca[x]]++; hb[cb[x]]++; }
    for (let i = 0; i < keys.length; i++) if (ha[i] !== hb[i]) return false;
    if (keys.length === before) return true;
  }
}

function search(ga, gb, ca, cb, budget) {
  if (budget.left-- <= 0) return null;
  const V = ga.length;
  const size = new Map();
  for (const x of ca) size.set(x, (size.get(x) || 0) + 1);
  let cell = -1, best = Infinity;
  for (const [col, s] of size) if (s > 1 && (s < best || (s === best && col < cell))) { best = s; cell = col; }
  if (cell < 0) {
    const pos = new Map();
    for (let y = 0; y < V; y++) pos.set(cb[y], y);
    const f = ca.map((col) => pos.get(col));
    for (let x = 0; x < V; x++) {
      const img = new Set(ga[x].map((y) => f[y]));
      if (img.size !== gb[f[x]].length || gb[f[x]].some((y) => !img.has(y))) return false;
    }
    budget.map = f;
    return true;
  }
  const x = ca.indexOf(cell);
  const fresh = Math.max(...ca, ...cb) + 1;
  for (let y = 0; y < V; y++) {
    if (cb[y] !== cell) continue;
    const na = ca.slice(), nbb = cb.slice();
    na[x] = fresh; nbb[y] = fresh;
    if (!refine(ga, gb, na, nbb)) continue;
    const r = search(ga, gb, na, nbb, budget);
    if (r === true) return true;
    if (r === null) return null;
  }
  return false;
}

function isomorphic(c, a, b) {
  const n = c.n;
  const ga = haar(c, a), gb = haar(c, b);
  const ca = [], cb = [];
  for (let x = 0; x < 2 * n; x++) { ca.push(x < n ? 0 : 1); cb.push(x < n ? 0 : 1); }
  // the translations act transitively on side 0: send (0, 0) to (0, 0)
  ca[0] = 2; cb[0] = 2;
  if (!refine(ga, gb, ca, cb)) return false;
  const budget = { left: 1e6 };
  const r = search(ga, gb, ca, cb, budget);
  lastMap = budget.map;
  return r;
}
let lastMap = null;

// node scripts/bci_note_clocks.js iso N A B, chords as 0,1,4,6,12: prints the renaming e of the
// transpositions (side 0) of an isomorphism, as the list e(0), ..., e(N - 1), if there is one.
module.exports = { clock, isRep, invariants, isomorphic, popcount, gcd, lastMap: () => lastMap };

if (require.main === module && process.argv[2] === 'iso') {
  const n = Number(process.argv[3]);
  const c = clock(n);
  const mask = (t) => t.split(',').map(Number).reduce((m, x) => (m | (1 << x)) >>> 0, 0);
  const r = isomorphic(c, mask(process.argv[4]), mask(process.argv[5]));
  console.log(r ? lastMap.slice(0, n).join(' ') : String(r));
  process.exit(0);
}

if (require.main === module) for (let n = FROM; n <= TO; n++) {
  const c = clock(n);
  const kmax = Math.min(Number.isFinite(KMAX) ? KMAX : n, Math.floor(n / 2));
  const reps = [];
  // chords containing 0, as masks with bit 0 set; skip larger sizes by walking combinations
  const walk = (m, next, k) => {
    if (isRep(c, m)) reps.push(m);
    if (k === kmax) return;
    for (let i = next; i < n; i++) walk((m | (1 << i)) >>> 0, i + 1, k + 1);
  };
  walk(1, 1, 1);
  const buckets = new Map();
  for (const m of reps) {
    const key = popcount(m) + '#' + invariants(c, m);
    if (!buckets.has(key)) buckets.set(key, []);
    buckets.get(key).push(m);
  }
  const badBySize = new Array(kmax + 1).fill(0);
  const examples = [];
  let haarClasses = 0, undecided = 0;
  for (const [, v] of buckets) {
    const cls = [];
    for (const s of v) {
      let placed = false;
      for (const cl of cls) {
        const r = isomorphic(c, cl[0], s);
        if (r === null) undecided++;
        if (r === true) { cl.push(s); placed = true; break; }
      }
      if (!placed) cls.push([s]);
    }
    haarClasses += cls.length;
    for (const cl of cls) if (cl.length > 1) {
      badBySize[popcount(cl[0])] += cl.length;
      examples.push(cl.map((x) => '{' + c.elems(x).join(',') + '}').join(' ~ '));
    }
  }
  const bad = badBySize.reduce((a, b) => a + b, 0);
  const sizes = badBySize.map((b, k) => [k, b]).filter(([, b]) => b > 0).map(([k, b]) => k + ':' + b);
  console.log(`n=${n} sizes<=${kmax} affine_classes=${reps.length} haar_classes=${haarClasses} ` +
    `${bad === 0 ? 'BCI' : 'NOT_BCI'} non_bci_classes=${bad} by_size=[${sizes.join(' ')}] undecided=${undecided}`);
  examples.sort((p, q) => p.length - q.length);
  for (const e of examples.slice(0, 4)) console.log('  ' + e);
}
