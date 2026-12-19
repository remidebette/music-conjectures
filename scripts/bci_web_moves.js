// Which chords share a web, and why: on the note clocks that are not BCI, are the affine classes
// with one web linked by slides?
//
// Usage: node scripts/bci_web_moves.js N [KMAX]
//   every affine class of chords on N notes of at most min(KMAX, N/2) notes, grouped by web as in
//   scripts/bci_note_clocks.js; then, inside each web shared by several affine classes, the classes
//   linked by the moves below. An enumeration, not a proof.
//
// Moves, each tried on every affine image of the chord and on its complement (complements have
// complementary webs, so a move on the complements links the chords too):
// - slide. A divisor e of N, H the union of the cosets of the multiples of e that lie in the
//   chord (or, for the lemma, the multiples of e alone), E the other notes, all in one class
//   modulo a divisor d > 1 of e; a unit u with (1 - u) d a multiple of e. Each note x of E moves
//   to r + u (x - r), r the residue of x modulo d (0 ≤ r < d), and H stays. "lemma" slides are
//   those `nerveIso_slide` (BCISlides.lean) proves: H the multiples of e, E = {1, 1 + j}; all
//   are covered by `nerveIso_slide_class` (BCIWebMoves.lean).
// Each move is checked against the web classes computed first; the script counts the moves that
// change the web (none is expected) and the shared webs whose classes the moves do not link.
// For those, it takes the renaming the isomorphism search finds and asks whether it is affine on
// each class modulo 2 or 4, on the notes and on the transpositions (`nerveIso_classAffine`).
'use strict';
const { clock, isRep, invariants, isomorphic, popcount, lastMap } = require('./bci_note_clocks.js');

const N = Number(process.argv[2]);
const KMAX = Math.min(Number(process.argv[3]) || N, Math.floor(N / 2));
const c = clock(N);
const n = N;
const full = c.full;

function canon(m) {
  let best = m;
  for (let ui = 0; ui < c.units.length; ui++) {
    const v = ui === 0 ? m : c.mul(m, ui);
    for (let t = 0; t < n; t++) { const w = c.rot(v, t); if (w < best) best = w; }
  }
  return best;
}

// 1. affine classes and their webs
const reps = [];
const walk = (m, next, k) => {
  if (isRep(c, m)) reps.push(m);
  if (k === KMAX) return;
  for (let i = next; i < n; i++) walk((m | (1 << i)) >>> 0, i + 1, k + 1);
};
walk(1, 1, 1);
const buckets = new Map();
for (const m of reps) {
  const key = popcount(m) + '#' + invariants(c, m);
  if (!buckets.has(key)) buckets.set(key, []);
  buckets.get(key).push(m);
}
const webOf = new Map();
const shared = [];
let webs = 0;
for (const [, v] of buckets) {
  const cls = [];
  for (const s of v) {
    let placed = false;
    for (const cl of cls) if (isomorphic(c, cl[0], s) === true) { cl.push(s); placed = true; break; }
    if (!placed) cls.push([s]);
  }
  for (const cl of cls) {
    for (const s of cl) webOf.set(s, webs);
    if (cl.length > 1) shared.push(cl);
    webs++;
  }
}

// 2. moves
const divisors = [];
for (let e = 1; e < n; e++) if (n % e === 0) divisors.push(e);
const mult = (e) => { let m = 0; for (let x = 0; x < n; x += e) m |= 1 << x; return m >>> 0; };
const slide = (E, d, u) => {
  let r = 0;
  for (const x of c.elems(E)) { const res = x % d; r |= 1 << ((res + u * (x - res)) % n); }
  return r >>> 0;
};
// calls f(B, kind) for every slide of the chord m, kind 'lemma' or 'slide'
function moves(m, f) {
  for (let ui = 0; ui < c.units.length; ui++) {
    const w = ui === 0 ? m : c.mul(m, ui);
    for (let t = 0; t < n; t++) {
      const A = c.rot(w, t);
      for (const e of divisors) {
        const K = mult(e);
        let P = 0;
        for (let r = 0; r < e; r++) { const C = c.rot(K, r); if ((A & C) === C) P |= C; }
        P >>>= 0;
        for (const H of (A & K) === K && P !== K ? [K, P] : P ? [P] : []) {
          const E = (A & ~H) >>> 0;
          if (E === 0) continue;
          const el = c.elems(E);
          for (const d of divisors) {
            if (e % d !== 0 || d === 1 || new Set(el.map((x) => x % d)).size !== 1) continue;
            const lemma = H === K && el.length === 2 && el[0] === 1;
            for (const u of c.units) {
              if (u === 1 || ((((1 - u) * d) % n) + n) % n % e !== 0) continue;
              f((H | slide(E, d, u)) >>> 0, lemma ? 'lemma' : 'slide');
            }
          }
        }
      }
    }
  }
}

// the map f (side off of an isomorphism) as x -> u x + p on each class modulo d, or null
function classAffine(f, off, d) {
  const out = [];
  for (let r = 0; r < d; r++) {
    let found = null;
    for (const u of c.units) {
      const p = (((f[off + r] - off - u * r) % n) + n) % n;
      let ok = true;
      for (let x = r; x < n; x += d) if (f[off + x] - off !== (u * x + p) % n) { ok = false; break; }
      if (ok) { found = `${u}x+${p}`; break; }
    }
    if (!found) return null;
    out.push(found);
  }
  return out;
}

function find(p, x) { while (p.get(x) !== x) { p.set(x, p.get(p.get(x))); x = p.get(x); } return x; }
const kinds = { lemma: ['lemma'], slide: ['lemma', 'slide'] };
const parent = {};
for (const k in kinds) { parent[k] = new Map(); for (const cl of shared) for (const s of cl) parent[k].set(s, s); }
const changed = { lemma: 0, slide: 0 };
const changedEx = [];
for (const cl of shared) for (const s of cl) {
  const w = webOf.get(s);
  const take = (B, kind) => {
    const b = canon(B);
    if (b === s) return;
    if (!webOf.has(b)) return;
    if (webOf.get(b) !== w) { changed[kind]++; if (changedEx.length < 3) changedEx.push([kind, s, b]); return; }
    for (const k in kinds) if (kinds[k].includes(kind)) parent[k].set(find(parent[k], s), find(parent[k], b));
  };
  moves(s, take);
  moves((full & ~s) >>> 0, (B, kind) => take((full & ~B) >>> 0, kind));
}

const show = (m) => '{' + c.elems(m).join(',') + '}';
const linked = { lemma: 0, slide: 0 };
const bySize = {};
const rest = [];
for (const cl of shared) {
  const k = popcount(cl[0]);
  bySize[k] = bySize[k] || [0, 0, 0];
  bySize[k][0]++;
  ['lemma', 'slide'].forEach((kind, i) => {
    if (new Set(cl.map((s) => find(parent[kind], s))).size === 1) { linked[kind]++; bySize[k][i + 1]++; }
    else if (kind === 'slide') rest.push(cl);
  });
}
console.log(`n=${n} sizes<=${KMAX} affine_classes=${reps.length} webs=${webs} shared_webs=${shared.length} ` +
  `linked_by_lemma_slides=${linked.lemma} by_all_slides=${linked.slide} ` +
  `slides_changing_the_web=${changed.lemma + changed.slide}`);
console.log('  by size (shared/lemma/slides): ' +
  Object.entries(bySize).map(([k, v]) => `${k}:${v.join('/')}`).join(' '));
for (const [kind, a, b] of changedEx) console.log(`  ${kind} changes the web: ${show(a)} -> ${show(b)}`);
for (const cl of rest) {
  const parts = new Map();
  for (const s of cl) { const r = find(parent.slide, s); if (!parts.has(r)) parts.set(r, []); parts.get(r).push(s); }
  const groups = [...parts.values()];
  // the renaming the search finds between two parts: is it affine on each class modulo 2 or 4?
  isomorphic(c, groups[0][0], groups[1][0]);
  const f = lastMap();
  let found = 'not affine on classes modulo 2 or 4';
  for (const d of [2, 4]) {
    if (n % d) continue;
    const t = classAffine(f, 0, d), s2 = classAffine(f, n, d);
    if (t && s2) { found = `affine on classes mod ${d}: transpositions ${t.join('; ')}, notes ${s2.join('; ')}`; break; }
  }
  console.log('  not linked by slides: ' + groups.map((p) => p.map(show).join(' = ')).join('  |  '));
  console.log('    renaming found: ' + found);
}
