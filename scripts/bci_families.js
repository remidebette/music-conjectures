// Explicit pairs of chords with the same shared-note web on note clocks past 31 notes, for the
// forbidden divisors of MusicConjectures/Chords/BCINoteClocks.lean (p², 9 p); and the class lists
// of MusicConjectures/Chords/BCITwelve.lean.
//
// Usage:
//   node scripts/bci_families.js iso N A B        chords as 0,1,4: the renaming of transpositions
//                                                  of an isomorphism of webs, or "false"
//   node scripts/bci_families.js sub N D K        every chord made of the multiples of N / D (a
//                                                  sub-clock of D notes) and K more notes, one per
//                                                  affine class: the pairs with one web
//   node scripts/bci_families.js reps N           one chord in each affine class of each size up
//                                                  to N / 2 (the lists of BCITwelve.lean for 12),
//                                                  and the classes that chordSig of
//                                                  MusicConjectures/Chords/WebRefinement.lean (same
//                                                  hashes, in BigInt) fails to tell apart
//   node scripts/bci_families.js lean MODULE NAME=N ...
//                                                  the Lean module MusicConjectures.Chords.MODULE
//                                                  proving IsBCI N as isBCI_NAME for each pair
//                                                  (BCICompute.lean's recipe); stops if chordSig
//                                                  does not tell the classes of some N apart
// Same method as scripts/bci_note_clocks.js (refinement and individualisation), on arrays.
'use strict';
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const mod = (x, n) => ((x % n) + n) % n;

function haar(n, A) {
  const adj = [];
  for (let v = 0; v < 2 * n; v++) adj.push([]);
  for (let g = 0; g < n; g++) for (const a of A) { const s = (g + a) % n; adj[g].push(n + s); adj[n + s].push(g); }
  return adj;
}
function refine(ga, gb, ca, cb) {
  const V = ga.length;
  for (;;) {
    const sig = (g, col, x) => col[x] + ':' + g[x].map((y) => col[y]).sort((p, q) => p - q).join(',');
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
  const V = ga.length, size = new Map();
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
  const x = ca.indexOf(cell), fresh = Math.max(...ca, ...cb) + 1;
  for (let y = 0; y < V; y++) {
    if (cb[y] !== cell) continue;
    const na = ca.slice(), nb = cb.slice();
    na[x] = fresh; nb[y] = fresh;
    if (!refine(ga, gb, na, nb)) continue;
    const r = search(ga, gb, na, nb, budget);
    if (r !== false) return r;
  }
  return false;
}
function isomorphic(n, A, B) {
  if (A.length !== B.length) return { r: false };
  const ga = haar(n, A), gb = haar(n, B), ca = [], cb = [];
  for (let x = 0; x < 2 * n; x++) { ca.push(x < n ? 0 : 1); cb.push(x < n ? 0 : 1); }
  ca[0] = 2; cb[0] = 2;
  if (!refine(ga, gb, ca, cb)) return { r: false };
  const budget = { left: 1e6 };
  const r = search(ga, gb, ca, cb, budget);
  return { r, map: budget.map };
}
const units = (n) => { const u = []; for (let i = 1; i < n; i++) if (gcd(i, n) === 1) u.push(i); return u; };
const less = (v, w) => { for (let i = 0; i < v.length; i++) if (v[i] !== w[i]) return v[i] < w[i]; return false; };
function canon(n, A, U) {
  let best = null;
  for (const u of U) for (const a of A) {
    const v = A.map((x) => mod(u * (x - a), n)).sort((p, q) => p - q);
    if (!best || less(v, best)) best = v;
  }
  return best;
}
const affine = (n, A, B) => canon(n, A, units(n)).join() === canon(n, B, units(n)).join();
module.exports = { isomorphic, affine, canon, units };

if (require.main === module) {
  const [cmd, N, x, y] = process.argv.slice(2);
  const n = Number(N);
  const parse = (t) => t.split(',').map(Number);
  if (cmd === 'iso') {
    const A = parse(x), B = parse(y), { r, map } = isomorphic(n, A, B);
    console.log('affine:', affine(n, A, B));
    console.log(r ? map.slice(0, n).join(' ') : String(r));
  } else if (cmd === 'sub') {
    const d = Number(x), k = Number(y), step = n / d, U = units(n);
    const H = []; for (let i = 0; i < d; i++) H.push(i * step);
    const seen = new Map();
    const rest = []; for (let i = 1; i < n; i++) if (i % step) rest.push(i);
    const rec = (start, chosen) => {
      if (chosen.length === k) {
        const C = canon(n, H.concat(chosen), U), key = C.join();
        if (!seen.has(key)) seen.set(key, C);
        return;
      }
      for (let i = start; i < rest.length; i++) rec(i + 1, chosen.concat([rest[i]]));
    };
    rec(0, []);
    const cls = [...seen.values()], groups = [];
    for (const C of cls) {
      let placed = false;
      for (const g of groups) if (isomorphic(n, g[0], C).r) { g.push(C); placed = true; break; }
      if (!placed) groups.push([C]);
    }
    console.log(`n=${n} sub-clock of ${d} notes + ${k}: ${cls.length} classes, ${groups.length} webs`);
    for (const g of groups) if (g.length > 1) console.log('  ' + g.map((C) => '{' + C.join(',') + '}').join(' ~ '));
  } else if (cmd === 'reps' || cmd === 'lean') {
    const P = (1n << 61n) - 1n, mix = (c) => (c * c * c + 3n * c + 11n) % P;
    const tables = (n) => {
      const blocks = (A) => {
        const S = new Map();
        for (let x = 0; x < n; x++) { const b = A.map((a) => mod(x - a, n)).sort((p, q) => p - q); S.set(b.join(), b); }
        return [...S.values()];
      };
      // colourSig S r w K: r and w coloured 1 and 2, the rest 3, then K rounds
      const colourSig = (S, r, w, K) => {
        let pc = []; for (let t = 0; t < n; t++) pc.push(t === r ? 1n : t === w ? 2n : 3n);
        for (let k = 0; k < K; k++) {
          const bc = S.map((b) => b.reduce((acc, t) => acc + mix(pc[t]), 0n) % P);
          pc = pc.map((c, t) => { let acc = 0n; S.forEach((b, i) => { if (b.includes(t)) acc += mix(bc[i]); }); return (c * 1000003n + acc) % P; });
        }
        return pc.reduce((acc, c) => acc + mix(c), 0n) % P;
      };
      const webSig = (S, K) => { let acc = 0n; for (let w = 0; w < n; w++) acc += mix(colourSig(S, 0, w, K)); return acc % P; };
    const U = units(n), out = [];
    for (let k = 1; k <= n / 2; k++) {
      const cls = new Map();
      const rec = (start, chosen) => {
        if (chosen.length === k) { const C = canon(n, chosen, U); cls.set(C.join(), C); return; }
        for (let i = start; i < n; i++) rec(i + 1, chosen.concat([i]));
      };
      rec(1, [0]);
      const L = [...cls.values()].sort((a, b) => { for (let i = 0; i < k; i++) if (a[i] !== b[i]) return a[i] - b[i]; return 0; });
      const seen = new Map(), clash = [];
      for (const C of L) {
        const S = blocks(C), key = colourSig(S, 0, 0, 3) + ',' + webSig(S, 2);
        if (seen.has(key)) clash.push('{' + seen.get(key) + '} {' + C.join(',') + '}'); else seen.set(key, C.join(','));
      }
      out.push({ k, L, clash });
    }
    return out;
    };
    if (cmd === 'reps') {
      for (const { k, L, clash } of tables(n)) {
        console.log(`size ${k}: ${L.length} classes; chordSig clashes: ${clash.length ? clash.join(' ') : 'none'}`);
        console.log('  ' + L.map((C) => '{' + C.join(', ') + '}').join(', '));
      }
    } else {
      const moduleName = N, pairs = process.argv.slice(4).map((t) => t.split('='));
      const wrap = (items, indent) => {
        const lines = []; let cur = indent + '[';
        items.forEach((it, i) => {
          const piece = it + (i < items.length - 1 ? ', ' : ']');
          if (cur.length + piece.length > 100) { lines.push(cur.trimEnd()); cur = indent + ' '; }
          cur += piece;
        });
        lines.push(cur);
        return lines.join('\n');
      };
      const body = [];
      for (const [name, nStr] of pairs) {
        const m = Number(nStr), T = tables(m), U = [];
        for (let u = 1; u < m; u++) if (gcd(u, m) === 1) U.push(u);
        for (const { k, clash } of T) if (clash.length) { console.error(`n=${m} size ${k}: chordSig clashes ${clash[0]}`); process.exit(1); }
        const Name = name[0].toUpperCase() + name.slice(1);
        body.push(`/-! ### ${m} notes -/\n`);
        for (const { k, L } of T) {
          body.push(`/-- One chord of ${k} note${k > 1 ? 's' : ''} in each affine class on ${m} notes (${L.length}). -/`);
          body.push(`def reps${Name}${k} : List (Finset (ZMod ${m})) :=`);
          body.push(wrap(L.map((C) => '{' + C.join(', ') + '}'), '  ') + '\n');
          body.push(`theorem reps${Name}${k}_cover :\n    coverCheck ${m} ${k} [${U.join(', ')}] reps${Name}${k} = true := by\n  decide +kernel\n`);
          body.push(`theorem reps${Name}${k}_sig : (reps${Name}${k}.map chordSig).Nodup := by decide +kernel\n`);
        }
        const kmax = T.length;
        body.push(`/-- **The note clock of ${m} notes is BCI.** -/`);
        body.push(`theorem isBCI_${name} : IsBCI ${m} := by`);
        body.push(`  have hU : ∀ u ∈ [${U.join(', ')}], Nat.Coprime u ${m} := by decide`);
        body.push(`  refine isBCI_of_tables (fun u hu => (ZMod.isUnit_iff_coprime u ${m}).mpr (hU u hu)) ?_`);
        body.push(`  intro k h1 h2`);
        body.push(`  have hk : k ≤ ${kmax} := by omega`);
        body.push(`  interval_cases k`);
        for (const { k } of T) body.push(`  · exact ⟨_, reps${Name}${k}_cover, reps${Name}${k}_sig⟩`);
        body.push('');
      }
      const list = pairs.map(([name, nStr]) => `\n* \`isBCI_${name}\`: ${nStr} notes`).join('');
      console.log(`module

public import MusicConjectures.Chords.BCICompute
public import Mathlib.Tactic.IntervalCases

/-!
# Small BCI note clocks, by computation

Generated by \`node scripts/bci_families.js lean ${moduleName} ${process.argv.slice(4).join(' ')}\`;
do not edit by hand. The recipe of \`BCICompute\` (\`isBCI_of_tables\`): for each size up to half the
notes, one chord in each affine class, a kernel check that every chord is an affine image of one
of them, and a kernel check that \`chordSig\` tells them apart. Proved here:
${list}
-/

@[expose] public section

namespace OrbitCover

${body.join('\n')}
end OrbitCover`);
    }
  }
}
