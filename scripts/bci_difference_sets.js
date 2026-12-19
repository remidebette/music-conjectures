// The primitive case of the "if" half (BCIPrimitive.lean) leaves the chords that are cyclic
// difference sets. Are two of them with one web always affine images of each other?
//
// Usage: node scripts/bci_difference_sets.js
//   every n from 7 to 31 (the bit masks of scripts/bci_note_clocks.js stop at 32 notes), every
//   size k with 3 ≤ k ≤ n/2 and k (k - 1) a multiple of n - 1: the difference sets with
//   λ = k (k - 1) / (n - 1), one per affine class, found by backtracking on the counts of the
//   differences; then, for each pair of classes, whether their webs are isomorphic.
'use strict';
const m = require('./bci_note_clocks.js');
for (let n = 7; n <= 31; n++) {
  const c = m.clock(n);
  const canon = (x) => { let b = x; for (let ui = 0; ui < c.units.length; ui++) { const v = ui ? c.mul(x, ui) : x; for (let t = 0; t < n; t++) { const w = c.rot(v, t); if (w < b) b = w; } } return b; };
  for (let k = 3; k <= n / 2; k++) {
    if ((k * (k - 1)) % (n - 1)) continue;
    const lam = k * (k - 1) / (n - 1);
    const found = new Set(); const cnt = new Array(n).fill(0); const S = [0];
    const rec = (next) => {
      if (S.length === k) { let m2 = 0; for (const x of S) m2 |= 1 << x; found.add(canon(m2 >>> 0)); return; }
      for (let x = next; x < n; x++) {
        let ok = true; const ds = [];
        for (const y of S) { const d1 = (x - y) % n, d2 = (y - x + n) % n; ds.push(d1, d2); }
        for (const d of ds) cnt[d]++;
        for (const d of ds) if (cnt[d] > lam) ok = false;
        if (ok) { S.push(x); rec(x + 1); S.pop(); }
        for (const d of ds) cnt[d]--;
      }
    };
    S.length = 0; S.push(0); rec(1);
    if (!found.size) continue;
    const cls = [...found]; let pairs = 0, same = 0;
    for (let i = 0; i < cls.length; i++) for (let j = i + 1; j < cls.length; j++) { pairs++; if (m.isomorphic(c, cls[i], cls[j]) === true) same++; }
    console.log(`n=${n} k=${k} lambda=${lam} affine_classes=${cls.length} pairs_with_one_web=${same}/${pairs}`, cls.map((x) => '{' + c.elems(x).join(',') + '}').join(' '));
  }
}
