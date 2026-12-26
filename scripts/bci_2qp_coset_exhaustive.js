// Exhaustive check of BCI on n = 6 p for chords whose split classes lie in a coset of H
// (H = "03": split part in classes 0, 3; "024": in classes 0, 2, 4), other classes full or empty.
// Invariant: colour refinement of the Haar graph after marking note 0; equal invariants -> isomorphic()?
const { isomorphic, affine, canon, units } = require(process.argv[2]);
const n = +process.argv[3], H = process.argv[4], maxSplit = +process.argv[5] || 99, p = n / 6;
const splitCls = H === '03' ? [0, 3] : [0, 2, 4], other = [0, 1, 2, 3, 4, 5].filter((c) => !splitCls.includes(c));
const splitNotes = []; for (const c of splitCls) for (let k = 0; k < p; k++) splitNotes.push(c + 6 * k);
const U = units(n);
function haarAdj(A) { const adj = []; for (let v = 0; v < 2 * n; v++) adj.push([]); for (let g = 0; g < n; g++) for (const a of A) { const s = (g + a) % n; adj[g].push(n + s); adj[n + s].push(g); } return adj; }
function inv(A) {
  const adj = haarAdj(A); let col = new Array(2 * n).fill(0); for (let v = n; v < 2 * n; v++) col[v] = 1; col[0] = 2;
  let k = 3;
  for (let it = 0; it < 12; it++) {
    const sig = col.map((c, v) => c + ':' + adj[v].map((w) => col[w]).sort((a, b) => a - b).join(','));
    const keys = [...new Set(sig)].sort(); const id = new Map(keys.map((s, i) => [s, i]));
    const nc = sig.map((s) => id.get(s)); const nk = keys.length;
    col = nc; if (nk === k) break; k = nk;
    // keep the signatures for a canonical hash
    inv.last = keys;
  }
  const hist = new Map(); for (const c of col) hist.set(c, (hist.get(c) || 0) + 1);
  return (inv.last || []).join('|').length + '#' + [...hist.values()].sort((a, b) => a - b).join(',') + '#' + simpleHash((inv.last || []).join('|'));
}
function simpleHash(s) { let h = 2166136261; for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619) >>> 0; } return h; }
const seen = new Set(), byInv = new Map(); let chords = 0, classes = 0;
const total = 1 << splitNotes.length;
for (let mask = 1; mask < total; mask++) {
  const sp = []; for (let i = 0; i < splitNotes.length; i++) if (mask >> i & 1) sp.push(splitNotes[i]);
  if (sp.length > maxSplit) continue;
  // the split classes must really be split: each class of splitCls partly in
  if (!splitCls.every((c) => { const k = sp.filter((x) => x % 6 === c).length; return k > 0 && k < p; })) continue;
  for (let pm = 0; pm < 1 << other.length; pm++) {
    const A = sp.slice(); other.forEach((c, i) => { if (pm >> i & 1) for (let k = 0; k < p; k++) A.push(c + 6 * k); });
    if (A.length > n / 2) continue;
    A.sort((a, b) => a - b); chords++;
    const key = canon(n, A, U).join(); if (seen.has(key)) continue; seen.add(key); classes++;
    const iv = inv(A); if (!byInv.has(iv)) byInv.set(iv, []); byInv.get(iv).push(A);
  }
}
let clashes = 0, bad = 0;
for (const list of byInv.values()) for (let i = 0; i < list.length; i++) for (let j = i + 1; j < list.length; j++) {
  if (list[i].length !== list[j].length) continue; clashes++;
  const r = isomorphic(n, list[i], list[j]).r;
  if (r === true) { bad++; console.log('SAME WEB, NOT AFFINE', JSON.stringify(list[i]), JSON.stringify(list[j])); }
  if (r === null) console.log('budget', JSON.stringify(list[i]), JSON.stringify(list[j]));
}
console.log({ n, H, chords, classes, invariants: byInv.size, clashes, sameWebNotAffine: bad });
