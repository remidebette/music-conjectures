// Counterexample to Lemma E (b) of notes/problems/bci-2m-rstar.md for a level j outside L_in, k = 4
// (read-only: nothing here is used by a proof). Lemma E (b) says that θ_{a,u} on f and θ_{a,b} on
// g = f + D have the same level-j multiplier for a B-row D whose slice sees y_j; it holds for j in
// L_in (Lemma Theta), and this chord shows that it fails for j outside L_in, the (O2) situation.
// n = 2310, coordinates (D mod 6, y2 mod 5, y3 mod 7, y4 mod 11), positions D in Z_6:
//   row 0 = T_s x Z_11 with T_s = {1,2,4}, {1,3}, {0,5}, {2}, {6,1} for y2 = s = 0..4;
//   row 2 = T_s x Z_11 with T_s = {0}, {3,4}, {1,2,6}, {5,0}, {2,3};
//   row 1 = Z_5 x Z_7 x {1,3,8,10}; the other rows empty.
// So N*_2 = {0, 2}, H_2 = <2>, the inside rows see y3 only (L_in = {3}), and the B-row 1 sees y4
// only (j = 4 is not in L_in). c' = π t π^{-1}, π multiplying y4 by m(D) on notes and by m(D − 1)
// on blocks, m = (1, −1, 1, 1, 1, 1) (π is an involution). With a = u = 0 (a' = u' = 0, so
// θ_{a,u} = id) and b odd, b' = 1155 by the rule (odd, 0 mod 3, 5, 7, 11), θ_{a,b} = t^{b'} c'^{-b'}.
// Prints: the periods of the chord (none: aperiodic), the edges of the web broken by c' (0), the
// orbit lengths of c' on notes and on blocks (n: regular), and for the B-pairs (f, f + 1),
// f = 0, 2, 4, the level-4 multiplier of θ_{a,b} on the block fibre f + 1 (that of θ_{a,u} = id
// is 1). Expected: multiplier 10 = −1 mod 11 on block fibre 5, so Lemma E (b) fails there.
// Usage: node scripts/bci_2m_lemma_e.js   (about a second)
'use strict';
const n = 2310;
const T = new Int32Array(n);
for (let a = 0; a < n; a++) T[(a % 6) + 6 * ((a % 5) + 5 * ((a % 7) + 7 * (a % 11)))] = a;
const pt = (D, s, x, z) => T[((D % 6) + 6) % 6 + 6 * (s + 5 * (x + 7 * (((z % 11) + 11) % 11)))];

// the chord
const In = new Uint8Array(n), R = new Set([1, 3, 8, 10]);
const T0 = [[1, 2, 4], [1, 3], [0, 5], [2], [6, 1]], T2 = [[0], [3, 4], [1, 2, 6], [5, 0], [2, 3]];
for (let a = 0; a < n; a++) {
  const D = a % 6, s = a % 5, x = a % 7, z = a % 11;
  In[a] = D === 0 ? +T0[s].includes(x) : D === 2 ? +T2[s].includes(x) : D === 1 ? +R.has(z) : 0;
}
const per = [];
for (let c = 1; c < n; c++) { let ok = true; for (let a = 0; a < n && ok; a++) if (In[a] !== In[(a + c) % n]) ok = false; if (ok) per.push(c); }
console.log('periods', per);

// c' = π t π^{-1}
const m = [1, -1, 1, 1, 1, 1];
const note = (a) => pt(a % 6, a % 5, a % 7, m[a % 6] * (a % 11)), blk = (a) => pt(a % 6, a % 5, a % 7, m[(a + 5) % 6] * (a % 11));
const cN = (a) => note((note(a) + 1) % n), cB = (a) => blk((blk(a) + 1) % n);
let bad = 0;
for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) if (In[(b - a + n) % n] !== In[(cB(b) - cN(a) + n) % n]) bad++;
let x = 0, l = 0; do { x = cN(x); l++; } while (x);
let y = 0, lb = 0; do { y = cB(y); lb++; } while (y);
console.log("edges broken by c'", bad, 'orbits', l, lb);

// θ_{a,b} = t^{b'} c'^{-b'} on blocks, b' = 1155
const bp = 1155;
const cBinv = (v) => { for (let i = 0; i < n - bp; i++) v = cB(v); return v; }; // c'^{-b'} = c'^{n - b'}
const th = (v) => (cBinv(v) + bp) % n;
for (const D of [0, 2, 4]) {
  const G = D + 1, im = [0, 1].map((z) => th(pt(G, 0, 0, z)));
  console.log('note fibre', D, '(theta_{a,u} = id, multiplier 1); block fibre', G, '-> fibre', im[0] % 6, 'level-4 multiplier of theta_{a,b}', ((im[1] % 11) - (im[0] % 11) + 11) % 11);
}
