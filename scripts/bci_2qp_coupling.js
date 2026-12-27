// Probe the coupling question for n = m p, m = 6: chords whose split classes lie in a coset of a
// proper subgroup H of Z_6, other classes full or empty. B = same split part, other full pattern.
const { isomorphic, affine } = require('./bci_families.js');
const n = +process.argv[2], m = 6, p = n / m, trials = +process.argv[3] || 200;
let rnd = 12345; const rand = () => (rnd = (rnd * 1103515245 + 12345) % 2147483648) / 2147483648;
const cls = (c) => [...Array(p).keys()].map((k) => c + m * k);
function subsets(arr) { const out = [[]]; for (const a of arr) for (const s of out.slice()) out.push(s.concat(a)); return out; }
let tested = 0, iso = 0, isoNotAff = 0;
for (const [H, other] of [[[0, 2, 4], [1, 3, 5]], [[0, 3], [1, 2, 4, 5]]]) {
  for (let t = 0; t < trials; t++) {
    // split part: in each class of H (or a random nonempty subset of H with >= 2 classes)
    let split = [];
    const Hs = H.length === 3 && rand() < 0.3 ? H.slice(0, 2) : H;
    for (const c of Hs) { const C = cls(c); let k = 1 + Math.floor(rand() * (p - 1)); const s = C.slice().sort(() => rand() - 0.5).slice(0, k); split = split.concat(s); }
    const pats = subsets(other);
    const pa = pats[Math.floor(rand() * pats.length)];
    const A = split.concat(...pa.map(cls)).sort((a, b) => a - b);
    for (const pb of pats) {
      if (pb.length !== pa.length || pb.join() === pa.join()) continue;
      const B = split.concat(...pb.map(cls)).sort((a, b) => a - b);
      tested++;
      const r = isomorphic(n, A, B).r;
      if (r === true) { iso++; if (!affine(n, A, B)) { isoNotAff++; console.log('ISO NOT AFFINE', JSON.stringify(A), JSON.stringify(B)); } }
      if (r === null) console.log('budget', JSON.stringify(A), JSON.stringify(B));
    }
  }
}
console.log({ n, tested, iso, isoNotAff });
