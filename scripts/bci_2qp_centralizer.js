// For case-A chords on n = 6p with a small non-affine group G: enumerate G, take C = centralizer of
// x -> x + 6, its image on the 6 note classes and the 6 block classes; report the image order and
// whether some element s of C acting as a 6-cycle on note classes is not conjugate in C-bar to a
// power of the standard 6-cycle.
const { autGroup } = require(process.argv[2]);
const n = +process.argv[3], N = +process.argv[4]; let seed = +(process.argv[5] || 11), LIM = 200000;
const rnd = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const p = n / 6, V = 2 * n;
const divs = []; for (let d = 2; d < n; d++) if (n % d === 0) divs.push(d);
const U = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) U.push(u);
const key = (f) => f.join(','), mul = (f, g) => g.map((x) => f[x]);
const t6 = []; for (let x = 0; x < V; x++) t6.push(x < n ? (x + 6) % n : n + ((x - n + 6) % n));
const t1 = []; for (let x = 0; x < V; x++) t1.push(x < n ? (x + 1) % n : n + ((x - n + 1) % n));
const cls = (f) => { const r = []; for (let i = 0; i < 6; i++) r.push(f[i] % 6); for (let i = 0; i < 6; i++) r.push(6 + ((f[n + i] - n) % 6)); return r; };
const seen = new Set(); let found = 0, bad = 0, sizes = {};
for (let t = 0; t < N; t++) {
  const d = divs[Math.floor(rnd() * divs.length)]; const pf = rnd(), pe = rnd() * (1 - pf); const A = [];
  for (let c = 0; c < d; c++) { const r = rnd(); if (r < pf) { for (let x = c; x < n; x += d) A.push(x); } else if (r < pf + pe) { } else { for (let x = c; x < n; x += d) if (rnd() < 0.5) A.push(x); } }
  if (A.length < 3 || A.length > n / 2) continue; A.sort((a, b) => a - b); if (seen.has(A.join())) continue; seen.add(A.join());
  const AS = new Set(A); let mult = 0; for (const u of U) { const uA = A.map((x) => (u * x) % n); let ok = false; for (let s = 0; s < n && !ok; s++) ok = uA.every((x) => AS.has((x + s) % n)); if (ok) mult++; }
  let G; try { G = autGroup(n, A); } catch (e) { continue; }
  if (G.order % BigInt(p * p) === 0n || G.order <= BigInt(n * mult) || G.order > BigInt(LIM)) continue;
  // enumerate
  const gens = [...G.gens, t1]; const S = new Map([[key(t1.map((_, i) => i)), t1.map((_, i) => i)]]); const q = [...S.values()];
  while (q.length) { const x = q.pop(); for (const g of gens) { const y = mul(g, x); const k = key(y); if (!S.has(k)) { S.set(k, y); q.push(y); } } }
  if (BigInt(S.size) !== G.order) { console.log('order mismatch', S.size, String(G.order)); continue; }
  const C = [...S.values()].filter((g) => key(mul(g, t6)) === key(mul(t6, g)));
  // classes well defined for C (C commutes with +6)
  const Cb = new Map(); for (const g of C) Cb.set(key(cls(g)), cls(g));
  const els = [...Cb.values()];
  const a = cls(t1); const ap = []; { let x = [...Array(12).keys()]; for (let i = 0; i < 6; i++) { ap.push(x); x = mul(a, x); } }
  const inv = (f) => { const r = []; f.forEach((v, i) => (r[v] = i)); return r; };
  const conj = new Set(); for (const c of els) for (const x of ap) conj.add(key(mul(mul(c, x), inv(c))));
  const isSix = (f) => { let x = 0, c = 0; do { x = f[x]; c++; } while (x !== 0 && c < 7); return c === 6; };
  // candidate s: images of elements of C of order divisible by 6 acting as 6-cycle on note classes
  const badS = els.filter((s) => isSix(s) && !conj.has(key(s)));
  found++; sizes[S.size + '/' + els.length] = (sizes[S.size + '/' + els.length] || 0) + 1;
  if (badS.length) { bad++; console.log('BAD', JSON.stringify(A), S.size, els.length, badS.length); }
}
console.log({ n, found, bad, sizes });
