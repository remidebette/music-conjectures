const { autGroup } = require(process.argv[2]);
const n = +process.argv[3], N = +process.argv[4]; let seed = +(process.argv[5] || 7);
const rnd = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const fac = []; { let m = n; for (let d = 2; d <= m; d++) while (m % d === 0) { fac.push(d); m /= d; } }
const p = Math.max(...fac); const divs = []; for (let d = 2; d < n; d++) if (n % d === 0) divs.push(d);
const U = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) U.push(u);
const stats = {}; const seen = new Set();
for (let t = 0; t < N; t++) {
  // two-level structure: modulus d; each class mod d empty, full, or a random subset (prob)
  const d = divs[Math.floor(rnd() * divs.length)]; const pf = rnd(), pe = rnd() * (1 - pf);
  const A = [];
  for (let c = 0; c < d; c++) { const r = rnd(); if (r < pf) { for (let x = c; x < n; x += d) A.push(x); } else if (r < pf + pe) { } else { for (let x = c; x < n; x += d) if (rnd() < 0.5) A.push(x); } }
  if (A.length < 3 || A.length > n / 2) continue; A.sort((a, b) => a - b);
  const key = A.join(); if (seen.has(key)) continue; seen.add(key);
  const AS = new Set(A);
  let mult = 0; for (const u of U) { const uA = A.map((x) => (u * x) % n); let ok = false; for (let s = 0; s < n && !ok; s++) ok = uA.every((x) => AS.has((x + s) % n)); if (ok) mult++; }
  let order; try { ({ order } = autGroup(n, A)); } catch (e) { stats.budget = (stats.budget || 0) + 1; continue; }
  const aff = BigInt(n * mult); const caseB = order % BigInt(p * p) === 0n;
  const k = (caseB ? 'B' : 'A') + (order > aff ? '+nonaffine' : ''); stats[k] = (stats[k] || 0) + 1;
  if (!caseB && order > aff) console.log('case A non-affine d=' + d, JSON.stringify(A), String(order), String(aff));
}
console.log(n, stats);
