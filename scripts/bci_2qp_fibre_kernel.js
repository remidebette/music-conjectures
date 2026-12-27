// Claim R: if the group G of the web of A is larger than its affine part, then for some prime r | n
// the kernel K_r (automorphisms keeping every class mod n/r of notes and of blocks) is larger than
// the r translations by multiples of n/r.
const { autGroup } = require(process.argv[2]);
const n = +process.argv[3], N = +process.argv[4]; let seed = +(process.argv[5] || 3);
const rnd = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648);
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
const primes = []; { let m = n; for (let d = 2; d <= m; d++) if (m % d === 0) { primes.push(d); while (m % d === 0) m /= d; } }
const divs = []; for (let d = 2; d < n; d++) if (n % d === 0) divs.push(d);
const U = []; for (let u = 1; u < n; u++) if (gcd(u, n) === 1) U.push(u);
const seen = new Set(); const st = { affineOnly: 0, nonAffine: 0, nonAffineWithBigKernel: 0, counter: 0, budget: 0 };
for (let t = 0; t < N; t++) {
  const d = divs[Math.floor(rnd() * divs.length)]; const pf = rnd(), pe = rnd() * (1 - pf); const A = [];
  for (let c = 0; c < d; c++) { const r = rnd(); if (r < pf) { for (let x = c; x < n; x += d) A.push(x); } else if (r < pf + pe) { } else { for (let x = c; x < n; x += d) if (rnd() < 0.5) A.push(x); } }
  if (A.length < 3 || A.length > n / 2) continue; A.sort((a, b) => a - b); if (seen.has(A.join())) continue; seen.add(A.join());
  const AS = new Set(A); let mult = 0; for (const u of U) { const uA = A.map((x) => (u * x) % n); let ok = false; for (let s = 0; s < n && !ok; s++) ok = uA.every((x) => AS.has((x + s) % n)); if (ok) mult++; }
  try {
    const G = autGroup(n, A); if (G.order <= BigInt(n * mult)) { st.affineOnly++; continue; }
    st.nonAffine++;
    const big = primes.filter((r) => { const m = n / r; const K = autGroup(n, A, (x) => (x < n ? x % m : m + ((x - n) % m))); if (K.order > BigInt(r)) { const sq = K.order % BigInt(r * r) === 0n; st['K' + r + (sq ? ' r2' : ' no r2')] = (st['K' + r + (sq ? ' r2' : ' no r2')] || 0) + 1; return true; } return false; });
    // structural: split classes mod n/r in a coset of a proper subgroup of Z_{n/r}
    const coset = primes.filter((r) => { const m = n / r; const cnt = new Array(m).fill(0); for (const a of A) cnt[a % m]++; const sp = []; for (let c = 0; c < m; c++) if (cnt[c] > 0 && cnt[c] < r) sp.push(c); if (sp.length === 0) return true; let g = 0; for (const c of sp) g = gcd(g, (c - sp[0] + m) % m); g = gcd(g, m); return g > 1; });
    if (!coset.length) { st.noCoset = (st.noCoset || 0) + 1; console.log('NO COSET', JSON.stringify(A), String(G.order)); }
    if (big.length) st.nonAffineWithBigKernel++;
    const sqAny = primes.some((r) => { const m = n / r; const K = autGroup(n, A, (x) => (x < n ? x % m : m + ((x - n) % m))); return K.order % BigInt(r * r) === 0n; });
    if (!sqAny) { st.noSquare = (st.noSquare || 0) + 1; console.log('NO r^2 KERNEL', JSON.stringify(A), String(G.order)); } else { st.withSquare = (st.withSquare || 0) + 1; }
  } catch (e) { st.budget++; }
}
console.log(n, st);
