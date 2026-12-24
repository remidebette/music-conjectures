// Fuglede's question on small pulse cycles, by exact integer arithmetic (enumeration, not proof).
//
// A rhythm A in Z/n (0 in A) has the mask polynomial A(x) = sum of x^a. Everything asked here depends
// only on its size m and on its zero set D = { d | n, d > 1 : Phi_d divides A(x) }:
//   * spectral: m frequencies whose differences all have their order in D, that is a clique of m
//     vertices in the Cayley graph Cay(Z/n, {x : order(x) in D}). No clique can be larger than m
//     (orthogonal characters on A), so A is spectral exactly when the clique number is m;
//   * tile: some B with |A||B| = n whose zero set contains every d > 1 that is not in D
//     (E. M. Coven, A. Meyerowitz, J. Algebra 212 (1999) 161-174);
//   * period: t | n is a period of A exactly when D contains every d | n that does not divide t.
// Phi_d | A(x) is tested on the remainders of x^a mod Phi_d, packed in base 2b+1 into 31-bit
// integers, where b bounds every coefficient a sum of these remainders can have: the packing is
// injective, so there is no rounding and no false zero.
//
//   node scripts/fuglede_small.js --brute 2 30        every subset of Z/n for n = 2..30 (seconds each)
//   node scripts/fuglede_small.js --brute 36 36 12    the same for 36, on 12 threads
//   node scripts/fuglede_small.js --classes 72        zero sets that a spectral set which does not
//                                                     tile would need (orders with two primes)
//   node scripts/fuglede_small.js --list 12          the tiles up to translation, each with one partner
//                                                     and one spectrum, as JSON (n up to about 20)
//   node scripts/fuglede_small.js --orders 400        orders left open by the families in COVERED
'use strict'
const { Worker, isMainThread, parentPort, workerData } = require('worker_threads')

const divisors = n => { const r = []; for (let d = 1; d <= n; d++) if (n % d === 0) r.push(d); return r }
const gcd = (a, b) => b ? gcd(b, a % b) : a
const factor = n => { const f = []; for (let p = 2; n > 1; p++) { let e = 0; while (n % p === 0) { n /= p; e++ } if (e) f.push([p, e]) } return f }

// Exact division of integer polynomials (coefficients from degree 0), q monic.
function divExact(a, q) {
  a = a.slice(); const out = []
  for (let i = a.length - q.length; i >= 0; i--) {
    const c = a[i + q.length - 1]; out[i] = c
    for (let j = 0; j < q.length; j++) a[i + j] -= c * q[j]
  }
  if (a.some(x => x !== 0)) throw Error('inexact division')
  return out
}
const cycloMemo = {}
function cyclotomic(d) {
  if (cycloMemo[d]) return cycloMemo[d]
  let f = Array(d + 1).fill(0); f[0] = -1; f[d] = 1
  for (const e of divisors(d)) if (e < d) f = divExact(f, cyclotomic(e))
  return cycloMemo[d] = f
}
// weights[k][a]: k-th packed word of the remainders of x^a; words of the same d share bit[k].
function tables(n) {
  const ds = divisors(n).slice(1), weights = [], bit = []
  ds.forEach((d, i) => {
    const phi = cyclotomic(d), deg = phi.length - 1, rem = []
    let r = Array(deg).fill(0); r[0] = 1
    for (let a = 0; a < n; a++) {
      rem.push(r)
      const top = r[deg - 1], s = [0, ...r.slice(0, deg - 1)]
      r = s.map((c, j) => c - top * phi[j])
    }
    let word = Array(n).fill(0), scale = 1, limit = 0, used = false
    const flush = () => { if (used) { weights.push(word); bit.push(i) } word = Array(n).fill(0); scale = 1; limit = 0; used = false }
    for (let j = 0; j < deg; j++) {
      const b = rem.reduce((s, v) => s + Math.abs(v[j]), 0)
      if (limit + b * scale >= 2 ** 30) flush()
      for (let a = 0; a < n; a++) word[a] += rem[a][j] * scale
      limit += b * scale; scale *= 2 * b + 1; used = true
    }
    flush()
  })
  return { ds, weights, bit }
}

// Clique number of Cay(Z/n, {x : order(x) in D}), D a bitmask over ds. Branch and bound with
// greedy colouring; the graph is vertex transitive, so 0 may be taken in the clique.
function cliqueNumber(n, ds, D) {
  const adj = Array(n).fill(false)
  for (let x = 1; x < n; x++) adj[x] = !!(D >> ds.indexOf(n / gcd(n, x)) & 1)
  let best = 1
  const go = (cand, size) => {
    if (size > best) best = size
    const classes = []
    for (const v of cand) {
      let c = classes.find(k => k.every(u => !adj[Math.abs(u - v)]))
      if (!c) classes.push(c = []); c.push(v)
    }
    const order = [], col = []
    classes.forEach((c, i) => c.forEach(v => { order.push(v); col.push(i + 1) }))
    for (let i = order.length - 1; i >= 0; i--) {
      if (size + col[i] <= best) return
      go(order.slice(0, i).filter(u => adj[Math.abs(u - order[i])]), size + 1)
    }
  }
  go([...Array(n).keys()].filter(x => adj[x]), 1)
  return best
}

// Counts of the sets with 0 in A by (zero set, size), over one block of the top elements.
function enumerate(n, fixedBits, block) {
  const { ds, weights, bit } = tables(n), W = weights.length, low = n - 1 - fixedBits
  const w = new Int32Array(W * n), s = new Int32Array(W)
  for (let k = 0; k < W; k++) for (let a = 0; a < n; a++) w[a * W + k] = weights[k][a]
  let size = 1
  for (let k = 0; k < W; k++) s[k] = w[k]
  for (let j = 0; j < fixedBits; j++) if (block >> j & 1) { size++; for (let k = 0; k < W; k++) s[k] += w[(low + 1 + j) * W + k] }
  const hist = new Float64Array((n + 1) << ds.length), full = (1 << ds.length) - 1
  const bits = Int32Array.from(bit, b => 1 << b), inSet = new Uint8Array(n)
  const read = () => { let D = full; for (let k = 0; k < W; k++) if (s[k] !== 0) D &= ~bits[k]; hist[D * (n + 1) + size]++ }
  read()
  for (let i = 1, end = 2 ** low; i < end; i++) {            // Gray code on the elements 1..low
    const a = 32 - Math.clz32(i & -i), o = a * W
    let D = full
    if (inSet[a]) { inSet[a] = 0; size--; for (let k = 0; k < W; k++) if ((s[k] -= w[o + k]) !== 0) D &= ~bits[k] }
    else { inSet[a] = 1; size++; for (let k = 0; k < W; k++) if ((s[k] += w[o + k]) !== 0) D &= ~bits[k] }
    hist[D * (n + 1) + size]++
  }
  const out = []
  hist.forEach((c, i) => { if (c) out.push([Math.floor(i / (n + 1)), i % (n + 1), c]) })
  return out
}

function stabilizer(n, ds, D) {
  for (const t of divisors(n)) if (ds.every((d, i) => t % d === 0 || D >> i & 1)) return n / t
}

async function brute(n, threads) {
  const t0 = Date.now(), fixedBits = Math.max(0, Math.min(n - 1, n - 27)), blocks = 2 ** fixedBits, hist = new Map()
  const add = rows => rows.forEach(([D, m, c]) => hist.set(D * 1000 + m, (hist.get(D * 1000 + m) || 0) + c))
  if (blocks === 1) add(enumerate(n, 0, 0))
  else {
    let next = 0
    await Promise.all(Array.from({ length: Math.min(threads, blocks) }, () => new Promise((ok, bad) => {
      const wk = new Worker(__filename, { workerData: { n, fixedBits } })
      const feed = () => { if (next < blocks) wk.postMessage(next++); else { wk.terminate(); ok() } }
      wk.on('message', rows => { add(rows); feed() }); wk.on('error', bad); feed()
    })))
  }
  const ds = divisors(n).slice(1), full = (1 << ds.length) - 1, omega = new Map()
  const classes = [...hist].map(([k, c]) => ({ D: Math.floor(k / 1000), m: k % 1000, c }))
  if (classes.reduce((s, x) => s + x.c, 0) !== 2 ** (n - 1)) throw Error('sets missed')
  const r = { tiles: 0, spectral: 0, tilesUpTo: 0, spectralUpTo: 0, bySize: {} }, bad = []
  for (const { D, m, c } of classes) {
    if (!omega.has(D)) omega.set(D, cliqueNumber(n, ds, D))
    const om = omega.get(D)
    if (om > m) throw Error('more orthogonal frequencies than points')
    const spec = om === m, tile = n % m === 0 && classes.some(x => x.m === n / m && (x.D | D) === full)
    const orbits = c * stabilizer(n, ds, D) / m, total = c * n / m   // Double counting over 0 in A
    if (tile) { r.tiles += total; r.tilesUpTo += orbits; r.bySize[m] = (r.bySize[m] || 0) + orbits }
    if (spec) { r.spectral += total; r.spectralUpTo += orbits }
    if (spec !== tile) bad.push({ zeros: ds.filter((_, i) => D >> i & 1), m, spec, tile })
  }
  console.log(`n=${n}: tiles ${r.tiles} (${r.tilesUpTo} up to translation), spectral ${r.spectral} (${r.spectralUpTo}); ` +
    `${bad.length ? 'DIFFERENT ' + JSON.stringify(bad) : 'same sets'}; by size ${JSON.stringify(r.bySize)}; ${classes.length} classes, ${((Date.now() - t0) / 1000).toFixed(1)} s`)
}

// For n with at most two primes a set tiles iff it meets (T1) and (T2). List the (D, m) with
// clique number m that fail them and pass the divisibility every zero set obeys.
function candidates(n) {
  const ds = divisors(n).slice(1), pp = ds.map(d => { const f = factor(d); return f.length === 1 ? f[0][0] : 0 }), out = []
  for (let D = 0; D < 2 ** ds.length; D++) {
    let P = 1; ds.forEach((_, i) => { if (pp[i] && D >> i & 1) P *= pp[i] })
    const t2 = ds.every((a, i) => !pp[i] || !(D >> i & 1) || ds.every((b, j) => !pp[j] || !(D >> j & 1) || gcd(a, b) > 1 || D >> ds.indexOf(a * b) & 1))
    const m = cliqueNumber(n, ds, D)
    if (m % P === 0 && !(m === P && t2)) out.push({ zeros: ds.filter((_, i) => D >> i & 1), m, P, t2 })
  }
  return { total: 2 ** ds.length, out }
}

// The tiles of Z/n up to translation (least translate with 0), one partner and one spectrum each.
function list(n) {
  const { ds, weights, bit } = tables(n), full = (1 << ds.length) - 1, sets = []
  for (let b = 1; b < 2 ** n; b += 2) {
    const A = [...Array(n).keys()].filter(a => b >> a & 1); let D = full
    weights.forEach((w, k) => { if (A.reduce((s, a) => s + w[a], 0) !== 0) D &= ~(1 << bit[k]) })
    sets.push({ A, D })
  }
  const key = A => A.map(a => String(a).padStart(3, '0')).join()
  const least = A => A.map(t => A.map(a => (a - t + n) % n).sort((x, y) => x - y)).reduce((x, y) => key(x) <= key(y) ? x : y)
  const orthogonal = (L, D) => L.every((l, i) => L.slice(i + 1).every(u => D >> ds.indexOf(n / gcd(n, u - l)) & 1))
  const rows = []
  for (const { A, D } of sets) {
    if (key(least(A)) !== key(A)) continue
    const B = sets.find(x => x.A.length * A.length === n && (x.D | D) === full); if (!B) continue
    if (new Set(A.flatMap(a => B.A.map(b => (a + b) % n))).size !== n) throw Error('not a tiling')
    const L = sets.find(x => x.A.length === A.length && orthogonal(x.A, D)); if (!L) throw Error('no spectrum')
    rows.push({ rhythm: A, entries: B.A, spectrum: L.A })
  }
  return rows.sort((x, y) => x.rhythm.length - y.rhythm.length || (key(x.rhythm) < key(y.rhythm) ? -1 : 1))
}

// Families for which "spectral implies tile" is claimed (sources: notes/problems/fuglede-dim-1.md).
const COVERED = [
  ['p^a q^b', f => f.length <= 2],
  ['p^a times square-free', f => f.filter(x => x[1] > 1).length <= 1],
  ['p^2 q^2 r', f => f.length === 3 && f.map(x => x[1]).sort().join() === '1,2,2'],
  ['(pqr)^2', f => f.length === 3 && f.every(x => x[1] === 2)],
  ['p^n q^a m, p odd, p > gcd(2,m) q^(a-1) (q odd) or p > 2^a (q = 2)', f => {
    const sq = f.filter(x => x[1] > 1); if (sq.length !== 2) return false
    const even = f.some(x => x[0] === 2 && x[1] === 1)
    return [[0, 1], [1, 0]].some(([i, j]) => { const p = sq[i][0], [q, a] = sq[j]; return p > 2 && (q === 2 ? 2 ** a < p : (even ? 2 : 1) * q ** (a - 1) < p) })
  }],
]

if (!isMainThread) parentPort.on('message', b => parentPort.postMessage(enumerate(workerData.n, workerData.fixedBits, b)))
else (async () => {
  const [mode, a, b, t] = process.argv.slice(2)
  if (mode === '--brute') for (let n = +a; n <= +(b || a); n++) await brute(n, +(t || 8))
  else if (mode === '--classes') {
    const { total, out } = candidates(+a)
    console.log(`n=${a}: ${total} zero sets, ${out.length} candidates`); out.forEach(x => console.log(JSON.stringify(x)))
  } else if (mode === '--list') {
    const rows = list(+a)
    console.log(`{"pulses": ${+a}, "tiles": [\n  ${rows.map(r => JSON.stringify(r)).join(',\n  ')}\n]}`)
  } else if (mode === '--orders') {
    for (let n = 2; n <= +a; n++) if (!COVERED.some(([, ok]) => ok(factor(n)))) console.log(n, factor(n).map(x => x.join('^')).join(' * '))
  } else console.log('see the header for usage')
})()
