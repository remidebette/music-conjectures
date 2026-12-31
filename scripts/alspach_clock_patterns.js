// Patterns for eight neighbours on note clocks of 101 to 1 440 notes.
//
//   node scripts/alspach_clock_patterns.js choices   the choices of numbers of classes that no theorem
//                                                    of MiddleTable.lean settles     (some seconds)
//   node scripts/alspach_clock_patterns.js notes     for each choice, a number m of notes on which
//                                                    patterns serve all its steps    (some minutes)
//   node scripts/alspach_clock_patterns.js patterns  the patterns, short             (some minutes)
//   node scripts/alspach_clock_patterns.js check     counts and tests with separate code
//   node scripts/alspach_clock_patterns.js write     the Lean files in ClockPatterns/
//
// Each stage reads what the one before wrote in out/clock-patterns/. Nothing here has to be trusted:
// the Lean kernel checks the lists. A step is a number below n / 2; its number of classes is its
// greatest common divisor with n. A pattern is a way to give one of four colours to the edges on m
// notes, so that each colour is one closed walk through all m notes, and so that the walk, repeated,
// goes through all n notes (ClockPatterns.lean).
'use strict'
const fs = require('fs')
const path = require('path')
const { Worker, isMainThread, parentPort } = require('worker_threads')

const OUT = path.join(__dirname, '..', 'out', 'clock-patterns')
const LEAN = path.join(__dirname, '..', 'MusicConjectures', 'Paths', 'ClockPatterns')
const FIRST = 101
const LAST = 1440
const THREADS = Math.max(1, require('os').cpus().length - 8)

const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a }
const mod = (x, n) => ((x % n) + n) % n
const low = (x, n) => { x = mod(x, n); return Math.min(x, n - x) }
const phi = n => { let k = 0; for (let i = 1; i <= n; i++) if (gcd(i, n) === 1) k++; return k }

// ---------------------------------------------------------------- the theorems (TourTable.lean)
const div = (x, y) => (y ? Math.floor(x / y) : 0)
const rem = (x, y) => (y ? x % y : x)
const sub = (a, b) => Math.max(a - b, 0)

function carry(N, M, m, r, s, t) {
  const w = m === 1 ? 2 * s : s
  return (r <= 2 || (3 * w + 29) * M <= N) && (r % 2 === 1 || (4 * w + 9) * M + 4 * t <= N) &&
    (m <= 2 || (6 * s + 24 * r + 29) * m <= N) && (m % 2 === 1 || (8 * s + 24 * r + 9) * m + 4 * t <= N)
}
function pair(N, a, b, c, d) {
  if (gcd(a, b) !== 1) return false
  const M = gcd(c, d), p = gcd(M, a), q = gcd(M, b)
  return carry(N, M, p, div(M, p), a, c) || carry(N, M, q, div(M, q), a, c)
}
const gaps = (x, M) => {
  const k = Math.min(sub(M, 3), div(sub(x, 8), 3))
  return sub(k, (sub(M, k) + 1) % 2)
}
const rounds = (N, x, M, g) => g >= 1 && g + 3 <= M && (M - g) % 2 === 1 && 3 * g + 8 <= x &&
  ((6 * x + 17) * M <= N + 18 * g * M || ((x - 3 * g) % 2 === 1 && (6 * x + 11) * M <= N + 18 * g * M))
const short = (N, x, M) => x >= 25 && M >= 5 && 29 * M <= N && (M >= 13 || 65 * M <= N)
function lone(N, x, y, z, w) {
  const M = gcd(y, gcd(z, w)), odd = x % 2 === 1, oddM = M % 2 === 1
  if (!odd && y % 2 && z % 2 && w % 2) return false
  const off = [y, z, w].filter(k => rem(k, x) >= 1).length
  if (29 * M <= N && x >= 2 &&
    (x + 3 <= M || (oddM && x + 1 <= M) || (x >= 14 && x + 27 <= 3 * M))) return true
  if (rounds(N, x, M, gaps(x, M)) || (off === 3 && short(N, x, M))) return true
  if (odd) {
    return (oddM && M >= 3 && x >= 3 && (6 * x + 11) * M <= N && (2 * x + 27) * M <= N) ||
      (!oddM && M >= 4 && x >= 11 && 6 * x * M <= N) ||
      (!oddM && M >= 4 && x >= 5 && 6 * x * M <= N && 41 * M <= N && off >= 2)
  }
  return (oddM && M >= 5 && x >= 4 && (6 * x + 5) * M <= N && (2 * x + 25) * M <= N) ||
    (oddM && M >= 3 && x >= 4 && (6 * x + 17) * M <= N)
}
const fillsLong = (N, a, b, c, d) => gcd(c, d) === b && a >= 3 && b >= 2 && 5 * a * b <= N &&
  (b === 2 || (3 * a + 26) * b <= N)
const filled = (N, x, p, q, e) => gcd(p, q) === e && p % x >= 1 && q % x >= 1 && (2 * e) % x >= 1 &&
  ((e >= 5 && 65 * e <= N) || (e >= 11 && 29 * e <= N)) &&
  (x >= 25 || (x % 2 === 0 && x >= 16 && p === e && q === e) ||
    ((2 * p) % x >= 1 && (2 * q) % x >= 1 && (x >= 20 || (x >= 17 && gcd(p, x) !== gcd(q, x)))))
const twins = (a, b, c, d) => a === b && a >= 3 && (2 * c) % a >= 1 && (2 * d) % a >= 1
const half = (N, c, b, a, d) => b === 2 * c && c >= 9 && 10 * c <= N && (2 * a) % c >= 1 &&
  (2 * d) % c >= 1
const settled = (N, a, b, c, d) =>
  pair(N, a, b, c, d) || pair(N, a, c, b, d) || pair(N, a, d, b, c) || pair(N, b, c, a, d) ||
  pair(N, b, d, a, c) || pair(N, c, d, a, b) || lone(N, a, b, c, d) || lone(N, b, a, c, d) ||
  lone(N, c, a, b, d) || lone(N, d, a, b, c) || fillsLong(N, a, b, c, d) || filled(N, a, b, c, d) ||
  filled(N, b, a, c, d) || (d % 2 === 0 && b === c && a % b === 0 && d + 1 <= b && 29 * b <= N) ||
  twins(a, b, c, d) || twins(b, c, a, d) || twins(c, d, a, b) || half(N, c, b, a, d) ||
  half(N, c, a, b, d)
const far = (N, a, b, c, d) => a >= 45 && div(N, a) + 17 <= a &&
  [b, c, d].every(x => (2 * x) % a >= 1) &&
  (a !== 4 * gcd(b, a) || (gcd(b, a) !== gcd(c, a) && gcd(b, a) !== gcd(d, a))) &&
  (a !== 4 * gcd(c, a) || gcd(c, a) !== gcd(d, a))

// ------------------------------------------------------- the theorems of MiddleTable.lean (`more`)
const labelsKept = g => Math.min(g, 8 + (g % 2))
function enough(m, d) {
  if ((m === 3 && d >= 7) || (m === 4 && d >= 24) || d >= 54) return true
  if ((m === 5 || m === 7 || m >= 8) && 3 * m <= d + 2) return true
  let t = 0
  for (let g = 1; g <= m; g++) if (m % g === 0) t = Math.max(t, labelsKept(g))
  return m >= 5 && t <= 9 && 4 * t + 9 <= d && m + 2 * t <= d + 1
}
function more(N, a, b, c, d) {
  const off = x => x % a !== 0, M = gcd(b, gcd(c, d)), e = gcd(c, d), m = N / a
  const [gb, gc, gd] = [b, c, d].map(x => gcd(x, a)), cd2 = off(2 * c) && off(2 * d)
  const k = Math.round(Math.log2(b / a))
  return (b % a === 0 && 4 * b + N <= (a + 2) * a && cd2) || fillsLong(N, a, b, c, d) ||
    (off(2 * b) && cd2 && gb !== gc && gb !== gd &&
      (gc !== gd || (a >= 26 && 3 * a <= N && a !== 4 * gc)) && enough(m, a)) ||
    (a === 3 && M !== 1 && 19 * M <= N) || (M >= 2 && N <= 28 * M && a + 2 <= 3 * M) ||
    (4 * a <= N && gb === 1 && gc === 1 && gd === 1 && enough(m, a)) ||
    (b === 2 * a && a >= 9 && 10 * a <= N && cd2) ||
    (a >= 3 && a % 2 === 1 && b >= 2 && e === 2 * b && off(c) && off(d) && 6 * a * b <= N &&
      (b === 2 || (3 * a + 26) * b <= N)) ||
    (a >= 3 && a % 2 === 1 && e >= 2 && b === 2 * e && c !== e && d !== e && off(c) && off(d) &&
      6 * a * e <= N && (e === 2 || (3 * a + 26) * e <= N)) ||
    (a >= 3 && k >= 1 && b === 2 ** k * a && cd2 &&
      ((c + d) % 2 === 1 || (a % 2 === 1 && c % 2 === 1 && d % 2 === 1)))
}
function orders(N, a, b, c, d) {
  const g = (a, b, c, d) => more(N, a, b, c, d) || more(N, a, c, b, d) || more(N, a, d, b, c)
  return g(a, b, c, d) || g(b, a, c, d) || g(c, a, b, d) || g(d, a, b, c)
}
function choices() {
  const left = []
  for (let n = FIRST; n <= LAST; n++) {
    const D = []
    for (let k = 2; 3 * k <= n; k++) if (n % k === 0) D.push(k)
    for (const a of D) for (const b of D) if (b <= a) for (const c of D) if (c <= b) for (const d of D) {
      if (d <= c && gcd(gcd(a, b), gcd(c, d)) === 1 && !settled(n, a, b, c, d) &&
        !far(n, a, b, c, d) && !orders(n, a, b, c, d)) left.push([n, a, b, c, d])
    }
  }
  return left
}

// The steps with these numbers of classes, up to multiplication by a unit. The first is a divisor.
function stepsOf(n, q) {
  const [d, c, b, a] = [...q].sort((x, y) => x - y), by = {}
  for (let x = 1; 2 * x < n; x++) (by[gcd(x, n)] = by[gcd(x, n)] || []).push(x)
  const U = []
  for (let u = 1; u < n; u++) if (gcd(u, n) === 1 && low(u * d, n) === d) U.push(u)
  const seen = new Set(), out = []
  for (const x of by[c]) for (const y of by[b]) for (const z of by[a]) {
    if (new Set([x, y, z, d]).size < 4 || (c === b && x > y) || (b === a && y > z)) continue
    if (seen.has([x, y, z].join())) continue
    for (const u of U) {
      seen.add([x, y, z].map(w => low(u * w, n)).sort((s, t) => gcd(s, n) - gcd(t, n) || s - t).join())
    }
    out.push([d, x, y, z])
  }
  return out
}

// ------------------------------------------------------------------------------- colours on m notes
let seed = 1
const random = k => {
  seed = (Math.imul(seed, 1103515245) + 12345) >>> 0
  return Math.floor(((seed >>> 1) / 2147483648) * k)
}
// The edge of the step number i from the note v has the number 4 v + i. The moves 4 to 7 go back.
class Colours {
  constructor(m, r, col) {
    this.m = m
    this.r = r
    this.col = Uint8Array.from(col)
    this.moves = [...r, ...r.map(x => (m - x) % m)]
    this.seen = new Uint8Array(m)
    this.info = [0, 1, 2, 3].map(c => this.cycles(c))
  }
  edge(v, d) { return d < 4 ? 4 * v + d : 4 * ((v + this.moves[d]) % this.m) + d - 4 }
  next(c, v, from) {
    for (let d = 0; d < 8; d++) if (d !== from && this.col[this.edge(v, d)] === c) return d
    throw new Error('no edge of this colour')
  }
  // the number of cycles k of a colour; if it is one, how often it uses each step, less its opposite
  cycles(c) {
    const { m, moves, seen } = this
    seen.fill(0)
    let k = 0, count
    for (let v = 0; v < m; v++) {
      if (seen[v]) continue
      k++
      count = [0, 0, 0, 0, 0, 0, 0, 0]
      let x = v, d = this.next(c, v, -1)
      do { seen[x] = 1; count[d]++; x = (x + moves[d]) % m; d = this.next(c, x, d ^ 4) } while (x !== v)
    }
    return { k, net: k === 1 ? [0, 1, 2, 3].map(i => count[i] - count[i + 4]) : null }
  }
  total() { return this.info.reduce((s, x) => s + x.k, 0) }
  // the square x, i, j can be used if its opposite sides have one colour each, and two in all
  square(x, i, j) {
    const { m, r, col } = this
    const a = 4 * x + i, b = 4 * ((x + r[j]) % m) + i, p = 4 * x + j, q = 4 * ((x + r[i]) % m) + j
    if (col[a] !== col[b] || col[p] !== col[q] || col[a] === col[p] || a === b || p === q) return null
    return [a, b, p, q]
  }
  flip(E) {
    const c = this.col[E[0]], d = this.col[E[2]]
    this.col[E[0]] = this.col[E[1]] = d
    this.col[E[2]] = this.col[E[3]] = c
    return [c, d]
  }
  nets() {
    return this.info.map(({ net }) => {
      const S = net.reduce((s, x, i) => s + x * this.r[i], 0)
      if (S % this.m) throw new Error('the walk is not closed')
      return [S / this.m, ...net]
    })
  }
}
const plain = m => Array.from({ length: 4 * m }, (_, i) => i % 4)
// a requirement [K, e]: on n = m K notes the steps are r_i + m e_i
const meets = (nets, [K, e]) => K === 1 ||
  nets.every(([J, ...N]) => gcd(mod(J + N.reduce((s, x, i) => s + x * e[i], 0), K), K) === 1)

// Four walks on m notes for the steps s on n notes, by exchanges along closed trails of two colours.
function solve(n, m, s, tries, start) {
  seed = start
  const p = n / m, moves = [...s.map(x => x % m), ...s.map(x => (m - (x % m)) % m)]
  const shift = [...s, ...s.map(x => -x)], col = Uint8Array.from(plain(m)), seen = new Uint8Array(m)
  const edge = (v, d) => (d < 4 ? 4 * v + d : 4 * ((v + moves[d]) % m) + d - 4)
  const next = (c, v, from) => {
    for (let d = 0; d < 8; d++) if (d !== from && col[edge(v, d)] === c) return d
    throw new Error('no edge of this colour')
  }
  const cycles = c => {
    let k = 0, last = 0
    seen.fill(0)
    for (let v = 0; v < m; v++) {
      if (seen[v]) continue
      k++
      let x = v, d = next(c, v, -1), S = 0
      do { seen[x] = 1; S += shift[d]; x = (x + moves[d]) % m; d = next(c, x, d ^ 4) } while (x !== v)
      last = S
    }
    return k > 1 ? k : gcd(mod(last, n) / m, p) === 1 ? 1 : 1.5
  }
  const C = [0, 1, 2, 3].map(cycles)
  for (let T = 0; T < tries; T++) {
    if (C.every(x => x === 1)) {
      return [0, 1, 2, 3].map(c => {
        const W = []
        let x = 0, d = next(c, 0, -1)
        for (let k = 0; k < m; k++) { W.push(d); x = (x + moves[d]) % m; d = next(c, x, d ^ 4) }
        return W
      })
    }
    const a = random(4)
    let b = random(3)
    if (b >= a) b++
    if (C[a] === 1 && C[b] === 1 && random(4)) continue
    const v = random(m), E = [], used = new Set()
    let x = v, closed = false
    for (let L = 0; L < 6 && !closed; L++) {
      for (const c of [a, b]) {
        const ds = []
        for (let d = 0; d < 8; d++) if (col[edge(x, d)] === c && !used.has(edge(x, d))) ds.push(d)
        if (!ds.length) { L = 9; break }
        const d = ds[random(ds.length)], e = edge(x, d)
        used.add(e)
        E.push(e)
        x = (x + moves[d]) % m
      }
      if (L < 9 && x === v) closed = true
    }
    if (!closed) continue
    for (const e of E) col[e] = col[e] === a ? b : a
    const A = cycles(a), B = cycles(b), diff = A + B - C[a] - C[b]
    if (diff <= 0 || random(1000) < (diff < 1 ? 60 : diff < 2 ? 15 : 0)) { C[a] = A; C[b] = B }
    else for (const e of E) col[e] = col[e] === a ? b : a
  }
  return null
}

// ------------------------------------------------------------------------------------ stage `notes`
// Do patterns on m notes serve all these sets of steps? `ways`: the steps in the order of the key.
const netOf = W => W.map(w => [0, 1, 2, 3].map(i =>
  w.filter(d => d === i).length - w.filter(d => d === i + 4).length))
const served = (n, m, ways, N) => ways.some(w => N.every(r => {
  const S = mod(r.reduce((s, x, i) => s + x * w[i], 0), n)
  return S % m === 0 && gcd(S / m, n / m) === 1
}))
function tryNotes(m, jobs) {
  return jobs.map(([q, sets]) => [q, sets.every(([n, s], i) => {
    for (let k = 1; k <= 4; k++) if (solve(n, m, s, m < 100 ? 3000 : 6000, k * 7919 + m + i)) return true
    return false
  })])
}
function coverNotes(m, jobs) {
  return jobs.map(([, list]) => {
    const dead = []
    let rest = list, sd = 1
    while (rest.length) {
      const [n, id, ways] = rest[0]
      let best = null
      for (let k = 0; k < 12; k++) {
        const W = solve(n, m, ways[0], m < 100 ? 4000 : 8000, sd++ * 7919 + m)
        if (!W) { if (k >= 8 && !best) break; continue }
        const N = netOf(W), left = rest.filter(x => !served(x[0], m, x[2], N))
        if (!best || left.length < best.length) best = left
        if (!best.length || rest.length < 3) break
      }
      if (!best) { dead.push(id); rest = rest.slice(1) } else rest = best
    }
    return dead
  })
}
// all ways (unit, order, signs) that give the least key
function leastKeys(m, U, s) {
  let best = null, ways = []
  for (const u of U) {
    const r = s.map((x, i) => {
      const y = (u * x) % m, l = Math.min(y, m - y)
      return [l, i, l === y ? 1 : -1]
    })
    r.sort((a, b) => a[0] - b[0] || a[1] - b[1])
    let c = best ? 0 : -1
    for (let i = 0; best && i < 4 && !c; i++) c = r[i][0] - best[i]
    if (c < 0) { best = r.map(x => x[0]); ways = [r] } else if (c === 0 && ways.length < 8) ways.push(r)
  }
  return [best.join(), ways]
}

// --------------------------------------------------------------------------------- stage `patterns`
// A base: squares of three steps, from the plain colours, that leave three cycles in three colours.
function base(m, t, start, tries) {
  seed = start
  const r = [...t, 0]
  let best = null
  for (let R = 0; R < tries; R++) {
    const st = new Colours(m, r, plain(m)), used = []
    const total = () => st.info[0].k + st.info[1].k + st.info[2].k
    let mine = null
    for (let T = 0; T < 200 + 6 * m; T++) {
      const C = total()
      if (!mine || C < mine[0]) mine = [C, used.slice(), st.col.slice()]
      if (C <= 3) break
      let E = null, x, i, j
      for (let z = 0; z < 60 && !E; z++) {
        x = random(m); i = random(3); j = random(3)
        if (i > j) E = st.square(x, i, j)
      }
      if (!E) break
      const [c, d] = st.flip(E), ic = st.info[c], id = st.info[d]
      st.info[c] = st.cycles(c)
      st.info[d] = st.cycles(d)
      const C2 = total()
      if (C2 < C || (C2 === C && random(100) < 8) || (C2 > C && random(100) < 1)) used.push([x, i, j, c, d])
      else { st.flip(E); st.info[c] = ic; st.info[d] = id }
    }
    if (!best || mine[0] < best[0] || (mine[0] === best[0] && mine[1].length < best[1].length)) best = mine
  }
  return best
}
// Few squares from a base to a pattern that meets some of the requirements, as many as possible.
function search(m, r, col, reqs, start, tries, cap) {
  seed = start
  let best = null
  for (let R = 0; R < tries; R++) {
    const st = new Colours(m, r, col), used = []
    for (let T = 0; T < cap; T++) {
      const C = st.total()
      if (C === 4) {
        const nets = st.nets(), n = reqs.filter(q => meets(nets, q)).length
        if (n) {
          if (!best || n > best.n || (n === best.n && used.length < best.sq.length)) {
            best = { sq: used.slice(), nets, n }
          }
          break
        }
      }
      if (used.length > 40) break
      let E = null, x, i, j
      for (let z = 0; z < 60 && !E; z++) {
        x = random(m); i = random(4); j = random(4)
        if (i > j) E = st.square(x, i, j)
      }
      if (!E) break
      const [c, d] = st.flip(E), ic = st.info[c], id = st.info[d]
      st.info[c] = st.cycles(c)
      st.info[d] = st.cycles(d)
      const C2 = st.total()
      if (C2 < C || (C2 === C && random(100) < (C === 4 ? 50 : 12)) ||
        (C2 > C && random(100) < (C === 4 ? 20 : 2))) used.push([x, i, j, c, d])
      else { st.flip(E); st.info[c] = ic; st.info[d] = id }
    }
  }
  return best
}
// The patterns for the three steps `t` and each fourth step, with its requirements.
function patternsFor(m, t, fourth) {
  const bases = [], own = [], out = []
  const getBase = i => bases[i] || (bases[i] = base(m, t, 1000 * i + 7 + m, 6))
  for (const [d, all] of fourth) {
    const r = [...t, d], P = []
    let reqs = all, s = 1
    while (reqs.length) {
      let b = null
      for (let i = 0; i < 8 && !b; i++) {
        const f = search(m, r, getBase(i)[2], reqs, s++ * 101 + d, i ? 12 : 16, 60 + 3 * Math.min(m, 300))
        if (f) b = { ...f, base: i }
      }
      for (const o of own) {
        if (b) break
        if (o.r.join() !== r.join()) continue
        const f = search(m, r, o.col, reqs, s++ * 103 + d, 10, 60)
        if (f) b = { ...f, base: 100 + o.i }
      }
      if (!b) { // a base of its own, by longer trails
        const [K, e] = reqs[0], S = r.map((x, i) => x + m * e[i])
        let bb = null
        for (let k = 1; k <= 40; k++) {
          const W = solve(m * K, m, S, m < 100 ? 4000 : 8000, k * 7919 + m)
          if (!W) continue
          const col = new Uint8Array(4 * m)
          W.forEach((w, c) => {
            let x = 0
            for (const D of w) {
              if (D < 4) { col[4 * x + D] = c; x = (x + r[D]) % m }
              else { x = (x - r[D - 4] + m) % m; col[4 * x + D - 4] = c }
            }
          })
          const nets = new Colours(m, r, col).nets(), n = reqs.filter(q => meets(nets, q)).length
          if (!bb || n > bb.n) bb = { nets, n, col }
          if (k > 12) break
        }
        if (!bb) return { t, fail: [d, reqs[0]] }
        b = { sq: [], nets: bb.nets, n: bb.n, base: 100 + own.length }
        own.push({ i: own.length, r, col: bb.col })
      }
      P.push(b)
      reqs = reqs.filter(q => !meets(b.nets, q))
    }
    out.push([d, P])
  }
  const lists = {}
  bases.forEach((b, i) => { if (b) lists[i] = b[1] })
  own.forEach(o => { lists[100 + o.i] = Array.from(o.col).join('') })
  return { t, out, bases: lists }
}
// The least key with the step of the fewest classes last; its unit and its order.
function lastKey(m, U, t) {
  const h = t.map(x => gcd(x, m)), least = Math.min(...h)
  let best = null
  for (let o = 0; o < 4; o++) {
    if (h[o] !== least) continue
    for (const u of U) {
      const r = [0, 1, 2, 3].filter(i => i !== o).map(i => [low(u * t[i], m), i])
        .sort((a, b) => a[0] - b[0] || a[1] - b[1])
      const k = [...r.map(x => x[0]), low(u * t[o], m)]
      let c = best ? 0 : -1
      for (let i = 0; best && i < 4 && !c; i++) c = k[i] - best.k[i]
      if (c < 0) best = { k, u, ord: [...r.map(x => x[1]), o] }
    }
  }
  return best
}

// ----------------------------------------------------------------------------------------- workers
if (!isMainThread) {
  parentPort.on('message', ({ kind, m, jobs }) => {
    if (kind === 'try') parentPort.postMessage(tryNotes(m, jobs))
    if (kind === 'cover') parentPort.postMessage(coverNotes(m, jobs))
    if (kind === 'patterns') parentPort.postMessage(jobs.map(([t, fourth]) => patternsFor(m, t, fourth)))
  })
}
let workers = []
const send = (w, msg) => new Promise((resolve, reject) => {
  w.removeAllListeners('message')
  w.removeAllListeners('error')
  w.once('message', resolve)
  w.once('error', reject)
  w.postMessage(msg)
})
// the results come in the order of the jobs, so that the output does not depend on the timing
async function pool(kind, m, jobs) {
  if (!workers.length) workers = Array.from({ length: THREADS }, () => new Worker(__filename))
  const res = Array(jobs.length)
  let i = 0
  await Promise.all(workers.map(async w => {
    while (i < jobs.length) {
      const j = i++
      const [x] = await send(w, { kind, m, jobs: [jobs[j]] })
      res[j] = x
    }
  }))
  return res
}
const units = m => Array.from({ length: m }, (_, u) => u).filter(u => gcd(u, m) === 1)
const read = f => JSON.parse(fs.readFileSync(path.join(OUT, f), 'utf8'))
const save = (f, x) => fs.writeFileSync(path.join(OUT, f), JSON.stringify(x))

async function notes() {
  const Q = read('choices.json').map(([n, ...q]) => ({ n, q, sets: stepsOf(n, q), m: 0 }))
  let left = Q.length
  for (let m = 2; m <= LAST && left; m++) {
    const C = Q.filter(x => !x.m && x.n % m === 0 && x.q.every(y => y % m))
    if (!C.length) continue
    // twelve sets of steps of each choice, then all of them
    const tried = await pool('try', m, C.map(x => {
      const k = x.sets.length, l = []
      for (let i = 0; i < 12 && i < k; i++) l.push([x.n, x.sets[k <= 12 ? i : Math.floor((i * k) / 12)]])
      return [Q.indexOf(x), l]
    }))
    const A = tried.filter(x => x[1]).map(x => Q[x[0]]), groups = new Map(), U = units(m), keys = new Map()
    if (!A.length) continue
    for (const x of A) {
      for (const s of x.sets) {
        const r = s.map(y => y % m)
        if (!keys.has(r.join())) keys.set(r.join(), leastKeys(m, U, r))
        const [k, ways] = keys.get(r.join())
        if (!groups.has(k)) groups.set(k, [])
        groups.get(k).push([x.n, Q.indexOf(x), ways.map(w => w.map(([, j, sign]) => mod(sign * s[j], x.n)))])
      }
    }
    const dead = new Set((await pool('cover', m, [...groups])).flat())
    for (const x of A) if (!dead.has(Q.indexOf(x))) { x.m = m; left-- }
    console.log(`${m} notes: ${A.length - dead.size} choices, ${left} left`)
  }
  if (left) throw new Error(`${left} choices without patterns`)
  save('notes.json', Q.map(x => [x.m, x.n, ...x.q]))
}

async function patterns() {
  const by = {}, all = []
  for (const [m, ...q] of read('notes.json')) (by[m] = by[m] || []).push(q)
  for (const m of Object.keys(by).map(Number)) {
    const U = units(m).filter(u => 2 * u <= m), cache = new Map(), keys = new Map(), primes = new Set()
    for (let [n] of by[m]) for (let p = 2; n > 1; p++) while (n % p === 0) { primes.add(p); n /= p }
    for (const [n, a, b, c, d] of by[m]) {
      const X = {}
      for (let x = 1; 2 * x < n; x++) (X[gcd(x, n)] = X[gcd(x, n)] || []).push(x)
      for (const x of X[a]) for (const y of X[b]) if (a !== b || x < y) for (const z of X[c]) {
        if ((b === c && y >= z) || x === d || y === d || z === d) continue
        const s = [x, y, z, d], t = [low(x, m), low(y, m), low(z, m), d % m], ck = t.join()
        if (!cache.has(ck)) {
          const w = lastKey(m, U, t)
          w.V = w.u // the unit, now for each n
          while ([...primes].some(p => w.V % p === 0)) w.V += m
          cache.set(ck, w)
        }
        const w = cache.get(ck), key = w.k.join()
        if (!keys.has(key)) keys.set(key, new Map())
        if (n === m) { keys.get(key).set('1', [1, [0, 0, 0, 0]]); continue }
        const e = w.ord.map((i, j) => {
          let v = (w.V * s[i]) % n
          if (v % m !== w.k[j]) v = n - v
          if (v % m !== w.k[j]) throw new Error('the unit does not give the key')
          return (v - w.k[j]) / m
        })
        keys.get(key).set(`${n / m}:${e}`, [n / m, e])
      }
    }
    const jobs = new Map()
    for (const [k, R] of keys) {
      const [a, b, c, d] = k.split(',').map(Number), t = [a, b, c]
      if (!jobs.has(t.join())) jobs.set(t.join(), [t, []])
      jobs.get(t.join())[1].push([d, [...R.values()]])
    }
    const bases = [], pats = [], place = {}
    for (const o of await pool('patterns', m, [...jobs.values()])) {
      if (o.fail) throw new Error(`no pattern on ${m} notes for ${o.t}, ${JSON.stringify(o.fail)}`)
      const at = {}
      for (const [d, P] of o.out) {
        place[[...o.t, d].join()] = [pats.length, P.length]
        for (const p of P) {
          if (!(p.base in at)) { at[p.base] = bases.length; bases.push(o.bases[p.base]) }
          pats.push({ r: [...o.t, d], b: at[p.base], sq: p.sq })
        }
      }
    }
    const tup = [...cache].map(([ck, w]) => {
      const t = ck.split(',').map(Number), [p, c] = place[w.k.join()]
      return { t: [t[0], t[1], t[2], low(t[3], m)], V: w.V, ord: w.ord, p, c }
    })
    all.push({ m, quads: by[m], bases, pats, tup })
    console.log(`${m} notes: ${by[m].length} choices, ${pats.length} patterns, ${tup.length} entries`)
  }
  save('patterns.json', all)
}

// ------------------------------------------------------------------------------------ stage `check`
// Each choice has one m, and for steps drawn at random the entry gives four Hamilton cycles on all n
// notes. This goes through the n notes and uses neither units of n nor nets.
function check() {
  const all = read('patterns.json'), known = new Set(read('choices.json').map(q => q.join()))
  const got = all.flatMap(d => d.quads.map(q => q.join()))
  if (got.length !== known.size || got.some(q => !known.has(q))) throw new Error('the choices differ')
  let tested = 0, count = 0
  seed = 1
  for (const { m, quads, bases, pats, tup } of all) {
    count += pats.length
    const entry = new Map(tup.map(e => [e.t.join(), e]))
    const colour = ({ r, b, sq }) => {
      const own = typeof bases[b] === 'string', col = own ? [...bases[b]].map(Number) : plain(m)
      for (const [x, i, j, c, e] of [...(own ? [] : bases[b]), ...sq]) {
        col[4 * x + i] = col[4 * ((x + r[j]) % m) + i] = e
        col[4 * x + j] = col[4 * ((x + r[i]) % m) + j] = c
      }
      return col
    }
    for (const [n, a, b, c, d] of quads) {
      const X = g => Array.from({ length: Math.floor((n - 1) / 2) }, (_, i) => i + 1).filter(x => gcd(x, n) === g)
      const D = [X(a), X(b), X(c)]
      for (let k = 0; k < 20; k++) {
        const s = D.map(l => l[random(l.length)])
        if (new Set([...s, d]).size < 4) continue
        // two steps with the same number of classes are in the order of their size
        s.sort((x, y) => gcd(y, n) - gcd(x, n) || x - y).push(d)
        const { V, ord, p, c: many } = entry.get(s.map(x => low(x, m)).join())
        const ok = pats.slice(p, p + many).some(P => {
          const step = ord.map((i, j) => { const v = (V * s[i]) % n; return v % m === P.r[j] ? v : n - v })
          if (step.some((v, j) => v % m !== P.r[j])) return false
          const col = colour(P), used = new Set()
          const walks = [0, 1, 2, 3].every(c => { // one closed walk of length n
            const met = new Set()
            let x = 0, from = -1
            do {
              met.add(x)
              let next = -1
              for (let i = 0; i < 4 && next < 0; i++) {
                if (from !== i + 4 && col[4 * (x % m) + i] === c) next = i
                else if (from !== i && col[4 * (mod(x - step[i], n) % m) + i] === c) next = i + 4
              }
              const y = mod(x + (next < 4 ? step[next] : -step[next - 4]), n)
              used.add(`${Math.min(x, y)},${Math.max(x, y)}`)
              x = y
              from = next
            } while (!met.has(x))
            return x === 0 && met.size === n
          })
          return walks && used.size === 4 * n
        })
        if (!ok) throw new Error(`no four cycles on ${n} notes for ${s}`)
        tested++
      }
    }
  }
  console.log(`${got.length} choices, ${count} patterns; ${tested} sets of steps tested on all notes`)
}

// ------------------------------------------------------------------------------------ stage `write`
const big = BigInt
const bits = x => x.toString(2).length
const code = q => [q[1], q[2], q[3], q[4], q[0]].reduceRight((s, x) => s * 1441n + big(x), 0n)
function encode({ m, quads, bases, pats, tup }) {
  const net = quads.some(q => q[0] !== m)
  const flip = (col, r, [x, i, j, c, d]) => {
    const E = [4 * x + i, 4 * ((x + r[j]) % m) + i], F = [4 * x + j, 4 * ((x + r[i]) % m) + j]
    if (E.some(e => col[e] !== c) || F.some(e => col[e] !== d)) throw new Error('a square does not fit')
    for (const e of E) col[e] = d
    for (const e of F) col[e] = c
  }
  const squares = L => L.reduceRight((Q, [x, i, j, c, d]) =>
    Q * big(256 * m) + big(x * 256 + 64 * i + 16 * j + 4 * c + d), 0n)
  const at = (col, r, v) => { // the two moves of each colour at the note v
    const o = [[], [], [], []]
    for (let i = 0; i < 4; i++) {
      o[col[4 * v + i]].push(i)
      o[col[4 * mod(v - r[i], m) + i]].push(i + 4)
    }
    return o
  }
  const steps = {}
  for (const p of pats) if (!(p.b in steps)) steps[p.b] = p.r
  const B = bases.map((b, k) => {
    if (typeof b !== 'string') return 2n * (big(b.length) + 128n * squares(b))
    const col = [...b].map(Number)
    let X = 0n
    for (let v = 0; v < m; v++) {
      at(col, steps[k], v).forEach(([d, e], c) => { X |= big(d ^ e) << big(12 * v + 3 * c) })
    }
    return 2n * X + 1n
  })
  const H = [], R = []
  for (const { r, b, sq } of pats) {
    const own = typeof bases[b] === 'string', col = own ? [...bases[b]].map(Number) : plain(m)
    if (!own) for (const s of bases[b]) flip(col, r, s)
    for (const s of sq) flip(col, r, s)
    const o = at(col, r, 0), first = o.reduce((s, x, c) => s + (x[0] << (3 * c)), 0)
    if (b >= 256 || sq.length >= 64) throw new Error('too many bases or squares')
    H.push(big(first) + (big(b) << 12n) + (big(sq.length) << 20n) + (squares(sq) << 26n))
    let q = 0n
    for (let c = 0; net && c < 4; c++) {
      const count = [0, 0, 0, 0, 0, 0, 0, 0]
      let x = 0, d = o[c][0]
      for (let k = 0; k < m; k++) {
        count[d]++
        x = mod(x + (d < 4 ? r[d] : -r[d - 4]), m)
        const a = at(col, r, x)[c]
        d = a[0] === (d ^ 4) ? a[1] : a[0]
      }
      for (let i = 0; i < 4; i++) q += big(count[i] - count[i + 4] + m) * big(2 * m + 1) ** big(4 * c + i)
    }
    R.push(r.reduce((s, x, i) => s + big(x) * big(m) ** big(i), 0n) + big(m) ** 4n * q)
  }
  const width = L => L.reduce((w, x) => Math.max(w, bits(x)), 0)
  const join = (L, w) => L.reduceRight((s, x) => (s << big(w)) + x, 0n)
  const T = tup.map(({ t, V, ord, p, c }) => {
    const key = t.reduce((s, x, i) => s + (big(x) << big(10 * i)), 0n)
    if (c >= 256 || p >= 8192) throw new Error('too many patterns')
    const o = ord.reduce((s, x, i) => s + x * 4 ** i, 0)
    return [key, key + ((big(c) + (big(p) << 8n) + (big(o) << 21n) + (big(V) << 29n)) << 40n)]
  }).sort((x, y) => (x[0] < y[0] ? 1 : -1)).map(x => x[1])
  const w = width(R), w2 = width(T)
  let f = 0
  while (2 ** f < T.length) f++
  return { m, net, B, H, R: join(R, w), w, E: join(T, w2), w2, f, Q: quads.map(code) }
}
const literal = x => (x > 99n ? '0x' + x.toString(16) : x.toString())
function list(L, indent = '  ') { // on lines of at most 100 characters, but for longer numbers
  const out = []
  let cur = indent
  L.forEach((x, i) => {
    const t = literal(x) + (i < L.length - 1 ? ',' : ']')
    if (cur.length + t.length + 1 > 100 && cur.trim()) { out.push(cur.trimEnd()); cur = indent }
    cur += t + ' '
  })
  out.push(cur.trimEnd())
  return '[\n' + out.join('\n')
}
function chunks(L, weight, cap) {
  const out = [[]]
  let s = 0
  for (const x of L) {
    if (out[out.length - 1].length && s + weight(x) > cap) { out.push([]); s = 0 }
    out[out.length - 1].push(x)
    s += weight(x)
  }
  return out
}
const phis = {}
const triples = q => { // about the number of sets of steps of a choice
  const n = Number(q / 1441n ** 4n)
  return Math.floor([1n, 1441n, 1441n ** 2n].reduce((s, k) => {
    const g = Number((q / k) % 1441n)
    return s * (phis[n / g] = phis[n / g] || phi(n / g))
  }, 1) / 8)
}
function leanOf(d) {
  const { m } = d, out = [], names = [], cs = []
  out.push(`private def l${m} : Lists :=\n  ⟨${d.net}, ${m}, ${d.H.length},\n    0x${d.R.toString(16)},\n` +
    `    ${d.w},\n    0x${d.E.toString(16)},\n    ${d.w2}, ${d.f}⟩\n\nprivate def b${m} : List ℕ := ${list(d.B)}\n`)
  let p = 0
  for (const h of chunks(d.H, () => m, 80000)) {
    out.push(`private theorem p${m}_${p} : l${m}.Part ${p} ${p + h.length} :=\n` +
      `  Lists.part (B := b${m}) (H := ${list(h, '    ')})\n    (by decide +kernel)\n`)
    names.push(`p${m}_${p}`)
    p += h.length
  }
  let sound = names[0]
  if (names.length > 1) {
    out.push(`private theorem p${m} : l${m}.Part 0 ${p} :=\n  ${names.join('\n    |>.trans ')}\n`)
    sound = `p${m}`
  }
  chunks(d.Q, triples, 25000).forEach((q, i, all) => {
    const nm = `choices${m}` + (all.length > 1 ? `_${i}` : '')
    cs.push([nm, q])
    out.push(`theorem covered${nm.slice(7)} : ∀ q ∈ ${nm}, CoveredCode q :=\n` +
      `  Lists.Part.covered (L := l${m}) ${sound} (by decide +kernel)\n`)
  })
  return [out.join('\n'), cs]
}
function write() {
  // about a minute of the kernel in each file
  const cost = d => d.H.length * d.m * 0.2e-3 + d.Q.reduce((s, q) => s + triples(q), 0) * 0.7e-3
  const files = chunks(read('patterns.json').map(encode), cost, 60), all = []
  fs.mkdirSync(LEAN, { recursive: true })
  for (const F of files) {
    const a = F[0].m, b = F[F.length - 1].m
    let t = 'module\n\npublic import MusicConjectures.Paths.ClockPatterns\n' +
      'public import MusicConjectures.Paths.ClockPatterns.Choices\n\n/-!\n' +
      `# Patterns on ${a === b ? a : `${a} to ${b}`} notes\n\n` +
      'Written by `scripts/alspach_clock_patterns.js`; do not edit by hand. The kernel checks each pattern,\n' +
      'and which steps it serves (`ClockPatterns.lean`).\n-/\n\npublic section\n\nnamespace ClockPatterns\n\n' +
      'set_option maxRecDepth 100000\n\n'
    for (const d of F) { const [x, cs] = leanOf(d); t += x + '\n'; all.push(...cs) }
    fs.writeFileSync(path.join(LEAN, `Notes${a}${a === b ? '' : `To${b}`}.lean`), t + 'end ClockPatterns\n')
  }
  let t = 'module\n\npublic import MusicConjectures.Paths.ClockPatterns\n\n/-!\n' +
    '# The choices of steps that need a pattern\n\n' +
    'Written by `scripts/alspach_clock_patterns.js`; do not edit by hand. A choice is a number of notes,\n' +
    'from 101 to 1 440, and four numbers of classes, for which no theorem of `MiddleTable.lean` applies.\n' +
    'It is written in base 1 441. `choices9` are the choices settled by patterns on 9 notes, and so on.\n-/\n\n' +
    '@[expose] public section\n\nnamespace ClockPatterns\n\n'
  for (const [n, q] of all) t += `def ${n} : List ℕ := ${list(q)}\n\n`
  t += '/-- All these choices. -/\ndef choices : List ℕ :=\n  '
  const lines = []
  let line = ''
  all.forEach(([n], i) => {
    const w = n + (i < all.length - 1 ? ' ++' : '')
    if (line.length + w.length + 3 > 98) { lines.push(line.trimEnd()); line = '' }
    line += w + ' '
  })
  lines.push(line.trimEnd())
  fs.writeFileSync(path.join(LEAN, 'Choices.lean'), t + lines.join('\n  ') + '\n\nend ClockPatterns\n')
}

async function main() {
  const stage = process.argv[2]
  fs.mkdirSync(OUT, { recursive: true })
  if (stage === 'choices') { const q = choices(); save('choices.json', q); console.log(`${q.length} choices`) }
  else if (stage === 'notes') await notes()
  else if (stage === 'patterns') await patterns()
  else if (stage === 'check') check()
  else if (stage === 'write') write()
  else console.log('stages: choices, notes, patterns, check, write')
  for (const w of workers) w.terminate()
}
if (isMainThread) main()
