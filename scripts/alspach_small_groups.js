// Eight neighbours in small commutative groups that are not cyclic: writes the lists that the
// kernel checks.
//
// `MusicConjectures/Paths/GroupSquares.lean` says what a list is. A group is a product of note
// clocks ZMod m1 x ... x ZMod mr, each of a size that is a power of a prime; its elements are
// numbered in mixed radix, the first factor first. The script goes through the choices of four
// steps p < q < r < s that come before their opposites, in the order of `todo`. A choice that an
// automorphism of the list takes to a smaller weight needs nothing, nor does one inside a subgroup
// of prime index. Each other choice gets squares, found by a random search and checked again here
// by code that shares nothing with the search (`walks`); where the search finds no squares, a
// wider search gives the four walks themselves.
//
// Usage, from the root of the repository:
//   node scripts/alspach_small_groups.js FIRST LAST        writes the files for the groups of
//                                                          FIRST to LAST elements; if FIRST is
//                                                          at most 4, also the file of cases
//   node scripts/alspach_small_groups.js FIRST LAST count  only counts the choices
//   node scripts/alspach_small_groups.js 4 LAST cases      only writes the file of cases
'use strict'
const fs = require('fs')
const FOLDER = 'MusicConjectures/Paths/GroupLists'
const LIMIT = 128 // automorphisms kept: a subgroup of at most this size

// the groups of n elements that are not cyclic, as powers of primes in the order of their sizes
function groups(n) {
  const out = [], pp = []
  for (let q = 2; q <= n; q++) { let p = 2; while (q % p) p++; let x = q; while (x % p === 0) x /= p; if (x === 1) pp.push([q, p]) }
  const rec = (rem, from, acc) => {
    if (rem === 1) { if (new Set(acc.map(x => x[1])).size < acc.length) out.push(acc.map(x => x[0])); return }
    for (let i = from; i < pp.length; i++) if (rem % pp[i][0] === 0) rec(rem / pp[i][0], i, acc.concat([pp[i]]))
  }
  rec(n, 0, [])
  return out
}

class Group {
  constructor(mod) {
    this.mod = mod; this.r = mod.length; this.N = mod.reduce((a, b) => a * b, 1)
    const N = this.N
    this.dec = v => { const x = []; for (let i = this.r - 1; i >= 0; i--) { x[i] = v % mod[i]; v = (v - x[i]) / mod[i] } return x }
    this.enc = x => x.reduce((v, a, i) => v * mod[i] + a, 0)
    this.add = Array.from({ length: N }, () => new Uint8Array(N))
    const D = Array.from({ length: N }, (_, v) => this.dec(v))
    for (let a = 0; a < N; a++) for (let b = 0; b < N; b++) this.add[a][b] = this.enc(D[a].map((x, i) => (x + D[b][i]) % mod[i]))
    this.neg = D.map(x => this.enc(x.map((a, i) => (mod[i] - a) % mod[i])))
    this.order = D.map((_, v) => { let z = v, o = 1; while (z !== 0) { z = this.add[z][v]; o++ } return o })
    this.D = D
  }
  times(k, v) { let z = 0; for (let i = 0; i < k; i++) z = this.add[z][v]; return z }
  span(gens) {
    const seen = new Uint8Array(this.N); seen[0] = 1; const todo = [0]
    while (todo.length) { const x = todo.pop(); for (const g of gens) { const w = this.add[x][g]; if (!seen[w]) { seen[w] = 1; todo.push(w) } } }
    return seen
  }
  size(gens) { return this.span(gens).reduce((a, b) => a + b, 0) }
  // automorphisms, by the images of the unit vectors; `visit` returns false to stop
  automorphisms(visit) {
    const { N, r, mod } = this
    const rec = (i, imgs, sz) => {
      if (i === r) {
        const f = new Uint8Array(N)
        for (let v = 0; v < N; v++) { let z = 0; this.D[v].forEach((c, k) => { z = this.add[z][this.times(c, imgs[k])] }); f[v] = z }
        return visit(f)
      }
      for (let g = 0; g < N; g++) if (this.order[g] === mod[i]) {
        const sz2 = this.size(imgs.concat([g]))
        if (sz2 === sz * mod[i] && rec(i + 1, imgs.concat([g]), sz2) === false) return false
      }
    }
    rec(0, [], 1)
  }
  // a subgroup of the automorphisms, of at most LIMIT elements
  someAutomorphisms() {
    const key = f => Array.from(f).join(',')
    const id = Uint8Array.from({ length: this.N }, (_, v) => v)
    let A = new Map([[key(id), id]]), tried = 0
    const closure = (base, f) => {
      const C = new Map(base), gens = [...base.values(), f], todo = [f]
      C.set(key(f), f)
      while (todo.length) {
        const x = todo.pop()
        for (const g of gens) for (const y of [x.map(v => g[v]), g.map(v => x[v])]) {
          const k = key(y)
          if (!C.has(k)) { if (C.size >= LIMIT) return null; C.set(k, y); todo.push(y) }
        }
      }
      return C
    }
    this.automorphisms(f => {
      if (!A.has(key(f))) { const C = closure(A, f); if (C) A = C }
      return ++tried < 3000 && A.size < LIMIT
    })
    return [...A.values()]
  }
  // the subgroups of prime index, as sorted lists
  parts() {
    const { N, r, mod } = this, out = new Map()
    for (let p = 2; p <= N; p++) {
      if (N % p || [2, 3, 5, 7].some(q => q < p && p % q === 0)) continue
      const rec = (i, a) => {
        if (i === r) {
          if (a.every(x => x === 0)) return
          const S = []; for (let v = 0; v < N; v++) if (this.D[v].reduce((t, x, k) => t + x * a[k], 0) % p === 0) S.push(v)
          out.set(S.join(','), S); return
        }
        for (let x = 0; x < (mod[i] % p === 0 ? p : 1); x++) rec(i + 1, a.concat([x]))
      }
      rec(0, [])
    }
    return [...out.values()]
  }
}

// the choices that need squares for the last step s, in the order of `todo`
function needs(g, A, B, lows, s) {
  const out = [], mem = B.map(S => { const m = new Uint8Array(g.N); S.forEach(v => { m[v] = 1 }); return m })
  const nm = v => Math.min(v, g.neg[v])
  let count = 0
  for (const r of lows) if (r < s) for (const q of lows) if (q < r) for (const p of lows) if (p < q) {
    count++
    let small = false
    for (const f of A) {
      const t = [nm(f[p]), nm(f[q]), nm(f[r]), nm(f[s])].sort((a, b) => b - a)
      if (t[0] < s || (t[0] === s && (t[1] < r || (t[1] === r && (t[2] < q || (t[2] === q && t[3] < p)))))) { small = true; break }
    }
    if (small || mem.some(m => m[p] && m[q] && m[r] && m[s])) continue
    out.push([p, q, r, s])
  }
  return [out, count]
}

/* The search: random squares, kept if they do not raise the number of tours. */
function search(g, t, tries, seed) {
  const n = g.N, to = t.map(x => g.add.map(row => row[x]))
  let state = (BigInt(seed) * 0x9E3779B97F4A7C15n ^ 88172645463325252n) & 0xFFFFFFFFFFFFFFFFn
  let s0 = Number(state & 0xFFFFFFFFn) | 1, s1 = Number(state >> 32n) | 2
  const pick = m => { let x = s0; const y = s1; s0 = y; x ^= x << 23; x ^= x >>> 17; x ^= y ^ (y >>> 26); s1 = x; return ((x + y) >>> 0) % m }
  const nb = [0, 1, 2, 3].map(() => [new Int16Array(n), new Int16Array(n)])
  const used = [0, 1, 2, 3].map(() => new Uint8Array(n)), seen = new Int32Array(n)
  let mark = 0
  const tours = c => {
    let count = 0; mark++
    for (let v = 0; v < n; v++) {
      if (seen[v] === mark) continue
      let prev = nb[c][1][v], u = v; count++
      while (seen[u] !== mark) { const w = nb[c][0][u] === prev ? nb[c][1][u] : nb[c][0][u]; seen[u] = mark; prev = u; u = w }
    }
    return count
  }
  const change = (c, v, prev, next) => { if (nb[c][0][v] === prev) nb[c][0][v] = next; else nb[c][1][v] = next }
  const swap = (i, j, x, y, z, w) => {
    change(i, x, y, -2); change(i, y, x, -3); change(i, z, w, -2); change(i, w, z, -3)
    change(j, x, z, -2); change(j, z, x, -3); change(j, y, w, -2); change(j, w, y, -3)
    change(i, x, -2, z); change(i, z, -2, x); change(i, y, -3, w); change(i, w, -3, y)
    change(j, x, -2, y); change(j, y, -2, x); change(j, z, -3, w); change(j, w, -3, z)
  }
  let best = null
  for (let tr = 0; tr < tries && (!best || tr < 200); tr++) {
    const c = [0, 0, 0, 0], cur = []; let total = 0
    for (let k = 0; k < 4; k++) {
      for (let v = 0; v < n; v++) { nb[k][0][v] = to[k][v]; nb[k][1][to[k][v]] = v; used[k][v] = 0 }
      total += c[k] = tours(k)
    }
    for (let it = 0; it < 60 * n && total > 4; it++) {
      const x = pick(n), i = pick(4); let j = pick(3); if (j >= i) j++
      const y = to[i][x], z = to[j][x], w = to[j][y]
      if (used[i][x] || used[i][z] || used[j][x] || used[j][y]) continue
      swap(i, j, x, y, z, w)
      const ci = tours(i), cj = tours(j), sum = total - c[i] - c[j] + ci + cj
      if (sum < total || (sum === total && pick(4) === 0)) {
        total = sum; c[i] = ci; c[j] = cj
        used[i][x] = used[i][z] = used[j][x] = used[j][y] = 1
        cur.push([x, i, j])
      } else swap(i, j, x, z, y, w)
    }
    if (total === 4 && cur.length < 64 && (!best || cur.length < best.length)) best = cur
  }
  return best
}

/* The check, which shares nothing with the search: the four walks as lists of moves from 0. */
function colours(g, t, squares) {
  const n = g.N, col = new Map()
  for (let v = 0; v < n; v++) for (let i = 0; i < 4; i++) col.set(v * 4 + i, i)
  for (const [v, i, j] of squares) {
    for (const [e, old, nw] of [[v * 4 + i, i, j], [g.add[v][t[j]] * 4 + i, i, j], [v * 4 + j, j, i], [g.add[v][t[i]] * 4 + j, j, i]]) {
      if (col.get(e) !== old) return null
      col.set(e, nw)
    }
  }
  return col
}

// the four walks of a colouring of the edges (4 v + i for the edge from v by the step i)
function walks(g, t, col) {
  const n = g.N
  if (!col) return null
  const result = []
  for (let c = 0; c < 4; c++) {
    let v = 0, last = -1, moves = []; const seen = new Set()
    while (!seen.has(v)) {
      seen.add(v)
      let k = 0, w = 0, e = 0
      for (; k < 8; k++) {
        w = g.add[v][k < 4 ? t[k] : g.neg[t[k - 4]]]
        e = (k < 4 ? v : w) * 4 + k % 4
        if (col.get(e) === c && e !== last) break
      }
      if (k === 8) return null
      moves.push(k); v = w; last = e
    }
    if (v !== 0 || seen.size !== n) return null
    result.push(moves)
  }
  return result
}

function number(g, t, squares) {
  const w = walks(g, t, colours(g, t, squares))
  if (!w || squares.length >= 64) throw new Error('bad squares for ' + g.mod + ' ' + t)
  let h = 0n
  for (const [v, a, b] of squares.slice().reverse()) h = h * 2048n + BigInt(16 * v + 4 * a + b)
  for (const m of w.slice().reverse()) h = h * 8n + BigInt(m[0])
  return 2n * (h * 64n + BigInt(squares.length)) + 1n
}

/* A wider search, for the choices where squares fail: the two colours are exchanged along any
closed walk whose edges have these colours in turn. Returns the colours of the edges. */
function searchWalks(g, t, tries, seed) {
  const n = g.N
  let s = (seed >>> 0) || 1
  const pick = m => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0; return s % m }
  const to = t.map(x => g.add.map(row => row[x])), from = t.map(x => g.add.map(row => row[g.neg[x]]))
  const col = new Int8Array(4 * n), seen = new Int32Array(n); let mark = 0
  const eid = (v, k) => k < 4 ? v * 4 + k : from[k - 4][v] * 4 + (k - 4)
  const oth = (v, k) => k < 4 ? to[k][v] : from[k - 4][v]
  const tours = c => {
    let count = 0; mark++
    for (let v0 = 0; v0 < n; v0++) {
      if (seen[v0] === mark) continue
      count++
      let v = v0, last = -1
      while (seen[v] !== mark) {
        seen[v] = mark
        let k = 0; for (; k < 8; k++) { const e = eid(v, k); if (col[e] === c && e !== last) break }
        last = eid(v, k); v = oth(v, k)
      }
    }
    return count
  }
  for (let tr = 0; tr < tries; tr++) {
    for (let e = 0; e < 4 * n; e++) col[e] = e % 4
    const c = [0, 1, 2, 3].map(tours); let total = c[0] + c[1] + c[2] + c[3]
    for (let it = 0; it < 400 * n && total > 4; it++) {
      const i = pick(4); let j = pick(3); if (j >= i) j++
      const x = pick(n); let v = x; const path = []; let ok = false
      for (let step = 0; step < 8; step++) {
        const want = step % 2 ? j : i, cand = []
        for (let k = 0; k < 8; k++) { const e = eid(v, k); if (col[e] === want && !path.includes(e)) cand.push(k) }
        if (!cand.length) break
        const k = cand[pick(cand.length)]; path.push(eid(v, k)); v = oth(v, k)
        if (step % 2 && v === x && step >= 3) { ok = true; break }
      }
      if (!ok) continue
      path.forEach((e, q) => { col[e] = q % 2 ? i : j })
      const ci = tours(i), cj = tours(j), sum = total - c[i] - c[j] + ci + cj
      if (sum < total || (sum === total && pick(3) === 0)) { total = sum; c[i] = ci; c[j] = cj } else path.forEach((e, q) => { col[e] = q % 2 ? j : i })
    }
    if (total === 4) return new Map(Array.from(col).map((x, e) => [e, x]))
  }
  return null
}

function numberOfWalks(g, t, col) {
  const w = walks(g, t, col)
  if (!w) throw new Error('bad walks for ' + g.mod + ' ' + t)
  let h = 0n
  for (const m of w.slice().reverse()) for (const d of m.slice().reverse()) h = h * 8n + BigInt(d)
  return 2n * h
}

const table = f => { let h = 0n; for (let v = f.length - 1; v >= 0; v--) h = h * 128n + BigInt(f[v]); return '0x' + h.toString(16) }

function wrap(words, first, indent) {
  if (!words.length || words[0] === '') return first + ']'
  const lines = []; let line = first
  for (const w of words) {
    if (line.length + w.length + 1 > 99) { lines.push(line); line = indent + w } else line = line === first && first.endsWith('[') ? line + w : line + ' ' + w
  }
  lines.push(line)
  return lines.join('\n')
}

function typeOf(mod) { return mod.map(m => 'ZMod ' + m).join(' × ') }

function addOf(mod) { // the function `add` and the coding, as Lean text
  if (mod.length === 2) return [`addPair ${mod[0]} ${mod[1]}`, `coding_pair ${mod[0]} ${mod[1]}`]
  const [a, c] = addOf(mod.slice(1)), n = mod.slice(1).reduce((x, y) => x * y, 1)
  const inner = a.startsWith('fun') ? '(' + a + ')' : a
  return [`fun x y => (x / ${n} + y / ${n}) % ${mod[0]} * ${n} + (${inner}) (x % ${n}) (y % ${n})`,
    `((coding_zmod ${mod[0]}).prod (${c}))`]
}

function study(mod, countOnly) {
  const g = new Group(mod), plain = mod[mod.length - 1] <= 2 // every element is its own opposite
  const A = plain ? [] : g.someAutomorphisms(), B = plain ? [] : g.parts()
  const lows = []; for (let v = 0; v < g.N; v++) if (v < g.neg[v]) lows.push(v)
  const lists = new Map(); let cases = 0, all = 0
  for (const s of lows) { const [L, c] = needs(g, A, B, lows, s); all += c; if (c) lists.set(s, L); cases += L.length }
  console.log(mod.join('x'), 'automorphisms', A.length, 'subgroups', B.length, 'choices', all, 'with squares', cases)
  if (countOnly) return null
  let squares = 0, direct = 0
  const out = new Map()
  for (const [s, L] of lists) {
    out.set(s, L.map((t, k) => {
      const found = search(g, t, 2000, 1 + k + 7919 * s)
      if (found) { squares += found.length; return number(g, t, found) }
      for (let round = 0; round < 50; round++) {
        const col = searchWalks(g, t, 200, 1 + k + 7919 * s + 104729 * round)
        if (col) { direct++; return numberOfWalks(g, t, col) }
      }
      throw new Error('nothing found for ' + mod + ' ' + t)
    }))
  }
  console.log('  squares', squares, 'choices with the walks themselves', direct)
  return { g, A, B, lists: out }
}

const PART = 350 // lists in one file: about 40 seconds of kernel

const head = (imports, title, section) => `module

${imports.map(m => 'public import MusicConjectures.Paths.' + m).join('\n')}

/-!
# ${title}

Written by \`scripts/alspach_small_groups.js\`; do not edit by hand. The kernel checks each list
(\`GroupSquares.lean\`).
-/

${section}

namespace GroupSquares

open LayerStages
`

function write(mod, { g, A, B, lists }) {
  const name = mod.join('_'), file = 'Group' + mod.join('x'), type = typeOf(mod), N = g.N
  const [add, coding] = addOf(mod)
  const total = [...lists.values()].reduce((a, L) => a + L.length, 0), split = total > PART
  const p = split ? '' : 'private '
  const tables = ['\n' + wrap(add.split(' '), `${p}abbrev add${name} : ℕ → ℕ → ℕ :=\n `, '    ') + '\n',
    `\n${p}def ng${name} : ℕ :=\n  ${table(g.neg)}\n`,
    '\n' + wrap(A.map((f, i) => table(f) + (i + 1 < A.length ? ',' : ']')), `${p}def auts${name} : List ℕ := [`, '  ') + '\n',
    '\n' + wrap(B.map((S, i) => '[' + S.join(', ') + ']' + (i + 1 < B.length ? ',' : ']')).join(' ').split(' '),
      `${p}def parts${name} : List (List ℕ) := [`, '  ') + '\n']
  const args = `${N} add${name} ng${name} auts${name} parts${name}`
  const ss = [], pieces = [[]]; let inPiece = 0
  for (const [s, hs] of lists) {
    if (!hs.length) continue
    if (inPiece && inPiece + hs.length > PART) { pieces.push([]); inPiece = 0 }
    inPiece += hs.length
    ss.push(s)
    const names = [], o = pieces[pieces.length - 1]
    for (let k = 0; k * 100 < hs.length; k++) {
      const part = hs.slice(100 * k, 100 * k + 100)
      names.push(`l${name}_${s}_${k}`)
      o.push('\n' + wrap(part.map((h, i) => '0x' + h.toString(16) + (i + 1 < part.length ? ',' : ']')),
        `private def ${names[k]} : List ℕ := [`, '  ') + '\n')
    }
    o.push(`\n${p}theorem c${name}_${s} : Checked ${args} ${s} :=\n  ⟨${names.join(' ++ ')}, by decide +kernel⟩\n`)
  }
  let proof = '(List.forall_mem_nil _)'
  for (const s of ss.slice().reverse()) proof = `(List.forall_mem_cons.2 ⟨c${name}_${s}, ${proof}⟩)`
  const last = `\n/-- **Eight neighbours in \`${type}\`.** -/\ntheorem settlesEight_${name} : SettlesEight (${type}) :=\n` +
    `  settlesEight_of (ng := ng${name}) (G := [${mod.map((_, i) => mod.slice(i + 1).reduce((x, y) => x * y, 1)).join(', ')}])\n` +
    `    (A := auts${name}) (B := parts${name})\n` +
    `    ⟨${coding}, by simp [place], by decide, by decide +kernel⟩\n` +
    `    (by decide +kernel) (by decide +kernel) (by decide +kernel)\n` +
    '    ' + wrap((`(checked_of (L := [${ss.join(', ')}]) ` + proof).split(' '), '', '      ').trimStart() +
    '\n      (by decide +kernel))\n'
  const end = '\nend GroupSquares\n'
  fs.mkdirSync(FOLDER, { recursive: true })
  const put = (nm, text) => fs.writeFileSync(`${FOLDER}/${nm}.lean`, text)
  if (!split) {
    put(file, head(['GroupSquares'], `Lists of squares for the group \`${type}\``, 'public section') +
      tables.join('') + pieces[0].join('') + last + end)
    return
  }
  put(file + 'T', head(['GroupSquares'], `The tables of the group \`${type}\``, '@[expose] public section') + tables.join('') + end)
  pieces.forEach((o, k) => put(file + 'P' + (k + 1), head(['GroupLists.' + file + 'T'],
    `Lists of squares for the group \`${type}\`, part ${k + 1} of ${pieces.length}`, 'public section') + o.join('') + end))
  put(file, head(pieces.map((_, k) => 'GroupLists.' + file + 'P' + (k + 1)),
    `Eight neighbours in the group \`${type}\``, 'public section') + last + end)
}

/* The file of cases: each product of note clocks of at most `bound` elements, in the order of the
sizes of its factors, each a power of a prime. */
function cases(bound, done) {
  const names = 'abcdef', o = [head(done.map(m => 'GroupLists.Group' + m.join('x')).concat(['GroupProducts']),
    `Eight neighbours in the products of note clocks of at most ${bound} elements`, 'public section')]
  for (let k = 2; 2 ** k <= bound; k++) {
    const v = names.slice(0, k).split(''), prod = v.reduceRight((t, x) => t ? `${x} * ${t.length > 1 ? '(' + t + ')' : t}` : x, '')
    const type = v.map(x => 'ZMod ' + x).join(' × ')
    const hyps = ['(h2 : 2 ≤ a)'].concat(v.slice(1).map((x, i) => `(h${v[i]}${x} : ${v[i]} ≤ ${x})`))
      .concat(v.map(x => `(p${x} : OnePrime ${x})`)).concat([`(le\u00a0:\u00a0${prod.replace(/ /g, '\u00a0')}\u00a0≤\u00a0${bound})\u00a0:`])
    o.push('\n' + wrap(hyps, `theorem settlesEight_prod${k} {${v.join(' ')} : ℕ}`, '    ').replace(/\u00a0/g, ' ') + `\n    SettlesEight (${type}) := by\n`)
    const top = []
    for (let i = 0; i < k; i++) { // the factor i is at most `b`: 2 ^ i * (b + 1) ^ (k - i) > bound
      let b = 2; while (2 ** i * (b + 1) ** (k - i) <= bound) b++
      top.push(b)
      const term = v.map((x, j) => `(show ${j < i ? 2 : b + 1} ≤ ${x} by omega)`)
        .reduceRight((t, x) => t ? `(Nat.mul_le_mul ${x} ${t})` : x, '')
      o.push(`  have t${v[i]} : ${v[i]} ≤ ${b} := by\n    by_contra h\n` +
        wrap(term.replace(/ by omega/g, '\u00a0by\u00a0omega').split(' '), '    have :=', '      ').replace(/\u00a0/g, ' ') + '\n    omega\n')
    }
    // the cases that the tactics will meet, and the answer to each
    const isPP = q => { let p = 2; while (q % p) p++; while (q % p === 0) q /= p; return q === 1 }
    const gcd = (x, y) => y ? gcd(y, x % y) : x
    const key = m => m.join('_'), known = new Set(done.map(key)), used = new Set()
    const answer = m => {
      if (m.reduce((x, y) => x * y, 1) > bound) return 'exact absurd le (by decide)'
      const bad = m.findIndex(q => !isPP(q))
      if (bad >= 0) return `exact absurd p${v[bad]} (by decide +kernel)`
      if (known.has(key(m))) return `exact settlesEight_${key(m)}`
      if (m.some((x, i) => m.some((y, j) => i < j && gcd(x, y) > 1))) throw new Error('no file for ' + m)
      return `exact settlesEight_prod_of_coprime${k === 2 ? '' : '₃'} ${m.map(() => '(by decide)').join(' ')}`
    }
    const walk = m => {
      if (m.length === k) { used.add(answer(m)); return }
      for (let x = m.length ? m[m.length - 1] : 2; x <= top[m.length]; x++) walk(m.concat([x]))
    }
    walk([])
    if (k > 3 && [...used].some(a => a.includes('coprime'))) throw new Error('a cyclic product of ' + k)
    const fixed = v.filter((x, i) => top[i] === 2), free = v.filter((x, i) => top[i] > 2)
    for (const x of fixed) o.push(`  obtain rfl : ${x} = 2 := by omega\n`)
    const order = a => a.includes('absurd le') ? 0 : a.includes('absurd') ? 3 : a.includes('coprime') ? 2 : 1
    const alts = [...used].sort((x, y) => order(x) - order(y))
    if (!free.length) o.push('  ' + alts[0] + '\n')
    else {
      const tactic = free.map(x => 'interval_cases\u00a0' + x).join(' <;> ') + (alts.length > 1 ? ' <;> first' : ' <;>')
      o.push(wrap(tactic.split(' '), ' ', '    ').replace(/\u00a0/g, ' ') + '\n' +
        alts.map(a => (alts.length > 1 ? '    | ' : '    ') + a + '\n').join(''))
    }
  }
  o.push('\nend GroupSquares\n')
  fs.writeFileSync(`${FOLDER}/Cases.lean`, o.join(''))
}

function main() {
  const [first, last, mode] = process.argv.slice(2), done = []
  for (let n = +first; n <= +last; n++) for (const mod of groups(n)) {
    done.push(mod)
    if (mode === 'cases') continue
    const res = study(mod, mode === 'count')
    if (res) write(mod, res)
  }
  if (mode !== 'count' && +first <= 4) cases(+last, done)
}

main()
