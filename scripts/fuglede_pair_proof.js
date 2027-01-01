// A short proof that some clauses leave no choice, by conflict-driven clause learning; the clauses and the
// learned ones that the proof does not use are dropped, and the search is repeated on what is left.
//
//   node scripts/fuglede_pair_proof.js in.json out.json [seconds]
//
// in.json: {"size": number of literals, "neg": the opposite of each literal, "clauses": [[literals that do not all hold]]}
// out.json: {"used": indices of the clauses, "steps": [[literals, [[k, i], ..., [-1, i]]]]}. In a step, the literals of the
// step being known, clause or step i says that the literal k does not hold (the step numbers follow those of `used`); the
// last entry is a contradiction. The last step has no literal. Not trusted: the Lean kernel checks the steps.
const fs = require('fs')
const [, , source, target, seconds = '50'] = process.argv
const { size, neg, clauses } = JSON.parse(fs.readFileSync(source, 'utf8'))

function random(seed) {
  return () => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648
}

// Clauses are lists of literals that do not all hold: when all but one are known, the opposite of the last follows.
function solve(input, seed, limit) {
  const rnd = random(seed + 1), end = Date.now() + limit
  const cl = input.map(c => c.slice()), proof = cl.map(() => null)
  const val = new Uint8Array(size), level = new Int32Array(size), reason = new Int32Array(size).fill(-1)
  const place = new Int32Array(size), act = new Float64Array(size), watch = Array.from({ length: size }, () => [])
  let trail = [], cuts = [], head = 0, inc = 1
  const units = []
  const add = i => {
    const c = cl[i]
    if (c.length === 1) units.push(i)
    else { watch[c[0]].push(i); watch[c[1]].push(i) }
  }
  const set = (k, r) => { val[k] = 1; level[k] = cuts.length; reason[k] = r; place[k] = trail.length; trail.push(k) }
  const propagate = () => {
    while (head < trail.length) {
      const k = trail[head++], w = watch[k]
      let n = 0
      for (let a = 0; a < w.length; a++) {
        const i = w[a], c = cl[i]
        if (c[0] === k) { c[0] = c[1]; c[1] = k }
        if (val[neg[c[0]]]) { w[n++] = i; continue }
        let b = 2
        while (b < c.length && val[c[b]]) b++
        if (b < c.length) { c[1] = c[b]; c[b] = k; watch[c[1]].push(i); continue }
        w[n++] = i
        if (val[c[0]]) { while (++a < w.length) w[n++] = w[a]; w.length = n; return i }
        set(neg[c[0]], i)
      }
      w.length = n
    }
    return -1
  }
  const back = l => {
    while (trail.length > cuts[l]) { const k = trail.pop(); val[k] = 0; reason[k] = -1 }
    cuts.length = l; head = trail.length
  }
  // the learned clause (first unique implication point), made smaller, and its chain
  const analyse = conflict => {
    const seen = new Uint8Array(size), used = [conflict], out = []
    let open = 0, at = trail.length, i = conflict, last = -1
    const visit = c => {
      for (const k of c) if (val[k] && !seen[k]) {
        seen[k] = 1; act[k] += inc; act[neg[k]] += inc / 2
        if (cuts.length && level[k] === cuts.length) open++; else out.push(k)
      }
    }
    if (cuts.length) {
      for (;;) {
        visit(cl[i])
        do last = trail[--at]; while (!seen[last] || level[last] !== cuts.length)
        if (--open === 0) break
        i = reason[last]; used.push(i)
      }
      out.push(last)
    } else visit(cl[i])
    // literals that follow from the others are dropped, with their reasons
    const memo = new Map(out.map(k => [k, true]))
    const implied = k => {
      if (memo.has(k)) return memo.get(k)
      const r = reason[k], ok = r >= 0 && cl[r].every(q => q === neg[k] || implied(q))
      memo.set(k, ok)
      return ok
    }
    const drop = k => reason[k] >= 0 && k !== last && cl[reason[k]].every(q => q === neg[k] || implied(q))
    const keep = [], extra = new Set()
    for (const k of out) !cuts.length || drop(k) ? extra.add(k) : keep.push(k)
    const kept = new Set(keep), steps = new Map(), stack = [...extra]
    for (const r of used.slice(1)) for (const q of cl[r]) if (!val[q]) steps.set(neg[q], r)
    while (stack.length) {
      const k = stack.pop()
      if (kept.has(k) || steps.has(k)) continue
      steps.set(k, reason[k])
      for (const q of cl[reason[k]]) if (q !== neg[k]) stack.push(q)
    }
    const chain = [...steps].sort((a, b) => place[a[0]] - place[b[0]]).map(([k, r]) => [neg[k], r])
    chain.push([-1, conflict])
    return [keep, chain]
  }
  for (let i = 0; i < cl.length; i++) add(i)
  let conflicts = 0, next = 100
  for (;;) {
    let bad = -1
    if (cuts.length === 0) {
      while (units.length && bad < 0) {
        const i = units.pop(), k = cl[i][0]
        if (val[k]) bad = i
        else if (!val[neg[k]]) set(neg[k], i)
      }
    }
    if (bad < 0) bad = propagate()
    if (bad >= 0) {
      if (++conflicts % 256 === 0 && Date.now() > end) return null
      inc *= 1.05
      if (inc > 1e100) { for (let k = 0; k < size; k++) act[k] *= 1e-100; inc *= 1e-100 }
      const [c, chain] = analyse(bad), zero = cuts.length === 0
      if (zero) c.length = 0
      const n = cl.length
      if (c.length > 1) {
        const top = c.pop(); c.sort((a, b) => level[b] - level[a]); c.unshift(top)
      }
      cl.push(c); proof.push(chain)
      if (c.length === 0) break
      back(c.length > 1 ? level[c[1]] : 0)
      add(n)
      if (c.length > 1) set(neg[c[0]], n)
      if (conflicts >= next) { next += 100 + Math.floor(conflicts / 20); back(0) }
      continue
    }
    let best = -1
    for (let k = 0; k < size; k++) if (!val[k] && !val[neg[k]] && watch[k].length && (best < 0 || act[k] > act[best])) best = k
    if (best < 0) return { model: trail }
    if (rnd() < 0.02) { const k = Math.floor(rnd() * size); if (!val[k] && !val[neg[k]]) best = k }
    cuts.push(trail.length); set(best, -1)
  }
  // what the proof uses
  const need = new Uint8Array(cl.length); need[cl.length - 1] = 1
  for (let i = cl.length - 1; i >= 0; i--) if (need[i] && proof[i]) for (const [, r] of proof[i]) need[r] = 1
  const used = [], number = new Map(), steps = []
  for (let i = 0; i < input.length; i++) if (need[i]) { number.set(i, used.length); used.push(i) }
  let total = 0
  for (let i = input.length; i < cl.length; i++) if (need[i]) {
    number.set(i, used.length + steps.length)
    steps.push([cl[i], proof[i].map(([k, r]) => [k, number.get(r)])])
    total += proof[i].length
  }
  return { used, steps, total, conflicts }
}

const start = Date.now(), stop = 1000 * Number(seconds)
let index = clauses.map((_, i) => i), best = null, cost = Infinity, seed = 0
const price = r => 9 * r.used.length + r.total  // a certificate takes about nine times the place of one entry
while (Date.now() - start < stop) {
  const r = solve(index.map(i => clauses[i]), seed++, best ? Math.max(1, stop - (Date.now() - start)) : 1e9)
  if (!r) break
  if (r.model) { console.log('a choice is left:', r.model.length); process.exit(1) }
  if (price(r) < cost) {
    cost = price(r)
    best = { used: r.used.map(i => index[i]), steps: r.steps }
    index = best.used
    console.log(`${index.length} clauses, ${r.steps.length} steps, ${r.total} entries (${r.conflicts} conflicts)`)
  }
}
fs.writeFileSync(target, JSON.stringify(best))
