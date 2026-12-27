// Subgroups X of Sym(m) containing a = (x -> x+1): is every m-cycle of X conjugate in X to a power of a?
const m = +process.argv[2] || 6;
function perms(k) { if (k === 0) return [[]]; const out = []; for (const p of perms(k - 1)) for (let i = 0; i <= p.length; i++) out.push([...p.slice(0, i), k - 1, ...p.slice(i)]); return out; }
const all = perms(m), key = (p) => p.join(','), mul = (p, q) => p.map((_, i) => p[q[i]]); // (p*q)(i) = p(q(i))
const inv = (p) => { const r = []; p.forEach((v, i) => (r[v] = i)); return r; };
const a = [...Array(m).keys()].map((i) => (i + 1) % m);
function close(gens) { const id = [...Array(m).keys()]; const S = new Map([[key(id), id]]); const q = [id]; while (q.length) { const x = q.pop(); for (const g of gens) { const y = mul(g, x); const k = key(y); if (!S.has(k)) { S.set(k, y); q.push(y); } } } return S; }
const isCycle = (p) => { let x = 0, c = 0; do { x = p[x]; c++; } while (x !== 0); return c === m; };
const groups = new Map(); const start = close([a]); const gkey = (S) => [...S.keys()].sort().join('|');
groups.set(gkey(start), { S: start, gens: [a] }); const queue = [groups.get(gkey(start))];
while (queue.length) { const X = queue.pop(); for (const g of all) { if (X.S.has(key(g))) continue; const gens = X.gens.concat([g]); const S = close(gens); const k = gkey(S); if (!groups.has(k)) { const G = { S, gens }; groups.set(k, G); queue.push(G); } } }
const apows = []; { let x = [...Array(m).keys()]; for (let i = 0; i < m; i++) { apows.push(x); x = mul(a, x); } }
let bad = 0;
for (const { S } of groups.values()) {
  const els = [...S.values()];
  const conjOfPow = new Set(); for (const c of els) for (const ai of apows) conjOfPow.add(key(mul(mul(c, ai), inv(c))));
  const badCycles = els.filter((s) => isCycle(s) && !conjOfPow.has(key(s)));
  if (badCycles.length) { bad++; console.log('order', S.size, 'bad cycles', badCycles.length, 'e.g.', key(badCycles[0])); }
}
console.log('subgroups containing a:', groups.size, 'bad:', bad);
for (const { S } of groups.values()) {
  if (S.size !== 36) continue;
  const els = [...S.values()];
  const keeps = (part) => els.every((g) => part.every((B) => part.some((B2) => B.every((x) => B2.includes(g[x])))));
  console.log('mod-2 pairs {0,2,4},{1,3,5}:', keeps([[0, 2, 4], [1, 3, 5]]), ' mod-3 pairs {0,3},{1,4},{2,5}:', keeps([[0, 3], [1, 4], [2, 5]]));
  const ev = els.filter((g) => g.every((v, i) => (v - i) % 2 === 0 || true));
  const sign = (p) => { let s = 1; const seen = []; for (let i = 0; i < m; i++) { if (seen[i]) continue; let j = i, l = 0; while (!seen[j]) { seen[j] = 1; j = p[j]; l++; } if (l % 2 === 0) s = -s; } return s; };
  console.log('all even?', els.every((g) => sign(g) === 1), 'abelian?', els.every((x) => els.every((y) => key(mul(x, y)) === key(mul(y, x)))));
}
// 2-closure in Sym(m): permutations keeping every orbital (orbit on ordered pairs) of X
for (const { S } of groups.values()) {
  const els = [...S.values()];
  const orb = new Map(); let id = 0;
  for (let i = 0; i < m; i++) for (let j = 0; j < m; j++) { const k = i + ',' + j; if (orb.has(k)) continue; for (const g of els) orb.set(g[i] + ',' + g[j], id); id++; }
  const cl = all.filter((g) => { for (let i = 0; i < m; i++) for (let j = 0; j < m; j++) if (orb.get(i + ',' + j) !== orb.get(g[i] + ',' + g[j])) return false; return true; });
  console.log('group order', S.size, 'orbitals', id, '2-closure order', cl.length);
}
