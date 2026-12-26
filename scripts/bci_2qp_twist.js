// bad36 acting on 12 points: note classes by g, block classes by alpha(g), alpha an automorphism
// (any isomorphism onto a subgroup of Sym(6) given as a second transitive action) fixing a.
// Here: second actions = conjugates of bad36 by permutations pi with pi a pi^-1 = a, i.e. block side
// labelled through pi (blocks keep translation by 1). 2-closure on 12 points vs bad36.
const m = 6;
function perms(k) { if (k === 0) return [[]]; const out = []; for (const p of perms(k - 1)) for (let i = 0; i <= p.length; i++) out.push([...p.slice(0, i), k - 1, ...p.slice(i)]); return out; }
const all = perms(m), key = (p) => p.join(','), mul = (p, q) => p.map((_, i) => p[q[i]]);
const inv = (p) => { const r = []; p.forEach((v, i) => (r[v] = i)); return r; };
const a = [...Array(m).keys()].map((i) => (i + 1) % m), id = [...Array(m).keys()];
function close(gens) { const S = new Map([[key(id), id]]); const q = [id]; while (q.length) { const x = q.pop(); for (const g of gens) { const y = mul(g, x); const k = key(y); if (!S.has(k)) { S.set(k, y); q.push(y); } } } return S; }
// find bad36 again
const isCycle = (p) => { let x = 0, c = 0; do { x = p[x]; c++; } while (x !== 0); return c === m; };
let bad = null;
for (const g of all) for (const h of all) { const S = close([a, g, h]); if (S.size === 36) { bad = S; break; } } // first order-36 group found
// check it is the bad one: has a 6-cycle not conjugate to a power of a
const els = [...bad.values()];
const apows = []; { let x = id; for (let i = 0; i < m; i++) { apows.push(x); x = mul(a, x); } }
const cj = new Set(); for (const c of els) for (const ai of apows) cj.add(key(mul(mul(c, ai), inv(c))));
console.log('order', bad.size, 'bad cycles', els.filter((s) => isCycle(s) && !cj.has(key(s))).length);
// automorphisms of bad36 fixing a, as maps g -> alpha(g) inside Sym(6): try alpha(g) = pi g pi^-1 for pi in Sym(6)
// with pi a pi^-1 = a and pi bad pi^-1 = bad (inner-in-Sym(6) twists), plus identity.
const twists = all.filter((pi) => key(mul(mul(pi, a), inv(pi))) === key(a) && els.every((g) => bad.has(key(mul(mul(pi, g), inv(pi))))));
console.log('twists', twists.length);
for (const pi of twists) {
  const pairs = els.map((g) => [g, mul(mul(pi, g), inv(pi))]);
  // orbitals on 12 points: points 0..5 notes, 6..11 blocks
  const act = (pr, x) => (x < 6 ? pr[0][x] : 6 + pr[1][x - 6]);
  const orb = new Map(); let n = 0;
  for (let x = 0; x < 12; x++) for (let y = 0; y < 12; y++) { const k = x + ',' + y; if (orb.has(k)) continue; for (const pr of pairs) orb.set(act(pr, x) + ',' + act(pr, y), n); n++; }
  let cl = 0, clBad = 0;
  for (const g of all) for (const h of all) { const pr = [g, h]; let ok = true; for (let x = 0; x < 12 && ok; x++) for (let y = 0; y < 12; y++) if (orb.get(x + ',' + y) !== orb.get(act(pr, x) + ',' + act(pr, y))) { ok = false; break; } if (ok) { cl++; } }
  console.log('twist', key(pi), '2-closure order on 12 points', cl);
}
