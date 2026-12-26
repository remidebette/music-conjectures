// The Sylow-fibre step for a prime d with d^2 not dividing |G| (notes/problems/bci-2qp-draft.md,
// "42 and 78"). n = e d, gcd(e, d) = 1. After a Sylow conjugation the d-part of a regular cyclic C
// is T_d (adding multiples of e); C then lies in X = the centralizer of T_d in G, which acts on the
// cosets of the subgroup of order d (indexed by ZMod e, on notes and on blocks). This script lists
// X, its image Xbar on the e note cosets and e block cosets, the regular cyclic subgroups of Xbar
// (cyclic of order e, regular on both), and checks that they are conjugate in Xbar to the image of
// T. It also checks the Sylow hypothesis.
// Usage: node scripts/bci_fibre_step.js scripts/bci_web_aut.js n d '[[chord],...]' [CAP]
'use strict';
const { autGroup } = require(require('path').resolve(process.argv[2]));
const n = +process.argv[3], d = +process.argv[4], e = n / d, V = 2 * n; const chords = JSON.parse(process.argv[5]); const CAP = +(process.argv[6] || 200000);
const comp = (f, g) => { const h = new Array(f.length); for (let x = 0; x < f.length; x++) h[x] = f[g[x]]; return h; };
const inv = (f) => { const h = new Array(f.length); for (let x = 0; x < f.length; x++) h[f[x]] = x; return h; };
function closure(gens) { const id = [...Array(gens[0].length).keys()]; const seen = new Set([id.join()]); const q = [id];
  for (let i = 0; i < q.length; i++) for (const g of gens) { const h = comp(g, q[i]); const k = h.join(); if (!seen.has(k)) { if (seen.size > CAP) return null; seen.add(k); q.push(h); } } return q; }
const tr = (s) => { const f = []; for (let x = 0; x < n; x++) f.push((x + s) % n); for (let x = 0; x < n; x++) f.push(n + (x + s) % n); return f; };
for (const A of chords) {
  const { order, gens } = autGroup(n, A);
  const ord = Number(order); const sylowOK = ord % d === 0 && ord % (d * d) !== 0;
  if (ord > CAP) { console.log(JSON.stringify(A), '|G|', ord, 'above cap'); continue; }
  const G = closure(gens); const td = tr(e); const tdk = td.join();
  const X = G.filter((g) => comp(g, td).join() === comp(td, g).join());
  // image on cosets: note x -> coset x mod e (0..e-1), block n+z -> e + z mod e
  const bar = (g) => { const f = []; for (let k = 0; k < e; k++) f.push(g[k] % e); for (let k = 0; k < e; k++) f.push(e + (g[n + k] - n) % e); return f; };
  const Xb = new Map(); for (const g of X) Xb.set(bar(g).join(), bar(g)); const Xbar = [...Xb.values()];
  const Tb = bar(tr(1)); const Tkey = (() => { return Tb.join(); })();
  // regular cyclic of order e on both sides: elements c of order e, transitive on note cosets and block cosets
  const regKeys = new Set(); const reg = [];
  for (const c of Xbar) { const o = [0]; for (let i = 1; i < e; i++) o.push(c[o[i - 1]]); if (new Set(o).size < e) continue; const b = [e]; for (let i = 1; i < e; i++) b.push(c[b[i - 1]]); if (new Set(b).size < e) continue;
    // generator taking note coset 0 to 1
    let g = c; while (g[0] !== 1) g = comp(g, c); const k = g.join(); if (!regKeys.has(k)) { regKeys.add(k); reg.push(g); } }
  const conjT = new Set(); for (const x of Xbar) { let g = comp(comp(x, Tb), inv(x)); let h = g; while (h[0] !== 1) h = comp(h, g); conjT.add(h.join()); }
  // is Xbar faithful and 2-closed on the e note cosets? (brute force over S_e)
  const onN = new Map(); for (const g of Xbar) onN.set(g.slice(0, e).join(), g.slice(0, e)); const faithful = onN.size === Xbar.length;
  const orb = (x, y) => { let best = null; for (const g of onN.values()) { const k = g[x] * e + g[y]; if (best === null || k < best) best = k; } return best; };
  const col = []; for (let x = 0; x < e; x++) for (let y = 0; y < e; y++) col.push(orb(x, y));
  let aut = 0; const perm = (a, k) => { if (k === e) { for (let x = 0; x < e; x++) for (let y = 0; y < e; y++) if (col[x * e + y] !== col[a[x] * e + a[y]]) return; aut++; return; }
    for (let i = k; i < e; i++) { [a[k], a[i]] = [a[i], a[k]]; perm(a, k + 1); [a[k], a[i]] = [a[i], a[k]]; } };
  perm([...Array(e).keys()], 0);
  const twoClosed = aut === onN.size;
  const bad = reg.filter((g) => !conjT.has(g.join())).length;
  console.log(JSON.stringify(A), '|G|', ord, 'd^2 ∤ |G|:', sylowOK, '|X|', X.length, '|Xbar|', Xbar.length, 'regular subgroups of Xbar', reg.length, 'not conjugate to T:', bad, '| Xbar on note cosets: faithful', faithful, '2-closed', twoClosed);
}
