// The quotient group Xbar of the Sylow-fibre step, computed directly from the fibres, without
// listing G (notes/problems/bci-2qp-draft.md, "The Sylow-fibre step"). n = e d, d prime,
// gcd(e, d) = 1; F_k = fibre of A over k in ZMod e (a subset of ZMod d). Xbar is the set of pairs
// (sigma, sigma') of permutations of ZMod e for which shifts t, t' : ZMod e -> ZMod d exist with
// F_(sigma' k' - sigma k) = F_(k' - k) + t(k) - t'(k') for all k, k' (solved by potentials). Checks
// that Xbar is faithful on the note cosets and that its regular cyclic subgroups are conjugate in it
// to the image of T. Also prints |G| and whether d^2 divides it.
// Usage: node scripts/bci_fibre_quotient.js scripts/bci_web_aut.js n d '[[chord],...]'
'use strict';
const { autGroup } = require(require('path').resolve(process.argv[2]));
const n = +process.argv[3], d = +process.argv[4], e = n / d; const chords = JSON.parse(process.argv[5]);
const md = (x) => ((x % d) + d) % d, me = (x) => ((x % e) + e) % e;
const perms = []; (function p(a, k) { if (k === e) { perms.push(a.slice()); return; } for (let i = k; i < e; i++) { [a[k], a[i]] = [a[i], a[k]]; p(a, k + 1); [a[k], a[i]] = [a[i], a[k]]; } })([...Array(e).keys()], 0);
const comp = (f, g) => f.map((_, x) => f[g[x]]); const inv = (f) => { const h = []; f.forEach((y, x) => (h[y] = x)); return h; };
for (const A of chords) {
  const S = new Set(A); const F = [];
  for (let k = 0; k < e; k++) { const f = new Set(); for (let x = 0; x < n; x++) if (x % e === k && S.has(x)) f.add(x % d); F.push(f); }
  // shift c with F_b = F_a + c, or null; for empty/full: 0 if same type
  const shift = (a, b) => { const Fa = F[a], Fb = F[b]; if (Fa.size !== Fb.size) return null; if (Fa.size === 0 || Fa.size === d) return 'free';
    for (let c = 0; c < d; c++) { let ok = true; for (const y of Fa) if (!Fb.has(md(y + c))) { ok = false; break; } if (ok) return c; } return null; };
  const SH = []; for (let a = 0; a < e; a++) { SH.push([]); for (let b = 0; b < e; b++) SH[a].push(shift(a, b)); }
  const Xbar = [];
  for (const s of perms) for (const s2 of perms) {
    // unknowns: t(k) (index k) and t'(k') (index e + k'); constraint t(k) - t'(k') = c
    const par = [...Array(2 * e).keys()], pot = new Array(2 * e).fill(0); // value(x) = value(root) + pot[x]
    const find = (x) => { if (par[x] === x) return x; const r = find(par[x]); pot[x] = md(pot[x] + pot[par[x]]); par[x] = r; return r; };
    let ok = true;
    for (let k = 0; k < e && ok; k++) for (let k2 = 0; k2 < e && ok; k2++) {
      const c = SH[me(k2 - k)][me(s2[k2] - s[k])]; if (c === null) { ok = false; break; } if (c === 'free') continue;
      // t(k) - t'(k2) = c
      const a = find(k), b = find(e + k2);
      if (a === b) { if (md(pot[k] - pot[e + k2]) !== c) ok = false; } else { par[a] = b; pot[a] = md(c - pot[k] + pot[e + k2]); }
    }
    if (ok) Xbar.push(s.concat(s2.map((y) => y + e)));
  }
  const { order } = autGroup(n, A); const o = Number(order);
  const onN = new Set(Xbar.map((g) => g.slice(0, e).join()));
  const Tb = [...Array(e).keys()].map((x) => (x + 1) % e).concat([...Array(e).keys()].map((x) => e + (x + 1) % e));
  const norm = (g) => { let h = g; while (h[0] !== 1) h = comp(h, g); return h.join(); };
  const reg = new Set(); for (const c of Xbar) { const o1 = [0]; for (let i = 1; i < e; i++) o1.push(c[o1[i - 1]]); if (new Set(o1).size < e) continue; const b = [e]; for (let i = 1; i < e; i++) b.push(c[b[i - 1]]); if (new Set(b).size < e) continue; reg.add(norm(c)); }
  const conj = new Set(Xbar.map((x) => norm(comp(comp(x, Tb), inv(x)))));
  const bad = [...reg].filter((k) => !conj.has(k)).length;
  console.log(JSON.stringify(A), '|G|', o, 'd^2 | |G|:', o % (d * d) === 0, '|Xbar|', Xbar.length, 'faithful on note cosets:', onN.size === Xbar.length, 'regular cyclic subgroups', reg.size, 'not conjugate to T:', bad);
}
