// Z_m DCI for digraphs: psi with z-c in SA <-> psi z - psi c in SB implies u SA = SB for a unit u.
const m = +process.argv[2]; const gcd = (a, b) => (b ? gcd(b, a % b) : a);
function perms(k) { if (k === 0) return [[]]; const out = []; for (const p of perms(k - 1)) for (let i = 0; i <= p.length; i++) out.push([...p.slice(0, i), k - 1, ...p.slice(i)]); return out; }
const U = [...Array(m).keys()].filter((u) => gcd(u, m) === 1); let bad = 0;
const P = perms(m).filter((p) => p[0] === 0);
for (let SA = 0; SA < 1 << m; SA++) for (const psi of P) {
  let SB = 0; for (let z = 0; z < m; z++) if (SA >> z & 1) SB |= 1 << psi[z];
  let ok = true; for (let z = 0; z < m && ok; z++) for (let c = 0; c < m; c++) if (((SA >> ((z - c + m) % m)) & 1) !== ((SB >> ((psi[z] - psi[c] + m) % m)) & 1)) { ok = false; break; }
  if (!ok) continue;
  if (!U.some((u) => { let T = 0; for (let z = 0; z < m; z++) if (SA >> z & 1) T |= 1 << (u * z % m); return T === SB; })) bad++;
}
console.log('m', m, 'DCI failures', bad);
