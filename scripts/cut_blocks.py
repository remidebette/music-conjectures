"""Writes two files of KnownResults/Combinatorics/Graph/: CutBlocksData.lean, the table and the blocks of moduli
that CutBlocks.lean checks, and CutRangeData.lean, the longer table that CutRange.lean checks. Usage: python scripts/cut_blocks.py"""
from math import gcd
from pathlib import Path

N, W, START, END = 260, 10**6, 2000, 16000
S, G, E = [0, 0], [0, 0], [0, 0]
for k in range(1, N):
    f = sum(gcd(k, t) == 1 for t in range(k))
    c = hi = lo = 0
    for t in range(k):
        d = t * f - k * c
        hi, lo = max(hi, d), max(lo, -d)
        c += gcd(k, t) == 1
    S.append(S[-1] + f)
    G.append(G[-1] + W * f // k)
    E.append(E[-1] + -(-W * (f + hi + lo) // k))


def good(M, q, s):
    if s < 1 or s + q > N or s + 1 > M:
        return False
    c = s * (s + q)
    P, A, B = W * q * c, W * (s + q) * S[s] + c * G[s + q], c * G[s] + W * s * S[s + q]
    return P + 4 * B <= 4 * A and (M + 2) * P + 4 * E[s + q] * q * c + 4 * B * M < 4 * P + 4 * A * M


def covered(M, q, h):
    return good(M, q, max(h - 3 * q, 0) // 2) or good(M, q, abs(h - q) // 2) or good(M, q, (h + q) // 2)


def block(M):
    best = (0, 0)
    for Q in range(int(.55 * M**.5), int(1.2 * M**.5) + 1):
        lim = 4 * M
        for q in range(1, Q + 1):
            i = 0
            while i <= lim // (Q + 1):
                if not covered(M, q, q % 2 + 2 * i):
                    lim = i * (Q + 1) - 1
                    break
                i += 1
            if lim <= best[0]:
                break
        if lim > best[0]:
            best = (lim, Q)
    assert best[0] >= M
    return (M, *best)


blocks, M = [], START
while M < END:
    blocks.append(block(M))
    M = blocks[-1][1] + 1
last = blocks[-1][1]


def data(name, what, xs):
    h, lines = "%x" % sum(x << (32 * i) for i, x in enumerate(xs)), []
    return f"""/-- The values of `{name}`, 32 bits each. -/
def {name}Data : ℕ :=
  0x{h}

/-- The sum over `k < i` of {what}. -/
def {name} (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight {name}Data (Nat.mul 32 i)) {2**32}

"""


out = f"""module

public import KnownResults.Combinatorics.Graph.CutBlocks

/-!
# Enough cuts for every modulus from {START} to {last}

Written by `scripts/cut_blocks.py`: a table for `k < {N}` and {len(blocks)} blocks of moduli, checked by the kernel
with `CutBlocks.lean`.

* **`CyclicCut.enough_of_le_{last}`**: for `m` from {START} to {last} and any `a`, one of `a`, `a + 1`, `a + 2`
  has enough cuts.
-/

@[expose] public section

namespace CyclicCut

set_option linter.style.longLine false

"""
out += data("cutS", "`φ(k)`", S) + data("cutG", f"`{W} φ(k) / k`, each rounded down", G)
out += data("cutE", f"`{W}` times the discrepancy of `k`, each rounded up", E)
out += f"""theorem isTable_cut : IsTable {W} {N} cutS cutG cutE :=
  isTable_of_tableCheck (by decide +kernel)

"""
for i, (a, b, Q) in enumerate(blocks):
    out += f"""private theorem block{i + 1} : blockCheck {W} {N} cutS cutG cutE {a} {b} {Q} {Q} = true := by
  decide +kernel

"""
out += f"""/-- **Enough cuts for every modulus from {START} to {last}.** -/
theorem enough_of_le_{last} {{m : ℕ}} (h1 : {START} ≤ m) (h2 : m ≤ {last}) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
"""
for i, (a, b, Q) in enumerate(blocks[:-1]):
    out += f"""  rcases Nat.lt_or_ge {b} m with h | h
  swap
  · exact enough_of_blockCheck isTable_cut (by norm_num) block{i + 1} (by omega) h (by omega) a
"""
out += f"""  exact enough_of_blockCheck isTable_cut (by norm_num) block{len(blocks)} (by omega) h2 (by omega) a

end CyclicCut
"""
path = Path(__file__).parent.parent / "KnownResults/Combinatorics/Graph/CutBlocksData.lean"
path.write_text(out, encoding="utf-8", newline="\n")
print(blocks)

# The longer table, for moduli from `R0²` to `(R + 1)²`
R0, R = 130, 1200
assert R0 * R0 <= last
phi, two = [0, 1], [0, 1]
for k in range(2, 2 * R + 2):
    p = next((d for d in range(2, 50) if d * d <= k and k % d == 0), k)
    a = k // p
    phi.append((p if a % p == 0 else p - 1) * phi[a])
    two.append((1 if a % p == 0 else 2) * two[a])
P = U = 0
for k in range(1, 2 * R + 1):
    P += phi[k]
    U += two[k] if k >= N else 0
    assert 7 * P >= 2 * k * (k + 1)
    r = (k + 1) // 2
    assert k < 2 * R0 - 1 or k % 2 == 0 or 28 * (E[N] + W * U) < W * (r * r + 14), k


def data16(name, what, xs):
    h = "%x" % sum(x << (16 * i) for i, x in enumerate(xs))
    return f"""/-- The values of `{name}`, 16 bits each. -/
def {name}Data : ℕ :=
  0x{h}

/-- {what} -/
def {name} (k : ℕ) : ℕ := Nat.mod (Nat.shiftRight {name}Data (Nat.mul 16 k)) {2**16}

"""


out = f"""module

public import KnownResults.Combinatorics.Graph.CutBlocksData
public import KnownResults.Combinatorics.Graph.CutRange

/-!
# Enough cuts for every modulus from {R0}² to {R + 1}²

Written by `scripts/cut_blocks.py`: `φ(k)` and a discrepancy bound for `k ≤ {2 * R + 1}`, checked by the kernel with
`CutRange.lean`.

* **`CyclicCut.enough_of_range`**: for `{R0}² ≤ m < {R + 1}²` and any `a`, one of `a`, `a + 1`, `a + 2` has
  enough cuts.
-/

@[expose] public section

namespace CyclicCut

set_option linter.style.longLine false

"""
out += data16("cutPhi", f"`φ(k)`, for `k ≤ {2 * R + 1}`.", phi)
out += data16("cutTwo", f"`2` to the number of prime factors of `k`, for `k ≤ {2 * R + 1}`.", two)
out += f"""private theorem factorCheck_cut : factorCheck cutPhi cutTwo (2 * {R}) = true := by
  decide +kernel

private theorem rangeLoop_cut :
    rangeLoop {W} {N} {2 * R0 - 1} (cutE {N}) cutPhi cutTwo (2 * {R}) 1 0 0 = true := by
  decide +kernel

private theorem cutE_le : ∀ k < {N}, cutE k ≤ cutE (k + 1) := by
  decide +kernel

/-- **Enough cuts for every modulus from {R0}² to {R + 1}².** -/
theorem enough_of_range {{m : ℕ}} (h1 : {R0} * {R0} ≤ m) (h2 : m < {R + 1} * {R + 1}) (a : ℕ) :
    ∃ k < 3, Enough m ((a + k) % m) := by
  have h3 : {R0} ≤ m.sqrt := Nat.le_sqrt.2 h1
  have h4 : m.sqrt < {R + 1} := Nat.sqrt_lt.2 h2
  exact enough_of_rangeCheck (R := {R}) isTable_cut cutE_le (by norm_num) factorCheck_cut
    rangeLoop_cut (by omega) (by omega) (by omega) (by omega) (Nat.sqrt_le m) (Nat.lt_succ_sqrt m) a

end CyclicCut
"""
path = path.with_name("CutRangeData.lean")
path.write_text(out, encoding="utf-8", newline="\n")
