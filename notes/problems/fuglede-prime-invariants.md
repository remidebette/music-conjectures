# Class-size invariants for `p`-adic prime-power Fuglede cases

Notes from running `scripts/fuglede_next_lengths.py` and checking the class-size system of `TilingCanons.exists_card_class_eq_prime` (`MusicConjectures/Metre/SevenTwenty/SpectralPrimeClasses.lean`) across open cyclic lengths up to `2880`.

## The `p`-adic class-size system

For a spectral pair `(A, B)` of size `k = p * c` in `ZMod (p^2 * b)` (`p` odd prime, `p ∤ b`, `c ≠ 0`), `exists_card_class_eq_prime` gives for each `s : Fin p` a single `m s : ℕ` such that for all `u, t : Fin p`:

```
|A_{s + p*u mod p^2}| * |B_{t mod p}| = c * m s + (p * c) * r
```

for some `r : ℕ`, with `m s = 0` implying level-0 orthogonality between elements of `A` in distinct children mod `p^2` above `s`.

The finite class-size system is governed by `(p, c)` and the upper bound on a class mod `p^2`:

```
mx = min(b, min_{q^e || b} (b / q^e) * q^{v_q(k)}).
```

## Observed invariants

### 1. Independence of extra prime powers in `n` (fixed `k`)

Whenever `v_q(k) < v_q(n)` for a prime `q ≠ p`, raising `v_q(n)` leaves `(b / q^e) * q^{v_q(k)}` unchanged, so `mx` and the entire `p`-adic pattern space stay identical:

| Family | `(n, k)` examples | `c` | `mx` | `top_pairs` | `full_pats` |
|---|---|---:|---:|---:|---:|
| `2^a · 3^2 · 5 @ 60` (`a ≥ 4`) | `720@60`, `1440@60`, `2880@60` | 20 | 20 | 83 | **38** |
| `2^a · 3^2 · 7 @ 84` (`a ≥ 4`) | `1008@84`, `2016@84` | 28 | 28 | 165 | **84** |
| `2^a · 3^2 · 5 · 7 @ 105` (`a ≥ 2`) | `1260@105`, `2520@105` | 35 | 35 | 238 | **121** |
| `2^a · 3^2 · 5 @ 120` (`a ≥ 5`) | `1440@120`, `2880@120` | 40 | 40 | 471 | **295** |

### 2. Independence of `b` even across different odd cofactors

Even changing `b` from `2^4 · 5` to `2^3 · 5^2` (which doubles `mx` from `20` to `40`) keeps the `3`-adic pattern space for `k = 60` **identical**:

| `(n, k)` | `b` | `c` | `mx` | `top_pairs` | `full_pats` |
|---|---|---:|---:|---:|---:|
| `720@60` | `2^4 · 5` | 20 | 20 | 83 | **38** |
| `1440@60` | `2^5 · 5` | 20 | 20 | 83 | **38** |
| `2880@60` | `2^6 · 5` | 20 | 20 | 83 | **38** |
| `1800@60` | `2^3 · 5^2` | 20 | 40 | 83 | **38** |

### 3. Linear scaling in `c` for equal-thirds cases

For `p = 3`, a partner `A` of the equal-thirds class profile `(c, c, c)` satisfies `a * c ≡ 0 (mod 3 * c)` iff `3 ∣ a`. Thus the equal-thirds top-level partners are always exactly the positive 3-partitions of `c = k / 3` scaled by `3` (count `33` for `c = 20`, `65` for `c = 28`, `161` for `c = 44`).

When `k` doubles (`1440@60 → 1440@120`, i.e. `c = 20 → 40`), the full equal-thirds cases of `720@60` reappear scaled by `2`:
- `((12, 12, 36), (20, 20, 20))` → `((24, 24, 72), (40, 40, 40))`
- `((12, 24, 24), (20, 20, 20))` → `((24, 48, 48), (40, 40, 40))`
- `((15, 15, 30), (20, 20, 20))` → `((30, 30, 60), (40, 40, 40))`

along with 10 additional equal-thirds patterns (13 total).

### 4. Other open families up to `2880`

From `scripts/fuglede_next_lengths.py --upto 3000`:
- **`p = 3, p^2 || n, p || k`**: `1008@84`, `1260@105`, `1440@{60,120}`, `1584@132`, `1800@{60,150}`, `1980@165`, `2016@{84,168}`, `2250@75`, `2520@{105,210}`, `2772@231`, `2880@{60,120,240}`.
- **`p = 5, p^2 || n, p || k`**: `2400@60`, `2800@105` (directly covered by `exists_card_class_eq_prime` with `p = 5`).
- **`p = 3, p^3 || n`**: `1080@90`, `1512@126`, `2160@{60,75,90,180}`, `2376@198`, `2700@{60,75,90,225}`, plus `p^4`: `1620@45`, `2268@63` — now covered by `TilingCanons.exists_card_class_eq_prime_pow` in `MusicConjectures/Metre/SevenTwenty/SpectralPrimePowClasses.lean`.

### 5. Exact pattern-set equalities and `2`-adic side

Checked directly on the full pattern sets (not just counts):
- `1440@60 == 720@60` (exact same 38 `(A, B)` pairs)
- `1800@60 == 720@60` (exact same 38 `(A, B)` pairs, even though `mx = 40` vs `20`)
- `2 * (720@60) ⊂ 1440@120` (all **38/38** scaled patterns appear among the 295 patterns of `1440@120`; `177` of the 295 are all-even and `16` have both sides divisible by `3`)

On the `2`-adic side:
- `SpectralSevenTwentyPatterns.card_class_9_le_20` lifts directly to `2^a · 3^2 · 5` for every `a ≥ 4` (since `¬ 2^3 ∣ 60` still caps each class mod `45` at `4`).
- `SpectralBinaryPlace` (`sum_odd`, `sum_eq_zero`, `rowOrth_drop`) is a pure `2`-adic reduction `2^(e+1) → 2^e` with no dependence on `e = 3` beyond the `decide +kernel` check for `drop_spec` and the final `h360 : HasCommonComplements (2^3 * 45)` call.
