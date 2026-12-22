module

public import KnownResults.Combinatorics.MaximallyEven.Characterisation
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
# One maximally even scale per note clock and size, up to transposition

J. Clough and J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
https://doi.org/10.2307/843811: Thm 1.3,
p. 103 (when `gcd(c, d) = 1`, maximally even sets of the same `c` and `d` are transpositions of
each other), Thm 1.6, p. 108 (transposing keeps a set maximally even) and Thm 1.7, p. 108 (the
same uniqueness for every `c` and `d`).

Here (`IsMaximallyEven.exists_transpose`): two maximally even scales of `d` notes on a note clock of
`c` notes are the same up to transposition (`+ u` steps of the note clock) and up to which note is counted
first (`i + t`). Any `c`, any `d > 0`. Transposition keeping maximal evenness is immediate in
this language (a span does not change when a constant is added) and is not stated.

The proof is ours. With `g = gcd(c, d)` and Bézout's `g = c A + d B` (`Int.gcd_eq_gcd_ab`): the
J-function of mode index `m = g q + r` (`0 ≤ r < g`) is that of mode index `0`, started `q A`
notes later and moved `q B` steps up (`jFun_eq_jFun_zero_shift`). The `r` left over does not
count: `c i + g q` is a multiple of `g`, so is its remainder mod `d`, which is then at most
`d - g`, and adding `r < g` does not reach the next multiple of `d`.
-/

@[expose] public section

namespace MaximallyEven

variable {c d : ℤ}

/-- Every J-function is the one of mode index `0`, re-indexed and transposed. -/
theorem jFun_eq_jFun_zero_shift (hd : 0 < d) (m : ℤ) :
    ∃ t u, ∀ i, jFun c d m i = jFun c d 0 (i + t) + u := by
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = (Int.gcd c d : ℤ) := ⟨_, rfl⟩
  have hbez : g = c * Int.gcdA c d + d * Int.gcdB c d := by rw [hg]; exact Int.gcd_eq_gcd_ab c d
  have hgd : g ∣ d := by
    rw [hg]; exact Int.gcd_dvd_right c d
  have hgc : g ∣ c := by
    rw [hg]; exact Int.gcd_dvd_left c d
  have hg0 : 0 < g := by
    rw [hg]
    have : 0 < Int.gcd c d := by
      exact Int.gcd_pos_of_ne_zero_right c hd.ne'
    exact_mod_cast this
  obtain ⟨A, hA⟩ : ∃ A, A = Int.gcdA c d := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Int.gcdB c d := ⟨_, rfl⟩
  rw [← hA, ← hB] at hbez
  refine ⟨m / g * A, m / g * B, fun i => ?_⟩
  -- `m = r + g q`
  have em := emod_add_mul_ediv' m g
  have r0 := Int.emod_nonneg m hg0.ne'
  have r1 := Int.emod_lt_of_pos m hg0
  -- `x = c i + g q = R + d Q`
  have ex := emod_add_mul_ediv' (c * i + g * (m / g)) d
  have R0 := Int.emod_nonneg (c * i + g * (m / g)) hd.ne'
  have R1 := Int.emod_lt_of_pos (c * i + g * (m / g)) hd
  -- `R` is a multiple of `g`, so `R + g ≤ d`
  have hgx : g ∣ c * i + g * (m / g) := dvd_add (dvd_mul_of_dvd_left hgc i) (dvd_mul_right g _)
  have hgR : g ∣ (c * i + g * (m / g)) % d := by
    have : (c * i + g * (m / g)) % d = (c * i + g * (m / g)) - d * ((c * i + g * (m / g)) / d) := by
      linear_combination ex
    rw [this]
    exact dvd_sub hgx (dvd_mul_of_dvd_left hgd _)
  have hR : (c * i + g * (m / g)) % d + g ≤ d := by
    obtain ⟨R', hR'⟩ := hgR
    obtain ⟨d', hd'⟩ := hgd
    have hlt : g * R' < g * d' := by rw [← hR', ← hd']; exact R1
    have : R' < d' := lt_of_mul_lt_mul_left hlt hg0.le
    have := mul_le_mul_of_nonneg_left (show R' + 1 ≤ d' by omega) hg0.le
    linarith
  -- both sides are `Q` (or `Q - q B` before the transposition)
  have hright : (c * i + m) / d = (c * i + g * (m / g)) / d :=
    ediv_eq_of_le_of_lt hd (by linarith) (by linarith)
  have hid : c * (i + m / g * A) + 0 = (c * i + g * (m / g)) - d * (m / g * B) := by
    linear_combination (-(m / g)) * hbez
  have hleft : (c * (i + m / g * A) + 0) / d = (c * i + g * (m / g)) / d - m / g * B :=
    ediv_eq_of_le_of_lt hd (by rw [hid]; linarith) (by rw [hid]; linarith)
  unfold jFun
  rw [hright, hleft]
  ring

variable {a b : ℤ → ℤ}

/-- **Clough and Douthett, Thm 1.3 and Thm 1.7** (1991, pp. 103, 108), on every note clock: two
maximally even scales of the same size on the same note clock differ only by a transposition and by
which note is counted first. -/
theorem IsMaximallyEven.exists_transpose (hd : 0 < d) (ha : IsCyclic c d a) (hb : IsCyclic c d b)
    (hma : IsMaximallyEven a) (hmb : IsMaximallyEven b) : ∃ t u, ∀ i, a i = b (i + t) + u := by
  obtain ⟨m, hm⟩ := (isMaximallyEven_iff_exists_jFun hd ha).1 hma
  obtain ⟨m', hm'⟩ := (isMaximallyEven_iff_exists_jFun hd hb).1 hmb
  obtain ⟨t, u, htu⟩ := jFun_eq_jFun_zero_shift (c := c) hd m
  obtain ⟨t', u', htu'⟩ := jFun_eq_jFun_zero_shift (c := c) hd m'
  refine ⟨t - t', u - u', fun i => ?_⟩
  rw [hm i, htu i, hm' (i + (t - t')), htu' (i + (t - t')),
    show i + (t - t') + t' = i + t by ring]
  ring

end MaximallyEven
