module

public import KnownResults.Analysis.Fourier.ZModHexachord
public import KnownResults.Combinatorics.MaximallyEven.Preimage
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Maximally even is largest Fourier coefficient

In music: on a note clock of `c` notes, the `k`-th Fourier coefficient of a chord or scale (the
discrete Fourier transform of its indicator at `k`) measures how close the set comes to a
division of the note clock into `k` equal parts. For a set of `d` notes, the size of its `d`-th
coefficient measures how evenly its `d` notes are spread: it is largest exactly for the maximally
even sets. On 12 notes, the diatonic scale is the 7-note set whose 7th coefficient is largest:
"maximally even" read off a single number.

## Statement here

The coefficient is Mathlib's `ZMod.dft` of the indicator `(A : Set (ZMod c)).indicator 1` (values
in `ℂ`), at `(d : ZMod c)` with `d = A.card`; `ZMod.dft_indicator_apply` writes it as
`∑ x ∈ A, e(-d x / c)`.

* `preimageSet c d t`: the `x` that multiplication by `d` sends onto the `d / g` consecutive
  multiples `g t, …, g (t + d / g - 1)` of `g = gcd(c, d)`; `IsMaximallyEvenSet A`: `A` is
  `preimageSet c A.card t` for some `t`.
* `isMaximallyEvenSet_iff_forall_norm_dft_le`: `A` is `IsMaximallyEvenSet` iff
  `‖𝓕 1_B (d)‖ ≤ ‖𝓕 1_A (d)‖` for every `B` with `d` elements (any `c ≠ 0`, any `d`).
* `isMaximallyEven_iff_isMaximallyEvenSet`: the bridge to `IsMaximallyEven` of
  `Defs.lean` (a rising scale `a : ℤ → ℤ` going once round in `d` steps, with pitch classes `A`),
  through Amiot's Thm 10 (`isMaximallyEven_iff_preimage`); and
  `isMaximallyEven_iff_forall_norm_dft_le`, the two together.

## Proof (ours, after the route of the sources)

Write `g = gcd(c, d)`, `c = g c'`, `d = g d'`. The coefficient of `x` is `e(-d' x / c')`, a
`c'`-th root of unity. Turn the coefficient of `B` by `e^{iφ}` so that it becomes the real
number `‖𝓕 1_B (d)‖`: it is then the sum over `B` of the real parts `cos (φ - 2π d' x / c')`.
Choose `t` with `φ` within `π / c'` of the centre `(2t + d' - 1) π / c'` of the arc of
`preimageSet c d t` (`exists_abs_sub_le`); then every real part on `preimageSet c d t` is at least
`cos (π d' / c')`, and every one off it at most that (`re_threshold`). Among sets of the same size,
the sum is then largest on `preimageSet c d t` (`sum_le_sum_of_threshold`, the 0/1 case of the
fractional knapsack of the route), and that sum is at most the size of its coefficient, the same
for every `t` (`sum_preimageSet`: `g` times a geometric sum of `d'` roots, `preimageSet_eq_image`
listing the set as `(t + s) y + k c'` with `d y = g`).

Equality: if `A` reaches the largest size, the chain is tight. When `φ` is strictly within
`π / c'` of the centre, the values off the set are strictly below the threshold, so
`A = preimageSet c d t` (`sum_lt_sum_of_threshold`). When it is exactly `π / c'` away, the two
neighbouring sets `preimageSet c d t` and `preimageSet c d (t ± 1)` both reach the threshold sum,
so both coefficients turned by `e^{iφ}` would be the same nonnegative real, while they differ by
the factor `e(-g / c) ≠ 1` (`sum_preimageSet_add_one_ne`): this case does not happen.

## Sources

* E. Amiot, *Gammes bien réparties et transformée de Fourier discrète*, arXiv:math/0604210
  (2006): Déf. 2, p. 5 (the Fourier coefficients of a set of notes); Thm 10, p. 8 (maximally even
  sets are the preimages under multiplication by `d` of `d / g` consecutive multiples of `g`; it
  implies the J-function form).
* E. Amiot, *Music Through Fourier Space*, Springer (2016),
  doi:[10.1007/978-3-319-45581-5](https://doi.org/10.1007/978-3-319-45581-5): Def. 4.21 and
  Prop. 4.22, p. 105; Prop. 4.24, p. 107 (the case `gcd(c, d) > 1`); Thm 4.28, p. 109 (maximally
  even iff the `d`-th coefficient is largest among sets of `d` notes).
* E. Amiot, *David Lewin and maximally even sets*, J. Math. Music 1(3) (2007) 157–172,
  doi:[10.1080/17459730701654990](https://doi.org/10.1080/17459730701654990): Def. 3.1, p. 163 (the
  Fourier definition); Lemma 3.7, p. 165; Thm 3.8, p. 168 (the case `gcd(c, d) > 1`); Thm 3.9,
  p. 169 (the J-function sets are maximally even in the Fourier sense), giving the equivalence.
* I. Quinn, *A unified theory of chord quality in equal temperaments*, PhD thesis, Eastman
  School of Music (2004), ch. 3, PDF p. 96: an informal precursor (balances and maximally even
  species).

Ours: the Lean statements and proofs.
-/

@[expose] public section

open Finset Real

namespace MaximallyEven

section Threshold

variable {ι : Type*} [DecidableEq ι]

/-- If `T` holds values at least `l` and `B` holds values at most `l` outside `T`, then `T`
has the larger sum among sets of the same size. -/
theorem sum_le_sum_of_threshold {B T : Finset ι} (hBT : B.card = T.card) {r : ι → ℝ} {l : ℝ}
    (hT : ∀ x ∈ T, l ≤ r x) (hB : ∀ x ∈ B, x ∉ T → r x ≤ l) :
    ∑ x ∈ B, r x ≤ ∑ x ∈ T, r x := by
  have h1 := card_sdiff_add_card_inter B T
  have h2 := card_sdiff_add_card_inter T B
  rw [inter_comm] at h2
  have e1 := sum_inter_add_sum_sdiff B T r
  have e2 := sum_inter_add_sum_sdiff T B r
  rw [inter_comm] at e2
  have i1 : ∑ x ∈ B \ T, r x ≤ (B \ T).card • l :=
    sum_le_card_nsmul _ _ _ fun x hx => hB x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  have i2 : (T \ B).card • l ≤ ∑ x ∈ T \ B, r x :=
    card_nsmul_le_sum _ _ _ fun x hx => hT x (mem_sdiff.1 hx).1
  rw [show (B \ T).card = (T \ B).card by omega] at i1
  linarith

/-- The strict form: if moreover `B ≠ T` and the values of `B` outside `T` are below `l`. -/
theorem sum_lt_sum_of_threshold {B T : Finset ι} (hBT : B.card = T.card) (hne : B ≠ T)
    {r : ι → ℝ} {l : ℝ} (hT : ∀ x ∈ T, l ≤ r x) (hB : ∀ x ∈ B, x ∉ T → r x < l) :
    ∑ x ∈ B, r x < ∑ x ∈ T, r x := by
  have h1 := card_sdiff_add_card_inter B T
  have h2 := card_sdiff_add_card_inter T B
  rw [inter_comm] at h2
  have e1 := sum_inter_add_sum_sdiff B T r
  have e2 := sum_inter_add_sum_sdiff T B r
  rw [inter_comm] at e2
  have hnon : (B \ T).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    rw [sdiff_eq_empty_iff_subset] at h
    exact hne (eq_of_subset_of_card_le h hBT.ge)
  have i1 : ∑ x ∈ B \ T, r x < ∑ x ∈ B \ T, l :=
    sum_lt_sum_of_nonempty hnon fun x hx => hB x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  have i2 : (T \ B).card • l ≤ ∑ x ∈ T \ B, r x :=
    card_nsmul_le_sum _ _ _ fun x hx => hT x (mem_sdiff.1 hx).1
  rw [sum_const, show (B \ T).card = (T \ B).card by omega] at i1
  linarith

end Threshold

section Cos

private theorem cos_le_cos_of_abs_le' {θ α : ℝ} (h : |θ| ≤ α) (hα : α ≤ π) : cos α ≤ cos θ := by
  rw [← cos_abs θ]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hα h

private theorem cos_le_of_le_of_le {θ α : ℝ} (hα : 0 ≤ α) (h1 : α - 2 * π ≤ θ) (h2 : θ ≤ -α) :
    cos θ ≤ cos α := by
  by_cases hθ : -π ≤ θ
  · rw [← cos_neg θ]
    exact cos_le_cos_of_nonneg_of_le_pi hα (by linarith) (by linarith)
  · rw [← cos_add_two_pi θ]
    exact cos_le_cos_of_nonneg_of_le_pi hα (by linarith) (by linarith)

private theorem cos_lt_of_lt_of_lt {θ α : ℝ} (hα : 0 ≤ α) (h1 : α - 2 * π < θ) (h2 : θ < -α) :
    cos θ < cos α := by
  by_cases hθ : -π ≤ θ
  · rw [← cos_neg θ]
    exact cos_lt_cos_of_nonneg_of_le_pi hα (by linarith) (by linarith)
  · rw [← cos_add_two_pi θ]
    exact cos_lt_cos_of_nonneg_of_le_pi hα (by linarith) (by linarith)

end Cos

section Sets

variable {c : ℕ} [NeZero c]

open scoped Classical in
/-- The notes `x` of a note clock of `c` notes that multiplication by `d` sends onto the
`d / g` consecutive multiples `g t, g (t + 1), …, g (t + d / g - 1)` of `g = gcd(c, d)`. -/
noncomputable def preimageSet (c d : ℕ) [NeZero c] (t : ℤ) : Finset (ZMod c) :=
  univ.filter fun x => ∃ s : ℕ, s < d / Nat.gcd c d ∧
    (d : ZMod c) * x = ((Nat.gcd c d * (t + s) : ℤ) : ZMod c)

theorem mem_preimageSet {d : ℕ} {t : ℤ} {x : ZMod c} :
    x ∈ preimageSet c d t ↔ ∃ s : ℕ, s < d / Nat.gcd c d ∧
      (d : ZMod c) * x = ((Nat.gcd c d * (t + s) : ℤ) : ZMod c) := by
  simp [preimageSet]

variable {d g c' d' : ℕ}

theorem mem_preimageSet_iff_emod (hg : Nat.gcd c d = g) (hc : c = g * c') (hd : d = g * d')
    (hg0 : 0 < g) (hdc : d' ≤ c') (t : ℤ) (x : ZMod c) :
    x ∈ preimageSet c d t ↔ ((x.val * d' : ℤ) - t) % c' < d' := by
  have hc'0 : 0 < c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · exact absurd (by rw [hc, h, mul_zero]) (NeZero.ne c)
    · exact h
  rw [mem_preimageSet, hg, show d / g = d' by rw [hd]; exact Nat.mul_div_cancel_left _ hg0]
  have hx : (d : ZMod c) * x = (((x.val * d : ℕ) : ℤ) : ZMod c) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  simp_rw [hx, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have key : ∀ s : ℤ, (c : ℤ) ∣ g * (t + s) - ((x.val * d : ℕ) : ℤ) ↔
      (c' : ℤ) ∣ t + s - x.val * d' := by
    intro s
    have e1 : (c : ℤ) = g * c' := by rw [hc]; push_cast; ring
    have e2 : g * (t + s) - ((x.val * d : ℕ) : ℤ) = g * (t + s - x.val * d') := by
      rw [hd]; push_cast; ring
    rw [e1, e2]
    exact mul_dvd_mul_iff_left (by exact_mod_cast hg0.ne')
  constructor
  · rintro ⟨s, hs, hdvd⟩
    obtain ⟨k, hk⟩ := (key s).1 hdvd
    have e : ((x.val * d' : ℤ) - t) = s + c' * (-k) := by linarith
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)]
    exact_mod_cast hs
  · intro hm
    have hm0 : 0 ≤ ((x.val * d' : ℤ) - t) % c' := Int.emod_nonneg _ (by omega)
    have hv := emod_add_mul_ediv' ((x.val * d' : ℤ) - t) c'
    refine ⟨(((x.val * d' : ℤ) - t) % c').toNat, by omega, (key _).2
      ⟨-(((x.val * d' : ℤ) - t) / c'), ?_⟩⟩
    rw [Int.toNat_of_nonneg hm0]
    linarith

/-- The real part of `e^{iφ}` times the coefficient of `x`: the cosine of an angle that is
`φ - (2 t + d' - 1) π / c'` plus `(d' - 1 - 2 m) π / c'`, where `m` places `d' x` among the
residues counted from `t` (`mem_preimageSet_iff_emod`). -/
theorem re_exp_mul_stdAddChar (hc : c = g * c') (hd : d = g * d') (hg0 : 0 < g) (hc'0 : 0 < c')
    (φ : ℝ) (t : ℤ) (x : ZMod c) :
    (Complex.exp (φ * Complex.I) * ZMod.stdAddChar (-(x * (d : ZMod c)))).re =
      cos (φ - (2 * t + d' - 1) * (π / c') +
        (d' - 1 - 2 * ((((x.val * d' : ℤ) - t) % c' : ℤ) : ℝ)) * (π / c')) := by
  have hv := emod_add_mul_ediv' ((x.val * d' : ℤ) - t) c'
  have hx : -(x * (d : ZMod c)) = ((-((x.val * d : ℕ) : ℤ) : ℤ) : ZMod c) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hx, ZMod.stdAddChar_coe, ← Complex.exp_add,
    show (φ : ℂ) * Complex.I + 2 * π * Complex.I * ((-((x.val * d : ℕ) : ℤ) : ℤ) : ℂ) / (c : ℂ) =
      ((φ - 2 * π * (x.val * d) / c : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re,
    ← cos_sub_int_mul_two_pi _ (-(((x.val * d' : ℤ) - t) / c'))]
  congr 1
  have hv' : ((((x.val * d' : ℤ) - t) % c' : ℤ) : ℝ) +
      c' * ((((x.val * d' : ℤ) - t) / c' : ℤ) : ℝ) = x.val * d' - t := by exact_mod_cast hv
  have h1 : (c' : ℝ) ≠ 0 := by positivity
  have h2 : (g : ℝ) ≠ 0 := by positivity
  have hcR : (c : ℝ) = g * c' := by exact_mod_cast hc
  have hdR : (d : ℝ) = g * d' := by exact_mod_cast hd
  rw [hcR, hdR]
  rw [show 2 * π * (x.val * (g * d')) / (g * c') = 2 * π * (x.val * d') / c' by
    field_simp]
  have h3 : (x.val : ℝ) * d' = ((((x.val * d' : ℤ) - t) % c' : ℤ) : ℝ) +
      c' * ((((x.val * d' : ℤ) - t) / c' : ℤ) : ℝ) + t := by linarith
  rw [h3]
  push_cast
  field_simp
  ring

omit [NeZero c] in
/-- Multiplication by `d` sends `(t + s) y + k c'` to `g (t + s)`, when `d y = g`. -/
theorem mul_param (hc : c = g * c') (hd : d = g * d') {y : ZMod c} (hy : (d : ZMod c) * y = g)
    (t : ℤ) (s k : ℕ) :
    (d : ZMod c) * (((t + s : ℤ) : ZMod c) * y + ((k * c' : ℕ) : ZMod c)) =
      ((g * (t + s) : ℤ) : ZMod c) := by
  have h0 : (d : ZMod c) * ((k * c' : ℕ) : ZMod c) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨k * d', by rw [hc, hd]; ring⟩
  rw [mul_add, h0, add_zero, ← mul_assoc, mul_comm (d : ZMod c), mul_assoc, hy]
  push_cast
  ring

/-- The set `preimageSet c d t`, listed: the `(t + s) y + k c'` for `s < d'` and `k < g`. -/
theorem preimageSet_eq_image (hg : Nat.gcd c d = g) (hc : c = g * c') (hd : d = g * d')
    (hg0 : 0 < g) (hcop : Nat.Coprime c' d') {y : ZMod c} (hy : (d : ZMod c) * y = g)
    (t : ℤ) : preimageSet c d t = (range d' ×ˢ range g).image
      fun p => ((t + p.1 : ℤ) : ZMod c) * y + ((p.2 * c' : ℕ) : ZMod c) := by
  ext x
  rw [mem_preimageSet, mem_image, hg, show d / g = d' by rw [hd]; exact Nat.mul_div_cancel_left _ hg0]
  constructor
  · rintro ⟨s, hs, hx⟩
    set z := x - ((t + s : ℤ) : ZMod c) * y with hz
    have hdz : ((d * z.val : ℕ) : ZMod c) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, hz, mul_sub, hx, ← mul_assoc, mul_comm (d : ZMod c), mul_assoc,
        hy]
      push_cast
      ring
    rw [ZMod.natCast_eq_zero_iff] at hdz
    have hdz' : g * c' ∣ g * (d' * z.val) := by rw [← mul_assoc, ← hd, ← hc]; exact hdz
    have h1 : c' ∣ d' * z.val := Nat.dvd_of_mul_dvd_mul_left hg0 hdz'
    obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left h1
    have hzc : z.val < g * c' := hc ▸ ZMod.val_lt z
    have hkg : k < g := by
      rw [hk, mul_comm] at hzc
      exact Nat.lt_of_mul_lt_mul_right hzc
    refine ⟨(s, k), mem_product.2 ⟨mem_range.2 hs, mem_range.2 hkg⟩, ?_⟩
    simp only
    rw [show k * c' = z.val by rw [hk]; ring, ZMod.natCast_zmod_val, hz]
    ring
  · rintro ⟨⟨s, k⟩, hp, rfl⟩
    exact ⟨s, mem_range.1 (mem_product.1 hp).1, mul_param hc hd hy t s k⟩

theorem injOn_param (hc : c = g * c') (hd : d = g * d') (hg0 : 0 < g) (hdc : d' ≤ c')
    {y : ZMod c} (hy : (d : ZMod c) * y = g) (t : ℤ) :
    Set.InjOn (fun p : ℕ × ℕ => ((t + p.1 : ℤ) : ZMod c) * y + ((p.2 * c' : ℕ) : ZMod c))
      (range d' ×ˢ range g : Finset (ℕ × ℕ)) := by
  rintro ⟨s, k⟩ hp ⟨s', k'⟩ hq hpq
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq hpq
  have e := congrArg (fun z => (d : ZMod c) * z) hpq
  simp only [mul_param hc hd hy] at e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  have hss : s = s' := by
    have e1 : (c : ℤ) = g * c' := by rw [hc]; push_cast; ring
    rw [e1, show (g : ℤ) * (t + s') - g * (t + s) = g * (s' - s) by ring] at e
    have e2 := (mul_dvd_mul_iff_left (by exact_mod_cast hg0.ne' : (g : ℤ) ≠ 0)).1 e
    have e3 := Int.eq_zero_of_abs_lt_dvd e2 (by rw [abs_lt]; constructor <;> omega)
    omega
  subst hss
  have hc'0 : 0 < c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · exact absurd (by rw [hc, h, mul_zero]) (NeZero.ne c)
    · exact h
  have hc0 : (k * c' : ℕ) < c := by rw [hc]; nlinarith [hp.2]
  have hc1 : (k' * c' : ℕ) < c := by rw [hc]; nlinarith [hq.2]
  have e4 := congrArg ZMod.val (add_left_cancel hpq)
  rw [ZMod.val_natCast_of_lt hc0, ZMod.val_natCast_of_lt hc1] at e4
  have : k = k' := Nat.eq_of_mul_eq_mul_right (by omega) e4
  rw [this]

theorem card_preimageSet (hg : Nat.gcd c d = g) (hc : c = g * c') (hd : d = g * d')
    (hg0 : 0 < g) (hdc : d' ≤ c') (hcop : Nat.Coprime c' d') {y : ZMod c}
    (hy : (d : ZMod c) * y = g) (t : ℤ) : (preimageSet c d t).card = d := by
  rw [preimageSet_eq_image hg hc hd hg0 hcop hy t, card_image_of_injOn
    (injOn_param hc hd hg0 hdc hy t), card_product, card_range, card_range, hd, mul_comm]

/-- The coefficient of `preimageSet c d t` at `d`: `g` times `e(-g t / c)` times a geometric sum of
`d'` terms. -/
theorem sum_preimageSet (hg : Nat.gcd c d = g) (hc : c = g * c') (hd : d = g * d')
    (hg0 : 0 < g) (hdc : d' ≤ c') (hcop : Nat.Coprime c' d') {y : ZMod c}
    (hy : (d : ZMod c) * y = g) (t : ℤ) :
    ∑ x ∈ preimageSet c d t, ZMod.stdAddChar (-(x * (d : ZMod c))) =
      g * (ZMod.stdAddChar (-((g * t : ℤ) : ZMod c)) *
        ∑ s ∈ range d', ZMod.stdAddChar (-(g : ZMod c)) ^ s) := by
  rw [preimageSet_eq_image hg hc hd hg0 hcop hy t, sum_image (injOn_param hc hd hg0 hdc hy t),
    sum_product, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have h : ∀ k : ℕ, ZMod.stdAddChar
      (-((((t + s : ℤ) : ZMod c) * y + ((k * c' : ℕ) : ZMod c)) * (d : ZMod c))) =
      ZMod.stdAddChar (-((g * t : ℤ) : ZMod c)) * ZMod.stdAddChar (-(g : ZMod c)) ^ s := by
    intro k
    rw [mul_comm _ (d : ZMod c), mul_param hc hd hy t s k, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_add_eq_mul]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  simp only [h, sum_const, card_range, nsmul_eq_mul]

theorem norm_stdAddChar (j : ZMod c) : ‖ZMod.stdAddChar j‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem stdAddChar_neg_natCast_ne_one {n : ℕ} (hn : 0 < n) (hnc : n < c) :
    ZMod.stdAddChar (-(n : ZMod c)) ≠ 1 := by
  intro h
  rw [← AddChar.map_zero_eq_one (ψ := ZMod.stdAddChar (N := c))] at h
  have h1 := ZMod.injective_stdAddChar h
  rw [neg_eq_zero, ZMod.natCast_eq_zero_iff] at h1
  exact absurd (Nat.le_of_dvd hn h1) (by omega)

theorem geom_sum_stdAddChar_ne_zero (hd : d = g * d') (hd0 : 0 < d) (hdc : d < c) :
    ∑ s ∈ range d', ZMod.stdAddChar (-(g : ZMod c)) ^ s ≠ 0 := by
  intro h
  have e := geom_sum_mul (ZMod.stdAddChar (-(g : ZMod c))) d'
  rw [h, zero_mul, ← AddChar.map_nsmul_eq_pow, eq_comm, sub_eq_zero] at e
  refine stdAddChar_neg_natCast_ne_one hd0 hdc ?_
  rw [← e, nsmul_eq_mul, hd]
  push_cast
  ring_nf

theorem norm_sum_preimageSet (hg : Nat.gcd c d = g) (hc : c = g * c') (hd : d = g * d')
    (hg0 : 0 < g) (hdc : d' ≤ c') (hcop : Nat.Coprime c' d') {y : ZMod c}
    (hy : (d : ZMod c) * y = g) (t u : ℤ) :
    ‖∑ x ∈ preimageSet c d t, ZMod.stdAddChar (-(x * (d : ZMod c)))‖ =
      ‖∑ x ∈ preimageSet c d u, ZMod.stdAddChar (-(x * (d : ZMod c)))‖ := by
  rw [sum_preimageSet hg hc hd hg0 hdc hcop hy, sum_preimageSet hg hc hd hg0 hdc hcop hy,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_stdAddChar, norm_stdAddChar]

/-- Moving `t` by one turns the coefficient by `e(-g / c) ≠ 1`, so it changes. -/
theorem sum_preimageSet_add_one_ne (hg : Nat.gcd c d = g) (hc : c = g * c') (hd : d = g * d')
    (hg0 : 0 < g) (hdc : d' ≤ c') (hcop : Nat.Coprime c' d') {y : ZMod c}
    (hy : (d : ZMod c) * y = g) (hd0 : 0 < d) (hdc' : d < c) (t : ℤ) :
    ∑ x ∈ preimageSet c d (t + 1), ZMod.stdAddChar (-(x * (d : ZMod c))) ≠
      ∑ x ∈ preimageSet c d t, ZMod.stdAddChar (-(x * (d : ZMod c))) := by
  rw [sum_preimageSet hg hc hd hg0 hdc hcop hy, sum_preimageSet hg hc hd hg0 hdc hcop hy]
  intro h
  have hχ : ZMod.stdAddChar (-((g * (t + 1) : ℤ) : ZMod c)) =
      ZMod.stdAddChar (-(g : ZMod c)) * ZMod.stdAddChar (-((g * t : ℤ) : ZMod c)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  rw [hχ] at h
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hχ0 : ZMod.stdAddChar (-((g * t : ℤ) : ZMod c)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_stdAddChar]
    exact one_ne_zero
  have hG := geom_sum_stdAddChar_ne_zero (c := c) hd hd0 hdc'
  have hω := stdAddChar_neg_natCast_ne_one (c := c) hg0
    (lt_of_le_of_lt (by rw [← hg]; exact Nat.le_of_dvd hd0 (Nat.gcd_dvd_right c d)) hdc')
  have e : (g * (ZMod.stdAddChar (-((g * t : ℤ) : ZMod c)) *
      ∑ s ∈ range d', ZMod.stdAddChar (-(g : ZMod c)) ^ s)) *
      (ZMod.stdAddChar (-(g : ZMod c)) - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h1 | h1
  · exact mul_ne_zero hg' (mul_ne_zero hχ0 hG) h1
  · exact hω (sub_eq_zero.1 h1)

/-- Where the real parts of `e^{iφ}` times the coefficients sit: at least `cos (π d' / c')` on
`preimageSet c d t`, at most that off it (strictly when `φ` is strictly within `π / c'` of the
centre of the set), when `φ` is within `π / c'` of `(2 t + d' - 1) π / c'`. -/
theorem re_threshold (hg : Nat.gcd c d = g) (hc : c = g * c') (hd : d = g * d') (hg0 : 0 < g)
    (hdc : d' ≤ c') (hc'0 : 0 < c') (φ : ℝ) (t : ℤ)
    (ht : |φ - (2 * t + d' - 1) * (π / c')| ≤ π / c') (x : ZMod c) :
    (x ∈ preimageSet c d t → cos (d' * (π / c')) ≤
        (Complex.exp (φ * Complex.I) * ZMod.stdAddChar (-(x * (d : ZMod c)))).re) ∧
      (x ∉ preimageSet c d t →
        (Complex.exp (φ * Complex.I) * ZMod.stdAddChar (-(x * (d : ZMod c)))).re ≤
          cos (d' * (π / c'))) ∧
      (|φ - (2 * t + d' - 1) * (π / c')| < π / c' → x ∉ preimageSet c d t →
        (Complex.exp (φ * Complex.I) * ZMod.stdAddChar (-(x * (d : ZMod c)))).re <
          cos (d' * (π / c'))) := by
  rw [re_exp_mul_stdAddChar hc hd hg0 hc'0, mem_preimageSet_iff_emod hg hc hd hg0 hdc]
  have m0 : 0 ≤ ((x.val * d' : ℤ) - t) % c' := Int.emod_nonneg _ (by omega)
  have m1 : ((x.val * d' : ℤ) - t) % c' < c' := Int.emod_lt_of_pos _ (by omega)
  set m := ((x.val * d' : ℤ) - t) % c'
  set δ := π / c' with hδdef
  have hδ : 0 < δ := by positivity
  have hπ : π = c' * δ := by rw [hδdef]; field_simp
  set ψ := φ - (2 * t + d' - 1) * δ
  have hdc' : (d' : ℝ) ≤ c' := by exact_mod_cast hdc
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast m0
  have hm1 : (m : ℝ) ≤ c' - 1 := by
    have : m ≤ (c' : ℤ) - 1 := by omega
    exact_mod_cast this
  refine ⟨fun hin => ?_, fun hout => ?_, fun hlt hout => ?_⟩
  · have hm : (m : ℝ) ≤ d' - 1 := by
      have : m ≤ (d' : ℤ) - 1 := by omega
      exact_mod_cast this
    apply cos_le_cos_of_abs_le'
    · rw [abs_le] at ht ⊢
      constructor <;> nlinarith
    · rw [hπ]
      nlinarith
  · have hm : (d' : ℝ) ≤ m := by
      have : (d' : ℤ) ≤ m := by omega
      exact_mod_cast this
    rw [abs_le] at ht
    apply cos_le_of_le_of_le (by positivity) <;> nlinarith
  · have hm : (d' : ℝ) ≤ m := by
      have : (d' : ℤ) ≤ m := by omega
      exact_mod_cast this
    rw [abs_lt] at hlt
    apply cos_lt_of_lt_of_lt (by positivity) <;> nlinarith

theorem exists_abs_sub_le (hc'0 : 0 < c') (φ : ℝ) :
    ∃ t : ℤ, |φ - (2 * t + d' - 1) * (π / c')| ≤ π / c' := by
  set u := (φ / (π / c') - (d' - 1)) / 2
  have hδ : 0 < π / c' := by positivity
  refine ⟨round u, ?_⟩
  have h := abs_sub_round u
  have e : φ - (2 * (round u : ℝ) + d' - 1) * (π / c') = 2 * (π / c') * (u - round u) := by
    simp only [u]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (π / c'))]
  nlinarith

/-- Turning `S` by `-arg S` makes it real and nonnegative. -/
theorem exp_neg_arg_mul (S : ℂ) : Complex.exp ((-Complex.arg S : ℝ) * Complex.I) * S = ‖S‖ := by
  nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I S]
  rw [mul_left_comm, ← Complex.exp_add,
    show ((-Complex.arg S : ℝ) : ℂ) * Complex.I + Complex.arg S * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, mul_one]

theorem eq_of_re_eq_norm {z w : ℂ} (hz : z.re = ‖z‖) (hw : w.re = ‖w‖) (h : ‖z‖ = ‖w‖) :
    z = w := by
  have im0 : ∀ v : ℂ, v.re = ‖v‖ → v.im = 0 := by
    intro v hv
    have e := Complex.sq_norm_sub_sq_re v
    rw [← hv, sub_self] at e
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e.symm
  exact Complex.ext (by rw [hz, hw, h]) (by rw [im0 z hz, im0 w hw])

theorem re_mul_sum (φ : ℝ) (B : Finset (ZMod c)) :
    (Complex.exp (φ * Complex.I) * ∑ x ∈ B, ZMod.stdAddChar (-(x * (d : ZMod c)))).re =
      ∑ x ∈ B, (Complex.exp (φ * Complex.I) * ZMod.stdAddChar (-(x * (d : ZMod c)))).re := by
  rw [mul_sum, Complex.re_sum]

/-- The inequality: no set of `d` notes has a larger coefficient at `d` than `preimageSet c d t`. -/
theorem norm_sum_le_norm_sum_preimageSet (hg : Nat.gcd c d = g) (hc : c = g * c')
    (hd : d = g * d') (hg0 : 0 < g) (hdc : d' ≤ c') (hcop : Nat.Coprime c' d') {y : ZMod c}
    (hy : (d : ZMod c) * y = g) (B : Finset (ZMod c)) (hB : B.card = d) (t₀ : ℤ) :
    ‖∑ x ∈ B, ZMod.stdAddChar (-(x * (d : ZMod c)))‖ ≤
      ‖∑ x ∈ preimageSet c d t₀, ZMod.stdAddChar (-(x * (d : ZMod c)))‖ := by
  have hc'0 : 0 < c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · exact absurd (by rw [hc, h, mul_zero]) (NeZero.ne c)
    · exact h
  set S := ∑ x ∈ B, ZMod.stdAddChar (-(x * (d : ZMod c)))
  set φ : ℝ := -Complex.arg S
  obtain ⟨t, ht⟩ := exists_abs_sub_le (d' := d') hc'0 φ
  have hT := re_threshold hg hc hd hg0 hdc hc'0 φ t ht
  calc ‖S‖ = (Complex.exp (φ * Complex.I) * S).re := by
        rw [exp_neg_arg_mul]; simp
    _ = _ := re_mul_sum φ B
    _ ≤ ∑ x ∈ preimageSet c d t,
          (Complex.exp (φ * Complex.I) * ZMod.stdAddChar (-(x * (d : ZMod c)))).re :=
        sum_le_sum_of_threshold (by rw [hB, card_preimageSet hg hc hd hg0 hdc hcop hy])
          (fun x hx => (hT x).1 hx) (fun x _ hx => (hT x).2.1 hx)
    _ = _ := (re_mul_sum φ _).symm
    _ ≤ _ := Complex.re_le_norm _
    _ = _ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          norm_sum_preimageSet hg hc hd hg0 hdc hcop hy]

/-- The equality: a set of `d` notes whose coefficient at `d` is largest is a `preimageSet`. -/
theorem exists_eq_preimageSet_of_forall_norm_le (hg : Nat.gcd c d = g) (hc : c = g * c')
    (hd : d = g * d') (hg0 : 0 < g) (hdc : d' ≤ c') (hcop : Nat.Coprime c' d') {y : ZMod c}
    (hy : (d : ZMod c) * y = g) (hd0 : 0 < d) (hdc' : d < c) (A : Finset (ZMod c))
    (hA : A.card = d)
    (hmax : ∀ B : Finset (ZMod c), B.card = d →
      ‖∑ x ∈ B, ZMod.stdAddChar (-(x * (d : ZMod c)))‖ ≤
        ‖∑ x ∈ A, ZMod.stdAddChar (-(x * (d : ZMod c)))‖) :
    ∃ t : ℤ, A = preimageSet c d t := by
  have hc'0 : 0 < c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · exact absurd (by rw [hc, h, mul_zero]) (NeZero.ne c)
    · exact h
  have hcard := card_preimageSet hg hc hd hg0 hdc hcop hy
  set S := fun B : Finset (ZMod c) => ∑ x ∈ B, ZMod.stdAddChar (-(x * (d : ZMod c))) with hSdef
  set φ : ℝ := -Complex.arg (S A)
  set e := Complex.exp (φ * Complex.I)
  set r := fun x : ZMod c => (e * ZMod.stdAddChar (-(x * (d : ZMod c)))).re
  have hre : ∀ B, (e * S B).re = ∑ x ∈ B, r x := fun B => re_mul_sum φ B
  have hnorm : ∀ B, ‖e * S B‖ = ‖S B‖ := fun B => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨t, ht⟩ := exists_abs_sub_le (d' := d') hc'0 φ
  have hT := re_threshold hg hc hd hg0 hdc hc'0 φ t ht
  have c1 : ‖S A‖ = ∑ x ∈ A, r x := by
    rw [← hre, exp_neg_arg_mul]; simp
  have c2 : ∑ x ∈ A, r x ≤ ∑ x ∈ preimageSet c d t, r x :=
    sum_le_sum_of_threshold (by rw [hA, hcard]) (fun x hx => (hT x).1 hx)
      (fun x _ hx => (hT x).2.1 hx)
  have c3 : (e * S (preimageSet c d t)).re ≤ ‖S (preimageSet c d t)‖ := by
    rw [← hnorm]; exact Complex.re_le_norm _
  have c4 : ‖S (preimageSet c d t)‖ ≤ ‖S A‖ := hmax _ (hcard t)
  rw [hre] at c3
  by_cases hlt : |φ - (2 * t + d' - 1) * (π / c')| < π / c'
  · refine ⟨t, by_contra fun hne => ?_⟩
    have := sum_lt_sum_of_threshold (hA.trans (hcard t).symm) hne (r := r)
      (fun x hx => (hT x).1 hx) (fun x _ hx => (hT x).2.2 hlt hx)
    linarith
  · exfalso
    have heq : |φ - (2 * t + d' - 1) * (π / c')| = π / c' := le_antisymm ht (not_lt.1 hlt)
    obtain ⟨t', ht', hne⟩ : ∃ t' : ℤ, |φ - (2 * t' + d' - 1) * (π / c')| ≤ π / c' ∧
        S (preimageSet c d t') ≠ S (preimageSet c d t) := by
      rcases (abs_eq (by positivity)).1 heq with h | h
      · refine ⟨t + 1, ?_, sum_preimageSet_add_one_ne hg hc hd hg0 hdc hcop hy hd0 hdc' t⟩
        push_cast
        rw [show φ - (2 * ((t : ℝ) + 1) + d' - 1) * (π / c') =
          (φ - (2 * t + d' - 1) * (π / c')) - 2 * (π / c') by ring, h, abs_le]
        constructor <;> linarith [show 0 < π / (c' : ℝ) by positivity]
      · refine ⟨t - 1, ?_, fun h' => sum_preimageSet_add_one_ne hg hc hd hg0 hdc hcop hy hd0
          hdc' (t - 1) (by rw [sub_add_cancel]; exact h'.symm)⟩
        push_cast
        rw [show φ - (2 * ((t : ℝ) - 1) + d' - 1) * (π / c') =
          (φ - (2 * t + d' - 1) * (π / c')) + 2 * (π / c') by ring, h, abs_le]
        constructor <;> linarith [show 0 < π / (c' : ℝ) by positivity]
    have hT' := re_threshold hg hc hd hg0 hdc hc'0 φ t' ht'
    have e1 : ∑ x ∈ preimageSet c d t, r x ≤ ∑ x ∈ preimageSet c d t', r x :=
      sum_le_sum_of_threshold ((hcard t).trans (hcard t').symm) (fun x hx => (hT' x).1 hx)
        (fun x _ hx => (hT' x).2.1 hx)
    have e2 : ∑ x ∈ preimageSet c d t', r x ≤ ∑ x ∈ preimageSet c d t, r x :=
      sum_le_sum_of_threshold ((hcard t').trans (hcard t).symm) (fun x hx => (hT x).1 hx)
        (fun x _ hx => (hT x).2.1 hx)
    have hn := norm_sum_preimageSet hg hc hd hg0 hdc hcop hy t t'
    have z1 : (e * S (preimageSet c d t)).re = ‖e * S (preimageSet c d t)‖ := by
      rw [hre, hnorm]; linarith
    have z2 : (e * S (preimageSet c d t')).re = ‖e * S (preimageSet c d t')‖ := by
      rw [hre, hnorm]; linarith
    have := eq_of_re_eq_norm z1 z2 (by rw [hnorm, hnorm]; exact hn)
    exact hne (mul_left_cancel₀ (Complex.exp_ne_zero _) this).symm

end Sets

section Main

variable {c : ℕ} [NeZero c]

/-- A set of notes on a note clock of `c` notes is maximally even, in the form of Amiot's Thm 10
(`isMaximallyEven_iff_preimage`): with `d` its number of notes, it is `preimageSet c d t` for some
`t`. `isMaximallyEven_iff_isMaximallyEvenSet` says this is `IsMaximallyEven` of its notes read
upward. -/
def IsMaximallyEvenSet (A : Finset (ZMod c)) : Prop :=
  ∃ t : ℤ, A = preimageSet c A.card t

/-- **Maximally even is largest Fourier coefficient** (Amiot 2016, Thm 4.28 p. 109; Amiot 2007, Thm 3.9, p. 169).
A set `A` of `d` notes on a note clock of `c` notes is maximally even exactly when the size of the
`d`-th Fourier coefficient of its indicator is at least that of every set of `d` notes. -/
theorem isMaximallyEvenSet_iff_forall_norm_dft_le (A : Finset (ZMod c)) :
    IsMaximallyEvenSet A ↔ ∀ B : Finset (ZMod c), B.card = A.card →
      ‖ZMod.dft ((B : Set (ZMod c)).indicator (1 : ZMod c → ℂ)) (A.card : ZMod c)‖ ≤
        ‖ZMod.dft ((A : Set (ZMod c)).indicator (1 : ZMod c → ℂ)) (A.card : ZMod c)‖ := by
  simp_rw [ZMod.dft_indicator_apply]
  unfold IsMaximallyEvenSet
  generalize hd : A.card = d
  have hdc : d ≤ c := hd ▸ (card_le_univ A).trans (ZMod.card c).le
  rcases Nat.eq_zero_or_pos d with h0 | hd0
  · subst h0
    have hA : A = ∅ := card_eq_zero.1 hd
    refine ⟨fun _ B hB => by rw [card_eq_zero.1 hB, hA], fun _ => ⟨0, ?_⟩⟩
    ext x
    simp [hA, mem_preimageSet]
  rcases eq_or_lt_of_le hdc with hdc' | hdc'
  · have hA : A = univ := eq_univ_of_card A (by rw [hd, hdc', ZMod.card])
    refine ⟨fun _ B hB => ?_, fun _ => ⟨0, ?_⟩⟩
    · rw [eq_univ_of_card B (by rw [hB, hdc', ZMod.card]), hA]
    · ext x
      simp only [hA, mem_univ, true_iff, mem_preimageSet]
      refine ⟨0, by rw [hdc', Nat.gcd_self, Nat.div_self (by omega)]; omega, ?_⟩
      rw [hdc', Nat.gcd_self, ZMod.natCast_self]
      push_cast
      rw [ZMod.natCast_self]
      ring
  -- the main case `0 < d < c`
  set g := Nat.gcd c d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right c hd0
  have hc : c = g * (c / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c d)).symm
  have hd' : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c d)).symm
  have hcop : Nat.Coprime (c / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg0
  have hdc'' : d / g ≤ c / g := Nat.div_le_div_right hdc
  have hy : (d : ZMod c) * ((Nat.gcdB c d : ℤ) : ZMod c) = g := by
    have h := congrArg (Int.cast : ℤ → ZMod c) (Nat.gcd_eq_gcd_ab c d)
    push_cast at h
    rw [ZMod.natCast_self, zero_mul, zero_add] at h
    exact h.symm
  constructor
  · rintro ⟨t, ht⟩ B hB
    rw [ht]
    exact norm_sum_le_norm_sum_preimageSet hg.symm hc hd' hg0 hdc'' hcop hy B hB t
  · intro h
    exact exists_eq_preimageSet_of_forall_norm_le hg.symm hc hd' hg0 hdc'' hcop hy hd0 hdc' A hd h

/-- The bridge to `IsMaximallyEven`: a rising scale `a` of `d` notes going once round the note
clock (`0 < d ≤ c`) is maximally even exactly when the set `A` of its pitch classes is
`IsMaximallyEvenSet`. -/
theorem isMaximallyEven_iff_isMaximallyEvenSet {d : ℕ} {a : ℤ → ℤ} (hd : 0 < d) (hdc : d ≤ c)
    (hc : IsCyclic c d a) (hs : StrictMono a) {A : Finset (ZMod c)}
    (hA : ∀ x : ℤ, x ∈ Set.range a ↔ (x : ZMod c) ∈ A) (hcard : A.card = d) :
    IsMaximallyEven a ↔ IsMaximallyEvenSet A := by
  rw [isMaximallyEven_iff_preimage (by exact_mod_cast hd) (by exact_mod_cast hdc) hc hs]
  unfold IsMaximallyEvenSet
  rw [hcard, Int.gcd_natCast_natCast, ← Int.natCast_div]
  refine exists_congr fun t => ?_
  have key : ∀ x : ℤ, (∃ s : ℤ, 0 ≤ s ∧ s < ((d / Nat.gcd c d : ℕ) : ℤ) ∧
      (d : ℤ) * x ≡ Nat.gcd c d * (t + s) [ZMOD c]) ↔ (x : ZMod c) ∈ preimageSet c d t := by
    intro x
    rw [mem_preimageSet]
    constructor
    · rintro ⟨s, hs0, hs1, hmod⟩
      refine ⟨s.toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg hs0]
      have := (ZMod.intCast_eq_intCast_iff _ _ c).2 hmod
      push_cast at this ⊢
      exact this
    · rintro ⟨s, hs, hmod⟩
      refine ⟨s, by omega, by exact_mod_cast hs, (ZMod.intCast_eq_intCast_iff _ _ c).1 ?_⟩
      push_cast at hmod ⊢
      exact hmod
  constructor
  · intro h
    ext y
    have := h (y.val : ℤ)
    rw [key, hA] at this
    simpa [ZMod.natCast_zmod_val] using this
  · intro h x
    rw [key, hA, ← h]

/-- **Maximally even is largest Fourier coefficient**, for a scale read upward: a rising scale `a`
of `d` notes going once round a note clock of `c` notes (`0 < d ≤ c`), with set of pitch classes
`A`, is maximally even exactly when no set of `d` notes has a larger `d`-th Fourier coefficient
than `A`. -/
theorem isMaximallyEven_iff_forall_norm_dft_le {d : ℕ} {a : ℤ → ℤ} (hd : 0 < d) (hdc : d ≤ c)
    (hc : IsCyclic c d a) (hs : StrictMono a) {A : Finset (ZMod c)}
    (hA : ∀ x : ℤ, x ∈ Set.range a ↔ (x : ZMod c) ∈ A) (hcard : A.card = d) :
    IsMaximallyEven a ↔ ∀ B : Finset (ZMod c), B.card = d →
      ‖ZMod.dft ((B : Set (ZMod c)).indicator (1 : ZMod c → ℂ)) (d : ZMod c)‖ ≤
        ‖ZMod.dft ((A : Set (ZMod c)).indicator (1 : ZMod c → ℂ)) (d : ZMod c)‖ := by
  rw [isMaximallyEven_iff_isMaximallyEvenSet hd hdc hc hs hA hcard,
    isMaximallyEvenSet_iff_forall_norm_dft_le, hcard]

end Main

end MaximallyEven
