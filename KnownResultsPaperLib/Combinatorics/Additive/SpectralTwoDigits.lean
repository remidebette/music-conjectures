module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLevelMatching
public import KnownResults.Analysis.Matrix.EqualProjections
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection

/-!
# Spectral pairs with two base-`p` digits: the levels match

Work in progress towards Fuglede's conjecture on 90 pulses and the 30-onset case on 180 pulses,
following A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, §§3-4 pp. 5-8 (Lemmas 2, 3 p. 5; 4, 5 p. 6;
6 p. 7; Proposition 7 pp. 7-8).

The setting is a spectral pair in coordinates `(z, x)` and `(w, y)`, with `z, w` modulo `p ^ 2`
and `x, y` modulo `b`, of size `k = p c` with `p ∤ c` and `b < p c` (Uyar's condition (5), for
`n = 2` and `v = 1`). Level 1 of the rows means that the characters of order `p` of `z` sum to `0`
over the rows (`PureOne`); the same for the columns.

**Lemma 3, for two digits** (`pureOne_iff_not_pureOne`). Level 1 belongs to exactly one of
the rows and the columns.

* Not both: the classes modulo `p` then all have `c` elements, and the Gram matrix of a class of
  rows over a class of columns is `k` times an idempotent, whose trace is a natural number: so
  `k ∣ c²`, against `p ∤ c` (Uyar's Lemma 2, the rank identity (6)).
* Not neither: two rows of one class modulo `p` with the same `x` would make level 1 belong to
  the columns; so no value repeats in a class, and the Gram matrix of a class of rows over a class
  of columns has squared norm `k ≤ b` (the Fourier bound of `SpectralLevelMatching.lean`), against
  `b < p c`.

**Lemma 5, for two digits** (`Qc_eq_of_not_pureOne`). When level 1 is in the columns, let `Q_t`
be the sum of `C(a, a', β)` over the columns with `w ≡ t` modulo `p`, for two rows of one class
modulo `p` of the rows. Then the `Q_t` are all equal. Off the blocks (rows with different `z`) it
is the child test; on the blocks it is Lemma 4 (`KnownResults/Analysis/Matrix/EqualProjections.lean`), with
`∑_t D_t = k` from the orthogonality of the rows, and `D_t ≤ b < k` from the Fourier bound, as
no value of `x` repeats in a block and no value of `y` in a class of columns (Uyar's bound (11)).
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace TwoDigits

open UnusedPrime UnusedPrimePow LevelMatching

/-! ### Idempotents have a natural trace -/

/-- If `G² = k G` on a finite set, the trace of `G` is `k` times a natural number. -/
theorem exists_trace_eq_mul_nat {ι : Type*} (s : Finset ι) (G : ι → ι → ℂ) {k : ℂ} (hk : k ≠ 0)
    (h : ∀ a ∈ s, ∀ a' ∈ s, ∑ a'' ∈ s, G a a'' * G a'' a' = k * G a a') :
    ∃ r : ℕ, ∑ a ∈ s, G a a = k * r := by
  classical
  let P : Matrix s s ℂ := Matrix.of fun i j => G i j / k
  have hP : P * P = P := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, Matrix.of_apply]
    rw [Finset.sum_coe_sort s (fun a => G i a / k * (G a j / k))]
    have := h i i.2 j j.2
    rw [show ∑ a ∈ s, G i a / k * (G a j / k) = (∑ a ∈ s, G i a * G a j) / k ^ 2 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, this]
    field_simp
  have he : IsIdempotentElem P.mulVecLin := by
    unfold IsIdempotentElem
    rw [← sq, ← Matrix.mulVecLin_pow, sq, hP]
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ he).trace
  rw [Matrix.trace_mulVecLin_eq] at htr
  refine ⟨Module.finrank ℂ (LinearMap.range P.mulVecLin), ?_⟩
  rw [← htr, Matrix.trace]
  simp only [Matrix.diag, P, Matrix.of_apply]
  rw [Finset.sum_coe_sort s (fun a => G a a / k), ← Finset.sum_div]
  field_simp

/-! ### The setting -/

variable {ι κ : Type*} {p b : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι}
  {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (1 + 1))}
  {w : κ → ZMod (p ^ (1 + 1))}

variable (A z) in
/-- Level 1 of the rows: the characters of order `p` of `z` sum to `0`, for every twist. -/
def PureOne : Prop :=
  ∀ u : ℕ, ¬ p ∣ u → ∑ a ∈ A, stdAddChar ((u : ZMod (p ^ (1 + 1))) * ((p : ZMod _) * z a)) = 0

/-- The orthogonality of the columns, untwisted, from the orthogonality with twists. -/
theorem colOrth_of_rowOrth_swap (hcol : RowOrth B A y x (1 + 1) w z) :
    ColOrth A B x y (1 + 1) z w := by
  intro β hβ β' hβ' hne
  have h := hcol 1 (Nat.Prime.not_dvd_one hp.out) β hβ β' hβ' hne
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cc, Nat.cast_one, one_mul, mul_comm (w β - w β'), mul_comm (y β - y β')]

/-- A class modulo `p` of the rows, and of the columns. -/
def rowClass (A : Finset ι) (z : ι → ZMod (p ^ (1 + 1))) (α : ℕ) : Finset ι :=
  A.filter fun a => (z a).val % p = α

/-- The classes modulo `p` all have `|A| / p` elements at level 1. -/
theorem card_rowClass_mul (hpure : PureOne A z) {α : ℕ} (hα : α < p) :
    (rowClass A z α).card * p = A.card := by
  classical
  set α' : ZMod (p ^ (1 + 1)) := ((α : ℕ) : ZMod (p ^ (1 + 1)))
  have hα' : α'.val % p = α := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hα
      (Nat.le_self_pow (by norm_num) p)), Nat.mod_eq_of_lt hα]
  have h0 : ∑ u ∈ (Finset.range (p ^ (1 + 1))).filter (fun u => ¬ p ∣ u), ∑ a ∈ A,
      stdAddChar ((u : ZMod (p ^ (1 + 1))) * ((p : ZMod _) * (z a - α'))) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have h1 := hpure u (Finset.mem_filter.1 hu).2
    rw [show ∑ a ∈ A, stdAddChar ((u : ZMod (p ^ (1 + 1))) * ((p : ZMod _) * (z a - α'))) =
        stdAddChar (-((u : ZMod (p ^ (1 + 1))) * ((p : ZMod _) * α'))) *
          ∑ a ∈ A, stdAddChar ((u : ZMod (p ^ (1 + 1))) * ((p : ZMod _) * z a)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring, h1, mul_zero]
  rw [Finset.sum_comm] at h0
  simp only [sum_units_stdAddChar] at h0
  have h2 : ∀ a, (p : ZMod (p ^ (1 + 1))) * ((p : ZMod _) * (z a - α')) = 0 := fun a => by
    rw [← mul_assoc, ← Nat.cast_mul, ← sq, ZMod.natCast_self, zero_mul]
  simp only [h2, ite_true, natCast_mul_eq_zero_iff, red_eq_zero_iff, pow_one,
    dvd_val_sub_iff (dvd_pow_self p (by norm_num : 1 + 1 ≠ 0)), hα', Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter] at h0
  have h3 : ((rowClass A z α).card : ℂ) * p = A.card := by
    rw [rowClass]
    have hp0 : ((p ^ 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.out.pos 1).ne'
    push_cast at h0 hp0
    have : (p : ℂ) * (((A.filter fun a => (z a).val % p = α).card : ℂ) * p - A.card) = 0 := by
      linear_combination h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by simpa using hp0))
  exact_mod_cast h3

/-- A class modulo `p` of the columns. -/
def colClass (B : Finset κ) (w : κ → ZMod (p ^ (1 + 1))) (w₀ : ZMod (p ^ (1 + 1))) : Finset κ :=
  B.filter fun β => (w β).val % p = w₀.val % p

theorem mod_eq_iff_dvd (t t' : ZMod (p ^ (1 + 1))) : t.val % p = t'.val % p ↔ p ∣ (t - t').val :=
  (dvd_val_sub_iff (dvd_pow_self p (by norm_num : 1 + 1 ≠ 0)) t t').symm

/-- **Lemma 2, the blocks.** Rows in different classes modulo `p` are orthogonal over a class
modulo `p` of the columns. -/
theorem gram_colClass_eq_zero (hrow : RowOrth A B x y (1 + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (hne : (z a).val % p ≠ (z a').val % p) (w₀ : ZMod (p ^ (1 + 1))) :
    gram (x := x) (y := y) z w (colClass B w w₀) a a' = 0 := by
  have hdp : ¬ p ∣ (z a - z a').val := by rwa [← mod_eq_iff_dvd]
  have h := sum_phase_eq_zero (n := 1) (j := 2) hrow ha ha' (fun h => hne (by rw [h]))
    (by norm_num) (by norm_num) (by simp) hdp w₀
  simpa [gram, colClass] using h

theorem gram_self (Bs : Finset κ) (a : ι) : gram (x := x) (y := y) z w Bs a a = Bs.card := by
  simp [gram, cc]

theorem conj_gram (Bs : Finset κ) (a a' : ι) :
    starRingEnd ℂ (gram (x := x) (y := y) z w Bs a a') = gram (x := x) (y := y) z w Bs a' a := by
  simp only [gram, map_sum, map_mul, conj_cc, ← AddChar.map_neg_eq_conj]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 2
  ring

/-- **Lemma 2.** Within a class of rows, the Gram matrix over a class of columns squares to `k`
times itself. -/
theorem sum_gram_rowClass (hrow : RowOrth A B x y (1 + 1) z w)
    (hcol : RowOrth B A y x (1 + 1) w z) (w₀ : ZMod (p ^ (1 + 1))) {α : ℕ} {a a' : ι}
    (ha : a ∈ rowClass A z α) (_ha' : a' ∈ rowClass A z α) :
    ∑ a'' ∈ rowClass A z α, gram (x := x) (y := y) z w (colClass B w w₀) a a'' *
      gram (x := x) (y := y) z w (colClass B w w₀) a'' a' =
        A.card * gram (x := x) (y := y) z w (colClass B w w₀) a a' := by
  classical
  have h := sum_gram_mul_gram (colOrth_of_rowOrth_swap hcol)
    (Finset.filter_subset _ _ : colClass B w w₀ ⊆ B) a a'
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a'' => (z a'').val % p = α),
    Finset.sum_eq_zero (s := A.filter fun a'' => ¬ (z a'').val % p = α) fun a'' ha'' => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha''
      have h0 := gram_colClass_eq_zero (x := x) (y := y) hrow (Finset.mem_filter.1 ha).1 h1
        (by rw [(Finset.mem_filter.1 ha).2]; exact Ne.symm h2) w₀
      unfold colClass at h0
      rw [h0, zero_mul], add_zero] at h
  exact h

/-- **Lemma 2, the rank identity (6).** `k` divides `|A_α| |B_β|`. -/
theorem exists_card_mul_card (hrow : RowOrth A B x y (1 + 1) z w)
    (hcol : RowOrth B A y x (1 + 1) w z) (hA : A.card ≠ 0) (w₀ : ZMod (p ^ (1 + 1))) (α : ℕ) :
    ∃ r : ℕ, (rowClass A z α).card * (colClass B w w₀).card = A.card * r := by
  obtain ⟨r, hr⟩ := exists_trace_eq_mul_nat (rowClass A z α)
    (gram (x := x) (y := y) z w (colClass B w w₀)) (Nat.cast_ne_zero.2 hA)
    fun a ha a' ha' => sum_gram_rowClass hrow hcol w₀ ha ha'
  refine ⟨r, ?_⟩
  simp only [gram_self, Finset.sum_const, nsmul_eq_mul] at hr
  exact_mod_cast hr

/-- Two rows of one class modulo `p` with the same `x` would put level 1 in the columns. -/
theorem x_ne_of_not_pureOne (hrow : RowOrth A B x y (1 + 1) z w) (hB : B.card ≠ 0)
    (hpure : ¬ PureOne B w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A) (haa : a ≠ a')
    (hcl : (z a).val % p = (z a').val % p) : x a ≠ x a' := by
  intro hx
  have hcc : ∀ β, cc x y a a' β = 1 := fun β => by simp [cc, hx]
  by_cases hz : z a = z a'
  · have h := hrow 1 (Nat.Prime.not_dvd_one hp.out) a ha a' ha' haa
    simp only [hz, sub_self, mul_zero, zero_mul, AddChar.map_zero_eq_one, hcc,
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h
    exact hB h
  apply hpure
  intro u' hu'
  obtain ⟨d, hd⟩ := (mod_eq_iff_dvd _ _).1 hcl
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hz (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (by simpa using hd)))
  have hdp : ¬ p ∣ d := by
    rintro ⟨e, rfl⟩
    have := (z a - z a').val_lt
    rw [hd] at this
    have h2 : p * (p * e) < p ^ (1 + 1) := this
    rw [show p ^ (1 + 1) = p * p by ring] at h2
    have h3 : p * e < p := Nat.lt_of_mul_lt_mul_left h2
    have h4 : e = 0 := by
      by_contra he
      exact absurd h3 (not_lt.2 (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero he)))
    exact hd0 (by rw [h4, mul_zero])
  have hdz : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set u : ℕ := ((u' : ZMod p) * (d : ZMod p)⁻¹).val
  have hu : (u : ZMod p) * d = u' := by
    simp only [u, ZMod.natCast_zmod_val]
    field_simp
  have hup : ¬ p ∣ u := by
    rw [← ZMod.natCast_eq_zero_iff]
    intro h0
    rw [h0, zero_mul] at hu
    exact hu' ((ZMod.natCast_eq_zero_iff _ _).1 hu.symm)
  have h := hrow u hup a ha a' ha' haa
  rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hcc, mul_one]
  congr 1
  have h1 : (z a - z a') = ((p * d : ℕ) : ZMod (p ^ (1 + 1))) := by
    rw [← hd, ZMod.natCast_zmod_val]
  have key : (u : ZMod (p ^ (1 + 1))) * ((p * d : ℕ) : ZMod (p ^ (1 + 1))) =
      (u' : ZMod (p ^ (1 + 1))) * p := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff,
      show u' * p = p * u' by ring, show u * (p * d) = p * (u * d) by ring,
      show p ^ (1 + 1) = p * p by ring]
    exact Nat.ModEq.mul_left' p ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact hu))
  rw [h1, key, mul_assoc]

/-- **The norm bound of Lemma 3.** A class of rows and a class of columns, with no value of `x`
repeated more than `M_A` times and no value of `y` more than `M_B` times: `k ≤ b M_A M_B`. -/
theorem card_le_of_mult (hrow : RowOrth A B x y (1 + 1) z w) (hcol : RowOrth B A y x (1 + 1) w z)
    {α : ℕ} {a₀ : ι} (ha₀ : a₀ ∈ rowClass A z α) {w₀ : ZMod (p ^ (1 + 1))}
    (hBc : (colClass B w w₀).Nonempty) {MA MB : ℕ}
    (hMA : ∀ t, ((rowClass A z α).filter fun a => x a = t).card ≤ MA)
    (hMB : ∀ s, ((colClass B w w₀).filter fun β => y β = s).card ≤ MB) :
    A.card ≤ b * MA * MB := by
  classical
  set Bc := colClass B w w₀
  have hG : ∑ a ∈ rowClass A z α, ‖gram (x := x) (y := y) z w Bc a a₀‖ ^ 2 =
      A.card * Bc.card := by
    have h := sum_gram_rowClass hrow hcol w₀ ha₀ ha₀
    rw [gram_self] at h
    apply Complex.ofReal_injective
    push_cast
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.mul_conj', conj_gram, mul_comm]
  have hphase : ∀ a ∈ rowClass A z α, ‖gram (x := x) (y := y) z w Bc a a₀‖ =
      ‖∑ β ∈ Bc, stdAddChar (x a * y β) * stdAddChar (-(x a₀ * y β))‖ := by
    intro a ha
    have hcl : (z a).val % p = (z a₀).val % p := by
      rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 ha₀).2]
    have h1 : gram (x := x) (y := y) z w Bc a a₀ = stdAddChar ((z a - z a₀) * w₀) *
        ∑ β ∈ Bc, stdAddChar (x a * y β) * stdAddChar (-(x a₀ * y β)) := by
      rw [gram, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hβ' := (Finset.mem_filter.1 hβ).2
      have hr : red p 1 (w β - w₀) = 0 := by
        rw [red_eq_zero_iff, pow_one]
        exact (mod_eq_iff_dvd _ _).1 hβ'
      have h2 : (z a - z a₀) * (w β - w₀) = 0 :=
        mul_eq_zero_of_low_of_red ((low_eq_zero_iff _).2 ((mod_eq_iff_dvd _ _).1 hcl)) hr
      rw [show (z a - z a₀) * w β = (z a - z a₀) * w₀ by linear_combination h2, cc,
        show (x a - x a₀) * y β = x a * y β + -(x a₀ * y β) by ring, AddChar.map_add_eq_mul]
    rw [h1, norm_mul, AddChar.norm_apply, one_mul]
  have hF := sum_norm_sq_le (rowClass A z α) Bc x y hMA hMB fun β => stdAddChar (-(x a₀ * y β))
  simp only [AddChar.norm_apply, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hF
  have h3 : (A.card : ℝ) * Bc.card ≤ b * MA * MB * Bc.card := by
    rw [← hG]
    calc ∑ a ∈ rowClass A z α, ‖gram (x := x) (y := y) z w Bc a a₀‖ ^ 2
        = ∑ a ∈ rowClass A z α,
            ‖∑ β ∈ Bc, stdAddChar (x a * y β) * stdAddChar (-(x a₀ * y β))‖ ^ 2 :=
          Finset.sum_congr rfl fun a ha => by rw [hphase a ha]
      _ ≤ _ := hF
  have hpos : (0 : ℝ) < Bc.card := by exact_mod_cast hBc.card_pos
  exact_mod_cast le_of_mul_le_mul_right h3 hpos

/-- **Lemma 3, for two digits.** Level 1 belongs to exactly one of the rows and the columns. -/
theorem pureOne_iff_not_pureOne (hrow : RowOrth A B x y (1 + 1) z w)
    (hcol : RowOrth B A y x (1 + 1) w z) {c : ℕ} (hA : A.card = p * c) (hB : B.card = p * c)
    (hc : ¬ p ∣ c) (hb : b < p * c) : PureOne A z ↔ ¬ PureOne B w := by
  classical
  have hc0 : c ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have hA0 : A.card ≠ 0 := by rw [hA]; exact mul_ne_zero hp.out.ne_zero hc0
  have hB0 : B.card ≠ 0 := by rw [hB]; exact mul_ne_zero hp.out.ne_zero hc0
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hA0)
  obtain ⟨β₀, hβ₀⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hB0)
  have ha₀c : a₀ ∈ rowClass A z ((z a₀).val % p) := Finset.mem_filter.2 ⟨ha₀, rfl⟩
  have hβ₀c : (colClass B w (w β₀)).Nonempty := ⟨β₀, Finset.mem_filter.2 ⟨hβ₀, rfl⟩⟩
  constructor
  · intro hpA hpB
    have hlt : (z a₀).val % p < p := Nat.mod_lt _ hp.out.pos
    have h1 := card_rowClass_mul hpA hlt
    have h2 := card_rowClass_mul hpB (Nat.mod_lt (w β₀).val hp.out.pos)
    obtain ⟨r, hr⟩ := exists_card_mul_card hrow hcol hA0 (w β₀) ((z a₀).val % p)
    have h3 : (rowClass A z ((z a₀).val % p)).card = c := by
      rw [hA] at h1; exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [h1]; ring)
    have h4 : (colClass B w (w β₀)).card = c := by
      have h5 : colClass B w (w β₀) = rowClass B w ((w β₀).val % p) := rfl
      rw [hB] at h2
      rw [h5]
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [h2]; ring)
    rw [h3, h4, hA, mul_assoc] at hr
    exact hc ⟨r, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc0) (by rw [hr]; ring)⟩
  · intro hpB
    by_contra hpA
    have hMA : ∀ t, ((rowClass A z ((z a₀).val % p)).filter fun a => x a = t).card ≤ 1 := by
      intro t
      refine Finset.card_le_one.2 fun a ha a' ha' => ?_
      by_contra haa
      obtain ⟨⟨haA, hacl⟩, hat⟩ := Finset.mem_filter.1 ha |>.imp_left Finset.mem_filter.1
      obtain ⟨⟨ha'A, ha'cl⟩, ha't⟩ := Finset.mem_filter.1 ha' |>.imp_left Finset.mem_filter.1
      exact x_ne_of_not_pureOne hrow hB0 hpB haA ha'A haa (by rw [hacl, ha'cl])
        (by rw [hat, ha't])
    have hMB : ∀ s, ((colClass B w (w β₀)).filter fun β => y β = s).card ≤ 1 := by
      intro s
      refine Finset.card_le_one.2 fun β hβ β' hβ' => ?_
      by_contra hbb
      obtain ⟨⟨hβB, hβcl⟩, hβs⟩ := Finset.mem_filter.1 hβ |>.imp_left Finset.mem_filter.1
      obtain ⟨⟨hβ'B, hβ'cl⟩, hβ's⟩ := Finset.mem_filter.1 hβ' |>.imp_left Finset.mem_filter.1
      exact x_ne_of_not_pureOne hcol hA0 hpA hβB hβ'B hbb (by rw [hβcl, hβ'cl])
        (by rw [hβs, hβ's])
    have := card_le_of_mult hrow hcol ha₀c hβ₀c hMA hMB
    rw [hA] at this
    lia

/-! ### Lemma 5: the sums over the classes of the columns -/

variable (B x y w) in
/-- The sum of `C(a, a', β)` over the columns with `w ≡ t` modulo `p`. -/
noncomputable def Qc (t : ℕ) (a a' : ι) : ℂ :=
  ∑ β ∈ B.filter (fun β => (w β).val % p = t), cc x y a a' β

theorem sum_Qc (a a' : ι) :
    ∑ t ∈ Finset.range p, Qc B x y w t a a' = ∑ β ∈ B, cc x y a a' β := by
  unfold Qc
  exact Finset.sum_fiberwise_of_maps_to (fun β _ => Finset.mem_range.2 (Nat.mod_lt _ hp.out.pos)) _

omit hp in
theorem Qc_eq_Qj {t : ℕ} (ht : t < p) (a a' : ι) :
    Qc B x y w t a a' = Qj B x y w 1 ((t : ℕ) : ZMod (p ^ (1 + 1))) a a' := by
  unfold Qc Qj
  have h1 : ((t : ℕ) : ZMod (p ^ (1 + 1))).val % p ^ 1 = t := by
    rw [ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt (lt_of_lt_of_le ht
      (Nat.le_self_pow (by norm_num) p)), Nat.mod_eq_of_lt ht]
  rw [h1, pow_one]

/-- **Off the blocks.** Two rows of one class modulo `p` with different `z`: the sums over the
classes of columns are all equal. -/
theorem Qc_eq_of_z_ne (hrow : RowOrth A B x y (1 + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hcl : (z a).val % p = (z a').val % p) (hz : z a ≠ z a') {t s : ℕ} (ht : t < p) (hs : s < p) :
    Qc B x y w t a a' = Qc B x y w s a a' := by
  have haa : a ≠ a' := fun h => hz (by rw [h])
  obtain ⟨d, hd⟩ := (mod_eq_iff_dvd _ _).1 hcl
  have hdp : ¬ p ∣ d := by
    rintro ⟨e, rfl⟩
    have h1 := (z a - z a').val_lt
    rw [hd, show p ^ (1 + 1) = p * p by ring] at h1
    have h2 : e = 0 := by
      by_contra he
      have : p * p ≤ p * (p * e) :=
        Nat.mul_le_mul_left p (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero he))
      lia
    exact hz (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (by rw [hd, h2]; simp)))
  have hd' : (z a - z a').val = p ^ (1 + 1 - 1) * d := by rw [hd]; simp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have key : ∀ r < p, (p : ℂ) * Qc B x y w r a a' = ∑ β ∈ B, cc x y a a' β := by
    intro r hr
    rw [Qc_eq_Qj hr, mul_Qj_eq hrow ha ha' haa le_rfl (by norm_num) hd' hdp]
    unfold Qj
    simp only [Nat.sub_self, pow_zero, Nat.mod_one, Finset.filter_true]
  exact mul_left_cancel₀ hp0 ((key t ht).trans (key s hs).symm)

/-- On a block, the full sum is the orthogonality of the rows. -/
theorem sum_cc_of_z_eq [DecidableEq ι] (hrow : RowOrth A B x y (1 + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (hz : z a = z a') :
    ∑ β ∈ B, cc x y a a' β = if a = a' then (B.card : ℂ) else 0 := by
  split_ifs with haa
  · subst haa
    simp [cc]
  · have h := hrow 1 (Nat.Prime.not_dvd_one hp.out) a ha a' ha' haa
    simpa [hz] using h

theorem gram_colClass_eq_Qc {a a' : ι} (hcl : (z a).val % p = (z a').val % p) {t : ℕ}
    (ht : t < p) :
    gram (x := x) (y := y) z w (colClass B w ((t : ℕ) : ZMod (p ^ (1 + 1)))) a a' =
      stdAddChar ((z a - z a') * ((t : ℕ) : ZMod (p ^ (1 + 1)))) * Qc B x y w t a a' := by
  have h1 : ((t : ℕ) : ZMod (p ^ (1 + 1))).val % p = t := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le ht (Nat.le_self_pow (by norm_num) p)),
      Nat.mod_eq_of_lt ht]
  rw [gram, Qc, colClass, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hr : red p 1 (w β - ((t : ℕ) : ZMod (p ^ (1 + 1)))) = 0 := by
    rw [red_eq_zero_iff, pow_one]
    exact (mod_eq_iff_dvd _ _).1 (by rw [(Finset.mem_filter.1 hβ).2, h1])
  have h2 : (z a - z a') * (w β - ((t : ℕ) : ZMod (p ^ (1 + 1)))) = 0 :=
    mul_eq_zero_of_low_of_red ((low_eq_zero_iff _).2 ((mod_eq_iff_dvd _ _).1 hcl)) hr
  rw [show (z a - z a') * w β = (z a - z a') * ((t : ℕ) : ZMod (p ^ (1 + 1))) by
    linear_combination h2]

/-- **`Q_t² = k Q_t`** on a class of rows modulo `p`. -/
theorem sum_Qc_mul_Qc (hrow : RowOrth A B x y (1 + 1) z w) (hcol : RowOrth B A y x (1 + 1) w z)
    {α : ℕ} {a a' : ι} (ha : a ∈ rowClass A z α) (ha' : a' ∈ rowClass A z α) {t : ℕ}
    (ht : t < p) :
    ∑ a'' ∈ rowClass A z α, Qc B x y w t a a'' * Qc B x y w t a'' a' =
      A.card * Qc B x y w t a a' := by
  have hcl : ∀ {a₁ a₂}, a₁ ∈ rowClass A z α → a₂ ∈ rowClass A z α →
      (z a₁).val % p = (z a₂).val % p := fun h1 h2 => by
    rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
  have h := sum_gram_rowClass (x := x) (y := y) hrow hcol ((t : ℕ) : ZMod (p ^ (1 + 1))) ha ha'
  rw [gram_colClass_eq_Qc (hcl ha ha') ht,
    Finset.sum_congr rfl fun a'' ha'' => by
      rw [gram_colClass_eq_Qc (hcl ha ha'') ht, gram_colClass_eq_Qc (hcl ha'' ha') ht]] at h
  have h2 : ∀ a'', stdAddChar ((z a - z a'') * ((t : ℕ) : ZMod (p ^ (1 + 1)))) *
      Qc B x y w t a a'' * (stdAddChar ((z a'' - z a') * ((t : ℕ) : ZMod (p ^ (1 + 1)))) *
        Qc B x y w t a'' a') = stdAddChar ((z a - z a') * ((t : ℕ) : ZMod (p ^ (1 + 1)))) *
          (Qc B x y w t a a'' * Qc B x y w t a'' a') := fun a'' => by
    rw [show (z a - z a') * ((t : ℕ) : ZMod (p ^ (1 + 1))) =
      (z a - z a'') * ((t : ℕ) : ZMod (p ^ (1 + 1))) +
        (z a'' - z a') * ((t : ℕ) : ZMod (p ^ (1 + 1))) by ring, AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun a'' _ => h2 a'', ← Finset.mul_sum, mul_left_comm] at h
  exact mul_left_cancel₀ (stdAddChar_ne_zero _) h

section MatrixPart

open Matrix
open scoped ComplexOrder

/-- Two different rows with the same `z` and `x` cannot both be in a spectral pair. -/
theorem x_ne_of_z_eq (hrow : RowOrth A B x y (1 + 1) z w) (hB : B.card ≠ 0) {a a' : ι}
    (ha : a ∈ A) (ha' : a' ∈ A) (haa : a ≠ a') (hz : z a = z a') : x a ≠ x a' := by
  intro hx
  have h := hrow 1 (Nat.Prime.not_dvd_one hp.out) a ha a' ha' haa
  simp only [hz, sub_self, mul_zero, zero_mul, AddChar.map_zero_eq_one, cc, hx,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h
  exact hB h

/-- **Lemma 5, for two digits**, when level 1 is not in the rows. On every block of rows (one
value of `z`), the sums over the classes modulo `p` of the columns are all equal. -/
theorem Qc_eq_of_not_pureOne (hrow : RowOrth A B x y (1 + 1) z w)
    (hcol : RowOrth B A y x (1 + 1) w z) {c : ℕ} (hA : A.card = p * c) (hB : B.card = p * c)
    (hc : ¬ p ∣ c) (hb : b < p * c) (hp2 : p ≠ 2) (hpA : ¬ PureOne A z) {a a' : ι}
    (ha : a ∈ A) (ha' : a' ∈ A) (hz : z a = z a') {t s : ℕ} (ht : t < p) (hs : s < p) :
    Qc B x y w t a a' = Qc B x y w s a a' := by
  classical
  have hc0 : c ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have hB0 : B.card ≠ 0 := by rw [hB]; exact mul_ne_zero hp.out.ne_zero hc0
  have hA0 : A.card ≠ 0 := by rw [hA]; exact mul_ne_zero hp.out.ne_zero hc0
  set S := rowClass A z ((z a).val % p)
  have haS : a ∈ S := Finset.mem_filter.2 ⟨ha, rfl⟩
  have ha'S : a' ∈ S := Finset.mem_filter.2 ⟨ha', by rw [hz]⟩
  have hSA : ∀ i : S, (i : ι) ∈ A := fun i => (Finset.mem_filter.1 i.2).1
  have hScl : ∀ i j : S, (z i).val % p = (z j).val % p := fun i j => by
    rw [(Finset.mem_filter.1 i.2).2, (Finset.mem_filter.1 j.2).2]
  let D : ℕ → Matrix S S ℂ := fun t => Matrix.of fun i j =>
    if z i = z j then Qc B x y w t i j else 0
  let E : S → S → ℂ := fun i j => if z i = z j then 0 else Qc B x y w 0 i j
  have hQ : ∀ t < p, ∀ i j : S, Qc B x y w t i j = D t i j + E i j := by
    intro t ht i j
    simp only [D, E, Matrix.of_apply]
    split_ifs with hij
    · simp
    · rw [zero_add, Qc_eq_of_z_ne hrow (hSA i) (hSA j) (hScl i j) hij ht hp.out.pos]
  have hT : 3 ≤ (Finset.range p).card := by
    rw [Finset.card_range]
    have := hp.out.two_le
    lia
  have hH : ∀ t ∈ Finset.range p, (D t).IsHermitian := by
    intro t _
    ext i j
    simp only [Matrix.conjTranspose_apply, D, Matrix.of_apply, RCLike.star_def]
    split_ifs with h1 h2 h2
    · simp only [Qc, map_sum, conj_cc]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  -- `k D_t - D_t² = Z` with `Z` the diagonal part of `E²`
  let Z : Matrix S S ℂ := Matrix.of fun i j =>
    if z i = z j then ∑ l ∈ Finset.univ.filter (fun l : S => z l ≠ z i), E i l * E l j else 0
  have hZ : ∀ t ∈ Finset.range p, ((A.card : ℝ) : ℂ) • D t - D t * D t = Z := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, D, Z,
      Matrix.of_apply, Complex.ofReal_natCast]
    by_cases hij : z i = z j
    · simp only [ite_eq_left hij]
      have hsq := sum_Qc_mul_Qc hrow hcol i.2 j.2 ht'
      rw [← Finset.sum_coe_sort S] at hsq
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : S => z l = z i)] at hsq
      have h1 : ∑ l ∈ Finset.univ.filter (fun l : S => z l = z i),
          Qc B x y w t i l * Qc B x y w t l j =
            ∑ l : S, (if z i = z l then Qc B x y w t i l else 0) *
              (if z l = z j then Qc B x y w t l j else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : z l = z i
        · rw [ite_eq_left hl, ite_eq_left hl.symm, ite_eq_left (hl.trans hij)]
        · rw [ite_eq_right hl, ite_eq_right (Ne.symm hl), zero_mul]
      have h2 : ∑ l ∈ Finset.univ.filter (fun l : S => ¬ z l = z i),
          Qc B x y w t i l * Qc B x y w t l j =
            ∑ l ∈ Finset.univ.filter (fun l : S => z l ≠ z i), E i l * E l j := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := (Finset.mem_filter.1 hl).2
        rw [hQ t ht' i l, hQ t ht' l j]
        simp only [D, E, Matrix.of_apply, ite_eq_right (Ne.symm hl'), ite_eq_right (fun h : z l = z j => hl' (h.trans hij.symm))]
        ring
      rw [h1, h2] at hsq
      linear_combination -hsq
    · simp only [hij, ite_false, mul_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h1 : z i = z l
      · rw [ite_eq_right (fun h2 => hij (h1.trans h2)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  -- `∑_t D_t = k`
  have hsumD : ∑ t ∈ Finset.range p, D t = ((A.card : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
    ext i j
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [D, Matrix.of_apply]
    by_cases hij : z i = z j
    · simp only [hij, ite_true]
      rw [sum_Qc, sum_cc_of_z_eq hrow (hSA i) (hSA j) hij, hB, ← hA]
      by_cases h : i = j
      · subst h; simp
      · rw [ite_eq_right (fun h' => h (Subtype.ext h')), ite_eq_right h, smul_zero]
    · simp only [hij, ite_false, Finset.sum_const_zero]
      rw [ite_eq_right (fun h => hij (by rw [h])), smul_zero]
  have hsum : ∀ v : S → ℂ, RCLike.re (star v ⬝ᵥ ((∑ t ∈ Finset.range p, D t) *ᵥ v)) ≤
      (A.card : ℝ) * RCLike.re (star v ⬝ᵥ v) := by
    intro v
    rw [hsumD, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]
  -- `D_t < k`: the Fourier bound on each block
  have hlt : ∀ t ∈ Finset.range p, ∀ v : S → ℂ, v ≠ 0 →
      RCLike.re (star v ⬝ᵥ (D t *ᵥ v)) < (A.card : ℝ) * RCLike.re (star v ⬝ᵥ v) := by
    intro t ht v hv
    have ht' := Finset.mem_range.1 ht
    set Bt := B.filter (fun β => (w β).val % p = t)
    set F : ZMod (p ^ (1 + 1)) → κ → ℂ := fun g β =>
      ∑ j ∈ Finset.univ.filter (fun j : S => z j = g), v j * stdAddChar (-(x j * y β))
    have hform : star v ⬝ᵥ (D t *ᵥ v) =
        ∑ g : ZMod (p ^ (1 + 1)), ∑ β ∈ Bt, ((‖F g β‖ ^ 2 : ℝ) : ℂ) := by
      have hc' : ∀ g β, ((‖F g β‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ Finset.univ.filter (fun i : S => z i = g),
          ∑ j ∈ Finset.univ.filter (fun j : S => z j = g),
            star (v i) * (stdAddChar (x i * y β) * stdAddChar (-(x j * y β))) * v j := by
        intro g β
        push_cast
        rw [← Complex.mul_conj', mul_comm, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg, RCLike.star_def]
        ring
      simp only [hc']
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := Bt)]
      rw [dotProduct]
      rw [← Finset.sum_fiberwise Finset.univ (fun i : S => z i)]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i hi => ?_
      have hig := (Finset.mem_filter.1 hi).2
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [D, Matrix.of_apply, Qc, cc]
      by_cases hj : z j = g
      · rw [ite_eq_left (hig.trans hj.symm), ite_eq_left hj, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [show (x i - x j) * y β = x i * y β + -(x j * y β) by ring, AddChar.map_add_eq_mul]
        simp only [Pi.star_apply]
        ring
      · rw [ite_eq_right (fun h => hj (h.symm.trans hig)), ite_eq_right hj]
        simp
    have hbound : ∀ g : ZMod (p ^ (1 + 1)), ∑ β ∈ Bt, ‖F g β‖ ^ 2 ≤
        b * ∑ j ∈ Finset.univ.filter (fun j : S => z j = g), ‖v j‖ ^ 2 := by
      intro g
      have h := sum_norm_sq_le Bt (Finset.univ.filter (fun j : S => z j = g)) y
        (fun j : S => -x j) (MA := 1) (MB := 1) ?_ ?_ v
      · simp only [Nat.cast_one, mul_one] at h
        refine le_trans (le_of_eq ?_) h
        refine Finset.sum_congr rfl fun β _ => ?_
        congr 2
        exact Finset.sum_congr rfl fun j _ => by rw [mul_neg, mul_comm (y β)]; ring
      · intro s'
        refine Finset.card_le_one.2 fun β hβ β' hβ' => ?_
        by_contra hbb
        obtain ⟨⟨hβB, hβcl⟩, hβs⟩ := Finset.mem_filter.1 hβ |>.imp_left Finset.mem_filter.1
        obtain ⟨⟨hβ'B, hβ'cl⟩, hβ's⟩ := Finset.mem_filter.1 hβ' |>.imp_left Finset.mem_filter.1
        exact x_ne_of_not_pureOne hcol hA0 hpA hβB hβ'B hbb (by rw [hβcl, hβ'cl])
          (by rw [hβs, hβ's])
      · intro s'
        refine Finset.card_le_one.2 fun i hi j hj => ?_
        by_contra hij
        obtain ⟨hig, his⟩ := Finset.mem_filter.1 hi |>.imp_left (Finset.mem_filter.1 · |>.2)
        obtain ⟨hjg, hjs⟩ := Finset.mem_filter.1 hj |>.imp_left (Finset.mem_filter.1 · |>.2)
        exact x_ne_of_z_eq hrow hB0 (hSA i) (hSA j) (fun h => hij (Subtype.ext h))
          (hig.trans hjg.symm) (neg_injective (his.trans hjs.symm))
    have hre : RCLike.re (star v ⬝ᵥ (D t *ᵥ v)) ≤ b * RCLike.re (star v ⬝ᵥ v) := by
      rw [hform, map_sum]
      simp only [map_sum, RCLike.re_to_complex, Complex.ofReal_re]
      have h1 : (star v ⬝ᵥ v).re = ∑ g : ZMod (p ^ (1 + 1)),
          ∑ j ∈ Finset.univ.filter (fun j : S => z j = g), ‖v j‖ ^ 2 := by
        rw [Finset.sum_fiberwise Finset.univ (fun j : S => z j), dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj']
        norm_cast
      rw [h1, Finset.mul_sum]
      exact Finset.sum_le_sum fun g _ => by simpa using hbound g
    have hpos : 0 < RCLike.re (star v ⬝ᵥ v) := by
      rcases (EqualProjections.re_star_dotProduct_self_nonneg v).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hv
        refine dotProduct_star_self_eq_zero.1 (Complex.ext (by simpa using h.symm) ?_)
        have := (RCLike.nonneg_iff.1 (dotProduct_star_self_nonneg v)).2
        simpa using this
    have hbk : (b : ℝ) < A.card := by rw [hA]; exact_mod_cast hb
    nlinarith
  have heq := EqualProjections.eq_of_sum_le (Finset.range p) hT D Z hH hZ hsum hlt t
    (Finset.mem_range.2 ht) s (Finset.mem_range.2 hs)
  have := congrFun (congrFun heq ⟨a, haS⟩) ⟨a', ha'S⟩
  simpa [D, hz] using this

end MatrixPart

/-! ### Lemma 6: erasing the matched digit -/

section Erasure

variable (A z) in
/-- Level 2 of the rows: the characters of order `p ^ 2` of `z` sum to `0`, for every twist. -/
def PureTwo : Prop :=
  ∀ u : ℕ, ¬ p ∣ u → ∑ a ∈ A, stdAddChar ((u : ZMod (p ^ (1 + 1))) * z a) = 0

/-- At level 2 the values of `z` in a class modulo `p` are equally often taken. -/
theorem card_filter_z_mul (hpure : PureTwo A z) (ζ : ZMod (p ^ (1 + 1))) :
    (A.filter fun a => z a = ζ).card * p = (rowClass A z (ζ.val % p)).card := by
  classical
  have h0 : ∑ u ∈ (Finset.range (p ^ (1 + 1))).filter (fun u => ¬ p ∣ u), ∑ a ∈ A,
      stdAddChar ((u : ZMod (p ^ (1 + 1))) * (z a - ζ)) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [show ∑ a ∈ A, stdAddChar ((u : ZMod (p ^ (1 + 1))) * (z a - ζ)) =
        stdAddChar (-((u : ZMod (p ^ (1 + 1))) * ζ)) *
          ∑ a ∈ A, stdAddChar ((u : ZMod (p ^ (1 + 1))) * z a) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring, hpure u (Finset.mem_filter.1 hu).2,
      mul_zero]
  rw [Finset.sum_comm] at h0
  simp only [sum_units_stdAddChar, natCast_mul_eq_zero_iff, red_eq_zero_iff, pow_one,
    sub_eq_zero, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul] at h0
  have h1 : (A.filter fun a => p ∣ (z a - ζ).val) = rowClass A z (ζ.val % p) :=
    Finset.filter_congr fun a _ => by rw [← mod_eq_iff_dvd]
  rw [h1] at h0
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  push_cast at h0
  have h2 : (p : ℂ) * (((A.filter fun a => z a = ζ).card : ℂ) * p -
      (rowClass A z (ζ.val % p)).card) = 0 := by linear_combination h0
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hp0)

/-- **The fibre bound.** If level 1 is not in the rows, level 2 is: otherwise no value of `y`
would repeat among the columns, and `p c ≤ b`. -/
theorem pureTwo_of_not_pureOne (hcol : RowOrth B A y x (1 + 1) w z) {c : ℕ}
    (hA : A.card = p * c) (hB : B.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c)
    (hpA : ¬ PureOne A z) : PureTwo A z := by
  classical
  have hc0 : c ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have hA0 : A.card ≠ 0 := by rw [hA]; exact mul_ne_zero hp.out.ne_zero hc0
  by_contra hP2
  have hinj : Set.InjOn y B := by
    intro β hβ β' hβ' hyy
    by_contra hbb
    by_cases hcl : (w β).val % p = (w β').val % p
    · exact x_ne_of_not_pureOne hcol hA0 hpA hβ hβ' hbb hcl hyy
    · apply hP2
      intro u' hu'
      have hlow : low p 1 (w β - w β') ≠ 0 := by
        rw [Ne, low_eq_zero_iff, ← mod_eq_iff_dvd]; exact hcl
      have hu := isUnit_of_low_ne_zero hlow
      set u : ℕ := ((u' : ZMod (p ^ (1 + 1))) * ↑(hu.unit⁻¹)).val
      have huδ : (u : ZMod (p ^ (1 + 1))) * (w β - w β') = u' := by
        simp only [u, ZMod.natCast_zmod_val, mul_assoc]
        rw [show (↑(hu.unit⁻¹) : ZMod (p ^ (1 + 1))) * (w β - w β') = 1 from hu.val_inv_mul,
          mul_one]
      have hup : ¬ p ∣ u := by
        intro hpu
        apply hu'
        have h1 : low p 1 (u : ZMod (p ^ (1 + 1))) = 0 := by
          rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hpu
        have h2 := congrArg (low p 1) huδ
        rw [map_mul, h1, zero_mul, map_natCast] at h2
        exact (ZMod.natCast_eq_zero_iff _ _).1 h2.symm
      have h := hcol u hup β hβ β' hβ' hbb
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [cc, hyy, sub_self, zero_mul, AddChar.map_zero_eq_one, mul_one, ← huδ, mul_assoc]
  have hle := Finset.card_le_card_of_injOn y (fun β _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_univ, ZMod.card, hB] at hle
  lia

/-- The twisted orthogonality of the columns, from that of the rows: the matrix is square. -/
theorem rowOrth_swap {m : ℕ} (hcard : A.card = B.card) {z : ι → ZMod (p ^ m)}
    {w : κ → ZMod (p ^ m)} (hrow : RowOrth A B x y m z w) : RowOrth B A y x m w z := by
  intro u hu β hβ β' hβ' hbb
  have hrow' : RowOrth A B x y m (fun a => (u : ZMod (p ^ m)) * z a) w := by
    intro u' hu' a ha a' ha' haa
    have h := hrow (u' * u) (fun h => (Nat.Prime.dvd_mul hp.out).1 h |>.elim hu' hu) a ha a' ha' haa
    rw [← h]
    refine Finset.sum_congr rfl fun β _ => ?_
    push_cast
    ring_nf
  have h := colOrth_of_rowOrth hcard hrow' β hβ β' hβ' hbb
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cc]
  congr 1 <;> congr 1 <;> ring

variable (A B z w) in
/-- The retained rows: one value of `z` in each class modulo `p`. -/
def keptRows (ρ : ℕ → ZMod (p ^ (1 + 1))) : Finset ι := A.filter fun a => z a = ρ ((z a).val % p)

/-- **Lemma 6, for two digits**, when level 1 is in the columns. Keep one value `ρ α` of `z` in
each class `α` modulo `p`, and the columns with `w ≡ t₀` modulo `p`; erase the high digit of `z`
and the low digit of `w`. The pair left has `c` rows and `c` columns, orthogonal for every twist
modulo `p`. -/
theorem erasure (hrow : RowOrth A B x y (1 + 1) z w) (hcol : RowOrth B A y x (1 + 1) w z) {c : ℕ}
    (hA : A.card = p * c) (hB : B.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c) (hp2 : p ≠ 2)
    (hpB : PureOne B w) {ρ : ℕ → ZMod (p ^ (1 + 1))} (hρ : ∀ α < p, (ρ α).val % p = α) {t₀ : ℕ}
    (ht₀ : t₀ < p) :
    (keptRows A z ρ).card = c ∧ (B.filter fun β => (w β).val % p = t₀).card = c ∧
      RowOrth (keptRows A z ρ) (B.filter fun β => (w β).val % p = t₀) x y 1
        (fun a => (((z a).val % p : ℕ) : ZMod (p ^ 1)))
        (fun β => (((w β).val / p : ℕ) : ZMod (p ^ 1))) := by
  classical
  have hc0 : c ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have hpA : ¬ PureOne A z :=
    fun h => (pureOne_iff_not_pureOne hrow hcol hA hB hc hb).1 h hpB
  have hP2 := pureTwo_of_not_pureOne hcol hA hB hc hb hpA
  set A' := keptRows A z ρ
  set B' := B.filter fun β => (w β).val % p = t₀
  -- the sizes
  have hA' : A'.card = c := by
    have h1 : A'.card = ∑ α ∈ Finset.range p, (A.filter fun a => z a = ρ α).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun a => (z a).val % p) (t := Finset.range p)
        (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hp.out.pos))]
      refine Finset.sum_congr rfl fun α hα => ?_
      congr 1
      ext a
      simp only [A', keptRows, Finset.mem_filter]
      constructor
      · rintro ⟨⟨ha, h1⟩, h2⟩
        exact ⟨ha, by rw [h1, h2]⟩
      · rintro ⟨ha, h1⟩
        have h2 : (z a).val % p = α := by
          rw [h1]; exact hρ α (Finset.mem_range.1 hα)
        exact ⟨⟨ha, by rw [h2, h1]⟩, h2⟩
    have h2 : ∀ α ∈ Finset.range p, (A.filter fun a => z a = ρ α).card * p =
        (rowClass A z α).card := fun α hα => by
      rw [card_filter_z_mul hP2, hρ α (Finset.mem_range.1 hα)]
    have h3 : ∑ α ∈ Finset.range p, (rowClass A z α).card = A.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun a => (z a).val % p) (t := Finset.range p)
        (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hp.out.pos))]
      rfl
    have h4 : A'.card * p = A.card := by
      rw [h1, Finset.sum_mul, ← h3]
      exact Finset.sum_congr rfl h2
    rw [hA, mul_comm] at h4
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos h4
  have hB' : B'.card = c := by
    have := card_rowClass_mul hpB ht₀
    rw [hB, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  refine ⟨hA', hB', ?_⟩
  -- the orthogonality of the rows
  intro u hu a ha a' ha' haa
  obtain ⟨haA, haρ⟩ := Finset.mem_filter.1 ha
  obtain ⟨ha'A, ha'ρ⟩ := Finset.mem_filter.1 ha'
  by_cases hcl : (z a).val % p = (z a').val % p
  · -- one block: Lemma 5
    have hz : z a = z a' := by rw [haρ, ha'ρ, hcl]
    have h1 : ∀ β, (((u : ℕ) : ZMod (p ^ 1)) * ((((z a).val % p : ℕ) : ZMod (p ^ 1)) -
        (((z a').val % p : ℕ) : ZMod (p ^ 1))) * (((w β).val / p : ℕ) : ZMod (p ^ 1))) = 0 :=
      fun β => by rw [hcl, sub_self, mul_zero, zero_mul]
    simp only [h1, AddChar.map_zero_eq_one, one_mul]
    have h2 : ∀ t < p, Qc B x y w t a a' = Qc B x y w t₀ a a' := fun t ht =>
      Qc_eq_of_not_pureOne hrow hcol hA hB hc hb hp2 hpA haA ha'A hz ht ht₀
    have h3 := sum_Qc (B := B) (x := x) (y := y) (w := w) a a'
    rw [sum_cc_of_z_eq hrow haA ha'A hz, ite_eq_right haa, Finset.sum_congr rfl fun t ht =>
      h2 t (Finset.mem_range.1 ht), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    exact (mul_eq_zero.1 h3).resolve_left hp0
  · -- two blocks: the child test at level 2
    have hdp : ¬ p ∣ (z a - z a').val := by rwa [← mod_eq_iff_dvd]
    have hd : (z a - z a').val = p ^ (1 + 1 - 2) * (z a - z a').val := by simp
    set S := ∑ β ∈ B', cc x y a a' β
    have hfib : ∀ s < p, (p : ℂ) * ∑ β ∈ B.filter (fun β => (w β).val % p = t₀ ∧
        (w β).val / p = s), cc x y a a' β = S := by
      intro s hs
      set w₀ : ZMod (p ^ (1 + 1)) := ((t₀ + p * s : ℕ) : ZMod (p ^ (1 + 1)))
      have hlt : t₀ + p * s < p ^ (1 + 1) := by
        rw [show p ^ (1 + 1) = p * p by ring]; nlinarith
      have hw₀ : w₀.val = t₀ + p * s := by
        simp only [w₀, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have h1 := mul_Qj_eq hrow haA ha'A haa (j := 2) (by norm_num) le_rfl hd hdp w₀
      simp only [Qj, Nat.reduceSub, pow_one, hw₀] at h1
      have e1 : (B.filter fun β => (w β).val % p ^ 2 = (t₀ + p * s) % p ^ 2) =
          B.filter (fun β => (w β).val % p = t₀ ∧ (w β).val / p = s) := by
        refine Finset.filter_congr fun β _ => ?_
        have hv : (w β).val < p ^ 2 := lt_of_lt_of_eq (w β).val_lt (by ring)
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_eq hlt (by ring)), Nat.mod_eq_of_lt hv]
        constructor
        · intro h
          rw [h]
          refine ⟨?_, ?_⟩
          · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht₀]
          · rw [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt ht₀, zero_add]
        · rintro ⟨h1, h2⟩
          rw [← h1, ← h2, Nat.mod_add_div]
      have e2 : (B.filter fun β => (w β).val % p = (t₀ + p * s) % p) = B' := by
        refine Finset.filter_congr fun β _ => ?_
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht₀]
      rw [e1, e2] at h1
      exact h1
    have hsum : ∑ β ∈ B', stdAddChar (((u : ℕ) : ZMod (p ^ 1)) *
        ((((z a).val % p : ℕ) : ZMod (p ^ 1)) - (((z a').val % p : ℕ) : ZMod (p ^ 1))) *
          (((w β).val / p : ℕ) : ZMod (p ^ 1))) * cc x y a a' β =
        ∑ s ∈ Finset.range p, stdAddChar (s • (((u : ℕ) : ZMod (p ^ 1)) *
          ((((z a).val % p : ℕ) : ZMod (p ^ 1)) - (((z a').val % p : ℕ) : ZMod (p ^ 1))))) *
            ∑ β ∈ B.filter (fun β => (w β).val % p = t₀ ∧ (w β).val / p = s), cc x y a a' β := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := B') (t := Finset.range p)
        (g := fun β => (w β).val / p) (fun β _ => Finset.mem_range.2 (by
          have hv : (w β).val < p * p := lt_of_lt_of_eq (w β).val_lt (by ring)
          exact Nat.div_lt_of_lt_mul hv))]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      have e : B'.filter (fun β => (w β).val / p = s) =
          B.filter (fun β => (w β).val % p = t₀ ∧ (w β).val / p = s) := by
        rw [Finset.filter_filter]
      rw [e]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [(Finset.mem_filter.1 hβ).2.2, nsmul_eq_mul]
      ring_nf
    rw [hsum]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    rw [Finset.sum_congr rfl fun s hs => by
      rw [show ∑ β ∈ B.filter (fun β => (w β).val % p = t₀ ∧ (w β).val / p = s),
          cc x y a a' β = S / p by
        rw [eq_div_iff hp0, mul_comm]; exact hfib s (Finset.mem_range.1 hs)],
      ← Finset.sum_mul]
    have hne : ((u : ℕ) : ZMod (p ^ 1)) *
        ((((z a).val % p : ℕ) : ZMod (p ^ 1)) - (((z a').val % p : ℕ) : ZMod (p ^ 1))) ≠ 0 := by
      have hp1 : Fact (p ^ 1).Prime := by rw [pow_one]; exact hp
      rw [mul_ne_zero_iff]
      refine ⟨?_, ?_⟩
      · rw [Ne, ZMod.natCast_eq_zero_iff, pow_one]; exact hu
      · rw [sub_ne_zero, Ne, ZMod.natCast_eq_natCast_iff', pow_one, Nat.mod_mod, Nat.mod_mod]
        exact hcl
    rw [sum_range_stdAddChar_nsmul p (by
      rw [nsmul_eq_mul, show ((p : ℕ) : ZMod (p ^ 1)) = 0 by
        rw [pow_one]; exact ZMod.natCast_self p, zero_mul]), ite_eq_right hne, zero_mul]

end Erasure

/-! ### Proposition 7: two rows that a common complement could collide on -/

section Collision

/-- After the erasure: the values of `x` on the rows left are distinct, and they form a spectral
pair in `ℤ/b` with the values of `y` on the columns left (Lemma 1 of `SpectralUnusedPrimePower`,
as `p ∤ c`). -/
theorem isSpectralPair_image {A' : Finset ι} {B' : Finset κ} {c : ℕ} (hp2 : p ≠ 2)
    (hcA : A'.card = c) (hcB : B'.card = c) (hc : ¬ p ∣ c) {z' : ι → ZMod (p ^ 1)}
    {w' : κ → ZMod (p ^ 1)} (hrow : RowOrth A' B' x y 1 z' w') :
    Set.InjOn x A' ∧ ZMod.IsSpectralPair (A'.image x) (B'.image y) := by
  classical
  have hcard : A'.card = B'.card := by rw [hcA, hcB]
  have hc0 : c ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have hsumA := sum_cc_eq_zero hp2 (by rw [hcA]; exact hc) hcard 1 z' w' hrow
  have hsumB := sum_cc_eq_zero hp2 (by rw [hcB]; exact hc) hcard.symm 1 w' z'
    (rowOrth_swap hcard hrow)
  have hinjA : Set.InjOn x A' := by
    intro a ha a' ha' hxx
    by_contra haa
    have h := hsumA a ha a' ha' haa
    simp only [cc, hxx, sub_self, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_eq_zero, hcB] at h
    exact hc0 h
  have hinjB : Set.InjOn y B' := by
    intro β hβ β' hβ' hyy
    by_contra hbb
    have h := hsumB β hβ β' hβ' hbb
    simp only [cc, hyy, sub_self, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_eq_zero, hcA] at h
    exact hc0 h
  refine ⟨hinjA, ZMod.isSpectralPair_iff.2 ⟨?_, ?_⟩⟩
  · rw [Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB, hcard]
  · intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hl₁
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.1 hl₂
    have hbb : β ≠ β' := fun h => hne (by rw [h])
    rw [Finset.sum_image hinjA, ← hsumB β hβ β' hβ' hbb]
    exact Finset.sum_congr rfl fun a _ => by rw [cc, mul_comm]

/-- **Proposition 7, level 1 in the columns.** Two rows whose values of `z` are equal or in
different classes modulo `p` lie in one set of `x` values that is spectral, with the fixed
spectrum given by the columns with `w ≡ 0` modulo `p`. -/
theorem exists_isSpectralPair_of_pureOne_right (hrow : RowOrth A B x y (1 + 1) z w)
    (hcol : RowOrth B A y x (1 + 1) w z) {c : ℕ} (hA : A.card = p * c) (hB : B.card = p * c)
    (hc : ¬ p ∣ c) (hb : b < p * c) (hp2 : p ≠ 2) (hpB : PureOne B w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (haa : a ≠ a') (hz : z a = z a' ∨ (z a).val % p ≠ (z a').val % p) :
    ∃ X : Finset (ZMod b), X.card = c ∧ x a ∈ X ∧ x a' ∈ X ∧ x a ≠ x a' ∧
      ZMod.IsSpectralPair X ((B.filter fun β => (w β).val % p = 0).image y) := by
  classical
  set ρ : ℕ → ZMod (p ^ (1 + 1)) := fun α =>
    if α = (z a).val % p then z a else if α = (z a').val % p then z a' else ((α : ℕ) : ZMod _)
  have hρ : ∀ α < p, (ρ α).val % p = α := by
    intro α hα
    simp only [ρ]
    split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hα (Nat.le_self_pow (by norm_num) p)),
        Nat.mod_eq_of_lt hα]
  have haK : a ∈ keptRows A z ρ := Finset.mem_filter.2 ⟨ha, by simp [ρ]⟩
  have ha'K : a' ∈ keptRows A z ρ := by
    refine Finset.mem_filter.2 ⟨ha', ?_⟩
    simp only [ρ]
    rcases hz with h | h
    · rw [ite_eq_left (by rw [h]), h]
    · rw [ite_eq_right (Ne.symm h), ite_true]
  obtain ⟨hcA, hcB, hrow'⟩ := erasure hrow hcol hA hB hc hb hp2 hpB hρ hp.out.pos
  obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 hcA hcB hc hrow'
  exact ⟨_, by rw [Finset.card_image_of_injOn hinj, hcA], Finset.mem_image_of_mem _ haK,
    Finset.mem_image_of_mem _ ha'K, fun h => haa (hinj haK ha'K h), hsp⟩

/-- **Proposition 7, level 1 in the rows.** Two rows whose values of `z` agree modulo `p` lie in
one set of `x` values that is spectral, with a fixed spectrum. -/
theorem exists_isSpectralPair_of_pureOne_left (hrow : RowOrth A B x y (1 + 1) z w)
    (hcol : RowOrth B A y x (1 + 1) w z) {c : ℕ} (hA : A.card = p * c) (hB : B.card = p * c)
    (hc : ¬ p ∣ c) (hb : b < p * c) (hp2 : p ≠ 2) (hpA : PureOne A z) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (haa : a ≠ a') (hz : (z a).val % p = (z a').val % p) :
    ∃ X : Finset (ZMod b), X.card = c ∧ x a ∈ X ∧ x a' ∈ X ∧ x a ≠ x a' ∧
      ZMod.IsSpectralPair X ((keptRows B w (fun α => ((α : ℕ) : ZMod (p ^ (1 + 1))))).image y) := by
  classical
  have hρ : ∀ α < p, (((α : ℕ) : ZMod (p ^ (1 + 1)))).val % p = α := fun α hα => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hα (Nat.le_self_pow (by norm_num) p)),
      Nat.mod_eq_of_lt hα]
  obtain ⟨hcB, hcA, hrow'⟩ := erasure hcol hrow hB hA hc hb hp2 hpA hρ
    (Nat.mod_lt (z a).val hp.out.pos)
  have hrow'' := rowOrth_swap (by rw [hcB, hcA]) hrow'
  obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 hcA hcB hc hrow''
  have haK : a ∈ A.filter fun a'' => (z a'').val % p = (z a).val % p :=
    Finset.mem_filter.2 ⟨ha, rfl⟩
  have ha'K : a' ∈ A.filter fun a'' => (z a'').val % p = (z a).val % p :=
    Finset.mem_filter.2 ⟨ha', hz.symm⟩
  exact ⟨_, by rw [Finset.card_image_of_injOn hinj, hcA], Finset.mem_image_of_mem _ haK,
    Finset.mem_image_of_mem _ ha'K, fun h => haa (hinj haK ha'K h), hsp⟩

end Collision

end TwoDigits

end TilingCanons
