module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLevelMatching
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection

/-!
# Spectral pairs with two base-`p` digits: the levels match

Work in progress towards Fuglede's conjecture on 90 pulses and the 30-onset case on 180 pulses,
following A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, §3 pp. 5-6.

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

end TwoDigits

end TilingCanons
