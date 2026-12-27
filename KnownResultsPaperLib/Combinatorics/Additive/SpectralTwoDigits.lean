module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLevelMatching
public import KnownResults.Analysis.Matrix.EqualProjections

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

theorem mod_eq_iff_dvd (t t' : ZMod (p ^ (1 + 1))) : t.val % p = t'.val % p ↔ p ∣ (t - t').val :=
  (dvd_val_sub_iff (dvd_pow_self p (by norm_num : 1 + 1 ≠ 0)) t t').symm

omit hp in
theorem val_natCast_mod {α : ℕ} (hα : α < p) : (α : ZMod (p ^ (1 + 1))).val % p = α := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self p two_ne_zero), Nat.mod_eq_of_lt hα]

theorem natCast_mul_sub_eq_zero_iff (t t' : ZMod (p ^ (1 + 1))) :
    (p : ZMod (p ^ (1 + 1))) * (t - t') = 0 ↔ t.val % p = t'.val % p := by
  rw [natCast_mul_eq_zero_iff, red_eq_zero_iff, pow_one, mod_eq_iff_dvd]

/-- Two values in one class modulo `p` differ by `p` times a unit. -/
theorem exists_val_sub_eq_mul {t t' : ZMod (p ^ (1 + 1))} (h : t.val % p = t'.val % p)
    (hne : t ≠ t') : ∃ d, (t - t').val = p * d ∧ ¬ p ∣ d := by
  obtain ⟨d, hd⟩ := (mod_eq_iff_dvd _ _).1 h
  refine ⟨d, hd, ?_⟩
  rintro ⟨e, rfl⟩
  refine sub_ne_zero.2 hne ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt ?_ (t - t').val_lt))
  exact ⟨e, by rw [hd]; ring⟩

/-- The classes modulo `p` all have `|A| / p` elements at level 1. -/
theorem card_rowClass_mul (hpure : PureOne A z) {α : ℕ} (hα : α < p) :
    (rowClass A z α).card * p = A.card := by
  have h := mul_sum_filter_eq_of_twist (F := fun _ => 1) (v := fun a => (p : ZMod _) * z a)
    (fun u hu => by simpa only [mul_one] using hpure u hu) ((p : ZMod _) * (α : ZMod (p ^ (1 + 1))))
  have h1 (t : ZMod (p ^ (1 + 1))) : (p : ZMod (p ^ (1 + 1))) * ((p : ZMod _) * t) = 0 := by
    rw [← mul_assoc, ← Nat.cast_mul, ← sq, ZMod.natCast_self, zero_mul]
  simp only [← sub_eq_zero (a := _ * z _), ← mul_sub, natCast_mul_sub_eq_zero_iff, h1,
    val_natCast_mod hα, Finset.filter_true, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [mul_comm]
  exact_mod_cast h

/-- A class modulo `p` of the columns. -/
def colClass (B : Finset κ) (w : κ → ZMod (p ^ (1 + 1))) (w₀ : ZMod (p ^ (1 + 1))) : Finset κ :=
  B.filter fun β => (w β).val % p = w₀.val % p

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
  have h := fun u hu => hrow.twist ha ha' haa u hu
  simp only [hcc] at h
  by_cases hz : z a = z a'
  · simpa [hz, hB] using h 1 hp.out.not_dvd_one
  obtain ⟨d, hd, hdp⟩ := exists_val_sub_eq_mul hcl hz
  have hd' : z a - z a' = (d : ZMod (p ^ (1 + 1))) * p := by
    rw [← ZMod.natCast_zmod_val (z a - z a'), hd, Nat.cast_mul, mul_comm]
  simp only [hd', mul_assoc] at h
  refine hpure fun u hu => ?_
  simpa only [mul_one] using twist_of_isUnit ((ZMod.isUnit_iff_coprime _ _).2
    ((hp.out.coprime_iff_not_dvd.2 hdp).symm.pow_right _)) h hu

/-- When level 1 is not in the columns, no value of `x` repeats in a class modulo `p` of the
rows. -/
theorem card_filter_x_le_one (hrow : RowOrth A B x y (1 + 1) z w) (hB : B.card ≠ 0)
    (hpure : ¬ PureOne B w) (α : ℕ) (t : ZMod b) :
    ((A.filter fun a => (z a).val % p = α).filter fun a => x a = t).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha a' ha' => by_contra fun haa => ?_
  simp only [Finset.mem_filter] at ha ha'
  exact x_ne_of_not_pureOne hrow hB hpure ha.1.1 ha'.1.1 haa (ha.1.2.trans ha'.1.2.symm)
    (ha.2.trans ha'.2.symm)

/-- For two rows of one class modulo `p`, the phase is constant on a class of columns. -/
theorem gram_colClass_eq {a a' : ι} (hcl : (z a).val % p = (z a').val % p)
    (w₀ : ZMod (p ^ (1 + 1))) : gram (x := x) (y := y) z w (colClass B w w₀) a a' =
      stdAddChar ((z a - z a') * w₀) * ∑ β ∈ colClass B w w₀, cc x y a a' β := by
  rw [gram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have h := mul_eq_zero_of_low_of_red ((low_eq_zero_iff _).2 ((mod_eq_iff_dvd _ _).1 hcl))
    ((red_eq_zero_iff _).2 (by simpa using (mod_eq_iff_dvd _ _).1 (Finset.mem_filter.1 hβ).2))
  rw [show (z a - z a') * w β = (z a - z a') * w₀ by linear_combination h]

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
    rw [gram_colClass_eq hcl, norm_mul, AddChar.norm_apply, one_mul]
    refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
    rw [cc, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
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
    have := card_le_of_mult hrow hcol ha₀c hβ₀c (card_filter_x_le_one hrow hB0 hpB _)
      (card_filter_x_le_one hcol hA0 hpA _)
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
  rw [Qc, Qj, pow_one, val_natCast_mod ht]

/-- **Off the blocks.** Two rows of one class modulo `p` with different `z`: the sums over the
classes of columns are all equal. -/
theorem Qc_eq_of_z_ne (hrow : RowOrth A B x y (1 + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hcl : (z a).val % p = (z a').val % p) (hz : z a ≠ z a') {t s : ℕ} (ht : t < p) (hs : s < p) :
    Qc B x y w t a a' = Qc B x y w s a a' := by
  have haa : a ≠ a' := fun h => hz (by rw [h])
  obtain ⟨d, hd, hdp⟩ := exists_val_sub_eq_mul hcl hz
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
  rw [gram_colClass_eq hcl, colClass, val_natCast_mod ht, Qc]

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

private theorem re_star_dotProduct_self {l : Type*} [Fintype l] (u : l → ℂ) :
    RCLike.re (star u ⬝ᵥ u) = ∑ i, ‖u i‖ ^ 2 := by
  simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  norm_cast

/-- **Lemma 5, for two digits**, when level 1 is not in the rows. On every block of rows (one
value of `z`), the sums over the classes modulo `p` of the columns are all equal. -/
theorem Qc_eq_of_not_pureOne (hrow : RowOrth A B x y (1 + 1) z w)
    (hcol : RowOrth B A y x (1 + 1) w z) (hAB : A.card = B.card) (hb : b < A.card)
    (hp2 : p ≠ 2) (hpA : ¬ PureOne A z) {a a' : ι}
    (ha : a ∈ A) (ha' : a' ∈ A) (hz : z a = z a') {t s : ℕ} (ht : t < p) (hs : s < p) :
    Qc B x y w t a a' = Qc B x y w s a a' := by
  classical
  have hA0 : A.card ≠ 0 := Finset.card_ne_zero_of_mem ha
  have hB0 : B.card ≠ 0 := hAB ▸ hA0
  set S := rowClass A z ((z a).val % p)
  have haS : a ∈ S := Finset.mem_filter.2 ⟨ha, rfl⟩
  have ha'S : a' ∈ S := Finset.mem_filter.2 ⟨ha', by rw [hz]⟩
  have hSA : ∀ i : S, (i : ι) ∈ A := fun i => (Finset.mem_filter.1 i.2).1
  have hScl : ∀ i j : S, (z i).val % p = (z j).val % p := fun i j => by
    rw [(Finset.mem_filter.1 i.2).2, (Finset.mem_filter.1 j.2).2]
  -- `D t` is the part of `Q_t` on the blocks, `E` the rest, which does not depend on `t`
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
    have := hp.out.two_le
    simp only [Finset.card_range]
    lia
  -- `D t = W Wᴴ`, for the characters `W` of the columns `w ≡ t`, one copy for each block
  let W (t : ℕ) : Matrix S ({β // β ∈ B.filter fun β => (w β).val % p = t} × ZMod (p ^ (1 + 1))) ℂ :=
    Matrix.of fun i l => if z i = l.2 then stdAddChar (x i * y l.1) else 0
  have hDW (t : ℕ) : D t = W t * (W t)ᴴ := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hij : z i = z j
    · rw [show D t i j = _ from ite_eq_left hij, Qc, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [W, Matrix.of_apply, conjTranspose_apply, hij, RCLike.star_def, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, cc]
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
    · simp [D, W, hij]
  -- `k D_t - D_t² = Z` with `Z` the diagonal part of `E²`
  have hZ : ∀ t ∈ Finset.range p, ((A.card : ℝ) : ℂ) • D t - D t * D t =
      Matrix.of fun i j : S => if z i = z j then ∑ l, E i l * E l j else 0 := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
      Complex.ofReal_natCast]
    split_ifs with hij
    · have hsq := sum_Qc_mul_Qc hrow hcol i.2 j.2 ht'
      rw [← Finset.sum_coe_sort S, Finset.sum_congr rfl fun l _ => show _ =
        D t i l * D t l j + E i l * E l j by
          rw [hQ t ht', hQ t ht']
          by_cases hl : z i = z l
          · simp [D, E, hl, ← hij]
          · simp [D, E, hl, ← hij, Ne.symm hl], Finset.sum_add_distrib, hQ t ht' i j,
        show E i j = 0 from ite_eq_left hij] at hsq
      linear_combination -hsq
    · rw [show D t i j = 0 from ite_eq_right hij, mul_zero, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h1 : z i = z l
      · simp [D, ← h1, hij]
      · simp [D, h1]
  -- `∑_t D_t = k`
  have hsumD : ∑ t ∈ Finset.range p, D t = ((A.card : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
    ext i j
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : z i = z j
    · simp only [D, Matrix.of_apply, hij, ite_true]
      rw [sum_Qc, sum_cc_of_z_eq hrow (hSA i) (hSA j) hij, ← hAB]
      simp only [Subtype.ext_iff, smul_eq_mul, mul_ite, mul_one, mul_zero, Complex.ofReal_natCast]
    · simp [D, hij, show i ≠ j from fun h => hij (by rw [h])]
  have hsum : ∀ v : S → ℂ, RCLike.re (star v ⬝ᵥ ((∑ t ∈ Finset.range p, D t) *ᵥ v)) ≤
      (A.card : ℝ) * RCLike.re (star v ⬝ᵥ v) := by
    intro v
    rw [hsumD, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]
  -- `D_t < k`: the Fourier bound on each block
  have hlt : ∀ t ∈ Finset.range p, ∀ v : S → ℂ, v ≠ 0 →
      RCLike.re (star v ⬝ᵥ (D t *ᵥ v)) < (A.card : ℝ) * RCLike.re (star v ⬝ᵥ v) := by
    intro t _ v hv
    have hpos : 0 < RCLike.re (star v ⬝ᵥ v) :=
      (RCLike.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv)).1
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hb) hpos)
    rw [hDW, ← mulVec_mulVec, dotProduct_mulVec, show star v ᵥ* W t = star ((W t)ᴴ *ᵥ v) by
      rw [star_mulVec, conjTranspose_conjTranspose], re_star_dotProduct_self,
      re_star_dotProduct_self, Fintype.sum_prod_type_right,
      ← Finset.sum_fiberwise Finset.univ (fun i : S => z i), Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have h := sum_norm_sq_le (B.filter fun β => (w β).val % p = t)
      (Finset.univ.filter fun j : S => z j = g) y (fun j : S => -x j) (MA := 1) (MB := 1)
      (card_filter_x_le_one hcol hA0 hpA t) (fun s' => Finset.card_le_one.2 fun i hi j hj =>
        by_contra fun hij => ?_) v
    · rw [Nat.cast_one, mul_one, mul_one, ← Finset.sum_coe_sort] at h
      refine le_of_eq_of_le (Finset.sum_congr rfl fun β _ => ?_) h
      rw [mulVec, dotProduct, Finset.sum_filter]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [W, conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
      split_ifs
      · rw [← AddChar.map_neg_eq_conj, mul_neg, mul_comm (x j)]
      · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact x_ne_of_z_eq hrow hB0 (hSA i) (hSA j) (fun h => hij (Subtype.ext h))
        (hi.1.trans hj.1.symm) (neg_injective (hi.2.trans hj.2.symm))
  have heq := EqualProjections.eq_of_sum_le (Finset.range p) hT D _
    (fun t _ => hDW t ▸ isHermitian_mul_conjTranspose_self _) hZ hsum hlt t
    (Finset.mem_range.2 ht) s (Finset.mem_range.2 hs)
  simpa [D, hz] using congrFun (congrFun heq ⟨a, haS⟩) ⟨a', ha'S⟩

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
  have h := mul_sum_filter_eq_of_twist (F := fun _ => 1) (v := z) (fun u hu => by simpa only [mul_one] using hpure u hu) ζ
  simp only [natCast_mul_sub_eq_zero_iff, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [mul_comm]
  exact_mod_cast h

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
    · refine hP2 fun u hu => ?_
      have h := fun u hu => hcol.twist hβ hβ' hbb u hu
      simp only [cc, hyy, sub_self, zero_mul, AddChar.map_zero_eq_one] at h
      simpa only [mul_one] using twist_of_isUnit (isUnit_of_low_ne_zero (by
        rwa [Ne, low_eq_zero_iff, ← mod_eq_iff_dvd])) h hu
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
      Qc_eq_of_not_pureOne hrow hcol (hA.trans hB.symm) (hA ▸ hb) hp2 hpA haA ha'A hz ht ht₀
    have h3 := sum_Qc (B := B) (x := x) (y := y) (w := w) a a'
    rw [sum_cc_of_z_eq hrow haA ha'A hz, ite_eq_right haa, Finset.sum_congr rfl fun t ht =>
      h2 t (Finset.mem_range.1 ht), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    exact (mul_eq_zero.1 h3).resolve_left hp0
  · -- two blocks: the twists by `U`, over one class of columns
    have hred (t : ZMod (p ^ (1 + 1))) : red p 1 t = ((t.val % p : ℕ) : ZMod (p ^ 1)) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff', pow_one, Nat.mod_mod]
    have hclass (β : κ) : red p 1 (w β) = red p 1 (t₀ : ZMod _) ↔ (w β).val % p = t₀ := by
      rw [hred, hred, ZMod.natCast_eq_natCast_iff', pow_one, Nat.mod_mod, Nat.mod_mod,
        val_natCast_mod ht₀]
    have h := sum_filter_twist_eq_zero (hrow.twist haA ha'A haa) ((z a - z a') * (t₀ : ZMod _)) hu
    simp only [natCast_mul_mul_sub_eq_zero_iff (isUnit_of_low_ne_zero (δ := z a - z a') (by
      rwa [Ne, low_eq_zero_iff, ← mod_eq_iff_dvd])), hclass] at h
    set U : ZMod (p ^ (1 + 1)) := (u : ZMod (p ^ (1 + 1))) * (z a - z a') with hU
    have hU' : red p 1 U = (u : ZMod (p ^ 1)) * ((((z a).val % p : ℕ) : ZMod (p ^ 1)) -
        (((z a').val % p : ℕ) : ZMod (p ^ 1))) := by
      rw [hU, map_mul, map_natCast, map_sub, hred, hred]
    rw [← mul_right_inj' (stdAddChar_ne_zero (U * (t₀ : ZMod (p ^ (1 + 1))))), mul_zero, ← h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have h1 := stdAddChar_mul_mul (N := p ^ (1 + 1)) (M := p ^ 1) (l := p) (pow_succ' p 1)
      (pow_dvd_pow p (Nat.le_succ 1)) U ((w β).val / p : ℕ)
    have h2 : w β = (t₀ : ZMod (p ^ (1 + 1))) + ((p * ((w β).val / p : ℕ) : ℤ) : ZMod _) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (w β), ← Nat.mod_add_div (w β).val p,
        (Finset.mem_filter.1 hβ).2]
      rw [Nat.cast_add, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [← mul_assoc, ← mul_assoc, ← hU]
    conv_rhs => rw [h2, mul_add, AddChar.map_add_eq_mul, h1, hU', Int.cast_natCast]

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
    · exact val_natCast_mod hα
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
  obtain ⟨hcB, hcA, hrow'⟩ := erasure hcol hrow hB hA hc hb hp2 hpA (fun _ => val_natCast_mod)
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
