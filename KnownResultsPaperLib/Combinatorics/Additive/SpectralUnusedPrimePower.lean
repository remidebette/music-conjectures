module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrime
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# An odd prime power that does not divide the size of a spectral set can be removed

Let `p` be an odd prime, `e ≥ 1` and `b` prime to `p`. If a nonempty spectral set of `ℤ/p^e b`
has a size prime to `p`, then reduction modulo `b` is one to one on it and its image is spectral
in `ℤ/b`; so it tiles when Fuglede's conjecture holds on `ℤ/b`
(`TilingCanons.exists_isTiling_of_not_dvd_card_pow`). `SpectralUnusedPrime.lean` is the case
`e = 1`.

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint, doi:10.5281/zenodo.25109611, Lemma 1 p. 4. The argument is his, written here as sums
over the sets.

**The proof.** Write a point of `A` in coordinates `(z, x)` modulo `p^e` and `b`, a frequency
of `B` as `(w, y)`, so that the character is `χ(z w) χ(x y)`; let `C(a, a', β) = χ((x - x') y)`.
The aim is `∑_{β} C(a, a', β) = 0` for `a ≠ a'`. By induction on `e`, for index sets with only
the two orthogonality relations, the rows for every twist `u` prime to `p`
(`UnusedPrimePow.RowOrth`) and the columns (`UnusedPrimePow.ColOrth`). For `e = 0` it is the
orthogonality of the rows. For `e + 1`, call `z mod p` the block of a row, and let
`Q_{w₀}(a, a')` be the sum of `C(a, a', β)` over the `β` with `w = w₀`.

1. For rows in different blocks, `Q_{w₀}` depends only on `w₀ mod p^e`: averaging over the
   twists (`mul_Qs_eq_Ts`).
2. Within a class `g` of `w` modulo `p^e`, the sums `S(a, a') = ∑_{w ↦ g} Q_w(a, a')` of rows of
   one block satisfy `S² = k S` (`sum_Ts_mul_Ts`); a vector in the kernel of `S` is orthogonal to
   every column of the class, so `E S = k E` for `E = Q_{w₀}` between two blocks (`sum_Qs_mul_Ts`).
3. With `Q_{w₀}² = k Q_{w₀}`, this gives `k (p - 2) E = p ∑ E E`, over the rows in neither block
   (`card_mul_Qs_eq_sum`), and `E = 0` by the argument with powers of `p` of
   `SpectralUnusedPrime.lean`.
4. Remove the lowest digit of `z` and the highest of `w`: the same relations hold for `e`
   (`rowOrth_reduce`, `colOrth_reduce`, the columns from the rows as the matrix is square).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

namespace UnusedPrimePow

open UnusedPrime

/-! ### Arithmetic in `ℤ/p^(n+1)` -/

section Arith

variable {p n : ℕ} [hp : Fact p.Prime]

/-- Reduction from `p ^ (n + 1)` to `p ^ n`. -/
noncomputable abbrev red (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) :=
  ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))

/-- Reduction modulo `p`. -/
noncomputable abbrev low (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

instance : NeZero p := ⟨hp.out.ne_zero⟩

theorem low_eq_zero_iff (x : ZMod (p ^ (n + 1))) : low p n x = 0 ↔ p ∣ x.val :=
  (dvd_val_iff _ x).symm

theorem red_eq_zero_iff (x : ZMod (p ^ (n + 1))) : red p n x = 0 ↔ p ^ n ∣ x.val :=
  (dvd_val_iff _ x).symm

theorem natCast_mul_eq_zero_iff (x : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * x = 0 ↔ red p n x = 0 := by
  rw [red_eq_zero_iff, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.val_natCast, Nat.mod_eq_of_lt x.val_lt]
  generalize x.val = v
  rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.out.pos]

theorem pow_mul_ne_zero {δ : ZMod (p ^ (n + 1))} (hδ : low p n δ ≠ 0) :
    ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * δ ≠ 0 := by
  rw [Ne, low_eq_zero_iff] at hδ
  rw [← ZMod.natCast_zmod_val δ, ← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
  generalize δ.val = v at hδ ⊢
  rwa [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos n)]

theorem mul_eq_zero_of_low_of_red {x₁ x₂ : ZMod (p ^ (n + 1))} (h₁ : low p n x₁ = 0)
    (h₂ : red p n x₂ = 0) : x₁ * x₂ = 0 := by
  rw [low_eq_zero_iff] at h₁
  rw [red_eq_zero_iff] at h₂
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, hc₁, hc₂, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, pow_succ']
  exact ⟨c₁ * c₂, by ring⟩

theorem isUnit_of_low_ne_zero {δ : ZMod (p ^ (n + 1))} (hδ : low p n δ ≠ 0) : IsUnit δ := by
  rw [Ne, low_eq_zero_iff] at hδ
  rw [← ZMod.natCast_zmod_val δ, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hδ).symm

/-- The sum of the character over the units, a Ramanujan sum. -/
theorem sum_units_stdAddChar (y₀ : ZMod (p ^ (n + 1))) :
    ∑ u ∈ (Finset.range (p ^ (n + 1))).filter (fun u => ¬ p ∣ u),
      stdAddChar ((u : ZMod (p ^ (n + 1))) * y₀) =
        (if y₀ = 0 then ((p ^ (n + 1) : ℕ) : ℂ) else 0) -
          (if (p : ZMod (p ^ (n + 1))) * y₀ = 0 then ((p ^ n : ℕ) : ℂ) else 0) := by
  have hall : ∑ u ∈ Finset.range (p ^ (n + 1)), stdAddChar ((u : ZMod (p ^ (n + 1))) * y₀) =
      if y₀ = 0 then ((p ^ (n + 1) : ℕ) : ℂ) else 0 := by
    simp only [← nsmul_eq_mul]
    refine sum_range_stdAddChar_nsmul _ ?_
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have himg : (Finset.range (p ^ (n + 1))).filter (fun u => p ∣ u) =
      (Finset.range (p ^ n)).image (p * ·) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, ⟨c, rfl⟩⟩
      exact ⟨c, by rw [pow_succ'] at hu; exact Nat.lt_of_mul_lt_mul_left hu, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hc hp.out.pos, ⟨c, rfl⟩⟩
  have hdvd : ∑ u ∈ (Finset.range (p ^ (n + 1))).filter (fun u => p ∣ u),
      stdAddChar ((u : ZMod (p ^ (n + 1))) * y₀) =
        if (p : ZMod (p ^ (n + 1))) * y₀ = 0 then ((p ^ n : ℕ) : ℂ) else 0 := by
    rw [himg, Finset.sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.out.pos h]
    have h1 : ∀ j : ℕ, stdAddChar (((p * j : ℕ) : ZMod (p ^ (n + 1))) * y₀) =
        stdAddChar (j • ((p : ZMod (p ^ (n + 1))) * y₀)) := fun j => by
      rw [nsmul_eq_mul]
      push_cast
      ring_nf
    simp only [h1]
    refine sum_range_stdAddChar_nsmul _ ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← pow_succ, ZMod.natCast_self, zero_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ (n + 1)))
    (fun u => p ∣ u) (fun u => stdAddChar ((u : ZMod (p ^ (n + 1))) * y₀))
  rw [hall, hdvd] at hsplit
  linear_combination hsplit

/-- The fibres of the reduction have `p` elements. -/
theorem card_filter_red_eq (g : ZMod (p ^ n)) :
    (Finset.univ.filter fun w : ZMod (p ^ (n + 1)) => red p n w = g).card = p := by
  set g' : ZMod (p ^ (n + 1)) := ((g.val : ℕ) : ZMod (p ^ (n + 1)))
  have hg' : red p n g' = g := by simp [g']
  have heq : (Finset.univ.filter fun w : ZMod (p ^ (n + 1)) => red p n w = g) =
      (Finset.range p).image fun t => g' + ((p ^ n * t : ℕ) : ZMod (p ^ (n + 1))) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hw
      have hd : red p n (w - g') = 0 := by rw [map_sub, hw, hg', sub_self]
      rw [red_eq_zero_iff] at hd
      obtain ⟨c, hc⟩ := hd
      refine ⟨c, ?_, ?_⟩
      · have := (w - g').val_lt
        rw [hc, pow_succ'] at this
        rw [mul_comm p] at this
        exact Nat.lt_of_mul_lt_mul_left this
      · rw [← hc, ZMod.natCast_zmod_val, add_sub_cancel]
    · rintro ⟨t, -, rfl⟩
      rw [map_add, hg', map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro t ht t' ht' htt
  simp only [add_right_inj] at htt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at htt
  · exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) htt
  · rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_coe.1 ht' |> Finset.mem_range.1)
      (pow_pos hp.out.pos n)
  · rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_coe.1 ht |> Finset.mem_range.1)
      (pow_pos hp.out.pos n)

/-- The character at `δ w` sums to `0` over a fibre of the reduction, for `δ` a unit. -/
theorem sum_filter_red_stdAddChar {δ : ZMod (p ^ (n + 1))} (hδ : low p n δ ≠ 0)
    (g : ZMod (p ^ n)) :
    ∑ w ∈ Finset.univ.filter (fun w : ZMod (p ^ (n + 1)) => red p n w = g),
      stdAddChar (δ * w) = 0 := by
  set h : ZMod (p ^ (n + 1)) := ((p ^ n : ℕ) : ZMod (p ^ (n + 1)))
  have hred : red p n h = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hshift : ∑ w ∈ Finset.univ.filter (fun w : ZMod (p ^ (n + 1)) => red p n w = g),
      stdAddChar (δ * w) = stdAddChar (δ * h) *
        ∑ w ∈ Finset.univ.filter (fun w : ZMod (p ^ (n + 1)) => red p n w = g),
          stdAddChar (δ * w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun w => w - h) (fun w => w + h) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [map_sub, hred, sub_zero, hw]
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [map_add, hred, add_zero, hw]
    · intro w _
      simp
    · intro w _
      simp
    · intro w _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
  have hne : stdAddChar (δ * h) ≠ 1 := fun h1 => by
    have := injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
    exact pow_mul_ne_zero hδ (by rw [mul_comm]; exact this)
  have := sub_eq_zero.2 hshift
  rw [← one_sub_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)

end Arith

/-! ### The induction step on index sets -/

section Abstract

variable {ι κ : Type*} {p b : ℕ} [NeZero p] [NeZero b] (A : Finset ι) (B : Finset κ)
  (x : ι → ZMod b) (y : κ → ZMod b)

/-- The part modulo `b` of the product of two rows at a column. -/
noncomputable def cc (a a' : ι) (β : κ) : ℂ := stdAddChar ((x a - x a') * y β)

/-- The rows are orthogonal for every twist `u` prime to `p`. -/
def RowOrth (m : ℕ) (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) : Prop :=
  ∀ u : ℕ, ¬ p ∣ u → ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
    ∑ β ∈ B, stdAddChar ((u : ZMod (p ^ m)) * (z a - z a') * w β) * cc x y a a' β = 0

/-- The columns are orthogonal. -/
def ColOrth (m : ℕ) (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) : Prop :=
  ∀ β ∈ B, ∀ β' ∈ B, β ≠ β' →
    ∑ a ∈ A, stdAddChar (z a * (w β - w β')) * stdAddChar (x a * (y β - y β')) = 0

variable {A B x y}

theorem cc_mul (a a' a'' : ι) (β : κ) : cc x y a a'' β * cc x y a'' a' β = cc x y a a' β := by
  rw [cc, cc, cc, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The Gram sum of the rows over a set of columns. -/
noncomputable def gram {m : ℕ} (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) (Bs : Finset κ)
    (a a' : ι) : ℂ :=
  ∑ β ∈ Bs, stdAddChar ((z a - z a') * w β) * cc x y a a' β

/-- **Orthogonal columns.** The Gram sum over any set of columns squares to `k` times itself. -/
theorem sum_gram_mul_gram {m : ℕ} {z : ι → ZMod (p ^ m)} {w : κ → ZMod (p ^ m)}
    (hcol : ColOrth A B x y m z w) {Bs : Finset κ} (hBs : Bs ⊆ B) (a a' : ι) :
    ∑ a'' ∈ A, gram (x := x) (y := y) z w Bs a a'' * gram (x := x) (y := y) z w Bs a'' a' =
      A.card * gram (x := x) (y := y) z w Bs a a' := by
  classical
  have key : ∀ β ∈ Bs, ∀ β' ∈ Bs, ∑ a'' ∈ A,
      stdAddChar ((z a - z a'') * w β) * cc x y a a'' β *
        (stdAddChar ((z a'' - z a') * w β') * cc x y a'' a' β') =
      if β = β' then (A.card : ℂ) * (stdAddChar ((z a - z a') * w β) * cc x y a a' β)
        else 0 := by
    intro β hβ β' hβ'
    have h1 : ∀ a'' : ι, stdAddChar ((z a - z a'') * w β) * cc x y a a'' β *
        (stdAddChar ((z a'' - z a') * w β') * cc x y a'' a' β') =
        (stdAddChar (z a * w β - z a' * w β') * stdAddChar (x a * y β - x a' * y β')) *
          (stdAddChar (z a'' * (w β' - w β)) * stdAddChar (x a'' * (y β' - y β))) := by
      intro a''
      have e1 : (z a - z a'') * w β + (z a'' - z a') * w β' =
          (z a * w β - z a' * w β') + z a'' * (w β' - w β) := by ring
      have e2 : (x a - x a'') * y β + (x a'' - x a') * y β' =
          (x a * y β - x a' * y β') + x a'' * (y β' - y β) := by ring
      calc _ = stdAddChar ((z a - z a'') * w β + (z a'' - z a') * w β') *
            stdAddChar ((x a - x a'') * y β + (x a'' - x a') * y β') := by
            rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, cc, cc]; ring
        _ = _ := by rw [e1, e2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
    rw [Finset.sum_congr rfl fun a'' _ => h1 a'', ← Finset.mul_sum]
    split_ifs with hbb
    · subst hbb
      simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one, Finset.sum_const,
        nsmul_eq_mul]
      rw [cc, show z a * w β - z a' * w β = (z a - z a') * w β by ring,
        show x a * y β - x a' * y β = (x a - x a') * y β by ring]
      ring
    · rw [hcol β' (hBs hβ') β (hBs hβ) (Ne.symm hbb), mul_zero]
  calc ∑ a'' ∈ A, gram (x := x) (y := y) z w Bs a a'' * gram (x := x) (y := y) z w Bs a'' a'
      = ∑ β ∈ Bs, ∑ β' ∈ Bs, ∑ a'' ∈ A,
          stdAddChar ((z a - z a'') * w β) * cc x y a a'' β *
            (stdAddChar ((z a'' - z a') * w β') * cc x y a'' a' β') := by
        simp only [gram, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ β ∈ Bs, (A.card : ℂ) * (stdAddChar ((z a - z a') * w β) * cc x y a a' β) := by
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [Finset.sum_congr rfl (key β hβ), Finset.sum_ite_eq, ite_eq_left hβ]
    _ = _ := by rw [gram, Finset.mul_sum]

end Abstract


/-! ### One step: the top digit of the columns -/

section Step

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι}
  {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (n + 1))}
  {w : κ → ZMod (p ^ (n + 1))}

variable (B x y w) in
/-- The sum of `C(a, a', β)` over the columns with `w = w₀`. -/
noncomputable def Qs (w₀ : ZMod (p ^ (n + 1))) (a a' : ι) : ℂ :=
  ∑ β ∈ B.filter (fun β => w β = w₀), cc x y a a' β

variable (B x y w) in
/-- The sum of `C(a, a', β)` over the columns with `w ≡ g` modulo `p ^ n`. -/
noncomputable def Ts (g : ZMod (p ^ n)) (a a' : ι) : ℂ :=
  ∑ β ∈ B.filter (fun β => red p n (w β) = g), cc x y a a' β

theorem stdAddChar_ne_zero {N : ℕ} [NeZero N] (t : ZMod N) : stdAddChar t ≠ 0 := fun h => by
  have := AddChar.map_add_eq_mul (stdAddChar (N := N)) t (-t)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

omit [NeZero b] in
/-- A sum over the columns of a class modulo `p ^ n`, split by the value of `w`. -/
theorem sum_filter_red_eq (F : κ → ℂ) (g : ZMod (p ^ n)) :
    ∑ β ∈ B.filter (fun β => red p n (w β) = g), F β =
      ∑ w₀ ∈ Finset.univ.filter (fun w₀ : ZMod (p ^ (n + 1)) => red p n w₀ = g),
        ∑ β ∈ B.filter (fun β => w β = w₀), F β := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := B.filter (fun β => red p n (w β) = g))
    (t := Finset.univ.filter (fun w₀ : ZMod (p ^ (n + 1)) => red p n w₀ = g)) (g := w)
    (fun β hβ => Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hβ).2⟩))]
  refine Finset.sum_congr rfl fun w₀ hw₀ => Finset.sum_congr ?_ fun _ _ => rfl
  ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀ ⊢
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [h2, hw₀]⟩, h2⟩

theorem sum_Qs_fiber (g : ZMod (p ^ n)) (a a' : ι) :
    ∑ w₀ ∈ Finset.univ.filter (fun w₀ : ZMod (p ^ (n + 1)) => red p n w₀ = g),
      Qs B x y w w₀ a a' = Ts B x y w g a a' := by
  rw [Ts, sum_filter_red_eq (B := B) (w := w)]
  rfl

/-- **Step 1.** Rows in different blocks: averaging over the twists. -/
theorem mul_Qs_eq_Ts (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : low p n (z a) ≠ low p n (z a')) (w₀ : ZMod (p ^ (n + 1))) :
    (p : ℂ) * Qs B x y w w₀ a a' = Ts B x y w (red p n w₀) a a' := by
  classical
  have hδ : low p n (z a - z a') ≠ 0 := by rwa [map_sub, sub_ne_zero]
  have hu := isUnit_of_low_ne_zero hδ
  have hu' := hu.map (red p n)
  have haa : a ≠ a' := fun h => hne (by rw [h])
  have h0 : ∑ u ∈ (Finset.range (p ^ (n + 1))).filter (fun u => ¬ p ∣ u), ∑ β ∈ B,
      stdAddChar ((u : ZMod (p ^ (n + 1))) * ((z a - z a') * (w β - w₀))) * cc x y a a' β =
        0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have hr := hrow u (Finset.mem_filter.1 hu).2 a ha a' ha' haa
    have h1 : ∀ β, stdAddChar ((u : ZMod (p ^ (n + 1))) * ((z a - z a') * (w β - w₀))) *
        cc x y a a' β = stdAddChar (-((u : ZMod (p ^ (n + 1))) * (z a - z a') * w₀)) *
          (stdAddChar ((u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) * cc x y a a' β) :=
      fun β => by
        rw [show stdAddChar (-((u : ZMod (p ^ (n + 1))) * (z a - z a') * w₀)) *
            (stdAddChar ((u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) * cc x y a a' β) =
            stdAddChar (-((u : ZMod (p ^ (n + 1))) * (z a - z a') * w₀) +
              (u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) * cc x y a a' β by
          rw [AddChar.map_add_eq_mul]; ring]
        congr 2
        ring
    rw [Finset.sum_congr rfl fun β _ => h1 β, ← Finset.mul_sum, hr, mul_zero]
  rw [Finset.sum_comm] at h0
  have h2 : ∀ β ∈ B, ∑ u ∈ (Finset.range (p ^ (n + 1))).filter (fun u => ¬ p ∣ u),
      stdAddChar ((u : ZMod (p ^ (n + 1))) * ((z a - z a') * (w β - w₀))) * cc x y a a' β =
        ((if w β = w₀ then ((p ^ (n + 1) : ℕ) : ℂ) else 0) -
          (if red p n (w β) = red p n w₀ then ((p ^ n : ℕ) : ℂ) else 0)) * cc x y a a' β := by
    intro β _
    rw [← Finset.sum_mul, sum_units_stdAddChar]
    congr 2
    · exact if_congr (by rw [hu.mul_right_eq_zero, sub_eq_zero]) rfl rfl
    · refine if_congr ?_ rfl rfl
      rw [natCast_mul_eq_zero_iff, map_mul, hu'.mul_right_eq_zero, map_sub, sub_eq_zero]
  rw [Finset.sum_congr rfl h2] at h0
  have h4 : ((p ^ (n + 1) : ℕ) : ℂ) * Qs B x y w w₀ a a' -
      ((p ^ n : ℕ) : ℂ) * Ts B x y w (red p n w₀) a a' = 0 := by
    rw [← h0, Qs, Ts, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> ring
  have hpn : ((p ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.out.pos n).ne'
  have h5 : ((p ^ n : ℕ) : ℂ) * ((p : ℂ) * Qs B x y w w₀ a a' -
      Ts B x y w (red p n w₀) a a') = 0 := by
    rw [← h4]
    push_cast
    ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hpn)

theorem Qs_eq_of_red_eq (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (hne : low p n (z a) ≠ low p n (z a')) {w₀ w₁ : ZMod (p ^ (n + 1))}
    (h : red p n w₀ = red p n w₁) : Qs B x y w w₀ a a' = Qs B x y w w₁ a a' := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have h0 := mul_Qs_eq_Ts hrow ha ha' hne w₀
  rw [h, ← mul_Qs_eq_Ts hrow ha ha' hne w₁] at h0
  exact mul_left_cancel₀ hp0 h0

/-- **Step 3, one value of `w`.** -/
theorem sum_Qs_mul_Qs (hcol : ColOrth A B x y (n + 1) z w) (w₀ : ZMod (p ^ (n + 1)))
    (a a' : ι) : ∑ a'' ∈ A, Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a' =
      A.card * Qs B x y w w₀ a a' := by
  have hg : ∀ a a', gram (x := x) (y := y) z w (B.filter fun β => w β = w₀) a a' =
      stdAddChar ((z a - z a') * w₀) * Qs B x y w w₀ a a' := by
    intro a a'
    rw [gram, Qs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.1 hβ).2]
  have h := sum_gram_mul_gram hcol (Finset.filter_subset (fun β => w β = w₀) B) a a'
  simp only [hg] at h
  have h2 : ∀ a'', stdAddChar ((z a - z a'') * w₀) * Qs B x y w w₀ a a'' *
      (stdAddChar ((z a'' - z a') * w₀) * Qs B x y w w₀ a'' a') =
        stdAddChar ((z a - z a') * w₀) * (Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a') := by
    intro a''
    rw [show (z a - z a') * w₀ = (z a - z a'') * w₀ + (z a'' - z a') * w₀ by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun a'' _ => h2 a'', ← Finset.mul_sum, mul_left_comm] at h
  exact mul_left_cancel₀ (stdAddChar_ne_zero _) h

theorem gram_filter_red_of_low_ne (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (hne : low p n (z a) ≠ low p n (z a')) (g : ZMod (p ^ n)) :
    gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a a' = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hδ : low p n (z a - z a') ≠ 0 := by rwa [map_sub, sub_ne_zero]
  have h1 : (p : ℂ) * gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a a' =
      0 := by
    calc (p : ℂ) * gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a a'
        = ∑ w₀ ∈ Finset.univ.filter (fun w₀ : ZMod (p ^ (n + 1)) => red p n w₀ = g),
            stdAddChar ((z a - z a') * w₀) * ((p : ℂ) * Qs B x y w w₀ a a') := by
          rw [gram, sum_filter_red_eq (B := B) (w := w), Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₀ _ => ?_
          rw [Qs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β hβ => ?_
          rw [(Finset.mem_filter.1 hβ).2]
          ring
      _ = ∑ w₀ ∈ Finset.univ.filter (fun w₀ : ZMod (p ^ (n + 1)) => red p n w₀ = g),
            stdAddChar ((z a - z a') * w₀) * Ts B x y w g a a' := by
          refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
          rw [mul_Qs_eq_Ts hrow ha ha' hne, (Finset.mem_filter.1 hw₀).2]
      _ = 0 := by rw [← Finset.sum_mul, sum_filter_red_stdAddChar hδ, zero_mul]
  exact (mul_eq_zero.1 h1).resolve_left hp0

theorem gram_filter_red_of_low_eq {a a' : ι} (heq : low p n (z a) = low p n (z a'))
    (g : ZMod (p ^ n)) :
    gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a a' =
      stdAddChar ((z a - z a') * ((g.val : ℕ) : ZMod (p ^ (n + 1)))) * Ts B x y w g a a' := by
  rw [gram, Ts, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have h0 : (z a - z a') * (w β - ((g.val : ℕ) : ZMod (p ^ (n + 1)))) = 0 :=
    mul_eq_zero_of_low_of_red (by rw [map_sub, heq, sub_self])
      (by rw [map_sub, (Finset.mem_filter.1 hβ).2, map_natCast, ZMod.natCast_zmod_val, sub_self])
  rw [show (z a - z a') * w β = (z a - z a') * ((g.val : ℕ) : ZMod (p ^ (n + 1))) by
    linear_combination h0]

/-- **Step 2.** Within one block, the sums over a class of columns square to `k` times
themselves. -/
theorem sum_Ts_mul_Ts (hrow : RowOrth A B x y (n + 1) z w) (hcol : ColOrth A B x y (n + 1) z w)
    {a a' : ι} (ha : a ∈ A) (heq : low p n (z a) = low p n (z a')) (g : ZMod (p ^ n)) :
    ∑ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a)),
      Ts B x y w g a a'' * Ts B x y w g a'' a' = A.card * Ts B x y w g a a' := by
  classical
  set g' : ZMod (p ^ (n + 1)) := ((g.val : ℕ) : ZMod (p ^ (n + 1)))
  have h := sum_gram_mul_gram hcol (Finset.filter_subset (fun β => red p n (w β) = g) B) a a'
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a'' => low p n (z a'') = low p n (z a)),
    Finset.sum_eq_zero (s := A.filter fun a'' => ¬ low p n (z a'') = low p n (z a))
      fun a'' ha'' => by
        rw [gram_filter_red_of_low_ne hrow ha (Finset.mem_filter.1 ha'').1
          (Ne.symm (Finset.mem_filter.1 ha'').2), zero_mul], add_zero,
    gram_filter_red_of_low_eq heq] at h
  have h2 : ∀ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a)),
      gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a a'' *
        gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a'' a' =
      stdAddChar ((z a - z a') * g') * (Ts B x y w g a a'' * Ts B x y w g a'' a') := by
    intro a'' ha''
    have h3 := (Finset.mem_filter.1 ha'').2
    rw [gram_filter_red_of_low_eq h3.symm, gram_filter_red_of_low_eq (h3.trans heq),
      show (z a - z a') * g' = (z a - z a'') * g' + (z a'' - z a') * g' by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, mul_left_comm] at h
  exact mul_left_cancel₀ (stdAddChar_ne_zero _) h

theorem conj_cc (a a' : ι) (β : κ) : starRingEnd ℂ (cc x y a a' β) = cc x y a' a β := by
  rw [cc, cc, ← AddChar.map_neg_eq_conj]
  congr 1
  ring

omit hp in
theorem conj_Qs (w₀ : ZMod (p ^ (n + 1))) (a a' : ι) :
    starRingEnd ℂ (Qs B x y w w₀ a a') = Qs B x y w w₀ a' a := by
  simp only [Qs, map_sum, conj_cc]

omit hp in
theorem conj_Ts (g : ZMod (p ^ n)) (a a' : ι) :
    starRingEnd ℂ (Ts B x y w g a a') = Ts B x y w g a' a := by
  simp only [Ts, map_sum, conj_cc]

/-- **Step 2, the kernel.** `E S = k E` between two blocks. -/
theorem sum_Qs_mul_Ts (hrow : RowOrth A B x y (n + 1) z w) (hcol : ColOrth A B x y (n + 1) z w)
    {a a' : ι} (ha' : a' ∈ A) (w₀ : ZMod (p ^ (n + 1))) :
    ∑ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a')),
      Qs B x y w w₀ a a'' * Ts B x y w (red p n w₀) a'' a' = A.card * Qs B x y w w₀ a a' := by
  classical
  set g := red p n w₀
  set s' := A.filter (fun a'' => low p n (z a'') = low p n (z a'))
  have ha's : a' ∈ s' := Finset.mem_filter.2 ⟨ha', rfl⟩
  set u : ι → ℂ := fun a'' => (if a'' = a' then (A.card : ℂ) else 0) - Ts B x y w g a'' a'
  have hSu : ∀ c ∈ s', ∑ a'' ∈ s', Ts B x y w g c a'' * u a'' = 0 := by
    intro c h3
    obtain ⟨h3A, h3b⟩ := Finset.mem_filter.1 h3
    have hS := sum_Ts_mul_Ts hrow hcol h3A h3b g
    have hfil : A.filter (fun a'' => low p n (z a'') = low p n (z c)) = s' :=
      Finset.filter_congr fun a'' _ => by rw [h3b]
    rw [hfil] at hS
    simp only [u, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', ha's,
      ite_true, hS]
    ring
  set V : κ → ℂ := fun β => ∑ a'' ∈ s', u a'' * stdAddChar (-(x a'' * y β))
  set Bg := B.filter fun β => red p n (w β) = g
  have hc : ∀ t : ZMod b, starRingEnd ℂ (stdAddChar (-t)) = stdAddChar t := fun t => by
    rw [AddChar.map_neg_eq_conj, Complex.conj_conj]
  have hVV : ∑ β ∈ Bg, V β * starRingEnd ℂ (V β) = 0 := by
    have h1 : ∀ β, V β * starRingEnd ℂ (V β) = ∑ c ∈ s', starRingEnd ℂ (u c) *
        ∑ a'' ∈ s', u a'' * stdAddChar ((x c - x a'') * y β) := by
      intro β
      simp only [V, map_sum, map_mul, hc, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [show (x c - x a'') * y β = -(x a'' * y β) + x c * y β by ring,
        AddChar.map_add_eq_mul]
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c h3 => ?_
    have h2 : ∑ β ∈ Bg, starRingEnd ℂ (u c) * ∑ a'' ∈ s', u a'' *
        stdAddChar ((x c - x a'') * y β) =
          starRingEnd ℂ (u c) * ∑ a'' ∈ s', Ts B x y w g c a'' * u a'' := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [Ts, Finset.sum_mul]
      exact Finset.sum_congr rfl fun β _ => by rw [cc]; ring
    rw [h2, hSu c h3, mul_zero]
  have hV0 : ∀ β ∈ Bg, V β = 0 := by
    have hre : ((∑ β ∈ Bg, Complex.normSq (V β) : ℝ) : ℂ) = 0 := by
      rw [← hVV, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun β _ => (Complex.mul_conj _).symm
    have h0 : ∑ β ∈ Bg, Complex.normSq (V β) = 0 := by exact_mod_cast hre
    intro β hβ
    exact Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 h0 β hβ)
  have hQu : ∑ a'' ∈ s', Qs B x y w w₀ a a'' * u a'' = 0 := by
    have h1 : ∀ a'', Qs B x y w w₀ a a'' = ∑ β ∈ B.filter (fun β => w β = w₀),
        stdAddChar (x a * y β) * stdAddChar (-(x a'' * y β)) := fun a'' => by
      rw [Qs]
      exact Finset.sum_congr rfl fun β _ => by
        rw [cc, ← AddChar.map_add_eq_mul]; congr 1; ring
    simp only [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hβg : β ∈ Bg := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hβ).1,
      by rw [(Finset.mem_filter.1 hβ).2]⟩
    have h2 := hV0 β hβg
    rw [show ∑ a'' ∈ s', stdAddChar (x a * y β) * stdAddChar (-(x a'' * y β)) * u a'' =
        stdAddChar (x a * y β) * V β by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h2, mul_zero]
  simp only [u, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', ha's,
    ite_true] at hQu
  linear_combination -hQu

theorem sum_Ts_mul_Qs (hrow : RowOrth A B x y (n + 1) z w) (hcol : ColOrth A B x y (n + 1) z w)
    {a a' : ι} (ha : a ∈ A) (w₀ : ZMod (p ^ (n + 1))) :
    ∑ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a)),
      Ts B x y w (red p n w₀) a a'' * Qs B x y w w₀ a'' a' = A.card * Qs B x y w w₀ a a' := by
  have h := congrArg (starRingEnd ℂ) (sum_Qs_mul_Ts (a := a') hrow hcol ha w₀)
  simp only [map_sum, map_mul, conj_Qs, conj_Ts, map_natCast] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Step 3.** `k (p - 2) E = p ∑ E E` over the rows in neither block. -/
theorem card_mul_Qs_eq_sum (hrow : RowOrth A B x y (n + 1) z w)
    (hcol : ColOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : low p n (z a) ≠ low p n (z a')) (w₀ : ZMod (p ^ (n + 1))) :
    (A.card : ℂ) * (p - 2) * Qs B x y w w₀ a a' = p *
      ∑ a'' ∈ (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
        (fun a'' => ¬ low p n (z a'') = low p n (z a')),
        Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a' := by
  classical
  set W := Finset.univ.filter fun w₁ : ZMod (p ^ (n + 1)) => red p n w₁ = red p n w₀
  have hW : W.card = p := card_filter_red_eq _
  have hL : ∑ w₁ ∈ W, ∑ a'' ∈ A, Qs B x y w w₁ a a'' * Qs B x y w w₁ a'' a' =
      A.card * p * Qs B x y w w₀ a a' := by
    simp only [sum_Qs_mul_Qs hcol]
    rw [Finset.sum_congr rfl fun w₁ hw₁ => by
      rw [Qs_eq_of_red_eq hrow ha ha' hne (Finset.mem_filter.1 hw₁).2], Finset.sum_const, hW,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not A
      (fun a'' => low p n (z a'') = low p n (z a)),
    ← Finset.sum_filter_add_sum_filter_not (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a))
      (fun a'' => low p n (z a'') = low p n (z a'))] at hL
  have h1 : ∑ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a)),
      ∑ w₁ ∈ W, Qs B x y w w₁ a a'' * Qs B x y w w₁ a'' a' = A.card * Qs B x y w w₀ a a' := by
    rw [← sum_Ts_mul_Qs (a' := a') hrow hcol ha w₀]
    refine Finset.sum_congr rfl fun a'' ha'' => ?_
    obtain ⟨ha''A, h2⟩ := Finset.mem_filter.1 ha''
    rw [Finset.sum_congr rfl fun w₁ hw₁ => by
      rw [Qs_eq_of_red_eq hrow ha''A ha' (by rwa [h2]) (Finset.mem_filter.1 hw₁).2],
      ← Finset.sum_mul, sum_Qs_fiber]
  have h2 : ∑ a'' ∈ (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
      (fun a'' => low p n (z a'') = low p n (z a')),
      ∑ w₁ ∈ W, Qs B x y w w₁ a a'' * Qs B x y w w₁ a'' a' = A.card * Qs B x y w w₀ a a' := by
    have hfil : (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
        (fun a'' => low p n (z a'') = low p n (z a')) =
          A.filter (fun a'' => low p n (z a'') = low p n (z a')) := by
      ext a''
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h3, -⟩, h4⟩
        exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨⟨h3, by rw [h4]; exact Ne.symm hne⟩, h4⟩
    rw [hfil, ← sum_Qs_mul_Ts (a := a) hrow hcol ha' w₀]
    refine Finset.sum_congr rfl fun a'' ha'' => ?_
    obtain ⟨ha''A, h3⟩ := Finset.mem_filter.1 ha''
    rw [Finset.sum_congr rfl fun w₁ hw₁ => by
      rw [Qs_eq_of_red_eq hrow ha ha''A (by rwa [h3]) (Finset.mem_filter.1 hw₁).2],
      ← Finset.mul_sum, sum_Qs_fiber]
  have h3 : ∑ a'' ∈ (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
      (fun a'' => ¬ low p n (z a'') = low p n (z a')),
      ∑ w₁ ∈ W, Qs B x y w w₁ a a'' * Qs B x y w w₁ a'' a' = p *
        ∑ a'' ∈ (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
          (fun a'' => ¬ low p n (z a'') = low p n (z a')),
          Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a'' ha'' => ?_
    obtain ⟨⟨ha''A, h4⟩, h5⟩ := Finset.mem_filter.1 ha'' |>.imp_left Finset.mem_filter.1
    rw [Finset.sum_congr rfl fun w₁ hw₁ => by
      rw [Qs_eq_of_red_eq hrow ha ha''A (Ne.symm h4) (Finset.mem_filter.1 hw₁).2,
        Qs_eq_of_red_eq hrow ha''A ha' h5 (Finset.mem_filter.1 hw₁).2], Finset.sum_const, hW,
      nsmul_eq_mul]
  rw [h1, h2, h3] at hL
  linear_combination -hL

/-- **Step 3, the end.** Between two blocks, `E = 0`. -/
theorem Qs_eq_zero (hp2 : p ≠ 2) (hk : ¬ p ∣ A.card) (hrow : RowOrth A B x y (n + 1) z w)
    (hcol : ColOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : low p n (z a) ≠ low p n (z a')) (w₀ : ZMod (p ^ (n + 1))) :
    Qs B x y w w₀ a a' = 0 := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; lia
  have hcop : ∀ l, IsCoprime ((A.card * (p - 2) : ℕ) : ℤ) ((p : ℤ) ^ l) := fun l => by
    rw [← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_mul_iff_left.2 ⟨?_, ?_⟩)
    · exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hk).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
        (Nat.not_dvd_of_pos_of_lt (by lia) (by lia))).symm
  have h0 : ∀ w₀ a a', IsPMul b p 0 (Qs B x y w w₀ a a') := fun _ _ _ =>
    isPMul_sum _ fun _ _ => isPMul_zero_stdAddChar _
  have hall : ∀ l, ∀ w₀, ∀ a ∈ A, ∀ a' ∈ A, low p n (z a) ≠ low p n (z a') →
      IsPMul b p l (Qs B x y w w₀ a a') := by
    intro l
    induction l with
    | zero => exact fun w₀ a _ a' _ _ => h0 w₀ a a'
    | succ l ih =>
      intro w₀ a ha a' ha' hne
      have hsum := isPMul_sum ((A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
          (fun a'' => ¬ low p n (z a'') = low p n (z a'))) (N := b) (c := p) (l := l + l)
        (g := fun a'' => Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a') fun a'' ha'' => by
          obtain ⟨⟨ha''A, h1⟩, h2⟩ := Finset.mem_filter.1 ha'' |>.imp_left Finset.mem_filter.1
          exact (ih w₀ a ha a'' ha''A (Ne.symm h1)).mul (ih w₀ a'' ha''A a' ha' h2)
      have hsum' : IsPMul b p (l + l + 1) ((p : ℂ) * ∑ a'' ∈ (A.filter fun a'' =>
          ¬ low p n (z a'') = low p n (z a)).filter (fun a'' => ¬ low p n (z a'') = low p n (z a')),
          Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a') := by
        obtain ⟨f, hf⟩ := hsum
        exact ⟨f, by rw [hf, pow_succ]; ring⟩
      rw [← card_mul_Qs_eq_sum hrow hcol ha ha' hne w₀] at hsum'
      have h3 : (A.card : ℂ) * (p - 2) = ((A.card * (p - 2) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by lia : 2 ≤ p)]
        ring
      rw [h3] at hsum'
      exact (IsPMul.of_intCast_mul (hcop _) (h0 w₀ a a') hsum').mono (by lia)
  exact eq_zero_of_forall_isPMul hp.out.two_le fun l => hall l w₀ a ha a' ha' hne

/-- **Step 4, the rows.** Removing the lowest digit of `z` and the highest of `w` keeps the
orthogonality of the rows. -/
theorem rowOrth_reduce (hp2 : p ≠ 2) (hk : ¬ p ∣ A.card) (hrow : RowOrth A B x y (n + 1) z w)
    (hcol : ColOrth A B x y (n + 1) z w) :
    RowOrth A B x y n (fun a => (((z a).val / p : ℕ) : ZMod (p ^ n))) (fun β => red p n (w β)) := by
  classical
  intro u hu a ha a' ha' haa
  beta_reduce
  by_cases heq : low p n (z a) = low p n (z a')
  · have hmod : (z a).val % p = (z a').val % p :=
      (dvd_val_sub_iff (dvd_pow_self p n.succ_ne_zero) _ _).1
        ((low_eq_zero_iff _).1 (by rw [map_sub, heq, sub_self]))
    have hsplit : ∀ t : ZMod (p ^ (n + 1)), t = (p : ZMod (p ^ (n + 1))) *
        ((t.val / p : ℕ) : ZMod (p ^ (n + 1))) + ((t.val % p : ℕ) : ZMod (p ^ (n + 1))) := by
      intro t
      have h := congrArg (Nat.cast : ℕ → ZMod (p ^ (n + 1))) (Nat.div_add_mod t.val p)
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at h
      exact h.symm
    have hz : z a - z a' = ((p : ZMod (p ^ (n + 1))) *
        ((((z a).val / p : ℕ) : ZMod (p ^ (n + 1))) - (((z a').val / p : ℕ) : ZMod (p ^ (n + 1))))) := by
      conv_lhs => rw [hsplit (z a), hsplit (z a')]
      rw [hmod]
      ring
    have hchar : ∀ β, stdAddChar ((u : ZMod (p ^ n)) *
        ((((z a).val / p : ℕ) : ZMod (p ^ n)) - (((z a').val / p : ℕ) : ZMod (p ^ n))) *
          red p n (w β)) = stdAddChar ((u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) := by
      intro β
      have h1 := stdAddChar_mul_mul (N := p ^ (n + 1)) (M := p ^ n) (l := p) (pow_succ' p n)
        (pow_dvd_pow p n.le_succ) ((u : ZMod (p ^ (n + 1))) *
          ((((z a).val / p : ℕ) : ZMod (p ^ (n + 1))) - (((z a').val / p : ℕ) : ZMod (p ^ (n + 1)))) *
            w β) 1
      simp only [Int.cast_one, mul_one, map_mul, map_sub, map_natCast] at h1
      rw [hz, ← h1]
      congr 1
      push_cast
      ring
    simp_rw [hchar]
    exact hrow u hu a ha a' ha' haa
  · rw [← Finset.sum_fiberwise B (fun β => red p n (w β))]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.1 hβ).2], ← Finset.mul_sum]
    have hT : Ts B x y w g a a' = 0 := by
      rw [← sum_Qs_fiber]
      exact Finset.sum_eq_zero fun w₀ _ => Qs_eq_zero hp2 hk hrow hcol ha ha' heq w₀
    rw [Ts] at hT
    rw [hT, mul_zero]

end Step

/-! ### The induction -/

section Induction

variable {ι κ : Type*} {p b : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι}
  {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b}

/-- **Step 4, the columns.** Orthogonal rows give orthogonal columns: the matrix is square. -/
theorem colOrth_of_rowOrth {m : ℕ} (hcard : A.card = B.card) {z : ι → ZMod (p ^ m)}
    {w : κ → ZMod (p ^ m)} (hrow : RowOrth A B x y m z w) : ColOrth A B x y m z w := by
  classical
  by_cases hk0 : A.card = 0
  · intro β _ β' _ _
    rw [Finset.card_eq_zero.1 hk0, Finset.sum_empty]
  have hk : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  let M : Matrix A B ℂ := Matrix.of fun i j => stdAddChar (z i * w j) * stdAddChar (x i * y j)
  have hprod : ∀ (i i' : ι) (β : κ), stdAddChar (z i * w β) * stdAddChar (x i * y β) *
      starRingEnd ℂ (stdAddChar (z i' * w β) * stdAddChar (x i' * y β)) =
        stdAddChar ((z i - z i') * w β) * cc x y i i' β := by
    intro i i' β
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, cc,
      show (z i - z i') * w β = z i * w β + -(z i' * w β) by ring,
      show (x i - x i') * y β = x i * y β + -(x i' * y β) by ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hMM : M * M.conjTranspose = (A.card : ℂ) • 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, M, hprod]
    rw [Finset.sum_coe_sort B (fun β => stdAddChar ((z i - z i') * w β) * cc x y i i' β)]
    split_ifs with hii
    · subst hii
      simp [cc, hcard]
    · have h1 := hrow 1 (Nat.Prime.not_dvd_one hp.out) i i.2 i' i'.2
        (fun h => hii (Subtype.ext h))
      simp only [Nat.cast_one, one_mul] at h1
      rw [h1, smul_zero]
  have e : A ≃ B := Fintype.equivOfCardEq (by simpa using hcard)
  have h1 : ((A.card : ℂ)⁻¹ • M) * M.conjTranspose = 1 := by
    rw [Matrix.smul_mul, hMM, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv e).1 h1
  rw [Matrix.mul_smul] at h2
  intro β hβ β' hβ' hne
  have h3 := congrFun (congrFun h2 ⟨β', hβ'⟩) ⟨β, hβ⟩
  rw [Matrix.smul_apply, Matrix.one_apply, ite_eq_right (fun h => hne (congrArg Subtype.val h).symm),
    Matrix.mul_apply, smul_eq_mul, mul_eq_zero] at h3
  have h4 := h3.resolve_left (inv_ne_zero hk)
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, M] at h4
  rw [Finset.sum_coe_sort A (fun a => starRingEnd ℂ (stdAddChar (z a * w β') *
    stdAddChar (x a * y β')) * (stdAddChar (z a * w β) * stdAddChar (x a * y β)))] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj,
    show z a * (w β - w β') = -(z a * w β') + z a * w β by ring,
    show x a * (y β - y β') = -(x a * y β') + x a * y β by ring,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

/-- **The induction on the power of `p`.** -/
theorem sum_cc_eq_zero (hp2 : p ≠ 2) (hk : ¬ p ∣ A.card) (hcard : A.card = B.card) :
    ∀ (n : ℕ) (z : ι → ZMod (p ^ n)) (w : κ → ZMod (p ^ n)), RowOrth A B x y n z w →
      ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∑ β ∈ B, cc x y a a' β = 0 := by
  intro n
  induction n with
  | zero =>
    intro z w hrow a ha a' ha' haa
    have h0 : ∀ t : ZMod (p ^ 0), t = 0 := fun t => (ZMod.val_eq_zero t).1
      (Nat.lt_one_iff.1 (lt_of_lt_of_eq (ZMod.val_lt t) (pow_zero p)))
    have := hrow 1 (Nat.Prime.not_dvd_one hp.out) a ha a' ha' haa
    rw [Finset.sum_congr rfl fun β _ => by
      rw [h0 (((1 : ℕ) : ZMod (p ^ 0)) * (z a - z a') * w β), AddChar.map_zero_eq_one,
        one_mul]] at this
    exact this
  | succ n ih =>
    intro z w hrow a ha a' ha' haa
    have hcol := colOrth_of_rowOrth hcard hrow
    exact ih _ _ (rowOrth_reduce hp2 hk hrow hcol) a ha a' ha' haa

end Induction

/-! ### Back to the cycle `ℤ/p^e b` -/

section Cycle

variable {p e b : ℕ} [hp : Fact p.Prime] [NeZero b]

/-- An inverse of `b` modulo `p ^ e`, as a number. -/
noncomputable def invB (p e b : ℕ) : ℕ := ((b : ZMod (p ^ e))⁻¹).val

theorem one_sub_eB (hpb : p.Coprime b) :
    1 - eB (p ^ e) b = ((b * invB p e b : ℕ) : ZMod (p ^ e * b)) := by
  have hpb' : (p ^ e).Coprime b := hpb.pow_left e
  rw [eq_iff_modP_modB hpb', map_sub, map_sub, map_one, map_one, modP_eB, modB_eB hpb',
    map_natCast, map_natCast, Nat.cast_mul, Nat.cast_mul, invB, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, sub_zero, sub_self]
  exact ⟨(ZMod.coe_mul_inv_eq_one b hpb'.symm).symm, rfl⟩

/-- The character of `ℤ/p^e b`, in coordinates modulo `p ^ e` and `b`. -/
theorem stdAddChar_eq_mul (hpb : p.Coprime b) (t : ZMod (p ^ e * b)) :
    stdAddChar t = stdAddChar (modP (p ^ e) b t * (invB p e b : ZMod (p ^ e))) *
      stdAddChar (modB (p ^ e) b t * (invP (p ^ e) b : ZMod b)) := by
  have h1 : t = t * (1 - eB (p ^ e) b) + t * eB (p ^ e) b := by ring
  have h2 := stdAddChar_mul_mul (N := p ^ e * b) (M := p ^ e) (l := b) (mul_comm _ _)
    (dvd_mul_right _ _) t (invB p e b : ℤ)
  push_cast at h2
  conv_lhs => rw [h1]
  rw [AddChar.map_add_eq_mul, stdAddChar_mul_eB, one_sub_eB hpb, Nat.cast_mul, h2]

theorem dvd_card_of_modB_eq_zero_pow {X : Finset (ZMod (p ^ e * b))} {ξ : ZMod (p ^ e * b)}
    (hξ : ξ ≠ 0) (hb : modB (p ^ e) b ξ = 0) (h : ∑ y ∈ X, stdAddChar (y * ξ) = 0) :
    p ∣ X.card := by
  have h1 : ∑ y ∈ X, stdAddChar (-(y * -ξ)) = 0 := by simpa using h
  rw [sum_stdAddChar_neg_eq_zero_iff] at h1
  have hbv : b ∣ (-ξ).val := (dvd_val_iff (dvd_mul_left b (p ^ e)) _).2
    (by rw [map_neg, hb, neg_zero])
  obtain ⟨v, hv, -, hq⟩ := exists_gcd_eq_of_dvd hp.out (Nat.pos_of_ne_zero (NeZero.ne b))
    (neg_ne_zero.2 hξ) hbv
  rw [hq] at h1
  obtain ⟨j, hj⟩ : ∃ j, e - v = j + 1 := ⟨e - v - 1, by lia⟩
  rw [hj] at h1
  have hev := Polynomial.eval_dvd (x := (1 : ℤ)) h1
  rw [eval_one_cyclotomic_prime_pow, eval_one_setMaskPoly] at hev
  exact_mod_cast hev

theorem injOn_modB_of_not_dvd_pow {X Y : Finset (ZMod (p ^ e * b))}
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∑ x ∈ X, stdAddChar (x * (y - y')) = 0)
    (hk : ¬ p ∣ X.card) : Set.InjOn (modB (p ^ e) b) Y := by
  intro y hy y' hy' hyy
  by_contra hne
  exact hk (dvd_card_of_modB_eq_zero_pow (sub_ne_zero.2 hne) (by rw [map_sub, hyy, sub_self])
    (h y hy y' hy' hne))

/-- The orthogonality of the rows of `X` over `Y` in `ℤ/p^e b`, in coordinates, for every twist
`u` prime to `p`: the columns carry the inverses of `b` and `p ^ e` (`invB`, `invP`). -/
theorem rowOrth_coords (hpb : p.Coprime b) {X Y : Finset (ZMod (p ^ e * b))}
    (ho : ∀ s ∈ X, ∀ s' ∈ X, s ≠ s' → ∑ t ∈ Y, stdAddChar (t * (s - s')) = 0) :
    RowOrth X Y (modB (p ^ e) b) (fun t => modB (p ^ e) b t * (invP (p ^ e) b : ZMod b)) e
      (modP (p ^ e) b) (fun t => modP (p ^ e) b t * (invB p e b : ZMod (p ^ e))) := by
  have hpb' : (p ^ e).Coprime b := hpb.pow_left e
  intro u hu a ha a' ha' haa
  obtain ⟨U, hUp, hUb⟩ : ∃ U, U ≡ u [MOD p ^ e] ∧ U ≡ 1 [MOD b] :=
    ⟨_, (Nat.chineseRemainder hpb' u 1).2⟩
  have hcop : U.Coprime (p ^ e * b) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hUp.gcd_eq]
      exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hu).symm
    · rw [Nat.Coprime, hUb.gcd_eq, Nat.gcd_one_left]
  have hU1 : modP (p ^ e) b (U : ZMod (p ^ e * b)) = (u : ZMod (p ^ e)) := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hUp
  have hU2 : modB (p ^ e) b (U : ZMod (p ^ e * b)) = 1 := by
    rw [map_natCast, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hUb
  have h0 := sum_stdAddChar_mul_natCast_mul hcop (ho a ha a' ha' haa)
  rw [← h0]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [stdAddChar_eq_mul hpb, cc]
  simp only [map_mul, map_sub, hU1, hU2]
  congr 1 <;> congr 1 <;> ring

/-- The same with the inverses on the rows. -/
theorem rowOrth_coords' (hpb : p.Coprime b) {X Y : Finset (ZMod (p ^ e * b))}
    (ho : ∀ s ∈ X, ∀ s' ∈ X, s ≠ s' → ∑ t ∈ Y, stdAddChar (t * (s - s')) = 0) :
    RowOrth X Y (fun t => modB (p ^ e) b t * (invP (p ^ e) b : ZMod b)) (modB (p ^ e) b) e
      (fun t => modP (p ^ e) b t * (invB p e b : ZMod (p ^ e))) (modP (p ^ e) b) := by
  have hpb' : (p ^ e).Coprime b := hpb.pow_left e
  intro u hu a ha a' ha' haa
  obtain ⟨U, hUp, hUb⟩ : ∃ U, U ≡ u [MOD p ^ e] ∧ U ≡ 1 [MOD b] :=
    ⟨_, (Nat.chineseRemainder hpb' u 1).2⟩
  have hcop : U.Coprime (p ^ e * b) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hUp.gcd_eq]
      exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hu).symm
    · rw [Nat.Coprime, hUb.gcd_eq, Nat.gcd_one_left]
  have hU1 : modP (p ^ e) b (U : ZMod (p ^ e * b)) = (u : ZMod (p ^ e)) := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hUp
  have hU2 : modB (p ^ e) b (U : ZMod (p ^ e * b)) = 1 := by
    rw [map_natCast, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hUb
  have h0 := sum_stdAddChar_mul_natCast_mul hcop (ho a ha a' ha' haa)
  rw [← h0]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [stdAddChar_eq_mul hpb, cc]
  simp only [map_mul, map_sub, hU1, hU2]
  congr 1 <;> congr 1 <;> ring

/-- **The image modulo `b` of a spectral set of `ℤ/p^e b` is spectral**, if `p` is odd and does
not divide its size. -/
theorem isSpectral_image_modB_pow (hp2 : p ≠ 2) (hpb : p.Coprime b)
    {A B : Finset (ZMod (p ^ e * b))} (h : ZMod.IsSpectralPair A B) (hk : ¬ p ∣ A.card) :
    Set.InjOn (modB (p ^ e) b) A ∧ TilingCanons.IsSpectral (A.image (modB (p ^ e) b)) := by
  classical
  have hpb' : (p ^ e).Coprime b := hpb.pow_left e
  have hkB : ¬ p ∣ B.card := h.card_eq ▸ hk
  have hinjA := injOn_modB_of_not_dvd_pow (fun y hy y' hy' hne =>
    h.symm.sum_stdAddChar_sub_eq_zero hy hy' hne) hkB
  have hinjB := injOn_modB_of_not_dvd_pow (fun y hy y' hy' hne =>
    h.sum_stdAddChar_sub_eq_zero hy hy' hne) hk
  -- the coordinates
  set v := (invB p e b : ZMod (p ^ e))
  set v' := (invP (p ^ e) b : ZMod b)
  have hrow := rowOrth_coords hpb (X := A) (Y := B) fun s hs s' hs' hne =>
    h.symm.sum_stdAddChar_sub_eq_zero hs hs' hne
  have hsum := sum_cc_eq_zero hp2 hk h.card_eq e _ _ hrow
  set w : ZMod b := v'
  have hw : IsUnit w := by
    rw [show w = ((p ^ e : ℕ) : ZMod b)⁻¹ by simp [w, v', invP]]
    exact IsUnit.of_mul_eq_one ((p ^ e : ℕ) : ZMod b)
      (by rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one _ hpb')
  set Λ := B.image fun β => modB (p ^ e) b β * w
  have hinjΛ : Set.InjOn (fun β => modB (p ^ e) b β * w) B := fun β hβ β' hβ' hbb =>
    hinjB hβ hβ' (hw.mul_left_injective hbb)
  refine ⟨hinjA, (isSpectral_iff_zmod_isSpectral _).2 (ZMod.isSpectral_iff.2 ⟨Λ, ?_⟩)⟩
  refine ZMod.IsSpectralPair.symm (ZMod.isSpectralPair_iff.2 ⟨?_, ?_⟩)
  · rw [Finset.card_image_of_injOn hinjΛ, Finset.card_image_of_injOn hinjA, h.card_eq]
  · intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl₁
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hl₂
    have hne' : a ≠ a' := fun h' => hne (by rw [h'])
    rw [Finset.sum_image hinjΛ, ← hsum a ha a' ha' hne']
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [cc]
    congr 1
    ring

end Cycle

end UnusedPrimePow

open UnusedPrime UnusedPrimePow in
/-- **An odd prime power that does not divide the size can be removed.** On a pulse cycle of
`N = p ^ e * b` pulses, `p` an odd prime prime to `b`, a nonempty spectral rhythm whose number of
onsets is prime to `p` tiles, if Fuglede's conjecture holds on `b` pulses. -/
theorem exists_isTiling_of_not_dvd_card_pow {N p e b : ℕ} [NeZero N] [NeZero b]
    (hN : N = p ^ e * b) (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b)
    (hF : FugledeOnClock b) {A B : Finset (ZMod N)} (hA : A.Nonempty)
    (h : ZMod.IsSpectralPair A B) (hk : ¬ p ∣ A.card) : ∃ C, IsTiling A C := by
  subst hN
  have := Fact.mk hp
  obtain ⟨hinj, hspec⟩ := isSpectral_image_modB_pow hp2 hpb h hk
  obtain ⟨T, hT⟩ := (hF _ (hA.image _)).2 hspec
  exact ⟨_, isTiling_of_image_castHom (dvd_mul_left b (p ^ e)) hinj hT⟩

end TilingCanons
