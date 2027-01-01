module

public import Cui.A11.Signs
public import Cui.Triple.NoMix

/-!
# A coefficient ring for arbitrary complex roots of unity

Allow any algebraic integer divided by an odd natural number. No fixed
cyclotomic field, chosen prime ideal above two or norm computation is needed.
-/

@[expose] public section

noncomputable section
namespace A11.Lift
open Matrix Finset

/-- Complex numbers becoming algebraic integers after odd scaling. -/
def coefficients : Subring ℂ where
  carrier := {z | ∃ n : ℕ, Odd n ∧ IsIntegral ℤ ((n : ℂ) * z)}
  zero_mem' := ⟨1, odd_one, by rw [mul_zero]; exact isIntegral_zero⟩
  one_mem' := ⟨1, odd_one, by rw [mul_one]; exact isIntegral_natCast _⟩
  neg_mem' := by
    rintro z ⟨n, hn, h⟩
    exact ⟨n, hn, by rw [mul_neg]; exact h.neg⟩
  add_mem' := by
    rintro z w ⟨m, hm, hz⟩ ⟨n, hn, hw⟩
    refine ⟨m * n, hm.mul hn, ?_⟩
    rw [Nat.cast_mul, mul_add, mul_comm (m : ℂ) (n : ℂ), mul_assoc (n : ℂ) (m : ℂ) z,
      mul_comm (n : ℂ) (m : ℂ), mul_assoc (m : ℂ) (n : ℂ) w]
    exact ((isIntegral_natCast n).mul hz).add ((isIntegral_natCast m).mul hw)
  mul_mem' := by
    rintro z w ⟨m, hm, hz⟩ ⟨n, hn, hw⟩
    refine ⟨m * n, hm.mul hn, ?_⟩
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact hz.mul hw

theorem odd_unit (n : ℕ) (hn : Odd n) : IsUnit (n : coefficients) := by
  have hn0 : n ≠ 0 := fun h => hn.not_two_dvd_nat (h ▸ dvd_zero _)
  have hinv : (n : ℂ) * (n : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0)
  have hmem : (n : ℂ)⁻¹ ∈ coefficients :=
    ⟨n, hn, by rw [hinv]; exact isIntegral_one⟩
  apply IsUnit.of_mul_eq_one (⟨(n : ℂ)⁻¹, hmem⟩ : coefficients)
  apply coefficients.subtype_injective
  rw [map_mul, map_natCast, map_one]
  exact hinv

theorem two_nonunit : ¬ IsUnit (2 : coefficients) := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_right_inv
  have he := congrArg coefficients.subtype hx
  rw [map_mul, map_ofNat, map_one] at he
  obtain ⟨n, hn, hi⟩ := x.property
  have hq : IsIntegral ℤ ((n : ℂ) / ((2 : ℕ) : ℂ)) := by
    rw [Nat.cast_two, div_eq_mul_inv, inv_eq_of_mul_eq_one_right he]
    exact hi
  exact hn.not_two_dvd_nat (TriplePriority.dvd_of_integral_quotient (by decide : 0 < 2) hq)

theorem root_mem {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) : z ∈ coefficients := by
  refine ⟨1, odd_one, ?_⟩
  rw [Nat.cast_one, one_mul]
  apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
  rw [hz]
  exact isIntegral_one

theorem inverse_root_mem {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) :
    z⁻¹ ∈ coefficients :=
  root_mem hn (by rw [inv_pow, hz, inv_one])

theorem root_mul_star {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hz hn,
    Complex.ofReal_one, one_pow]

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {D : ℕ}

private theorem bit_map {A B ι : Type*} [CommRing A] [CommRing B] [DecidableEq ι]
    (φ : A →+* B) (s : Finset ι) (x : ι) : φ (bit A s x) = bit B s x := by
  by_cases h : x ∈ s <;> simp [bit, h]

omit [Fintype X] in
/-- Pull mother-weighted cancellation back along a ring embedding. -/
theorem child_sums_of_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Injective φ) (K : Matrix X Y A) (R : Matrix Y X A)
    (rows : Fin D → Finset X) (cols : Fin D → Finset Y)
    (hs : ChildSums (K.map φ) (R.map φ) rows cols) : ChildSums K R rows cols := by
  constructor
  · intro x z hne hall
    apply hφ
    change (K * R).map φ x z = φ 0
    rw [map_zero, Matrix.map_mul]
    apply hs.same x z hne
    intro k
    rw [← bit_map φ, ← bit_map φ, hall k]
  · intro i x z hi hj w hw
    have hi' : bit B (rows i) x ≠ bit B (rows i) z := by
      rw [← bit_map φ, ← bit_map φ]
      exact fun h => hi (hφ h)
    have hj' : ∀ j, i < j → bit B (rows j) x = bit B (rows j) z := by
      intro j h
      rw [← bit_map φ, ← bit_map φ, hj j h]
    apply hφ
    simp only [map_sum, map_mul, map_sub, map_one, map_zero, map_ofNat, bit_map]
    exact hs.split i x z hi' hj' (fun y => φ (w y)) fun y t h => congrArg φ (hw y t h)

/-- The complex theorem accepts roots of potentially different orders.
All dyadic arithmetic and all inverse-matrix construction are internal. -/
theorem complex_of_child_sums (K : Matrix X Y ℂ)
    (rows : Fin D → Finset X) (cols : Fin D → Finset Y)
    (hcard : Fintype.card X = Fintype.card Y) (hm : Odd (Fintype.card X))
    (hroot : ∀ x y, ∃ n : ℕ, n ≠ 0 ∧ K x y ^ n = 1)
    (trees : ∀ y, Tree.Node K y univ {y}) (hodd : ∀ y, (trees y).oddBranches)
    (hc : ∀ y U V, (trees y).visits U V →
      Tree.Factors K U V ∧ Tree.Through K U V ∧ Tree.Through Kᵀ V U)
    (hs : ChildSums K Kᴴ rows cols) :
    K * Kᴴ = (Fintype.card X : ℂ) • (1 : Matrix X X ℂ) ∧
    (∀ y x, (trees y).denom x = Fintype.card X) ∧
    (∀ y U V, (trees y).visits U V → U.card * V.card = Fintype.card X) := by
  have hmem (x : X) (y : Y) : K x y ∈ coefficients := by
    obtain ⟨n, hn, hz⟩ := hroot x y
    exact root_mem hn hz
  have hstar (y : Y) (x : X) : star (K x y) ∈ coefficients := by
    obtain ⟨n, hn, hz⟩ := hroot x y
    rw [← inv_eq_of_mul_eq_one_right (root_mul_star hn hz)]
    exact inverse_root_mem hn hz
  let M : Matrix X Y coefficients := Matrix.of fun x y => ⟨K x y, hmem x y⟩
  let R : Matrix Y X coefficients := Matrix.of fun y x => ⟨star (K x y), hstar y x⟩
  have hk (x : X) (y : Y) : M x y * R y x = 1 := by
    apply coefficients.subtype_injective
    rw [map_mul, map_one]
    obtain ⟨n, hn, hz⟩ := hroot x y
    exact root_mul_star hn hz
  have hchild := child_sums_of_map coefficients.subtype coefficients.subtype_injective
    M R rows cols hs
  exact of_child_sums M R rows cols coefficients.subtype coefficients.subtype_injective
    two_nonunit odd_unit hcard hm hk (fun _ _ => rfl) trees hodd hc hchild

end A11.Lift
