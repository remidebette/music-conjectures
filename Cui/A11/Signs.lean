module

public import Cui.A11.Bootstrap
public import Cui.A11.Triangular

/-!
# Reflected signs from exact two-child identities

A column weight may vary between mothers, but must be constant inside
each mother. Only a true first difference licenses cancellation.
-/

@[expose] public section

namespace A11.Lift
open Matrix Finset

variable {A X Y : Type*} [CommRing A] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] {D : ℕ} (K : Matrix X Y A) (R : Matrix Y X A)
  (rows : Fin D → Finset X) (cols : Fin D → Finset Y)

/-- A weight depending only on column digits strictly before i. -/
def Earlier (i : Fin D) (w : Y → A) : Prop :=
  ∀ y z, (∀ k, k < i → (y ∈ cols k ↔ z ∈ cols k)) → w y = w z

/-- Vanishing of the signed child difference against all mother weights.
For identical binary row labels we need the ordinary inner product. -/
structure ChildSums : Prop where
  same : ∀ x z, x ≠ z → (∀ j, bit A (rows j) x = bit A (rows j) z) → (K * R) x z = 0
  split : ∀ (i : Fin D) (x z : X), bit A (rows i) x ≠ bit A (rows i) z →
    (∀ j, i < j → bit A (rows j) x = bit A (rows j) z) →
    ∀ w : Y → A, Earlier cols i w →
      (∑ y, K x y * R y z * (1 - 2 * bit A (cols i) y) * w y) = 0

omit [Fintype X] in
theorem child_first (hc : ChildSums K R rows cols) : FirstDifference K R rows cols := by
  intro i x z hi hj
  have h := hc.split i x z hi hj (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one, mul_sub] at h
  rw [sum_sub_distrib, sub_eq_zero] at h
  rw [transport, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_diagonal]
  ac_rfl

private def factor (A : Type*) [CommRing A] (x : X) (y : Y) (k : Fin D) : A :=
  1 - 2 * (bit A (rows k) x * bit A (cols k) y)

private def sign (A : Type*) [CommRing A] (x : X) (y : Y) : A :=
  ∏ k, factor rows cols A x y k

omit [Fintype X] [Fintype Y] in
private theorem pair_same (x z : X) (y : Y) (k : Fin D)
    (h : bit A (rows k) x = bit A (rows k) z) :
    factor rows cols A x y k * factor rows cols A z y k = 1 := by
  unfold factor
  rw [h]
  by_cases hz : z ∈ rows k <;> by_cases hy : y ∈ cols k <;>
    simp [bit, hz, hy, show (1 : A) - 2 = -1 by rw [← one_add_one_eq_two]; abel]

omit [Fintype X] [Fintype Y] in
private theorem pair_diff (x z : X) (y : Y) (k : Fin D)
    (h : bit A (rows k) x ≠ bit A (rows k) z) :
    factor rows cols A x y k * factor rows cols A z y k = 1 - 2 * bit A (cols k) y := by
  by_cases hx : x ∈ rows k <;> by_cases hz : z ∈ rows k <;>
    simp [factor, bit, hx, hz] at h ⊢

omit [Fintype X] [Fintype Y] in
private theorem sign_same (x z : X) (y : Y)
    (h : ∀ k, bit A (rows k) x = bit A (rows k) z) :
    sign rows cols A x y * sign rows cols A z y = 1 := by
  rw [sign, sign, ← prod_mul_distrib]
  exact prod_eq_one fun k _ => pair_same rows cols x z y k (h k)

omit [Fintype X] in
/-- On the last differing index i, the omitted factor supplies the sign
change. All remaining factors are constant on the mother. -/
private theorem signed_cancel (hc : ChildSums K R rows cols)
    (i : Fin D) (x z : X) (hi : bit A (rows i) x ≠ bit A (rows i) z)
    (hj : ∀ j, i < j → bit A (rows j) x = bit A (rows j) z)
    (w : Y → A) (hw : Earlier cols i w) :
    (∑ y, K x y * sign rows cols A x y * (R y z * sign rows cols A z y) * w y) = 0 := by
  let f := fun y k => factor rows cols A x y k * factor rows cols A z y k
  let v := fun y => (∏ k ∈ univ.erase i, f y k) * w y
  have hv : Earlier cols i v := by
    intro y t h
    unfold v
    rw [hw y t h]
    apply congrArg (· * w t)
    refine prod_congr rfl fun k hk => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with hl | hr
    · simp only [f, factor, bit, h k hl]
    · exact (pair_same rows cols x z y k (hj k hr)).trans (pair_same rows cols x z t k (hj k hr)).symm
  refine Eq.trans ?_ (hc.split i x z hi hj v hv)
  refine sum_congr rfl fun y _ => ?_
  have hprod : sign rows cols A x y * sign rows cols A z y =
      (1 - 2 * bit A (cols i) y) * ∏ k ∈ univ.erase i, f y k := by
    rw [sign, sign, ← prod_mul_distrib, ← pair_diff rows cols x z y i hi]
    exact (mul_prod_erase univ (f y) (mem_univ i)).symm
  calc
    _ = K x y * R y z * (sign rows cols A x y * sign rows cols A z y) * w y := by ac_rfl
    _ = _ := by rw [hprod]; unfold v; ac_rfl

omit [Fintype X] [Fintype Y] in
private theorem last_diff (x z : X) (j : Fin D) (hj : bit A (rows j) x ≠ bit A (rows j) z) :
    ∃ i, j ≤ i ∧ bit A (rows i) x ≠ bit A (rows i) z ∧
      ∀ k, i < k → bit A (rows k) x = bit A (rows k) z := by
  classical
  let s := univ.filter (fun i => bit A (rows i) x ≠ bit A (rows i) z)
  have hm : j ∈ s := mem_filter.mpr ⟨mem_univ _, hj⟩
  have hn : s.Nonempty := ⟨j, hm⟩
  refine ⟨s.max' hn, s.le_max' j hm, (mem_filter.mp (s.max'_mem hn)).2, ?_⟩
  intro k hk
  by_contra he
  exact (not_le.mpr hk) (s.le_max' k (mem_filter.mpr ⟨mem_univ _, he⟩))

omit [Fintype X] in
private theorem earlier_bit (i j : Fin D) (h : i < j) (y : Y) :
    Earlier cols j (bit A (colPiece cols i y)) := by
  intro u v huv
  have hmem : u ∈ colPiece cols i y ↔ v ∈ colPiece cols i y := by
    simp only [colPiece, mem_filter, mem_univ, true_and]
    exact forall_congr' fun k => forall_congr' fun hk => by rw [huv k (lt_of_le_of_lt hk h)]
  simp only [bit, hmem]

/-- Construct the reflected matrix, its inverse, and the complementary
prefix block vanishings over the coefficient ring itself. -/
theorem reflected_data (hcard : Fintype.card X = Fintype.card Y)
    (hm : IsUnit (Fintype.card X : A)) (hk : ∀ x y, K x y * R y x = 1)
    (hc : ChildSums K R rows cols) :
    ∃ G H, Signs K rows cols G H ∧
      ∀ i y x z, transport G H (bit A (colPiece cols i y)) x z ≠ 0 →
        ∀ j, i < j → bit A (rows j) x = bit A (rows j) z := by
  obtain ⟨u, hu⟩ := hm.exists_right_inv
  let G := Matrix.of fun x y => K x y * sign rows cols A x y
  let H := Matrix.of fun y x => R y x * sign rows cols A x y * u
  have hw (x : X) (y : Y) : G x y * H y x = u := by
    simp only [G, H, Matrix.of_apply]
    rw [← mul_assoc, mul_mul_mul_comm (K x y), hk,
      sign_same rows cols x x y (fun _ => rfl), one_mul, one_mul]
  have hright : G * H = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hx : x = z
    · subst z
      simp only [hw, ite_true, sum_const, card_univ, nsmul_eq_mul, ← hcard, hu]
    rw [ite_eq_right hx]
    by_cases hall : ∀ j, bit A (rows j) x = bit A (rows j) z
    · calc
        _ = (K * R) x z * u := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine sum_congr rfl fun y _ => ?_
          simp only [G, H, Matrix.of_apply]
          rw [← mul_assoc, mul_mul_mul_comm (K x y), sign_same rows cols x z y hall, mul_one]
        _ = 0 := by rw [hc.same x z hx hall, zero_mul]
    obtain ⟨j, hj⟩ := not_forall.mp hall
    obtain ⟨i, _, hi, hlast⟩ := last_diff rows x z j hj
    refine Eq.trans ?_ (signed_cancel K R rows cols hc i x z hi hlast (fun _ => u) (fun _ _ _ => rfl))
    simp only [G, H, Matrix.of_apply, mul_assoc]
  have hleft := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).mp hright
  refine ⟨G, H, ⟨?_, hleft, fun x y => by rw [hw x y, hu]⟩, ?_⟩
  · intro x y
    rw [← List.prod_toFinset _ (List.nodup_finRange D), List.toFinset_finRange]
    rfl
  · intro i y x z hn j hij
    by_contra hj
    obtain ⟨k, hjk, hk, hlast⟩ := last_diff rows x z j hj
    apply hn
    let w := bit A (colPiece cols i y)
    have hs := signed_cancel K R rows cols hc k x z hk hlast w
      (earlier_bit cols i k (lt_of_lt_of_le hij hjk) y)
    rw [transport, Matrix.mul_apply]
    calc
      _ = (∑ t, K x t * sign rows cols A x t * (R t z * sign rows cols A z t) * w t) * u := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [Matrix.mul_diagonal]
        simp only [G, H, Matrix.of_apply, w]
        ac_rfl
      _ = 0 := by rw [hs, zero_mul]

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Star 𝕜] [IsDomain A] [CharZero A]

/-- Conditional odd-part orthogonality. No matrix inverse, commutation,
reflected signs, area congruence or mod-two Gram assumption is an input. -/
theorem of_child_sums (φ : A →+* 𝕜) (hφ : Function.Injective φ)
    (h₂ : ¬ IsUnit (2 : A)) (ho : ∀ d : ℕ, Odd d → IsUnit (d : A))
    (hcard : Fintype.card X = Fintype.card Y) (hm : Odd (Fintype.card X))
    (hk : ∀ x y, K x y * R y x = 1)
    (hstar : ∀ x y, φ (R y x) = star (φ (K x y)))
    (trees : ∀ y, Tree.Node (K.map φ) y univ {y}) (hodd : ∀ y, (trees y).oddBranches)
    (hc : ∀ y U V, (trees y).visits U V →
      Tree.Factors (K.map φ) U V ∧ Tree.Through (K.map φ) U V ∧
      Tree.Through (K.map φ)ᵀ V U)
    (hs : ChildSums K R rows cols) :
    K.map φ * (K.map φ)ᴴ = (Fintype.card X : 𝕜) • (1 : Matrix X X 𝕜) ∧
    (∀ y x, (trees y).denom x = Fintype.card X) ∧
    (∀ y U V, (trees y).visits U V → U.card * V.card = Fintype.card X) := by
  obtain ⟨G, H, hsign, hb⟩ := reflected_data K R rows cols hcard (ho _ hm) hk hs
  exact bootstrap K R rows cols φ hφ h₂ ho hcard hm hk hstar trees hodd hc
    (fun J hl hr => triangular K G J H rows cols hl hr hsign.left hsign.signs hb)
    (child_first K R rows cols hs) hsign

end A11.Lift
