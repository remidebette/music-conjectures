module

public import Cui.A11.TreeInverse

/-!
# From the reflected signs and the column trees to orthogonality

Only integer path denominators need a separation argument. Initially
2^0 divides every same-index commutator. Higher commutator bounds follow
from equal child sums at genuine first differences.
-/

@[expose] public section

namespace A11.Lift
open Matrix Finset

variable {A X Y 𝕜 : Type*} [CommRing A]

/-- An odd integer divisible by two would make two invertible. -/
theorem even_of_dvd_cast (h₂ : ¬ IsUnit (2 : A)) {k : ℕ} (h : (2 : A) ∣ k) : 2 ∣ k := by
  by_contra hn
  have hn' : k = 2 * (k / 2) + 1 := by omega
  have he := congrArg (fun t : ℕ => (t : A)) hn'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one] at he
  have hd := dvd_sub h (dvd_mul_right (2 : A) ((k / 2 : ℕ) : A))
  rw [he, add_sub_cancel_left] at hd
  exact h₂ (isUnit_of_dvd_one hd)

section Separation

variable [IsDomain A] [CharZero A]

theorem pow_two_dvd_cast (h₂ : ¬ IsUnit (2 : A)) (n : ℕ) {k : ℕ}
    (h : (2 : A) ^ n ∣ k) : 2 ^ n ∣ k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨d, rfl⟩ := even_of_dvd_cast h₂ ((dvd_mul_right _ _).trans h)
    rw [Nat.cast_mul, Nat.cast_two, mul_dvd_mul_iff_left two_ne_zero] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h)

/-- All precisions separate natural numbers. This avoids any global
Krull intersection theorem or irreducibility hypothesis on two. -/
theorem eq_of_dyadic (h₂ : ¬ IsUnit (2 : A)) {a b : ℕ}
    (h : ∀ n : ℕ, (2 : A) ^ (n + 2) ∣ (a : A) - b) : a = b := by
  have le (u v : ℕ) (h' : ∀ n : ℕ, (2 : A) ^ (n + 2) ∣ (u : A) - v) : u ≤ v := by
    by_contra hu
    have hv : v ≤ u := by omega
    have hd := h' (u - v)
    rw [← Nat.cast_sub hv] at hd
    have hb := Nat.le_of_dvd (by omega : 0 < u - v) (pow_two_dvd_cast h₂ _ hd)
    have ht : u - v + 2 < 2 ^ (u - v + 2) := Nat.lt_two_pow_self
    omega
  apply Nat.le_antisymm (le a b h)
  exact le b a fun n => by rw [← neg_sub]; exact dvd_neg.mpr (h n)

end Separation

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field 𝕜]

omit [DecidableEq X] [DecidableEq Y] in
/-- Apply the sibling-count argument in the quotient at the new precision. -/
theorem denom_congr {M : Matrix X Y 𝕜} {y : Y}
    (t : Tree.Node M y univ {y}) (n : ℕ) (hm : IsUnit (Fintype.card X : A))
    (ha : ∀ U V, t.visits U V →
      (2 : A) ^ n ∣ (U.card : A) * V.card - (Fintype.card X : A)) (x : X) :
    (2 : A) ^ n ∣ (t.denom x : A) - (Fintype.card X : A) := by
  let J : Ideal A := Ideal.span {(2 : A) ^ n}
  let φ := Ideal.Quotient.mk J
  have hq : ∀ U V, t.visits U V →
      (U.card : A ⧸ J) * V.card = φ (Fintype.card X : A) := by
    intro U V hv
    have h : φ ((U.card : A) * V.card) = φ (Fintype.card X : A) :=
      (Ideal.Quotient.eq (I := J)).mpr (Ideal.mem_span_singleton.mpr (ha U V hv))
    simpa only [map_mul, map_natCast] using h
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := J)).mp
  simpa only [map_natCast, card_univ] using
    t.denom_eq_card_of_areas (hm.map φ) hq x (mem_univ _)

theorem matrix_dvd_of_entries (D : Matrix X X A) (n : ℕ)
    (h : ∀ x z, (2 : A) ^ n ∣ D x z) : (2 : Matrix X X A) ^ n ∣ D := by
  choose C hc using h
  refine ⟨Matrix.of C, ?_⟩
  have he : Matrix.scalar X ((2 : A) ^ n) = (2 : Matrix X X A) ^ n := by
    rw [map_pow, map_ofNat]
  rw [← he, Matrix.scalar_apply]
  ext x z
  rw [Matrix.diagonal_mul, Matrix.of_apply]
  exact hc x z

omit [DecidableEq X] [DecidableEq Y] [Fintype X] in
private theorem dot_congr (D : Matrix X Y A) (L R : Matrix Y X A) (m : A) (n : ℕ)
    (h : ∀ x y, (2 : A) ^ n ∣ m * L y x - R y x) (x z : X) :
    (2 : A) ^ n ∣ m * (D * L) x z - (D * R) x z := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro y _
  rw [mul_left_comm, ← mul_sub]
  exact dvd_mul_of_dvd_right (h z y) _

variable {D : ℕ} (K : Matrix X Y A) (L R : Matrix Y X A)
    (rows : Fin D → Finset X) (cols : Fin D → Finset Y)

/-- Later row bits agree, and the present bit differs. Only in this case
do we require the two child sums to agree. -/
def FirstDifference : Prop :=
  ∀ (i : Fin D) (x z : X), bit A (rows i) x ≠ bit A (rows i) z →
    (∀ j, i < j → bit A (rows j) x = bit A (rows j) z) →
    2 * transport K R (bit A (cols i)) x z = (K * R) x z

/-- Genuine triangular commutation over the original coefficient ring. -/
def ExactBlocks : Prop :=
  ∀ (i j : Fin D), i < j →
    Commute (diagonal (bit A (rows j))) (transport K L (bit A (cols i)))

variable [IsDomain A] [CharZero A]

/-- Separate the later-bit case from the first-difference case. -/
theorem same_digit (n : ℕ) (m : A) (hm : IsUnit m) (hr : K * L = 1)
    (ht : ExactBlocks K L rows cols) (hd : FirstDifference K R rows cols)
    (h : ∀ x y, (2 : A) ^ (n + 1) ∣ m * L y x - R y x) (i : Fin D) :
    (2 : Matrix X X A) ^ n ∣
      diagonal (bit A (rows i)) * transport K L (bit A (cols i)) -
      transport K L (bit A (cols i)) * diagonal (bit A (rows i)) := by
  apply matrix_dvd_of_entries
  intro x z
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (bit A (rows i) z),
    ← sub_mul]
  by_cases he : bit A (rows i) x = bit A (rows i) z
  · rw [he, sub_self, zero_mul]; exact dvd_zero _
  apply dvd_mul_of_dvd_right
  by_cases hj : ∀ j, i < j → bit A (rows j) x = bit A (rows j) z
  · have hxz : x ≠ z := fun e => he (congrArg _ e)
    have hh := dot_congr K L R m (n + 1) h x z
    rw [hr, Matrix.one_apply_ne hxz, mul_zero, zero_sub] at hh
    have hs := dot_congr (K * diagonal (bit A (cols i))) L R m (n + 1) h x z
    have ha := dvd_sub (dvd_mul_of_dvd_right hs 2) hh
    change (2 : A) ^ (n + 1) ∣
      2 * (m * transport K L (bit A (cols i)) x z - transport K R (bit A (cols i)) x z)
        - (-(K * R) x z) at ha
    rw [mul_sub, hd i x z he hj, sub_neg_eq_add, sub_add_cancel, pow_succ',
      mul_dvd_mul_iff_left two_ne_zero, hm.dvd_mul_left] at ha
    exact ha
  · obtain ⟨j, hj⟩ := not_forall.mp hj
    obtain ⟨hij, hne⟩ := Classical.not_imp.mp hj
    have hz := congrArg (fun M : Matrix X X A => M x z) (ht i j hij).eq
    change (diagonal (bit A (rows j)) * transport K L (bit A (cols i))) x z =
      (transport K L (bit A (cols i)) * diagonal (bit A (rows j))) x z at hz
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (bit A (rows j) z)] at hz
    have hzero : transport K L (bit A (cols i)) x z = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      rw [sub_mul, hz, sub_self, mul_zero]
    rw [hzero]
    exact dvd_zero _

/-- The reflected sign matrix and its normalized inverse. -/
structure Signs (G : Matrix X Y A) (H : Matrix Y X A) : Prop where
  signs : ∀ x y, G x y = K x y * ((List.finRange D).map fun i =>
    1 - 2 * (bit A (rows i) x * bit A (cols i) y)).prod
  left : H * G = 1
  weight : ∀ x y, (Fintype.card X : A) * (G x y * H y x) = 1

/-- The trace step applies first with n = 0 and no same-digit information.
From then on area at precision n+2 gives the next same-digit bound. -/
theorem all_precisions {M : Matrix X Y 𝕜} (trees : ∀ y, Tree.Node M y univ {y})
    (hl : L * K = 1) (hr : K * L = 1) (hm : IsUnit (Fintype.card X : A))
    (hden : ∀ x y, ((trees y).denom x : A) * L y x = R y x)
    (hc : ∀ y U V, (trees y).visits U V →
      Commute (diagonal (bit A U)) (transport K L (bit A V)) ∧
      trace (diagonal (bit A U) * transport K L (bit A V)) = 1)
    (ht : ExactBlocks K L rows cols) (hd : FirstDifference K R rows cols)
    {G : Matrix X Y A} {H : Matrix Y X A} (hs : Signs K rows cols G H) :
    ∀ n : ℕ, ∀ y U V, (trees y).visits U V →
      (2 : A) ^ (n + 2) ∣ (U.card : A) * V.card - (Fintype.card X : A) := by
  have tri := (List.pairwise_lt_finRange D).imp fun {i j} h => ht i j h
  have step (n : ℕ) (hsame : ∀ i, (2 : Matrix X X A) ^ n ∣
      diagonal (bit A (rows i)) * transport K L (bit A (cols i)) -
      transport K L (bit A (cols i)) * diagonal (bit A (rows i))) :
      ∀ y U V, (trees y).visits U V →
        (2 : A) ^ (n + 2) ∣ (U.card : A) * V.card - (Fintype.card X : A) := by
    intro y U V hv
    exact area_congr K L rows cols hl hr n (List.finRange D) U V G H (Fintype.card X)
      hs.signs hs.left hs.weight tri hsame (hc y U V hv).1 (hc y U V hv).2
  intro n
  induction n with
  | zero => exact step 0 (by simp)
  | succ n ih =>
    apply step
    apply same_digit K L R rows cols (n + 1) _ hm hr ht hd
    intro x y
    have hc' := denom_congr (trees y) (n + 2) hm (ih y) x
    rw [← hden x y, ← sub_mul]
    exact dvd_mul_of_dvd_left (by rw [← neg_sub]; exact dvd_neg.mpr hc') _

omit [DecidableEq Y] in
/-- Recover from all precisions. Only integer areas and integer
branching products have to agree exactly. -/
theorem recover {M : Matrix X Y 𝕜} (trees : ∀ y, Tree.Node M y univ {y})
    (hr : K * L = 1) (hm : IsUnit (Fintype.card X : A)) (h₂ : ¬ IsUnit (2 : A))
    (hden : ∀ x y, ((trees y).denom x : A) * L y x = R y x)
    (ha : ∀ n : ℕ, ∀ y U V, (trees y).visits U V →
      (2 : A) ^ (n + 2) ∣ (U.card : A) * V.card - (Fintype.card X : A)) :
    K * R = (Fintype.card X : A) • (1 : Matrix X X A) ∧
    (∀ y x, (trees y).denom x = Fintype.card X) ∧
    (∀ y U V, (trees y).visits U V → U.card * V.card = Fintype.card X) := by
  have hpath (y : Y) (x : X) : (trees y).denom x = Fintype.card X :=
    eq_of_dyadic h₂ fun n => denom_congr (trees y) (n + 2) hm (ha n y) x
  have hR : (Fintype.card X : A) • L = R := by
    ext y x
    rw [Matrix.smul_apply, smul_eq_mul, ← hpath y x]
    exact hden x y
  refine ⟨by rw [← hR, Matrix.mul_smul, hr], hpath, ?_⟩
  intro y U V hv
  exact eq_of_dyadic h₂ fun n => by rw [Nat.cast_mul]; exact ha n y U V hv

variable [CharZero 𝕜] [Star 𝕜]

/-- Orthogonality conditional on the actual trees, signed matrix and binary
block identities. The inverse of K is constructed in A from odd paths.
K is not required to be orthogonal even modulo two. -/
theorem bootstrap (φ : A →+* 𝕜) (hφ : Function.Injective φ)
    (h₂ : ¬ IsUnit (2 : A)) (ho : ∀ d : ℕ, Odd d → IsUnit (d : A))
    (hcard : Fintype.card X = Fintype.card Y) (hm : Odd (Fintype.card X))
    (hk : ∀ x y, K x y * R y x = 1)
    (hstar : ∀ x y, φ (R y x) = star (φ (K x y)))
    (trees : ∀ y, Tree.Node (K.map φ) y univ {y}) (hodd : ∀ y, (trees y).oddBranches)
    (hc : ∀ y U V, (trees y).visits U V →
      Tree.Factors (K.map φ) U V ∧ Tree.Through (K.map φ) U V ∧
      Tree.Through (K.map φ)ᵀ V U)
    (ht : ∀ J : Matrix Y X A, J * K = 1 → K * J = 1 → ExactBlocks K J rows cols)
    (hd : FirstDifference K R rows cols)
    {G : Matrix X Y A} {H : Matrix Y X A} (hs : Signs K rows cols G H) :
    K.map φ * (K.map φ)ᴴ = (Fintype.card X : 𝕜) • (1 : Matrix X X 𝕜) ∧
    (∀ y x, (trees y).denom x = Fintype.card X) ∧
    (∀ y U V, (trees y).visits U V → U.card * V.card = Fintype.card X) := by
  have hu (x : X) (y : Y) : IsUnit (K x y) := IsUnit.of_mul_eq_one _ (hk x y)
  obtain ⟨J, hl, hr, hw, hv⟩ :=
    Tree.odd_rectangles φ hφ ho K hu hcard trees hodd hc
  have hden (x : X) (y : Y) : ((trees y).denom x : A) * J y x = R y x := by
    apply (hu x y).mul_left_inj.mp
    rw [mul_assoc, hw x y, mul_comm (R y x), hk x y]
  have hall := all_precisions K J R rows cols trees hl hr (ho _ hm) hden hv (ht J hl hr) hd hs
  obtain ⟨horth, hpath, harea⟩ := recover K J R trees hr (ho _ hm) h₂ hden hall
  refine ⟨?_, hpath, harea⟩
  have hmapped : R.map φ = (K.map φ)ᴴ := by
    ext y x
    exact hstar x y
  rw [← hmapped, ← Matrix.map_mul, horth]
  ext x z
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast,
    Matrix.one_apply, apply_ite φ, map_one, map_zero]

end A11.Lift
