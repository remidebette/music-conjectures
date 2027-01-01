module

public import Cui.A11.AutoFactors
public import Cui.A11.BinaryPair
public import Cui.A11.Coefficients
public import Cui.Triple.ProjectCommon

/-!
# Binary projection from a two-sided tree certificate

A genuine spectral pair and the combinatorial certificate below suffice.
The proof derives actual complex orthogonality on the odd quotient and
lifts a fixed common complement from there. The construction of the trees
from the two-axis local theory is proved separately in Finite.lean.
-/

@[expose] public section

namespace A11.Binary

open Finset ZMod AddChar TriplePriority Matrix A11.Lift

variable {N M D m : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- The two prefix moduli multiply to the odd modulus. -/
def Complementary (M : ℕ) (U : Finset A) (V : Finset B) : Prop :=
  ∃ a b : ℕ, M = a * b ∧
    (∀ x ∈ U, ∀ z ∈ U, x.val.val % a = z.val.val % a) ∧
    (∀ y ∈ V, ∀ w ∈ V, y.val.val % b = w.val.val % b)

/-- Complementary pieces factor without an orthogonality argument. -/
theorem factors (hN : N = 2^D * M) {U : Finset A} {V : Finset B}
    (hu : U.Nonempty) (hv : V.Nonempty) (hc : Complementary M U V) :
    Tree.Factors (oddMatrix A B D) U V := by
  obtain ⟨a, b, hab, ha, hb⟩ := hc
  obtain ⟨z, hz⟩ := hu
  obtain ⟨w, hw⟩ := hv
  have hd : M ∣ N := by rw [hN]; exact dvd_mul_left _ _
  have had : a ∣ N := (show a ∣ M by rw [hab]; exact dvd_mul_right _ _).trans hd
  have hbd : b ∣ N := (show b ∣ M by rw [hab]; exact dvd_mul_left _ _).trans hd
  let k : ZMod N := ↑(2^D : ℕ)
  refine ⟨fun x ↦ oddMatrix A B D x w, fun y ↦ stdAddChar ((y.val - w.val) * (k * z.val)),
    fun x hx y hy ↦ ?_⟩
  have he : (y.val - w.val) * (k * (x.val - z.val)) = 0 := by
    rw [mul_left_comm, mul_comm (y.val - w.val)]
    unfold k
    rw [step_mul_eq_zero_iff (hN.trans (Nat.mul_comm ..)), val_mul,
      Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hd, ← Nat.dvd_iff_mod_eq_zero, hab]
    exact Nat.mul_dvd_mul ((residue_dvd_iff had _ _).mpr (ha x hx z hz))
      ((residue_dvd_iff hbd _ _).mpr (hb y hy w hw))
  rw [mul_sub, mul_sub, sub_eq_zero] at he
  change stdAddChar (y.val * (k * x.val)) =
    stdAddChar (w.val * (k * x.val)) * stdAddChar ((y.val - w.val) * (k * z.val))
  rw [← map_add_eq_mul, ← he, sub_mul, add_sub_cancel]

/-- The hypothesis remaining for a given pair. Only ordinary odd-part
character tests inside each tree, odd branching, and forward and
reverse paths through each used rectangle enter this certificate. -/
def Certificate (A B : Finset (ZMod N)) (D : ℕ) : Prop :=
  ∃ trees : ∀ y, Tree.Node (oddMatrix A B D) y univ {y},
    (∀ y, (trees y).oddBranches) ∧
    ∀ y U V, (trees y).visits U V →
      Tree.Through (oddMatrix A B D) U V ∧
        Tree.Through (oddMatrix A B D)ᵀ V U

theorem recover_odd (hs : SpectralPair A B) (hN : N = 2^D * M)
    (hM : Odd M) (hm : Odd A.card) (hc : Certificate A B D) :
    oddMatrix A B D * (oddMatrix A B D)ᴴ = (A.card : ℂ) • (1 : Matrix A A ℂ) ∧
    ∃ trees : ∀ y, Tree.Node (oddMatrix A B D) y univ {y},
      (∀ y x, (trees y).denom x = A.card) ∧
      (∀ y U V, (trees y).visits U V → U.card * V.card = A.card) := by
  obtain ⟨trees, ho, ht⟩ := hc
  have hcard : Fintype.card A = Fintype.card B := by simpa using hs.1
  have h := complex_of_child_sums (oddMatrix A B D) (binaryRows A D) (binaryCols B D)
    hcard (by simpa using hm) (fun x y ↦ ⟨M, hM.pos.ne', odd_roots hN x y⟩) trees ho
    (fun y U V hv ↦ ⟨(trees y).factors hv,ht y U V hv⟩)
    (child_sums hs hN hM)
  rw [Fintype.card_coe] at h
  exact ⟨h.1, trees, h.2⟩

/-- The scaled mask equalities are concluded, never assumed. -/
theorem scaled_zero (hs : SpectralPair A B) (hN : N = 2^D * M)
    (hM : Odd M) (hm : Odd A.card) (hc : Certificate A B D)
    (x : ZMod N) (hx : x ∈ A) (z : ZMod N) (hz : z ∈ A) (hne : x ≠ z) :
    mask B ((↑(2^D : ℕ) : ZMod N) * (x - z)) = 0 := by
  let u : A := ⟨x, hx⟩
  let v : A := ⟨z, hz⟩
  have huv : u ≠ v := fun h ↦ hne (congrArg Subtype.val h)
  have h := congrArg (fun K : Matrix A A ℂ ↦ K u v) (recover_odd hs hN hM hm hc).1
  change (oddMatrix A B D * (oddMatrix A B D)ᴴ) u v =
    ((A.card : ℂ) • (1 : Matrix A A ℂ)) u v at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_zero] at h
  have he (y : B) : oddMatrix A B D u y * (oddMatrix A B D)ᴴ y v =
      stdAddChar (y.val * ((↑(2^D : ℕ) : ZMod N) * (x - z))) := by
    have hstar (r : ZMod N) : star (stdAddChar r) = stdAddChar (-r) := by
      rw [Complex.star_def, stdAddChar_apply, ← Circle.coe_inv_eq_conj, stdAddChar_apply,
        map_neg_eq_inv]
    simp only [oddMatrix, of_apply, conjTranspose_apply, hstar, u, v,
      ← map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  simp_rw [he] at h
  rwa [sum_coe_sort B (fun y ↦ stdAddChar (y * ((↑(2^D : ℕ) : ZMod N) * (x - z))))] at h

variable [NeZero M]

/-- Both projections are injective and the quotient sets form an actual
complex spectral pair. The odd modulus has no prime-support restriction. -/
theorem projected (hs : SpectralPair A B) (hN : N = 2^D * M)
    (hM : Odd M) (hm : Odd A.card) (hc : Certificate A B D) :
    let π := ZMod.castHom (show M ∣ N by rw [hN]; exact dvd_mul_left _ _) (ZMod M)
    Set.InjOn π (A : Set (ZMod N)) ∧ Set.InjOn π (B : Set (ZMod N)) ∧
      SpectralPair (A.image π) (B.image π) := by
  have hn : ¬ 2 ∣ A.card := fun h ↦ Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h)
  have hn' : ¬ 2 ∣ B.card := by rwa [← hs.1]
  exact ⟨spectral_inj Nat.prime_two hN hn hs, spectral_inj Nat.prime_two hN hn' hs.symm,
    (spectralPair_of_quotient_mask Nat.prime_two hN hn' hs.symm
      (scaled_zero hs hN hM hm hc)).symm⟩

/-- The tree certificate can depend on the pair. The lifted tiling
complement is still chosen once for the whole family over B. -/
theorem common_remove_two (hN : N = 2^D * M) (hM : Odd M) (hm : Odd m)
    (cert : ∀ A B : Finset (ZMod N), B.card = m → SpectralPair A B → Certificate A B D)
    (common : CommonAt M m) : CommonAt N m := by
  have hn : ¬ 2 ∣ m := fun h ↦ Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h)
  apply common_of_quotient_mask Nat.prime_two hN hn _ common
  intro A B hB hs
  exact scaled_zero hs.symm hN hM (hB.symm ▸ hm) (cert B A (hs.1.trans hB) hs.symm)

end A11.Binary
