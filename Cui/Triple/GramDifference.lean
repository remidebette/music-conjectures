module

public import Cui.Triple.SpectralCuts

/-!
# Difference of two reflected child compressions

The positive remainder annihilates the difference by anticommutation.
The common defect does so by the scalar-action identity. Together these
give a cubic identity for the difference, before any residue-field reduction.
-/

@[expose] public section

namespace TriplePriority
open Matrix Finset
open scoped ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem cubic_of_common_defect (A B : Matrix X X ℂ)
    (hA : Aᴴ = A) (hB : Bᴴ = B) (c : ℂ)
    (hD : A - A*A = B - B*B)
    (ha : (A - c • 1) * (A - A*A) = 0)
    (hb : (B - c • 1) * (B - B*B) = 0)
    (hc : ∃ H : Matrix (X ⊕ X) X ℂ, 1 - A - B = Hᴴ * H) :
    (A - B)^3 = A - B := by
  let Z := A - B
  let C := 1 - A - B
  have hZ : Zᴴ = Z := by rw [show Z = A - B from rfl, conjTranspose_sub, hA, hB]
  have hanti : C*Z + Z*C = 0 := LocalGram.defect_anticommute A B hD
  obtain ⟨H,hH⟩ := hc
  have ht := LocalGram.trace_of_anticommute C Z hanti
  have hh : H * Z = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    change C = Hᴴ * H at hH
    rw [conjTranspose_mul, hZ, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ, ← hH,
      ← Matrix.mul_assoc]
    exact ht
  have hcz : C * Z = 0 := by
    change C = Hᴴ * H at hH
    rw [hH,Matrix.mul_assoc,hh,Matrix.mul_zero]
  have hzc : Z * C = 0 := by rwa [hcz,zero_add] at hanti
  have hd : Z * (A - A*A) = 0 := by
    rw [← hD] at hb
    have hx := congrArg₂ (· - ·) ha hb
    rw [← sub_mul, sub_sub_sub_cancel_right, sub_self] at hx
    exact hx
  have hs : Z ^ 2 = 1 - C*C - ((A-A*A)+(A-A*A)+(B-B*B)+(B-B*B)) := by
    unfold Z C
    noncomm_ring
  rw [← hD] at hs
  change Z ^ 3 = Z
  rw [pow_succ', hs, mul_sub, mul_sub, mul_one, ← mul_assoc, hzc]
  simp only [mul_add,hd,zero_mul,add_zero,sub_zero]

theorem cut_pair_remainder (S : Finset X) (Q R : Matrix X X ℂ)
    (hQ : Qᴴ = Q) (hR : Rᴴ = R) (hq : Q*Q = Q) (hr : R*R = R)
    (hqr : Q*R = 0) (hrq : R*Q = 0) :
    ∃ H : Matrix (X ⊕ X) X ℂ, 1 - cutGram S Q - cutGram S R = Hᴴ * H := by
  let P := cutP S
  let T := 1-Q-R
  have hp : P * P = P := cutP_idem S
  have hps : Pᴴ = P := cutP_star S
  have ht : T*T = T := by
    unfold T
    simp only [sub_mul,mul_sub,one_mul,mul_one,hq,hr,hqr,hrq]
    abel
  have hts : Tᴴ = T := by
    unfold T
    rw [conjTranspose_sub,conjTranspose_sub,conjTranspose_one,hQ,hR]
  have h1 : (1-P)ᴴ * (1-P) = 1-P := by
    rw [conjTranspose_sub,conjTranspose_one,hps,sub_mul,one_mul,mul_sub,mul_one,hp,
      sub_self,sub_zero]
  have h2 : (T*P)ᴴ * (T*P) = P * T * P := by
    rw [conjTranspose_mul, hts, hps, Matrix.mul_assoc, ← Matrix.mul_assoc T T, ht,
      ← Matrix.mul_assoc]
  refine ⟨Matrix.fromRows (1-P) (T*P), ?_⟩
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,h1,h2]
  change 1 - P * Q * P - P * R * P = _
  unfold T
  rw [mul_sub,mul_sub,mul_one,sub_mul,sub_mul,hp]
  abel

set_option maxHeartbeats 700000 in
theorem child_cubic {N q a M : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (hs : SpectralPair A B) (hq : q.Prime) (ho : 2 < q)
    (hN : N = q^(a+1)*M) (hM : ¬q ∣ M) (u : ℕ) {b : ℕ} (hb : b < q^a)
    (i j : Fin q) :
    let G := fun l => cutGram (rowFibre A q u) (childProj A B q a b l)
    (G i - G j)^3 = G i - G j := by
  intro G
  by_cases he : i = j
  · simp [he]
  let S := rowFibre A q u
  let Q := childProj A B q a b
  have hfac : N = q^(a+1)*(q^0*M) := by simpa using hN
  have hstar (l) : (Q l)ᴴ = Q l := colProj_hermitian _ _
  have hid (l) : Q l * Q l = Q l := colProj_idempotent hs (filter_subset _ _)
  have horth (k l) (h : k ≠ l) : Q k * Q l = 0 :=
    colProj_children_disjoint hs hq.pos hb h
  have hgs (l) : (G l)ᴴ = G l := by
    change (cutP S * Q l * cutP S)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,cutP_star,hstar,← Matrix.mul_assoc]
    rfl
  have hcross := spectral_cross_product hs hq hfac hM u hb
  have hp := (spectral_reflected_structure hs hq ho hfac hM u hb).1
  simp only [zero_add, pow_one] at hcross hp
  exact cubic_of_common_defect (G i) (G j) (hgs i) (hgs j) (q : ℂ)⁻¹
    (cutGram_common_defect S Q hid hcross i j) (hp i) (hp j)
    (cut_pair_remainder S _ _ (hstar i) (hstar j) (hid i) (hid j)
      (horth i j he) (horth j i (Ne.symm he)))

end TriplePriority
