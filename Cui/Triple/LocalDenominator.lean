module

public import Cui.Triple.OffBlock
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Polynomial and rank of a local determinant factor

Write the projection as D + Z with Z the off-diagonal part. Its cubic
identity factors at 0, −1/p and 1−1/p. The affine transformation
T = 1 + (p−4) Z gives the three factors used in the determinant bound.
-/

@[expose] public section

namespace TriplePriority
open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ}

theorem offBlock_factored (D Z : Matrix X X ℂ) (c : ℂ)
    (hd : D*Z = c • Z) (he : Z*D = c • Z) (hi : (D+Z)*(D+Z) = D+Z) :
    Z * (Z + c • 1) * (Z - (1-c) • 1) = 0 := by
  have hh := offBlock_cubic D Z c hd he hi
  rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, hh]
  rw [show 1-2*c = (1-c)-c by ring, show c-c*c = (1-c)*c by ring, sub_smul (1-c) c (Z*Z)]
  abel

theorem local_denominator (hp : p.Prime) (_ho : 2 < p)
    (D Z T : Matrix X X ℂ) (ht : T = 1 + ((p:ℂ)-4) • Z)
    (hd : D*Z = (p:ℂ)⁻¹ • Z) (he : Z*D = (p:ℂ)⁻¹ • Z) (hi : (D+Z)*(D+Z) = D+Z) :
    (T-1) * ((p:ℂ) • T - (4:ℂ) • 1) *
      ((p:ℂ) • T - (((p:ℂ)-2)^2) • 1) = 0 := by
  let b := (p:ℂ) * ((p:ℂ)-4)
  let c := (p:ℂ)⁻¹
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbc : b*c = (p:ℂ)-4 := by
    unfold b c
    rw [mul_right_comm, mul_inv_cancel₀ hn, one_mul]
  have hbc' : b*(1-c) = ((p:ℂ)-2)^2 - (p:ℂ) := by
    rw [mul_sub, mul_one, hbc]
    unfold b
    ring
  have h1 : T - 1 = ((p:ℂ)-4) • Z := by rw [ht,add_sub_cancel_left]
  have h2 : (p:ℂ) • T - (4:ℂ) • 1 = b • (Z + c • 1) := by
    rw [ht, smul_add, smul_smul, smul_add, smul_smul, hbc, sub_smul]
    unfold b
    abel
  have h3 : (p:ℂ) • T - (((p:ℂ)-2)^2) • 1 = b • (Z - (1-c) • 1) := by
    rw [ht, smul_add, smul_smul, smul_sub, smul_smul, hbc', sub_smul]
    unfold b
    abel
  rw [h1,h2,h3]
  simp only [Matrix.smul_mul, Matrix.mul_smul, offBlock_factored D Z c hd he hi, smul_zero]

theorem offBlock_rank (hp : p.Prime) (Z T : Matrix X X ℂ) (ht : T = 1 + ((p:ℂ)-4) • Z) :
    (T-1).rank = Z.rank := by
  have hn : p ≠ 4 := fun h => (show ¬Nat.Prime 4 by decide) (h ▸ hp)
  have hne : (p:ℂ) ≠ 4 := by exact_mod_cast hn
  rw [ht,add_sub_cancel_left]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors Z
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne))

end TriplePriority
