module

public import MusicConjectures.Chords.SandpileNoteCount

/-!
# The note and triad graphs on a finite abelian group: counts modulo `q`

Row G1 of `notes/problems/sandpile-h2-lean.md`. On a finite abelian group `P` with three offsets
`c : Fin 3 → P` whose differences generate `P` (`Sandpile.lean`: `shift`, `biadj`, `lapNote`,
`lapTriad`, stated for any such `P`), the elements of the sandpile group killed by `q`, times `q`
(for the free summand `ℤ` of the cokernel), are counted by the cokernel of the Laplacian
reduced modulo `q`: the index of `range Δ + q ℤ^P` in `ℤ^P`
(`card_torsionBy_intCriticalGroup_mul_eq`). This is the graph side of the comparison of G4.

The reduction from the critical group to the cokernel of the Laplacian is PaperLib's
`Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe` and
`Matrix.intCokernelEquivSubmatrixNeProdInt` (`PaperLib/LinearAlgebra/Matrix/
CofactorCriticalGroup.lean`, AI-written and agent-reviewed), as in `SandpileNoteCount.lean`.
-/

@[expose] public section

open AddCommGroup
open scoped Matrix

namespace Sandpile

/-- For a symmetric integer matrix with a kernel vector having a coordinate `±1`, whose minor at
that coordinate is nonsingular, the elements of the critical group killed by `q`, times `q`, are
the index of `range M + q ℤ^ι` in `ℤ^ι`. -/
theorem card_torsionBy_intCriticalGroup_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsSymm) {R : ι → ℤ} (hker : M *ᵥ R = 0) {i : ι}
    (hi : (R i).natAbs = 1)
    (hsub : (M.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val).det ≠ 0)
    (q : ℕ) [NeZero q] :
    Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup M) (q : ℤ)) * q =
      ((LinearMap.range M.mulVecLin).toAddSubgroup ⊔ nsmulSubgroup (ι → ℤ) q).index := by
  have := Matrix.finite_intCokernel_of_det_ne_zero hsub
  have := Matrix.finite_intCriticalGroup M
  have eK := Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe hM hker hi hsub
  have eC := Matrix.intCokernelEquivSubmatrixNeProdInt hM hker hi
  have hZ : (nsmulSubgroup ℤ q).index = q :=
    index_nsmulSubgroup_of_ker _ (Int.castRingHom (ZMod q)) (ZMod.ker_intCastRingHom _)
  have hp := index_nsmulSubgroup_prod (G := Matrix.intCokernel
    (M.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val)) (H := ℤ) q
  rw [hZ] at hp
  rw [← index_nsmulSubgroup_of_finite, index_nsmulSubgroup_congr eK, ← hp,
    ← index_nsmulSubgroup_congr eC,
    index_nsmulSubgroup_eq_sup (LinearMap.range M.mulVecLin).mkQ.toAddMonoidHom
      (Submodule.mkQ_surjective _)]
  congr 2
  ext x
  simp [Submodule.Quotient.mk_eq_zero]

variable {P : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]

theorem lapNote_isSymm (c : Fin 3 → P) : (lapNote c).IsSymm := by
  rw [Matrix.IsSymm, eq_sub_of_add_eq' (biadj_mul_add_lapNote c), Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem lapNote_mulVec_one (c : Fin 3 → P) : lapNote c *ᵥ (fun _ => (1 : ℤ)) = 0 := by
  rw [eq_sub_of_add_eq' (biadj_mul_add_lapNote c), Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, biadj_mulVec_one, Matrix.mulVec_smul,
    biadj_transpose_mulVec_one, smul_smul]
  ext a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  norm_num

/-- **The notes on `P`**: when the steps of the offsets generate `P`, the elements of the notes'
sandpile group killed by `q`, times `q`, are the index of `range Δ + q ℤ^P`. -/
theorem card_torsionBy_lapNote_mul_eq_index (c : Fin 3 → P)
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) (q : ℕ) [NeZero q] :
    Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapNote c)) (q : ℤ)) * q =
      ((LinearMap.range (lapNote c).mulVecLin).toAddSubgroup ⊔
        nsmulSubgroup (P → ℤ) q).index :=
  card_torsionBy_intCriticalGroup_mul_eq (lapNote_isSymm c) (lapNote_mulVec_one c) (i := 0)
    (by simp) (det_submatrix_ne_lapNote_ne_zero c hconn) q

omit [Fintype P] in
theorem lapTriad_isSymm (c : Fin 3 → P) : (lapTriad (3 : ℤ) (biadj c)).IsSymm := by
  rw [Matrix.IsSymm, lapTriad, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_neg, Matrix.transpose_transpose]

theorem lapTriad_mulVec_one (c : Fin 3 → P) :
    lapTriad (3 : ℤ) (biadj c) *ᵥ (fun _ => (1 : ℤ)) = 0 := by
  have h1 : (fun _ : P ⊕ P => (1 : ℤ)) = Sum.elim (fun _ => 1) (fun _ => 1) := by
    ext (x | x) <;> rfl
  have hnegB : (-biadj c) *ᵥ (fun _ => 1) = -((3 : ℤ) • fun _ => 1) := by
    rw [Matrix.neg_mulVec, biadj_mulVec_one]
  have hnegBT : (-(biadj c)ᵀ) *ᵥ (fun _ => 1) = -((3 : ℤ) • fun _ => 1) := by
    rw [Matrix.neg_mulVec, biadj_transpose_mulVec_one]
  rw [h1, lapTriad, Matrix.fromBlocks_mulVec]
  change (((3 : ℤ) • (1 : Matrix P P ℤ)) *ᵥ (fun _ => 1) + (-biadj c) *ᵥ (fun _ => 1)) ⊕ᵥ
    ((-(biadj c)ᵀ) *ᵥ (fun _ => 1) + ((3 : ℤ) • (1 : Matrix P P ℤ)) *ᵥ (fun _ => 1)) = 0
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, hnegB, hnegBT, add_neg_cancel, neg_add_cancel]
  ext (i | i) <;> rfl

/-- **The triads on `P`**: the same count for the triads' Laplacian `lapTriad 3 B` on `P ⊕ P`
(major and minor triads). -/
theorem card_torsionBy_lapTriad_mul_eq_index (c : Fin 3 → P)
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) (q : ℕ) [NeZero q] :
    Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c)))
        (q : ℤ)) * q =
      ((LinearMap.range (lapTriad (3 : ℤ) (biadj c)).mulVecLin).toAddSubgroup ⊔
        nsmulSubgroup (P ⊕ P → ℤ) q).index := by
  refine card_torsionBy_intCriticalGroup_mul_eq (lapTriad_isSymm c) (lapTriad_mulVec_one c)
    (i := Sum.inr 0) (by simp) ?_ q
  rw [det_submatrix_ne_lapTriad 3 (by norm_num) (biadj c) 0]
  have h9 : ((3 : ℤ) * 3) • (1 : Matrix P P ℤ) - (biadj c)ᵀ * biadj c = lapNote c := by
    rw [eq_sub_of_add_eq' (biadj_mul_add_lapNote c)]
    norm_num
  rw [h9]
  exact mul_ne_zero (by norm_num) (det_submatrix_ne_lapNote_ne_zero c hconn)

end Sandpile
