module

public import MusicConjectures.Chords.BCIChevalleyDiagram
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.HighestRoot
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.HighestRoot
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.HighestRoot
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Datum
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Model
import all TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.Basic

/-!
# The highest root of each type but `A` is orthogonal to all the simple roots but one

`hasSingleBondRoot_of_ne_A`: the condition of `BCIChevalleyDiagram.lean` holds for the types `B`,
`C`, `D`, `E`, `F₄` and `G₂`. The coordinates of the roots are those of Tau Ceti's tables. The
highest root is `e₁ + e₂` for `B` and `D`, `2 e₁` for `C`.

N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI, Plates II to IX.
-/

@[expose] public section

namespace TauCeti.DynkinType

private theorem highestRoot_E6 :
    ∃ (θ : Fin 72) (k₀ : Fin 6), (∀ k, 0 < e6SimplyConnectedRootDatum.coroot θ k) ∧
      ∀ k ≠ k₀, e6SimplyConnectedRootDatum.root θ k = 0 := by
  refine ⟨35, 1, ?_⟩
  rw [e6SimplyConnectedRootDatum_root, e6SimplyConnectedRootDatum_coroot,
    e6Root_apply_35, e6Coroot_apply_35]
  decide

private theorem highestRoot_E7 :
    ∃ (θ : Fin 126) (k₀ : Fin 7), (∀ k, 0 < e7SimplyConnectedRootDatum.coroot θ k) ∧
      ∀ k ≠ k₀, e7SimplyConnectedRootDatum.root θ k = 0 := by
  refine ⟨62, 0, ?_⟩
  rw [e7SimplyConnectedRootDatum_root, e7SimplyConnectedRootDatum_coroot,
    e7Root_apply_62, e7Coroot_apply_62]
  decide

private theorem highestRoot_E8 :
    ∃ (θ : Fin 240) (k₀ : Fin 8), (∀ k, 0 < e8SimplyConnectedRootDatum.coroot θ k) ∧
      ∀ k ≠ k₀, e8SimplyConnectedRootDatum.root θ k = 0 := by
  refine ⟨119, 7, ?_⟩
  rw [e8SimplyConnectedRootDatum_root, e8SimplyConnectedRootDatum_coroot,
    e8Root_apply_119, e8Coroot_apply_last_positive]
  decide

private theorem highestRoot_F4 :
    ∃ (θ : Fin 48) (k₀ : Fin 4), (∀ k, 0 < f4SimplyConnectedRootDatum.coroot θ k) ∧
      ∀ k ≠ k₀, f4SimplyConnectedRootDatum.root θ k = 0 := by
  rw [f4SimplyConnectedRootDatum_root, f4SimplyConnectedRootDatum_coroot]
  decide +kernel

private theorem highestRoot_G2 :
    ∃ (θ : Fin 12) (k₀ : Fin 2), (∀ k, 0 < g2SimplyConnectedRootDatum.coroot θ k) ∧
      ∀ k ≠ k₀, g2SimplyConnectedRootDatum.root θ k = 0 := by
  refine ⟨5, 1, ?_⟩
  rw [g2SimplyConnectedRootDatum_root, g2SimplyConnectedRootDatum_coroot,
    g2Root_apply, g2Coroot_apply]
  decide

private theorem highestRoot_C {n : ℕ} (hn : 0 < n) :
    ∃ (θ : Fin (2 * n ^ 2)) (k₀ : Fin n), (∀ k, 0 < (typeCSimplyConnectedRootDatum n).coroot θ k) ∧
      ∀ k ≠ k₀, (typeCSimplyConnectedRootDatum n).root θ k = 0 := by
  refine ⟨typeCIndexEquiv n (⟨0, hn⟩, ⟨0, hn⟩, false), ⟨0, hn⟩, ?_⟩
  rw [root_typeCIndexEquiv_of_not_lt (lt_irrefl _), coroot_typeCIndexEquiv_diag]
  refine ⟨fun k => by simp, fun k hk => ?_⟩
  have : 0 ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
  simp [this]

open TypeB in
private theorem highestRoot_B {n : ℕ} (hn : 1 < n) :
    ∃ (θ : Fin (2 * n ^ 2)) (k₀ : Fin n), (∀ k, 0 < (typeBSimplyConnectedRootDatum n).coroot θ k) ∧
      ∀ k ≠ k₀, (typeBSimplyConnectedRootDatum n).root θ k = 0 := by
  refine ⟨typeBEnum n (⟨0, by omega⟩, ⟨1, hn⟩), ⟨1, hn⟩, ?_⟩
  rw [root_typeBSimplyConnectedRootDatum, coroot_typeBSimplyConnectedRootDatum,
    Equiv.symm_apply_apply, rootIdx_def, corootIdx_def,
    shift_mk (c := 1) (by omega) hn (by omega) (by rw [ite_eq_left (by omega)])]
  have h0 : axis (⟨0, by omega⟩ : Fin (2 * n)) = 0 ∧ sgn (⟨0, by omega⟩ : Fin (2 * n)) = 1 := by
    simp [axis_def, sgn_def, show 0 < n by omega]
  have h1 : axis (⟨1, by omega⟩ : Fin (2 * n)) = 1 ∧ sgn (⟨1, by omega⟩ : Fin (2 * n)) = 1 := by
    simp [axis_def, sgn_def, hn]
  constructor
  · intro k
    rw [corootOfPair_apply, h0.1, h0.2, h1.1, h1.2]
    split_ifs <;> simp_all
  · intro k hk
    have hk' : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
    rw [rootOfPair_of_ne (by simp), signedWeight_def, signedWeight_def, h0.1, h0.2, h1.1, h1.2]
    simp only [one_smul, Pi.add_apply, weight_apply]
    simp only [show ¬ 0 = (k : ℕ) + 1 by omega, false_and, ite_false]
    split_ifs <;> omega

private theorem highestRoot_D {n : ℕ} (hn : 4 ≤ n) :
    ∃ (θ : Fin (2 * n * (n - 1))) (k₀ : Fin n),
      (∀ k, 0 < (typeDSimplyConnectedRootDatum n hn).coroot θ k) ∧
      ∀ k ≠ k₀, (typeDSimplyConnectedRootDatum n hn).root θ k = 0 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨(typeDRootEquiv n hn).symm (typeDRootAdd h01), (⟨1, by omega⟩ : Fin n).rev, ?_⟩
  constructor
  · intro k
    rw [coroot_typeDSimplyConnectedRootDatum, Equiv.apply_symm_apply, coe_typeDRootAdd,
      typeDSimpleRootCoordinates_apply]
    generalize k.rev = m
    have h1 : ∑ i : Fin n, ((Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1 : Fin n → ℤ) i) =
        2 := by simp [Finset.sum_add_distrib]
    simp only [typeDBourbakiSimpleRootCoordinates, typeDHalfTotal, h1]
    split_ifs with h2 h3
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_Iic,
        Fin.le_def, zero_le, ite_true]
      split_ifs <;> norm_num
    · simp only [Pi.add_apply, Pi.single_apply, Fin.mk.injEq]
      split_ifs <;> omega
    · norm_num
  · intro k hk
    have hk' : (k.rev : ℕ) ≠ 1 := fun h => hk (by rw [← Fin.rev_rev k]; congr 1; exact Fin.ext h)
    rw [root_typeDSimplyConnectedRootDatum, Equiv.apply_symm_apply, coe_typeDRootAdd,
      typeDSimpleRoot_eq, add_dotProduct, single_one_dotProduct, single_one_dotProduct]
    by_cases h : (k.rev : ℕ) + 1 < n
    · rw [typeDBourbakiSimpleRoot_of_add_one_lt _ h]
      simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, show ¬ 0 = (k.rev : ℕ) + 1 by omega,
        ite_false]
      split_ifs <;> omega
    · rw [typeDBourbakiSimpleRoot_of_not_add_one_lt _ h]
      simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega

/-- The condition of `exists_forall_ne` holds for all types but `A`. -/
theorem hasSingleBondRoot_of_ne_A {t : DynkinType} (ht : t.Valid) (hA : ∀ n, t ≠ A n) :
    HasSingleBondRoot ht := by
  unfold HasSingleBondRoot
  cases t with
  | A n => exact absurd rfl (hA n)
  | B n => rw [simplyConnectedRootDatum_B]; exact highestRoot_B (valid_B.1 ht)
  | C n => rw [simplyConnectedRootDatum_C]; exact highestRoot_C (by have := valid_C.1 ht; omega)
  | D n => rw [simplyConnectedRootDatum_D]; exact highestRoot_D _
  | E6 => rw [simplyConnectedRootDatum_E6]; exact highestRoot_E6
  | E7 => rw [simplyConnectedRootDatum_E7]; exact highestRoot_E7
  | E8 => rw [simplyConnectedRootDatum_E8]; exact highestRoot_E8
  | F4 => rw [simplyConnectedRootDatum_F4]; exact highestRoot_F4
  | G2 => rw [simplyConnectedRootDatum_G2]; exact highestRoot_G2

end TauCeti.DynkinType
