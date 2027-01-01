module

public import Cui.Triple.SpectralCuts
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A row population bound from equal child compressions

If all q child compressions agree, their sum is q times any one.
It is idempotent and factors through that child projection.
Comparing ranks therefore bounds the row population.
-/

@[expose] public section

namespace TriplePriority
open Matrix Finset

theorem trace_rank_of_idem {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Matrix X X ℂ) (hQ : Q*Q = Q) : Q.trace = (Q.rank : ℂ) := by
  have he : IsIdempotentElem Q.mulVecLin := by
    change Q.mulVecLin * Q.mulVecLin = Q.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hQ]
  rw [← Matrix.trace_mulVecLin_eq]
  rw [← Matrix.finrank_range_mulVecLin]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem Q.mulVecLin).mpr he).trace

/-- The population bound for one child whose rescaled compression is
idempotent. The scalar is moved to the left cut for the rank comparison. -/
theorem scaled_gram_bound {N q : ℕ} [NeZero N] {A B C : Finset (ZMod N)}
    (hs : SpectralPair A B) (hC : C ⊆ B) (hc : 0 < C.card)
    (S : Finset A)
    (hm : ((q : ℂ) • cutGram S (colProj A C)) * cutGram S (colProj A C) =
      cutGram S (colProj A C)) :
    q * S.card ≤ A.card := by
  have hA : 0 < A.card := by rw [hs.1]; exact hc.trans_le (card_le_card hC)
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  let Q := colProj A C
  let G := cutGram S Q
  let H := (q : ℂ) • G
  have hh : H*H = H := by
    change H * ((q : ℂ) • G) = (q : ℂ) • G
    rw [Matrix.mul_smul, show H*G = G from hm]
  have ht : Q.trace = (C.card : ℂ) := by
    simp only [Q, Matrix.trace, Matrix.diag_apply, colProj_diag, sum_const,
      card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hqr : Q.rank = C.card := by
    have h := (trace_rank_of_idem Q (colProj_idempotent hs hC)).symm.trans ht
    exact_mod_cast h
  have hle : H.rank ≤ C.card := by
    have he : H = ((q : ℂ) • cutP S) * Q * cutP S := by
      rw [Matrix.smul_mul, Matrix.smul_mul]
      rfl
    rw [he, ← hqr]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hflat : G.trace * (A.card : ℂ) = (S.card : ℂ) * C.card := colProj_trace A C S hA
  have hsize : (H.rank : ℂ) * A.card = (q : ℂ) * S.card * C.card := by
    rw [← trace_rank_of_idem H hh]
    change ((q : ℂ) • G).trace * _ = _
    rw [Matrix.trace_smul, smul_eq_mul, mul_assoc, hflat, mul_assoc]
  have he : H.rank * A.card = q * S.card * C.card := by exact_mod_cast hsize
  apply Nat.le_of_mul_le_mul_right _ hc
  rw [← he, mul_comm A.card]
  exact Nat.mul_le_mul_right _ hle

/-- The application to the first row digit and one nonempty child of a
fixed final column parent. No bound on the other factors is required. -/
theorem equal_gram_bound {N q a M : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (hs : SpectralPair A B) (hq : q.Prime) (hN : N = q^(a+1)*M) (hM : ¬ q ∣ M)
    (u : ℕ) {b : ℕ} (hb : b < q^a) (l : Fin q)
    (hl : 0 < (prefixSet B (q^(a+1)) (b+l.val*q^a)).card)
    (he : ∀ i j : Fin q, cutGram (rowFibre A q u) (childProj A B q a b i) =
      cutGram (rowFibre A q u) (childProj A B q a b j)) :
    q * (prefixSet A q u).card ≤ A.card := by
  let S := rowFibre A q u
  let Q := childProj A B q a b
  have hid (i) : Q i * Q i = Q i := colProj_idempotent hs (filter_subset _ _)
  have horth (i j : Fin q) (hij : i ≠ j) : Q i * Q j = 0 :=
    colProj_children_disjoint hs hq.pos hb hij
  have hcomm : cutP S * (∑ i, Q i) = (∑ i, Q i) * cutP S := by
    have hpar : (∑ i, Q i) = colProj A (prefixSet B (q^a) b) :=
      colProj_children A B hq.pos hb
    rw [hpar]
    have hfac : N = q^a * (q^1*M) := by rw [hN, pow_succ, pow_one, mul_assoc]
    simpa only [pow_one] using complementary_commute hs hq hfac hM u hb
  have hm := cutGram_sum_mul S Q hid horth hcomm l
  have hsum : (∑ i, cutGram S (Q i)) = (q : ℂ) • cutGram S (Q l) := by
    calc
      _ = ∑ _i : Fin q, cutGram S (Q l) := sum_congr rfl fun i _ => he i l
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hsum] at hm
  rw [← card_rowFibre]
  exact scaled_gram_bound hs (filter_subset _ _) hl S hm

end TriplePriority
