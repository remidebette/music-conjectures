module

public import Cui.Triple.Conclusion
public import Cui.Triple.Restore
public import Cui.Triple.CellSizes
public import Cui.Triple.CellOrth
public import Cui.Triple.Unequal
public import Cui.Triple.FinishChildren

/-! The common-complement theorem for the product of three distinct
primes, with the original complex pairing and no modulus restriction. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod

theorem no_critical_pair : NoCriticalPair := by
  intro p q r hp hq hr hp2 hpq hqr c a b _ ha hb N inst hN A B h
  have he : N=2^c*(q^b*(p^a*r)) := hN.trans (by ring)
  obtain ⟨i,u,hu,hup,hsize,_,hsp⟩ := h.middle.sparse.small
  have hlt := hsize.trans_lt (Nat.mul_lt_mul_of_pos_left hup hr.pos)
  have hl := small_lines h hp hq hr hp2 hpq hqr ha hb he i hsp hlt
  have hpar (x) (hx:x∈B) (y) (hy:y∈B) (hrxy:x.val%r=y.val%r) :=
    line_parent h.middle hp hq hr hp2 hpq hqr hb he hsp hlt hl hx hy hrxy
  apply h.gapB
  apply finish_children h hp hq hr hp2 hpq hqr ha hb he
  intro k hk
  obtain ⟨hcard,hort⟩ := restored_cells h hp hq hr hp2 hpq hqr ha hb he i hl hpar hk
  obtain ⟨v,hv⟩ := card_pos.mp (h.firstR.2 ⟨k,hk⟩)
  obtain ⟨hvB,hvk⟩ := mem_filter.mp hv
  let β := v.val % q^(b-1)
  have hβ : β < q^(b-1) := Nat.mod_lt _ (pow_pos hq.pos _)
  have hf (y) (hy : y∈prefixSet B r k) : y.val % q^(b-1) = β :=
    hpar _ (mem_filter.mp hy).1 _ hvB ((mem_filter.mp hy).2.trans hvk.symm)
  have hd := cell_sizes h hp hq hr hp2 hpq hqr ha hb he i hl hsize hu hup hk hβ hf hcard hort
  have ho := cell_orth h hp hq hr hp2 hpq hqr ha hb he i hsize hu hup hk hβ hf hd hort
  have hdiff := unequal_cells h hp hq hr hp2 hpq hqr ha hb he i hl hsize hu hup hk hβ hd ho
  refine ⟨β,hβ,hf,hd,hdiff,?_⟩
  obtain ⟨x,hx,y,hy,hyn,hxy⟩ := cross_pair_row h.firstP.1 h.middle.first_left hp2 (hp2.trans hpq) i
  obtain ⟨hxA,hxi⟩ := mem_filter.mp hx
  have hqxy : y.val%q ≠ x.val%q := fun h' ↦ hyn (mem_filter.mpr ⟨hy,h'.trans hxi⟩)
  exact ⟨y,hy,x,hxA,hxy.symm,hqxy,hort _ (mem_filter.mpr ⟨hxA,hxi⟩) _ hy
    (fun heq ↦ hxy (by rw [heq])) (.inl hyn)⟩

/-- The original goal, without a conditional premise. -/
theorem triple : TripleGoal := triple_of_no_critical no_critical_pair

/-- Expanded statement with all quantifiers, including the single T
outside the quantifier over partners A. -/
theorem triple_explicit (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (N : ℕ) [NeZero N]
    (B : Finset (ZMod N)) (hB : B.card = p*q*r) :
    ∃ T : Set (ZMod N), ∀ A : Finset (ZMod N), A.card = p*q*r →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v →
        ∑ x ∈ A, ZMod.stdAddChar (x * (u-v)) = (0 : ℂ)) →
      ∀ z : ZMod N, ∃! atpair : ZMod N × ZMod N,
        atpair.1 ∈ A ∧ atpair.2 ∈ T ∧ atpair.1 + atpair.2 = z := by
  obtain ⟨T,hT⟩ := triple p q r hp hq hr hpq hqr N B hB
  exact ⟨T,fun A hA hs ↦ hT A hA ⟨hA.trans hB.symm,hs⟩⟩

theorem odd_power : OddPowerGoal :=
  (triple_iff_even_and_odd.mp triple).2

theorem common_255_double : CommonAt 14688000 255 :=
  triple 3 5 17 (by decide) (by decide) (by decide) (by decide) (by decide) _

end TriplePriority
