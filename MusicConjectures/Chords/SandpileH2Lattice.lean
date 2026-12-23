module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.IntervalCases
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index

/-!
# H₂: from any lattice to a level of the torus by steps of index three

Proposition 4 of `notes/problems/sandpile-h2-pairs.md` chains a lattice `L` of relations, of
valuation `m`, to the torus level `π^m O ⊇ L` by steps `L_(i+1) ⊂ L_i` of index 3. The
existence of the chain is a fact about abelian groups, proved here in that generality: if
`L ≤ N` and `N / L` has `3^k` elements, there are subgroups `N = L_0 ≥ L_1 ≥ ⋯ ≥ L_k = L`, each
of index 3 in the one before (so `3 L_i ≤ L_(i+1)`). In the note the groups are `ℤ₃`-lattices;
every subgroup between two lattices is one, and the valuations of the note (`v₂ = m`, `v₁ ≥ m`)
come from `L ⊂ L_i ⊂ π^m O`, which needs the lattices themselves (`notes/problems/sandpile-h2-lean.md`,
row F).

* `Sandpile.relIndex_sup_zmultiples_eq_three`: if `w ∉ L` and `3w ∈ L`, then `L` has index 3 in
  `L + ℤw`.
* `Sandpile.exists_chain_relIndex_eq_three`: the chain.

Ours (elementary; the step is the proof of Proposition 4: an element of order 3 in `N / L`).
The step uses Tau Ceti's `AddSubgroup.relIndex_sup_zmultiples_eq_of_isLeast_nsmul_mem`
(`TauCeti/GroupTheory/SpecificGroups/Cyclic/Index.lean`).
-/

@[expose] public section

namespace Sandpile

open AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- **One step up.** If `w ∉ L` and `3 w ∈ L`, then `L` has index 3 in `L + ℤ w`. -/
theorem relIndex_sup_zmultiples_eq_three {L : AddSubgroup G} {w : G} (hw : w ∉ L)
    (h3 : (3 : ℤ) • w ∈ L) : L.relIndex (L ⊔ zmultiples w) = 3 := by
  have h3' : 3 • w ∈ L := by exact_mod_cast h3
  refine L.relIndex_sup_zmultiples_eq_of_isLeast_nsmul_mem (by simp [AddSubgroup.normalizer_eq_top])
    ⟨⟨by norm_num, h3'⟩, fun i ⟨hi, hiL⟩ => ?_⟩
  by_contra! hlt
  interval_cases i
  · exact hw (by simpa using hiL)
  · refine hw ?_
    have : w = 3 • w - 2 • w := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, add_sub_cancel_left]
    rw [this]; exact L.sub_mem h3' hiL

/-- **The chain of Proposition 4.** If `L ≤ N` with `3^k` cosets, there are subgroups
`N = c 0 ≥ c 1 ≥ ⋯ ≥ c k = L`, all containing `L`, each of index 3 in the one before. -/
theorem exists_chain_relIndex_eq_three :
    ∀ (k : ℕ) {L N : AddSubgroup G}, L ≤ N → L.relIndex N = 3 ^ k →
      ∃ c : ℕ → AddSubgroup G, c 0 = N ∧ c k = L ∧
        ∀ i < k, L ≤ c (i + 1) ∧ c (i + 1) ≤ c i ∧ (c (i + 1)).relIndex (c i) = 3 := by
  intro k
  induction k with
  | zero =>
    intro L N hLN hk
    rw [pow_zero, relIndex_eq_one] at hk
    exact ⟨fun _ => N, rfl, le_antisymm hk hLN, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro L N hLN hk
    -- An element of order 3 in `N / L`.
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    set L' := L.addSubgroupOf N
    have hidx : L'.index = 3 ^ (k + 1) := hk
    have : L'.FiniteIndex := ⟨by rw [hidx]; positivity⟩
    have hcard : 3 ∣ Nat.card (N ⧸ L') := by
      rw [← index_eq_card, hidx, pow_succ]; exact dvd_mul_left 3 _
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 3 hcard
    induction x using QuotientAddGroup.induction_on with
    | H w =>
      have hw : (w : G) ∉ L := by
        intro h
        have : (w : N ⧸ L') = 0 := (QuotientAddGroup.eq_zero_iff _).2 (mem_addSubgroupOf.2 h)
        rw [this, addOrderOf_zero] at hx
        omega
      have h3 : (3 : ℤ) • (w : G) ∈ L := by
        have h := addOrderOf_nsmul_eq_zero (w : N ⧸ L')
        rw [hx, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
          mem_addSubgroupOf] at h
        have h' : ((3 : ℕ) : ℤ) • (w : G) ∈ L := by
          rw [natCast_zsmul]; simpa using h
        exact_mod_cast h'
      set M := L ⊔ zmultiples (w : G)
      have hLM : L ≤ M := le_sup_left
      have hMN : M ≤ N := sup_le hLN ((zmultiples_le_of_mem w.2))
      have hLM3 : L.relIndex M = 3 := relIndex_sup_zmultiples_eq_three hw h3
      have hMk : M.relIndex N = 3 ^ k := by
        have := relIndex_mul_relIndex L M N hLM hMN
        rw [hLM3, hk, pow_succ'] at this
        omega
      obtain ⟨c, hc0, hck, hc⟩ := ih hMN hMk
      refine ⟨fun i => if i ≤ k then c i else L, by simp [hc0], by simp, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i k with hik | hik
      · have := hc i hik
        simp only [show i + 1 ≤ k by omega, show i ≤ k by omega, ite_true]
        exact ⟨hLM.trans this.1, this.2⟩
      · have hik' : i = k := by omega
        subst hik'
        simp only [le_refl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false, hck]
        exact ⟨trivial, hLM, hLM3⟩

end Sandpile
