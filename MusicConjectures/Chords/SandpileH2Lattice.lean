module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.IntervalCases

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
-/

@[expose] public section

namespace Sandpile

open AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- **One step up.** If `w ∉ L` and `3 w ∈ L`, then `L` has index 3 in `L + ℤ w`. -/
theorem relIndex_sup_zmultiples_eq_three {L : AddSubgroup G} {w : G} (hw : w ∉ L)
    (h3 : (3 : ℤ) • w ∈ L) : L.relIndex (L ⊔ zmultiples w) = 3 := by
  set M := L ⊔ zmultiples w
  have hmem (c : ℤ) : c • w ∈ L ↔ (3 : ℤ) ∣ c := by
    constructor
    · intro hc
      have hr : (c % 3) • w ∈ L := by
        have : (c % 3) • w = c • w - (c / 3) • ((3 : ℤ) • w) := by
          rw [smul_smul, ← sub_smul]; congr 1; omega
        rw [this]; exact L.sub_mem hc (L.zsmul_mem h3 _)
      have h0 : 0 ≤ c % 3 := Int.emod_nonneg c (by norm_num)
      have h2 : c % 3 < 3 := Int.emod_lt_of_pos c (by norm_num)
      interval_cases hcr : c % 3
      · exact Int.dvd_of_emod_eq_zero hcr
      · exact absurd (by simpa using hr) hw
      · refine absurd ?_ hw
        have : w = (3 : ℤ) • w - (2 : ℤ) • w := by rw [← sub_smul]; norm_num
        rw [this]; exact L.sub_mem h3 hr
    · rintro ⟨d, rfl⟩
      rw [mul_comm, ← smul_smul]
      exact L.zsmul_mem h3 d
  have hwM : w ∈ M := mem_sup_right (mem_zmultiples w)
  let f : ℤ →+ M ⧸ L.addSubgroupOf M :=
    (QuotientAddGroup.mk' _).comp (zmultiplesHom M ⟨w, hwM⟩)
  have hf : Function.Surjective f := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H m =>
      obtain ⟨y, hy, z, hz, hyz⟩ := mem_sup.1 m.2
      obtain ⟨c, rfl⟩ := mem_zmultiples_iff.1 hz
      refine ⟨c, ?_⟩
      change ((QuotientAddGroup.mk' _) (c • (⟨w, hwM⟩ : M)) : M ⧸ L.addSubgroupOf M) = _
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, mem_addSubgroupOf]
      have : (↑(-(c • (⟨w, hwM⟩ : M)) + m) : G) = y := by
        simp only [coe_add, coe_neg, coe_zsmul]
        rw [← hyz, add_comm y, neg_add_cancel_left]
      rw [this]; exact hy
  have hker : f.ker = zmultiples ((3 : ℕ) : ℤ) := by
    ext c
    rw [AddMonoidHom.mem_ker, Int.mem_zmultiples_iff]
    change ((QuotientAddGroup.mk' _) (c • (⟨w, hwM⟩ : M)) : M ⧸ L.addSubgroupOf M) = 0 ↔ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_addSubgroupOf, coe_zsmul]
    exact_mod_cast hmem c
  rw [relIndex, index_eq_card,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv, hker,
    Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 3).toEquiv, Nat.card_zmod]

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
