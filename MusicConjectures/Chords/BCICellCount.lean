module

public import MusicConjectures.Chords.BCIRootGroups

/-!
# The number of elements of the cells of a finite group with root groups

In a finite group with a Tits system `(B, N)` and root groups `X i` (`TitsSystem.RootGroups`), the
cell of `s_i w` has `|X i|` times as many elements as that of `w`, if `s_i w` is longer than `w`
(`RootGroups.card_bruhatCell_simple_mul`). This gives the order of the group, one cell at a time.
If a cell has `|B|²` elements, then `B` contains no normal subgroup but `1`
(`normalCore_subgroupB_eq_bot`).

R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, American Mathematical
Society, 2016, chapter 9.
-/

@[expose] public section

open scoped Pointwise

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] {T : TitsSystem G}

namespace RootGroups

/-- The cell of `s_i w` has `|X i|` times as many elements as that of `w`, if `s_i w` is longer. -/
theorem card_bruhatCell_simple_mul {p q : ℕ} (R : T.RootGroups p q) {i : T.simple}
    {w : T.WeylGroup}
    (h : T.coxeterSystem.length w < T.coxeterSystem.length ((i : T.WeylGroup) * w)) :
    Nat.card (T.bruhatCell ((i : T.WeylGroup) * w)) =
      Nat.card (R.X i) * Nat.card (T.bruhatCell w) := by
  obtain ⟨n, hn⟩ := exists_rep (T := T) (i : T.WeylGroup)
  have hn' : ((n⁻¹ : T.subgroupN) : T.WeylGroup) = i := by
    rw [QuotientGroup.mk_inv, hn, T.inv_simple i.2]
  have hcell := T.bruhatCell_mul_eq_of_wordLength_le i.2 (w := w) (by
    rw [← T.coxeterSystem_length, ← T.coxeterSystem_length]; exact h.le)
  let f : R.X i × T.bruhatCell w → T.bruhatCell ((i : T.WeylGroup) * w) := fun z =>
    ⟨z.1 * n * z.2, hcell ▸ Set.mul_mem_mul (by
      simpa using mul_mem_bruhatCell (R.X_le i z.1.2) (mem_bruhatCell_of_mk hn) (one_mem _)) z.2.2⟩
  rw [← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨x, hx⟩, g, hg⟩ ⟨⟨x', hx'⟩, g', hg'⟩ e
    have e : x * n * g = x' * n * g' := congrArg Subtype.val e
    have hy : x'⁻¹ * x ∈ R.X i := mul_mem (inv_mem hx') hx
    have e1 : ((n⁻¹ : T.subgroupN) : G) * (x'⁻¹ * x) * ((n⁻¹ : T.subgroupN) : G)⁻¹ * g = g' := by
      rw [Subgroup.coe_inv, inv_inv, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc x, e]
      group
    have h1 : x'⁻¹ * x = 1 := by
      by_contra h1
      have h2 : g' ∈ T.bruhatCell ((i : T.WeylGroup) * w) :=
        e1 ▸ hcell ▸ Set.mul_mem_mul (R.simple_conj_mem_bruhatCell hn' hy h1) hg
      have h3 := T.eq_of_mem_bruhatCell_of_mem hg' h2
      exact h.ne (congrArg _ h3)
    obtain rfl := inv_mul_eq_one.1 h1
    obtain rfl := mul_left_cancel e
    rfl
  · rintro ⟨g, hg⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.1 (hcell.symm ▸ hg)
    obtain ⟨x, hx, b, hb, rfl⟩ := R.exists_of_mem_bruhatCell_simple hn hu
    refine ⟨⟨⟨x, hx⟩, b * v, ?_⟩, Subtype.ext (by simp [f, mul_assoc])⟩
    simpa using mul_mem_bruhatCell hb hv (one_mem _)

end RootGroups

/-- The order of the group is the sum of the numbers of elements of the cells. -/
theorem card_eq_sum_bruhatCell [Finite G] [Fintype T.WeylGroup] :
    Nat.card G = ∑ w : T.WeylGroup, Nat.card (T.bruhatCell w) := by
  classical
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun z : Σ w : T.WeylGroup, T.bruhatCell w => (z.2 : G)) ⟨?_, fun g => ?_⟩)).symm
  · rintro ⟨w, g, hg⟩ ⟨v, g', hg'⟩ (rfl : g = g')
    obtain rfl := T.eq_of_mem_bruhatCell_of_mem hg hg'
    rfl
  · obtain ⟨w, hw, -⟩ := T.existsUnique_mem_bruhatCell g
    exact ⟨⟨w, g, hw⟩, rfl⟩

/-- If a cell has `|B|²` elements, `B` contains no normal subgroup but `1`. -/
theorem normalCore_subgroupB_eq_bot [Finite G] {w : T.WeylGroup}
    (h : Nat.card (T.bruhatCell w) = Nat.card T.subgroupB * Nat.card T.subgroupB) :
    T.subgroupB.normalCore = ⊥ := by
  obtain ⟨n, hn⟩ := RootGroups.exists_rep (T := T) w
  let f : T.subgroupB × T.subgroupB → T.bruhatCell w := fun z =>
    ⟨z.1 * n * z.2, RootGroups.mul_mem_bruhatCell z.1.2 (RootGroups.mem_bruhatCell_of_mk hn) z.2.2⟩
  have hf : Function.Surjective f := fun ⟨g, hg⟩ => by
    obtain ⟨b, hb, c, hc, rfl⟩ := RootGroups.exists_of_mem_bruhatCell hn hg
    exact ⟨⟨⟨b, hb⟩, ⟨c, hc⟩⟩, rfl⟩
  have hinj : Function.Injective f :=
    ((Nat.bijective_iff_surjective_and_card f).2 ⟨hf, by rw [Nat.card_prod, h]⟩).1
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have hxB := Subgroup.normalCore_le _ hx
  have hc : (n : G)⁻¹ * x⁻¹ * n ∈ T.subgroupB := Subgroup.normalCore_le _ (by
    simpa using T.subgroupB.normalCore_normal.conj_mem _ (inv_mem hx) (n : G)⁻¹)
  have := @hinj (⟨x, hxB⟩, ⟨_, hc⟩) (1, 1) (Subtype.ext (by simp [f, mul_assoc]))
  exact congrArg (fun z : T.subgroupB × T.subgroupB => (z.1 : G)) this

end TauCeti.TitsSystem
