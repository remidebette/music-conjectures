module

public import MusicConjectures.Chords.BCISylowAutomorphism
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Automorphisms of prime order that preserve `B`

Let `G` be a finite group with a Tits system and root groups, such that `B` contains no normal
subgroup but `1`. An automorphism of `G` of prime order `r` that preserves `B` is trivial, if `r` is
larger than the number of simple reflections and than the orders of the simple root groups
(`TauCeti.TitsSystem.RootGroups.mulAut_eq_one`).

The automorphism permutes the minimal parabolic subgroups that contain `B`, fewer than `r`, so it
preserves each of them. If it preserves a chamber `g B`, it permutes the other chambers of each of
its panels, fewer than `r` again, so it preserves them. So it preserves all the chambers.
-/

@[expose] public section

/-- A map whose `r`-th iterate fixes `x`, `r` a prime, fixes `x` if it preserves a set of fewer than
`r` elements that contains `x`. -/
theorem Function.IsPeriodicPt.isFixedPt_of_ncard_lt {α : Type*} {f : α → α} {r : ℕ} (hr : r.Prime)
    {x : α} (hx : Function.IsPeriodicPt f r x) {s : Set α} (hs : s.Finite) (hf : Set.MapsTo f s s)
    (hxs : x ∈ s) (hc : s.ncard < r) : Function.IsFixedPt f x := by
  rcases (Nat.dvd_prime hr).1 hx.minimalPeriod_dvd with h | h
  · exact Function.minimalPeriod_eq_one_iff_isFixedPt.1 h
  · have h1 := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
    rw [h] at h1
    have h2 := Set.ncard_le_ncard_of_injOn (fun k => f^[k] x) (s := Set.Iio r) (t := s)
      (fun k _ => hf.iterate k hxs) h1 hs
    rw [← Nat.card_coe_set_eq (Set.Iio r), Nat.card_eq_fintype_card, Fintype.card_Iio,
      Nat.card_Iio] at h2
    omega

namespace TauCeti.TitsSystem.RootGroups

private theorem ncard_range_le {α β : Type*} [Finite α] (f : α → β) :
    (Set.range f).ncard ≤ Nat.card α :=
  (Nat.card_coe_set_eq _).ge.trans (Finite.card_range_le f)

variable {G : Type*} [Group G] {T : TitsSystem G} {p q : ℕ} (R : T.RootGroups p q)

include R in
/-- **An automorphism of prime order `r` that preserves `B` is trivial**, if `r` is larger than the
number of simple reflections and than the orders of the simple root groups, and `B` contains no
normal subgroup but `1`. -/
theorem mulAut_eq_one [Finite G] (hcore : T.subgroupB.normalCore = ⊥) {r : ℕ} (hr : r.Prime)
    (hT : Nat.card T.simple < r) [Finite T.simple] (hX : ∀ i, Nat.card (R.X i) < r) {φ : MulAut G}
    (hφ : φ ^ r = 1) (hφB : ∀ x ∈ T.subgroupB, φ x ∈ T.subgroupB) : φ = 1 := by
  have hBmap : T.subgroupB.map φ.toMonoidHom = T.subgroupB := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.2 hφB) ?_
    rw [Subgroup.card_map_of_injective φ.injective]
  have hB : ∀ x, φ x ∈ T.subgroupB ↔ x ∈ T.subgroupB := fun x => by
    refine ⟨fun h => ?_, hφB x⟩
    rw [← hBmap] at h
    obtain ⟨y, hy, hyx⟩ := h
    exact φ.injective hyx ▸ hy
  -- `φ` preserves the minimal parabolic subgroups
  let F : Subgroup G → Subgroup G := fun H => H.map φ.toMonoidHom
  have hF : ∀ (k : ℕ) (H : Subgroup G), F^[k] H = H.map (φ ^ k).toMonoidHom := by
    intro k
    induction k with
    | zero => intro H; exact H.map_id.symm
    | succ k ih =>
      intro H
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact Subgroup.map_map _ _ _
  have hFle : ∀ {H K : Subgroup G}, F H ≤ F K ↔ H ≤ K := fun {H K} =>
    Subgroup.map_le_map_iff_of_injective φ.injective
  have hFP : ∀ i, ∃ j, F (T.standardParabolic {i}) = T.standardParabolic {j} := by
    intro i
    have h1 : T.subgroupB ≤ F (T.standardParabolic {i}) :=
      hBmap.ge.trans (Subgroup.map_mono (T.subgroupB_le_standardParabolic _))
    have h2 := T.standardParabolic_eq_of_subgroupB_le h1
    set J := {s : T.simple | T.bruhatCell (s : T.WeylGroup) ⊆ F (T.standardParabolic {i})}
    obtain ⟨j, hj⟩ : J.Nonempty := by
      by_contra hJ
      rw [Set.not_nonempty_iff_eq_empty.1 hJ, T.standardParabolic_empty] at h2
      have h3 : T.standardParabolic {i} ≤ T.standardParabolic ∅ := by
        rw [T.standardParabolic_empty, ← hFle]
        exact h2.ge.trans hBmap.ge
      exact ((T.standardParabolic_le_standardParabolic_iff _ _).1 h3) rfl
    refine ⟨j, le_antisymm ?_ ((T.standardParabolic_monotone
      (Set.singleton_subset_iff.2 hj)).trans h2.le)⟩
    -- the inverse image of `P_j` is `P_i`
    have h3 : T.subgroupB ≤ (T.standardParabolic {j}).comap φ.toMonoidHom := fun x hx =>
      T.subgroupB_le_standardParabolic _ (hφB x hx)
    have h4 := T.standardParabolic_eq_of_subgroupB_le h3
    set J' := {s : T.simple | T.bruhatCell (s : T.WeylGroup) ⊆
      (T.standardParabolic {j}).comap φ.toMonoidHom}
    have h5 : J' ⊆ {i} := by
      rw [← T.standardParabolic_le_standardParabolic_iff, h4, ← hFle]
      exact (Subgroup.map_comap_le _ _).trans ((T.standardParabolic_monotone
        (Set.singleton_subset_iff.2 hj)).trans h2.le)
    rcases Set.subset_singleton_iff_eq.1 h5 with h6 | h6
    · exfalso
      rw [h6, T.standardParabolic_empty] at h4
      have h7 : T.standardParabolic {j} ≤ T.standardParabolic ∅ := by
        rw [T.standardParabolic_empty]
        refine le_trans ?_ hBmap.le
        exact (Subgroup.map_comap_eq_self_of_surjective φ.surjective _).ge.trans
          (Subgroup.map_mono h4.ge)
      exact ((T.standardParabolic_le_standardParabolic_iff _ _).1 h7) rfl
    · rw [h6] at h4
      exact Subgroup.map_le_iff_le_comap.2 h4.le
  have hP : ∀ i, ∀ x ∈ T.standardParabolic {i}, φ x ∈ T.standardParabolic {i} := by
    intro i
    have h1 : F (T.standardParabolic {i}) = T.standardParabolic {i} := by
      refine Function.IsPeriodicPt.isFixedPt_of_ncard_lt hr (f := F) ?_
        (Set.finite_range fun i => T.standardParabolic {i}) ?_ ⟨i, rfl⟩ ?_
      · change F^[r] _ = _
        rw [hF, hφ]
        exact Subgroup.map_id _
      · rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hFP i
        exact ⟨j, hj.symm⟩
      · exact (ncard_range_le _).trans_lt hT
    exact fun x hx => h1 ▸ Subgroup.mem_map_of_mem _ hx
  -- `φ` permutes the chambers, the cosets of `B`
  let f : G ⧸ T.subgroupB → G ⧸ T.subgroupB := Quotient.map' φ fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact hφB _ h
  have hfmk (x : G) : f (x : G ⧸ T.subgroupB) = (φ x : G) := rfl
  have hfk : ∀ (k : ℕ) (x : G), f^[k] (x : G ⧸ T.subgroupB) = ((φ ^ k) x : G) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply', ih, hfmk, pow_succ']; rfl
  have hper (x : G) : Function.IsPeriodicPt f r (x : G ⧸ T.subgroupB) := by
    change f^[r] _ = _
    rw [hfk, hφ]
    rfl
  have hstep : ∀ i, ∀ g : G, f g = (g : G ⧸ T.subgroupB) → ∀ x ∈ T.standardParabolic {i},
      f (g * x : G) = ((g * x : G) : G ⧸ T.subgroupB) := by
    intro i g hg x hx
    obtain ⟨n, hn⟩ := exists_rep (T := T) (i : T.WeylGroup)
    have hgB : g⁻¹ * φ g ∈ T.subgroupB := QuotientGroup.eq.1 hg.symm
    rcases mem_standardParabolic_singleton hx with h | h
    · have h1 : ((g * x : G) : G ⧸ T.subgroupB) = g := (QuotientGroup.eq.2 (by simpa)).symm
      rw [h1, hg]
    have key : ∀ y ∈ T.bruhatCell (i : T.WeylGroup), ∃ z : R.X i,
        ((g * z * n : G) : G ⧸ T.subgroupB) = (g * y : G) := by
      intro y hy
      obtain ⟨z, hz, b, hb, rfl⟩ := R.exists_of_mem_bruhatCell_simple hn hy
      exact ⟨⟨z, hz⟩, QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)⟩
    obtain ⟨z, hz⟩ := key x h
    rw [← hz]
    refine Function.IsPeriodicPt.isFixedPt_of_ncard_lt hr (hper _)
      (Set.finite_range fun z : R.X i => ((g * z * n : G) : G ⧸ T.subgroupB)) ?_ ⟨z, rfl⟩
      ((ncard_range_le _).trans_lt (hX i))
    rintro _ ⟨z, rfl⟩
    have hzn : (z : G) * n ∈ T.bruhatCell (i : T.WeylGroup) := by
      simpa using mul_mem_bruhatCell (R.X_le i z.2) (mem_bruhatCell_of_mk hn) (one_mem _)
    have h1 : g⁻¹ * φ g * φ (z * n) ∈ T.bruhatCell (i : T.WeylGroup) := by
      refine (mem_standardParabolic_singleton (mul_mem (T.subgroupB_le_standardParabolic _ hgB)
        (hP i _ (T.bruhatCell_subset_standardParabolic rfl hzn)))).resolve_left fun h => ?_
      rw [Subgroup.mul_mem_cancel_left _ hgB, hB] at h
      have h2 := T.eq_of_mem_bruhatCell_of_mem (T.bruhatCell_one.ge h) hzn
      have h3 := T.coxeterSystem.length_simple i
      rw [T.coxeterSystem_simple, ← h2, T.coxeterSystem.length_one] at h3
      omega
    obtain ⟨z', hz'⟩ := key _ h1
    refine ⟨z', hz'.trans ?_⟩
    change _ = ((φ (g * z * n) : G) : G ⧸ T.subgroupB)
    congr 1
    simp [mul_assoc]
  have hall : ∀ g : G, f g = (g : G ⧸ T.subgroupB) := by
    have h1 : T.standardParabolic Set.univ ≤
        { carrier := {x | ∀ g : G, f g = (g : G ⧸ T.subgroupB) →
            f (g * x : G) = ((g * x : G) : G ⧸ T.subgroupB)}
          one_mem' := fun g hg => by simpa using hg
          mul_mem' := fun {x y} hx hy g hg => by
            rw [← mul_assoc]; exact hy _ (hx g hg)
          inv_mem' := fun {x} hx g hg => by
            have : ∀ k : ℕ, ∀ g : G, f g = (g : G ⧸ T.subgroupB) →
                f (g * x ^ k : G) = ((g * x ^ k : G) : G ⧸ T.subgroupB) := by
              intro k
              induction k with
              | zero => intro g hg; simpa using hg
              | succ k ih => intro g hg; rw [pow_succ, ← mul_assoc]; exact hx _ (ih g hg)
            have h2 := this (orderOf x - 1) g hg
            rwa [← inv_eq_of_mul_eq_one_right (a := x) (b := x ^ (orderOf x - 1)) (by
              rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x),
                pow_orderOf_eq_one])] at h2 } := by
      refine (T.standardParabolic_le_iff _ _).2 ⟨fun x hx g hg => ?_, fun i _ x hx g hg =>
        hstep i g hg x (T.bruhatCell_subset_standardParabolic rfl hx)⟩
      have h1 : ((g * x : G) : G ⧸ T.subgroupB) = g := (QuotientGroup.eq.2 (by simpa)).symm
      rw [h1, hg]
    intro g
    have h2 := h1 (T.standardParabolic_univ ▸ Subgroup.mem_top g) 1
      (by rw [hfmk, map_one])
    simpa using h2
  -- so `x⁻¹ φ(x)` is in all the conjugates of `B`
  ext x
  have h1 : x⁻¹ * φ x ∈ T.subgroupB.normalCore := by
    intro g
    have h2 := QuotientGroup.eq.1 (hall (x * g⁻¹)).symm
    have h3 := QuotientGroup.eq.1 (hall g⁻¹)
    have := mul_mem h2 h3
    simpa [mul_assoc] using this
  rw [hcore, Subgroup.mem_bot, inv_mul_eq_one] at h1
  exact h1.symm

end TauCeti.TitsSystem.RootGroups
