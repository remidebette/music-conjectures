module

public import MusicConjectures.Chords.BCISylowAutomorphism
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Automorphisms of prime order that preserve `B`

Let `G` be a finite group with a Tits system and root groups, and `S` its quotient by the largest
normal subgroup in `B`. An automorphism of `S` of prime order `r` that preserves the image of `B` is
trivial, if `r` is larger than the number of simple reflections and than the orders of the simple
root groups (`TauCeti.TitsSystem.RootGroups.mulAut_eq_one_of_surjective`).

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
/-- **An automorphism of prime order `r` of a quotient of `G` that preserves the image of `B` is
trivial**, if `r` is larger than the number of simple reflections and than the orders of the simple
root groups, and the kernel of the quotient is the largest normal subgroup in `B`. -/
theorem mulAut_eq_one_of_surjective [Finite G] {S : Type*} [Group S] {π : G →* S}
    (hπ : Function.Surjective π) (hker : π.ker = T.subgroupB.normalCore) {r : ℕ} (hr : r.Prime)
    (hT : Nat.card T.simple < r) [Finite T.simple] (hX : ∀ i, Nat.card (R.X i) < r) {φ : MulAut S}
    (hφ : φ ^ r = 1) (hφB : ∀ x ∈ T.subgroupB, φ (π x) ∈ T.subgroupB.map π) : φ = 1 := by
  have : Finite S := Finite.of_surjective π hπ
  set B := T.subgroupB.map π with hBdef
  have hkerB : π.ker ≤ T.subgroupB := hker.trans_le (Subgroup.normalCore_le _)
  have hcomap : ∀ {H : Subgroup G}, T.subgroupB ≤ H → (H.map π).comap π = H := fun h =>
    Subgroup.comap_map_eq_self (hkerB.trans h)
  have hmem : ∀ {H : Subgroup G}, T.subgroupB ≤ H → ∀ x, π x ∈ H.map π ↔ x ∈ H := fun h x => by
    rw [← Subgroup.mem_comap, hcomap h]
  have hBmap : B.map φ.toMonoidHom = B := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hφB x hx
    · exact (Subgroup.card_map_of_injective (K := B) φ.injective).ge
  have hB : ∀ x, φ x ∈ B ↔ x ∈ B := fun x => by
    refine ⟨fun h => ?_, fun h => hBmap ▸ Subgroup.mem_map_of_mem φ.toMonoidHom h⟩
    rw [← hBmap] at h
    obtain ⟨y, hy, hyx⟩ := h
    exact φ.injective hyx ▸ hy
  -- `φ` preserves the images of the minimal parabolic subgroups
  let P : T.simple → Subgroup S := fun i => (T.standardParabolic {i}).map π
  have hBP (J) : T.subgroupB ≤ T.standardParabolic J := T.subgroupB_le_standardParabolic J
  have hPB (i) : ¬ P i ≤ B := fun h => by
    have h1 : T.standardParabolic {i} ≤ T.standardParabolic ∅ := by
      rw [T.standardParabolic_empty]
      intro x hx
      exact (hmem le_rfl x).1 (h (Subgroup.mem_map_of_mem _ hx))
    exact ((T.standardParabolic_le_standardParabolic_iff _ _).1 h1) rfl
  -- a subgroup that contains `B` strictly contains one of them
  have hexists : ∀ H : Subgroup S, B ≤ H → ¬ H ≤ B → ∃ j, P j ≤ H := by
    intro H h1 h2
    have h3 : T.subgroupB ≤ H.comap π := Subgroup.map_le_iff_le_comap.1 h1
    have h4 := T.standardParabolic_eq_of_subgroupB_le h3
    set J := {s : T.simple | T.bruhatCell (s : T.WeylGroup) ⊆ H.comap π}
    obtain ⟨j, hj⟩ : J.Nonempty := by
      by_contra hJ
      rw [Set.not_nonempty_iff_eq_empty.1 hJ, T.standardParabolic_empty] at h4
      refine h2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := hπ x
      exact Subgroup.mem_map_of_mem _ (h4.ge hx)
    exact ⟨j, Subgroup.map_le_iff_le_comap.2 ((T.standardParabolic_monotone
      (Set.singleton_subset_iff.2 hj)).trans h4.le)⟩
  have hPinj : ∀ {i j}, P i ≤ P j → i = j := fun {i j} h => by
    have h1 : T.standardParabolic {i} ≤ T.standardParabolic {j} := fun x hx =>
      (hmem (hBP _) x).1 (h (Subgroup.mem_map_of_mem _ hx))
    exact Set.singleton_subset_singleton.1 ((T.standardParabolic_le_standardParabolic_iff _ _).1 h1)
  let F : Subgroup S → Subgroup S := fun H => H.map φ.toMonoidHom
  have hF : ∀ (k : ℕ) (H : Subgroup S), F^[k] H = H.map (φ ^ k).toMonoidHom := by
    intro k
    induction k with
    | zero => intro H; exact H.map_id.symm
    | succ k ih =>
      intro H
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact Subgroup.map_map _ _ _
  have hFle : ∀ {H K : Subgroup S}, F H ≤ F K ↔ H ≤ K := fun {H K} =>
    Subgroup.map_le_map_iff_of_injective φ.injective
  have hBPi (i) : B ≤ P i := Subgroup.map_mono (hBP _)
  have hFP : ∀ i, ∃ j, F (P i) = P j := by
    intro i
    obtain ⟨j, hj⟩ := hexists (F (P i)) (hBmap.ge.trans (Subgroup.map_mono (hBPi i)))
      fun h => hPB i (hFle.1 (h.trans hBmap.ge))
    refine ⟨j, le_antisymm ?_ hj⟩
    have h1 : F ((P j).comap φ.toMonoidHom) = P j :=
      Subgroup.map_comap_eq_self_of_surjective φ.surjective _
    obtain ⟨l, hl⟩ := hexists ((P j).comap φ.toMonoidHom)
      (fun x hx => hBPi j ((hB x).2 hx))
      fun h => hPB j (h1.ge.trans ((Subgroup.map_mono h).trans hBmap.le))
    have h2 : P l ≤ P i := hl.trans (hFle.1 (h1.trans_le hj))
    rw [hPinj h2] at hl
    exact Subgroup.map_le_iff_le_comap.2 hl
  have hP : ∀ i, ∀ x ∈ P i, φ x ∈ P i := by
    intro i
    have h1 : F (P i) = P i := by
      refine Function.IsPeriodicPt.isFixedPt_of_ncard_lt hr (f := F) ?_
        (Set.finite_range P) ?_ ⟨i, rfl⟩ ?_
      · change F^[r] _ = _
        rw [hF, hφ]
        exact Subgroup.map_id _
      · rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hFP i
        exact ⟨j, hj.symm⟩
      · exact (ncard_range_le _).trans_lt hT
    exact fun x hx => h1 ▸ Subgroup.mem_map_of_mem _ hx
  -- `φ` permutes the chambers, the cosets of the image of `B`
  let f : S ⧸ B → S ⧸ B := Quotient.map' φ fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact (hB _).2 h
  have hfmk (x : S) : f (x : S ⧸ B) = (φ x : S) := rfl
  have hfk : ∀ (k : ℕ) (x : S), f^[k] (x : S ⧸ B) = ((φ ^ k) x : S) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply', ih, hfmk, pow_succ']; rfl
  have hper (x : S) : Function.IsPeriodicPt f r (x : S ⧸ B) := by
    change f^[r] _ = _
    rw [hfk, hφ]
    rfl
  have hmkB : ∀ (g : S) {x : S}, x ∈ B → ((g * x : S) : S ⧸ B) = g := fun g x hx =>
    (QuotientGroup.eq.2 (by simpa)).symm
  have hstep : ∀ i, ∀ g : S, f g = (g : S ⧸ B) → ∀ x ∈ T.standardParabolic {i},
      f (g * π x : S) = ((g * π x : S) : S ⧸ B) := by
    intro i g hg x hx
    obtain ⟨n, hn⟩ := exists_rep (T := T) (i : T.WeylGroup)
    have hgB : g⁻¹ * φ g ∈ B := QuotientGroup.eq.1 hg.symm
    rcases mem_standardParabolic_singleton hx with h | h
    · rw [hmkB g (Subgroup.mem_map_of_mem _ h), hg]
    have key : ∀ y ∈ T.bruhatCell (i : T.WeylGroup), ∃ z : R.X i,
        ((g * π (z * n) : S) : S ⧸ B) = (g * π y : S) := by
      intro y hy
      obtain ⟨z, hz, b, hb, rfl⟩ := R.exists_of_mem_bruhatCell_simple hn hy
      refine ⟨⟨z, hz⟩, ?_⟩
      rw [map_mul π (z * n) b, ← mul_assoc, hmkB _ (Subgroup.mem_map_of_mem _ hb)]
    obtain ⟨z, hz⟩ := key x h
    rw [← hz]
    refine Function.IsPeriodicPt.isFixedPt_of_ncard_lt hr (hper _)
      (Set.finite_range fun z : R.X i => ((g * π (z * n) : S) : S ⧸ B)) ?_ ⟨z, rfl⟩
      ((ncard_range_le _).trans_lt (hX i))
    rintro _ ⟨z, rfl⟩
    have hzn : (z : G) * n ∈ T.bruhatCell (i : T.WeylGroup) := by
      simpa using mul_mem_bruhatCell (R.X_le i z.2) (mem_bruhatCell_of_mk hn) (one_mem _)
    obtain ⟨y, hy, hyx⟩ : g⁻¹ * φ g * φ (π (z * n)) ∈ P i :=
      mul_mem (hBPi i hgB) (hP i _ (Subgroup.mem_map_of_mem _
        (T.bruhatCell_subset_standardParabolic rfl hzn)))
    have h1 : y ∈ T.bruhatCell (i : T.WeylGroup) := by
      refine (mem_standardParabolic_singleton hy).resolve_left fun h => ?_
      have h := Subgroup.mem_map_of_mem π h
      rw [hyx, Subgroup.mul_mem_cancel_left _ hgB, hB, hmem le_rfl] at h
      have h2 := T.eq_of_mem_bruhatCell_of_mem (T.bruhatCell_one.ge h) hzn
      have h3 := T.coxeterSystem.length_simple i
      rw [T.coxeterSystem_simple, ← h2, T.coxeterSystem.length_one] at h3
      omega
    obtain ⟨z', hz'⟩ := key _ h1
    refine ⟨z', hz'.trans ?_⟩
    rw [hyx]
    change _ = ((φ (g * π (z * n)) : S) : S ⧸ B)
    congr 1
    simp [mul_assoc]
  have hall : ∀ g : S, f g = (g : S ⧸ B) := by
    have h1 : T.standardParabolic Set.univ ≤
        { carrier := {x | ∀ g : S, f g = (g : S ⧸ B) →
            f (g * π x : S) = ((g * π x : S) : S ⧸ B)}
          one_mem' := fun g hg => by simpa using hg
          mul_mem' := fun {x y} hx hy g hg => by
            rw [map_mul, ← mul_assoc]; exact hy _ (hx g hg)
          inv_mem' := fun {x} hx g hg => by
            have : ∀ k : ℕ, ∀ g : S, f g = (g : S ⧸ B) →
                f (g * π (x ^ k) : S) = ((g * π (x ^ k) : S) : S ⧸ B) := by
              intro k
              induction k with
              | zero => intro g hg; simpa using hg
              | succ k ih =>
                intro g hg
                rw [pow_succ, map_mul, ← mul_assoc]
                exact hx _ (ih g hg)
            have h2 := this (orderOf x - 1) g hg
            rwa [← inv_eq_of_mul_eq_one_right (a := x) (b := x ^ (orderOf x - 1)) (by
              rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x),
                pow_orderOf_eq_one])] at h2 } := by
      refine (T.standardParabolic_le_iff _ _).2 ⟨fun x hx g hg => ?_, fun i _ x hx g hg =>
        hstep i g hg x (T.bruhatCell_subset_standardParabolic rfl hx)⟩
      rw [hmkB g (Subgroup.mem_map_of_mem _ hx), hg]
    intro g
    obtain ⟨g, rfl⟩ := hπ g
    have h2 := h1 (T.standardParabolic_univ ▸ Subgroup.mem_top g) 1
      (by rw [hfmk, map_one])
    simpa using h2
  -- so `x⁻¹ φ(x)` is in all the conjugates of the image of `B`
  ext x
  obtain ⟨y, hy⟩ := hπ (x⁻¹ * φ x)
  have h1 : y ∈ T.subgroupB.normalCore := by
    intro g
    have h2 := QuotientGroup.eq.1 (hall (x * (π g)⁻¹)).symm
    have h3 := QuotientGroup.eq.1 (hall (π g)⁻¹)
    refine (hmem le_rfl _).1 ?_
    rw [map_mul, map_mul, map_inv, hy]
    change _ ∈ B
    convert mul_mem h2 h3 using 1
    rw [map_mul]
    group
  rw [← hker, MonoidHom.mem_ker, hy, inv_mul_eq_one] at h1
  exact h1.symm

end TauCeti.TitsSystem.RootGroups
