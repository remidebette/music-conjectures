module

public import MusicConjectures.Chords.BCISimpleGroups
public import MusicConjectures.Chords.BCISymplecticSylow
public import TauCeti.GroupTheory.GroupAction.TwoTransitive.FixingSubgroup
public import Mathlib.GroupTheory.Sylow

/-!
# The stabilisers in a normal subgroup of a 2-transitive group

Let `S` be a normal subgroup of a 2-transitive group `G`, and `L` the stabiliser of a point `x` in
`S`. The orbits of `L` on the other points have the same number of points `m`, and `m` divides
`n - 1`, where `n` is the number of points (W. Burnside; `Subgroup.ncard_orbit_fixingSubgroup_eq` in
Tau Ceti).

This is the first step of the argument on the groups of Lie type of
`notes/problems/bci-lie-type-argument.md`. What it gives there is on the `p`-subgroups of `L`.

* `MulAction.card_orbit_stabilizer_dvd`: the common number of points of the orbits divides `n - 1`.
* `Sylow.not_dvd_card_orbit`: if a Sylow `p`-subgroup of `L` has an orbit with `p ^ k` points at
  most, `p ^ (k + 1)` does not divide the number of points of the orbit of `L`. As the other orbits
  of `L` have the same number of points, the Sylow subgroup has an orbit with at most `p ^ k` points
  in each of them (`IsPGroup.exists_index_stabilizer`).
* `OrbitCover.Squarefree.simplePrimeOnce_of_forall_equalOrbits`: from a group `Γ` with quotient `T`
  to the statement for `T`, keeping only that the orbits have the same number of points
  (`OrbitCover.Squarefree.simplePrimeOnce_of_forall_normal` keeps the 2-transitive group too).
-/

@[expose] public section

/-- If the orbits of the stabiliser of `x` on the other points have the same number of points, this
number divides the number of the other points. -/
theorem MulAction.card_orbit_stabilizer_dvd {G X : Type*} [Group G] [MulAction G X] [Finite X]
    {x y : X}
    (h : ∀ z, z ≠ x → Nat.card (orbit (stabilizer G x) y) = Nat.card (orbit (stabilizer G x) z)) :
    Nat.card (orbit (stabilizer G x) y) ∣ Nat.card X - 1 := by
  classical
  have := Fintype.ofFinite (Quotient (orbitRel (stabilizer G x) X))
  rw [Nat.card_congr (selfEquivSigmaOrbits (stabilizer G x) X), Nat.card_sigma,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Quotient.mk'' x))]
  have h3 : (Quotient.mk'' x : Quotient (orbitRel (stabilizer G x) X)).out = x := by
    have h4 : (Quotient.mk'' x : Quotient (orbitRel (stabilizer G x) X)).out ∈
        orbit (stabilizer G x) x :=
      orbitRel_apply.1 (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' x)))
    obtain ⟨g, hg⟩ := h4
    exact hg.symm.trans g.2
  have h4 : orbit (stabilizer G x) x = {x} := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩; exact g.2
    · rintro rfl; exact mem_orbit_self _
  rw [h3, h4, Nat.card_unique (α := ({x} : Set X)), Nat.add_sub_cancel_left]
  refine Finset.dvd_sum fun o ho => ?_
  have ho' : o.out ≠ x := fun hx => Finset.ne_of_mem_erase ho
    ((Quotient.out_eq' o).symm.trans (congrArg Quotient.mk'' hx))
  exact (h _ ho').dvd

/-- If the index of the stabiliser of a point in a Sylow `p`-subgroup divides `p ^ k`, then
`p ^ (k + 1)` does not divide the number of points of its orbit under the group. -/
theorem Sylow.not_dvd_card_orbit {p : ℕ} [Fact p.Prime] {L : Type*} [Group L] [Finite L]
    (P : Sylow p L) {Y : Type*} [MulAction L Y] {k : ℕ} {y : Y}
    (h : (MulAction.stabilizer P y).index ∣ p ^ k) :
    ¬ p ^ (k + 1) ∣ Nat.card (MulAction.orbit L y) := by
  intro h1
  rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h
  -- the stabiliser of `y` in `P`, as a subgroup of the stabiliser in `L`
  have h2 : Nat.card (MulAction.stabilizer P y) ∣ Nat.card (MulAction.stabilizer L y) :=
    Subgroup.card_dvd_of_injective
      ((P.1.subtype.comp (MulAction.stabilizer P y).subtype).codRestrict _ fun g => g.2)
      fun a b hab => Subtype.ext (Subtype.ext
        (congrArg (fun g : MulAction.stabilizer L y => (g : L)) hab))
  have h3 : Nat.card (MulAction.orbit P y) * Nat.card (MulAction.stabilizer P y) = Nat.card P := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup P y)
  have h4 : Nat.card (MulAction.orbit L y) * Nat.card (MulAction.stabilizer L y) = Nat.card L := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup L y)
  have h5 : p * Nat.card P ∣ Nat.card L := by
    rw [← h3, ← h4, ← mul_assoc]
    refine mul_dvd_mul (dvd_trans ?_ h1) h2
    rw [pow_succ']
    exact mul_dvd_mul_left p h
  have h6 : Nat.card L = Nat.card P * P.1.index := (Subgroup.card_mul_index _).symm
  rw [h6, mul_comm p] at h5
  exact P.not_dvd_index (Nat.dvd_of_mul_dvd_mul_left Nat.card_pos h5)

namespace OrbitCover.Squarefree

/-- **From a group `Γ` with quotient `T` to the statement for `T`, inside `G`.** Let `Γ` act on `n`
points, transitively, through a normal subgroup of a 2-transitive group `G` of permutations, with
the kernel of `Γ → T`: for each point `x` the orbits of the stabiliser of `x` on the other points
have the same number of points. Suppose that then `Γ` fixes a point, or there is a prime divisor of
`n` that divides the order of `G` once only. Then the statement holds for `T`. -/
theorem simplePrimeOnce_of_forall_normal {Γ : Type*} [Group Γ] {T : Type} [Group T]
    [Nontrivial T] (τ : Γ →* T) (hτ : Function.Surjective τ) {n : ℕ}
    (H : ∀ {X : Type} [Finite X] [Nonempty X] [MulAction Γ X] [MulAction.IsPretransitive Γ X]
      (G : Subgroup (Equiv.Perm X)) (φ : Γ →* G), (∀ (g : Γ) (x : X), g • x = φ g • x) →
      φ.ker = τ.ker → φ.range.Normal → MulAction.IsMultiplyPretransitive G X 2 →
      Nat.card X = n → (∀ x y z : X, y ≠ x → z ≠ x →
        Nat.card (MulAction.orbit (MulAction.stabilizer Γ x) y) =
          Nat.card (MulAction.orbit (MulAction.stabilizer Γ x) z)) →
      (∃ x : X, MulAction.stabilizer Γ x = ⊤) ∨
        ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ Nat.card G) :
    SimplePrimeOnce T n := by
  intro X _ _ G S hG ⟨c, hc, h⟩ hS hcent ⟨e⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  let φ : Γ →* S := e.symm.toMonoidHom.comp τ
  have hφ : Function.Surjective φ := e.symm.surjective.comp hτ
  let : MulAction Γ X := MulAction.compHom X φ
  have hsmul : ∀ (g : Γ) (x : X), g • x = φ g • x := fun _ _ => rfl
  have hSbot : S ≠ ⊥ := fun h0 => by
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have := (Subgroup.eq_bot_iff_forall S).1 h0 _ (e.symm t).2
    exact ht ((map_eq_one_iff _ e.symm.injective).1 (Subtype.ext this))
  have hSX : MulAction.IsPretransitive S X := by
    have : MulAction.IsPreprimitive G X := MulAction.isPreprimitive_of_is_two_pretransitive hG
    exact MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot S hSbot
  have : MulAction.IsPretransitive Γ X := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S x y
    obtain ⟨g, rfl⟩ := hφ s
    exact ⟨g, hs⟩
  have hone : Nontrivial X := by
    by_contra h0
    have := not_nontrivial_iff_subsingleton.1 h0
    refine hSbot ((Subgroup.eq_bot_iff_forall S).2 fun s _ => ?_)
    exact Subtype.ext (Equiv.ext fun y => Subsingleton.elim _ _)
  -- the orbits of the stabilisers in `Γ` and in `S` are the same
  have horb : ∀ x y : X, MulAction.orbit (MulAction.stabilizer Γ x) y =
      MulAction.orbit (fixingSubgroup S {x}) y := by
    intro x y
    ext z
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨⟨φ g, (mem_fixingSubgroup_iff S).2 fun w hw => by
        rw [Set.mem_singleton_iff.1 hw]; exact hg⟩, rfl⟩
    · rintro ⟨⟨s, hs⟩, rfl⟩
      obtain ⟨g, rfl⟩ := hφ s
      exact ⟨⟨g, (mem_fixingSubgroup_iff S).1 hs x (Set.mem_singleton x)⟩, rfl⟩
  have hrange : (S.subtype.comp φ).range = S := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hφ, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  have hker : (S.subtype.comp φ).ker = τ.ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact (map_eq_one_iff _ S.subtype_injective).trans (map_eq_one_iff _ e.symm.injective)
  rcases H G (S.subtype.comp φ) (fun _ _ => rfl) hker (Eq.mpr (congrArg Subgroup.Normal hrange) hS)
      hG h.card_eq fun x y z hy hz => by
    rw [horb, horb, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact S.ncard_orbit_fixingSubgroup_eq (Set.finite_singleton x) (Set.ncard_singleton x) hy hz
    with ⟨x, hx⟩ | hr
  swap
  · exact .inr hr
  exfalso
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ x y
  exact hy (hg.symm.trans (hx ▸ Subgroup.mem_top g : g ∈ MulAction.stabilizer Γ x))

/-- **From a group `Γ` with quotient `T` to the statement for `T`, with equal orbits.** Suppose that
`Γ` fixes a point each time it acts on `n` points, transitively, so that for each point `x` the
orbits of the stabiliser of `x` on the other points have the same number of points. Then the
statement holds for `T`. -/
theorem simplePrimeOnce_of_forall_equalOrbits {Γ : Type*} [Group Γ] {T : Type} [Group T]
    [Nontrivial T] (τ : Γ →* T) (hτ : Function.Surjective τ) {n : ℕ}
    (H : ∀ {X : Type} [Finite X] [Nonempty X] [MulAction Γ X] [MulAction.IsPretransitive Γ X],
      Nat.card X = n → (∀ x y z : X, y ≠ x → z ≠ x →
        Nat.card (MulAction.orbit (MulAction.stabilizer Γ x) y) =
          Nat.card (MulAction.orbit (MulAction.stabilizer Γ x) z)) →
      ∃ x : X, MulAction.stabilizer Γ x = ⊤) :
    SimplePrimeOnce T n :=
  simplePrimeOnce_of_forall_normal τ hτ fun _ _ _ _ _ _ hn hor => .inl (H hn hor)

end OrbitCover.Squarefree
