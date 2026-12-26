module

public import MusicConjectures.Chords.BCIDegreeSucc
public import TauCeti.GroupTheory.Perm.Jordan
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Transitive groups on `m` points with an element of prime order `ℓ`, `ℓ + 3 ≤ m < 2 ℓ`

Let `ℓ` be a prime and `ℓ + 3 ≤ m < 2 ℓ`, for instance `ℓ = 7` and `m = 12`, and let `G` be a
transitive group of permutations of `m` points with an element of order `ℓ`. Then `G` contains the
alternating group (`alternatingGroup_le_of_orderOf`): the element is one cycle of length `ℓ`, more
than half of the points, so `G` is primitive, and a theorem of Jordan applies (H. Wielandt, *Finite
Permutation Groups*, Academic Press, 1964, Theorem 13.9;
`TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`).

So a normal subgroup `≠ 1` of `G` contains the alternating group (`alternatingGroup_le_of_normal`),
and for `x, y ≠ 1` in `G` some conjugate of `y` does not commute with `x`
(`exists_not_commute_conj_of_large`). The proof on paper is in
`notes/problems/bci-cyclic-step-lean.md`, section 6.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- On `m < 2 ℓ` points, a permutation whose order is a power of `ℓ` has order `1` or `ℓ`. -/
theorem pow_eq_one_of_card_lt {X : Type*} [Finite X] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hcard : Nat.card X < 2 * ℓ) {v : Equiv.Perm X} {k : ℕ} (hv : v ^ ℓ ^ k = 1) : v ^ ℓ = 1 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 (orderOf_dvd_of_pow_eq_one hv)
  have h2 : j < 2 := by
    by_contra h
    have h1 : ℓ ^ 2 ∣ (Nat.card X).factorial :=
      ((pow_dvd_pow ℓ (not_lt.1 h)).trans (hj ▸ orderOf_dvd_natCard v)).trans
        (by rw [Nat.card_perm])
    exact absurd (hℓ.sq_dvd_factorial_iff.mp h1) (by omega)
  exact orderOf_dvd_iff_pow_eq_one.1 (hj ▸ (pow_dvd_pow ℓ (by omega : j ≤ 1)).trans (by simp))

section Large

variable {X : Type*} [Fintype X] [DecidableEq X] {ℓ : ℕ}

/-- Only the identity commutes with the alternating group of four points or more. -/
theorem eq_one_of_commute_alternating (h4 : 4 ≤ Nat.card X) {x : Equiv.Perm X}
    (h : ∀ a ∈ alternatingGroup X, Commute x a) : x = 1 := by
  rw [Nat.card_eq_fintype_card] at h4
  by_contra hx
  obtain ⟨p, hp⟩ := exists_moved hx
  -- two more points
  have h1 : (({p, x p} : Finset X)ᶜ).card ≥ 2 := by
    have := Finset.card_le_two (a := p) (b := x p)
    rw [Finset.card_compl]
    omega
  obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.1 h1
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hq hr
  -- the 3-cycle on `x p`, `q`, `r` fixes `p` and moves `x p`
  have h2 : Equiv.swap (x p) q * Equiv.swap (x p) r ∈ alternatingGroup X := by
    rw [mem_alternatingGroup, map_mul, sign_swap (Ne.symm hq.2), sign_swap (Ne.symm hr.2)]
    decide
  have h3 := congrArg (fun f : Equiv.Perm X => f p) (h _ h2).eq
  simp only [Equiv.Perm.mul_apply] at h3
  rw [Equiv.swap_apply_of_ne_of_ne hp.symm (Ne.symm hr.1),
    Equiv.swap_apply_of_ne_of_ne hp.symm (Ne.symm hq.1), Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hr.2 (Ne.symm hqr)] at h3
  exact hr.2 h3.symm

variable {G : Subgroup (Equiv.Perm X)}

/-- **Such a group is primitive.** For this, `m < 2 ℓ` is enough. -/
theorem isPreprimitive_of_orderOf {X : Type*} [Finite X] {ℓ : ℕ} {G : Subgroup (Equiv.Perm X)}
    [MulAction.IsPretransitive G X] (hℓ : ℓ.Prime)
    (h2 : Nat.card X < 2 * ℓ) {a : Equiv.Perm X} (haG : a ∈ G) (ha : orderOf a = ℓ) :
    MulAction.IsPreprimitive G X := by
  -- the cycle has more than half of the points, and `⟨a⟩` is primitive on them
  obtain ⟨y, hy⟩ := exists_moved (v := a) (by
    rintro rfl; rw [orderOf_one] at ha; exact hℓ.one_lt.ne ha)
  set Z := Subgroup.zpowers a with hZ
  have hZG : Z ≤ G := Subgroup.zpowers_le.2 haG
  have hc : Nat.card (MulAction.orbit Z y) = ℓ := by
    have h1 : Nat.card (MulAction.orbit Z y) ∣ ℓ := by
      have h2 := Subgroup.index_dvd_card (MulAction.stabilizer Z y)
      rwa [MulAction.index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_zpowers, ha] at h2
    refine ((Nat.dvd_prime hℓ).1 h1).resolve_left fun h2 => hy ?_
    rw [Nat.card_eq_one_iff_unique] at h2
    exact congrArg Subtype.val (h2.1.elim
      ⟨a y, ⟨⟨a, Subgroup.mem_zpowers a⟩, rfl⟩⟩ ⟨y, MulAction.mem_orbit_self y⟩)
  have hO : MulAction.IsPreprimitive Z (MulAction.orbit Z y) :=
    MulAction.IsPreprimitive.of_prime_card (hc ▸ hℓ)
  let f : MulAction.orbit Z y →ₑ[Subgroup.inclusion hZG] X :=
    { toFun := Subtype.val
      map_smul' := fun _ _ => rfl }
  refine MulAction.IsPreprimitive.of_card_lt (f := f) ?_
  change Nat.card X < 2 * (Set.range (Subtype.val : MulAction.orbit Z y → X)).ncard
  rwa [Subtype.range_coe, ← Nat.card_coe_set_eq, hc]

/-- **Such a group contains the alternating group.** -/
theorem alternatingGroup_le_of_orderOf [MulAction.IsPretransitive G X] (hℓ : ℓ.Prime)
    (h3 : ℓ + 3 ≤ Nat.card X) (h2 : Nat.card X < 2 * ℓ) {a : Equiv.Perm X} (haG : a ∈ G)
    (ha : orderOf a = ℓ) : alternatingGroup X ≤ G := by
  have hF : Nat.card X = Fintype.card X := Nat.card_eq_fintype_card
  have hcyc : a.IsCycle := isCycle_of_prime_order' (ha ▸ hℓ) (by omega)
  have hs : a.supportFinset.card = ℓ := by rw [← hcyc.orderOf, ha]
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
    (isPreprimitive_of_orderOf hℓ h2 haG ha) hℓ h3 hcyc hs haG

/-- **A normal subgroup `≠ 1` contains the alternating group.** -/
theorem alternatingGroup_le_of_normal (h5 : 5 ≤ Nat.card X) (hA : alternatingGroup X ≤ G)
    (N : Subgroup G) [hN : N.Normal] (hN1 : N ≠ ⊥) : alternatingGroup X ≤ N.map G.subtype := by
  have : IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup h5
  obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hN1
  have hx1' : x.1 ≠ 1 := fun h => hx1 (Subtype.ext (Subtype.ext h))
  -- a commutator of `x` with an even permutation
  obtain ⟨a, ha, hxa⟩ : ∃ a ∈ alternatingGroup X, ¬ Commute x.1 a := by
    by_contra! h
    exact hx1' (eq_one_of_commute_alternating (by omega) h)
  let M : Subgroup (alternatingGroup X) := (N.map G.subtype).subgroupOf (alternatingGroup X)
  have hM : M.Normal := ⟨by
    rintro b ⟨n, hn, hb⟩ g
    exact ⟨⟨g.1, hA g.2⟩ * n * ⟨g.1, hA g.2⟩⁻¹, hN.conj_mem n hn _, by
      simpa using hb⟩⟩
  have hM1 : M ≠ ⊥ := fun h => by
    have h1 : x.1 * a * x.1⁻¹ * a⁻¹ ∈ alternatingGroup X := by
      rw [mem_alternatingGroup] at ha ⊢
      simp [ha]
    have h2 : (⟨_, h1⟩ : alternatingGroup X) ∈ M := by
      refine ⟨x * (⟨a, hA ha⟩ * x⁻¹ * ⟨a, hA ha⟩⁻¹),
        N.mul_mem hx (hN.conj_mem _ (N.inv_mem hx) _), ?_⟩
      simp [mul_assoc]
    rw [h, Subgroup.mem_bot] at h2
    have h3 := congrArg Subtype.val h2
    exact hxa (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h3))
  have hMt : M = ⊤ := hM.eq_bot_or_eq_top.resolve_left hM1
  intro b hb
  have : (⟨b, hb⟩ : alternatingGroup X) ∈ M := hMt ▸ Subgroup.mem_top _
  exact this

/-- **Two elements `≠ 1` do not commute up to conjugation.** -/
theorem exists_not_commute_conj_of_large (h5 : 5 ≤ Nat.card X) (hA : alternatingGroup X ≤ G)
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) : ∃ g : G, ¬ Commute x (g * y * g⁻¹) := by
  by_contra! hcon
  refine hx (Subtype.ext (eq_one_of_commute_alternating (by omega) fun a ha => ?_))
  have hN : Subgroup.normalClosure ({y} : Set G) ≠ ⊥ := fun h => hy (by
    have : y ∈ Subgroup.normalClosure ({y} : Set G) := Subgroup.subset_normalClosure rfl
    rwa [h, Subgroup.mem_bot] at this)
  have h1 : Subgroup.normalClosure ({y} : Set G) ≤ Subgroup.centralizer {x} := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro z hz
    obtain ⟨_, rfl, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    obtain ⟨g, rfl⟩ := isConj_iff.1 hc
    exact Subgroup.mem_centralizer_singleton_iff.2 (hcon g).symm.eq
  obtain ⟨n, hn, rfl⟩ := alternatingGroup_le_of_normal h5 hA _ hN ha
  exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 (h1 hn)).symm

/-- An element of odd order is an even permutation. -/
theorem mem_alternatingGroup_of_pow_eq_one {v : Equiv.Perm X}
    (hℓ : Odd ℓ) (hv : v ^ ℓ = 1) : v ∈ alternatingGroup X := by
  rw [mem_alternatingGroup]
  refine (Int.units_eq_one_or (sign v)).resolve_right fun h => ?_
  have h1 := congrArg sign hv
  rw [map_pow, h, map_one, hℓ.neg_one_pow] at h1
  exact absurd h1 (by decide)

end Large

end OrbitCover.Squarefree
