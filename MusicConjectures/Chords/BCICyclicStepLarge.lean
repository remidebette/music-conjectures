module

public import MusicConjectures.Chords.BCILargeBlock
public import MusicConjectures.Chords.BCICyclicStepSucc

/-!
# The cyclic step on `ℓ` blocks of `m` points, `ℓ + 3 ≤ m < 2 ℓ`

`blockStep_of_large : BlockStep ℓ m` for a prime `ℓ` and `ℓ + 3 ≤ m < 2 ℓ`, for instance 7 blocks of
12 points. Two permutations `u` and `w` of order `ℓ`, in one `ℓ`-subgroup of a group `H`, that both
send the block `i` to the block `i + 1`, and that each commute with an element of `H` that turns
every block in one cycle, are conjugate in `H`.

Let `K` be the group of the elements of `H` that keep each block. On each block, if `w ≠ u`, `K`
induces a group that contains the alternating group (`BCILargeBlock.lean`). If some element `≠ 1` of
`K` is the identity on some block, `exists_conj_eq_of_blockFacts` applies. If `K` is faithful on
each block, `u` and `w` both commute with the elements of `K` that are even on one block, so
`w u⁻¹` does, and it is the identity (`eq_of_faithful_of_large`).

The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, section 6.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

variable {ℓ m : ℕ}

/-- The facts on one block, for `ℓ + 3 ≤ m < 2 ℓ`. -/
theorem blockFacts_of_large (hℓ : ℓ.Prime) (h3 : ℓ + 3 ≤ m) (h2 : m < 2 * ℓ) : BlockFacts ℓ m where
  pow X _ hcard v k := pow_eq_one_of_card_lt hℓ (hcard ▸ h2)
  conj X _ G _ hcard v hvG hv x y hx hy := by
    classical
    have := Fintype.ofFinite X
    exact exists_not_commute_conj_of_large (by omega)
      (alternatingGroup_le_of_orderOf hℓ (by omega) (by omega) hvG hv) hx hy
  normal X _ G _ hcard v hvG hv N _ hN t ht := by
    classical
    have := Fintype.ofFinite X
    obtain ⟨n, hn, e⟩ := alternatingGroup_le_of_normal (by omega)
      (alternatingGroup_le_of_orderOf hℓ (by omega) (by omega) hvG hv) N hN
      (mem_alternatingGroup_of_pow_eq_one (hℓ.odd_of_ne_two (by omega)) (v := t.1)
        (congrArg Subtype.val ht))
    rwa [← Subtype.ext (show n.1 = t.1 from e)]

variable {Y : Type} [Finite Y] {H : Subgroup (Equiv.Perm Y)} {β : Y → ZMod ℓ}

/-- **If `K` is faithful on each block, `w = u`.** -/
theorem eq_of_faithful_of_large (hℓ : ℓ.Prime) (h3 : ℓ + 3 ≤ m) (h2 : m < 2 * ℓ)
    (hcard : ∀ i, Nat.card {x // β x = i} = m)
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u w z z' : Equiv.Perm Y}
    (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β) (hz' : z' ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y) (hzc' : ∀ x y, β x = β y → z'.SameCycle x y)
    (hzu : Commute u z) (hzw : Commute w z')
    (hF : ∀ k ∈ blockKer H β, ∀ i, (∀ x, β x = i → k x = x) → k = 1) : w = u := by
  classical
  have := Fintype.ofFinite Y
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hF0 := blockFacts_of_large hℓ h3 h2
  set φ := blockHom H β 0 with hφ
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun a ha =>
    Subtype.ext (hF a.1 a.2 0 (blockHom_eq_one_iff.1 ha))
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v : blockKer H β, v.1 = w * u⁻¹ :=
    ⟨⟨_, hPH (mul_mem hwP (inv_mem huP)), fun x => by
      rw [Equiv.Perm.mul_apply, hβw, shift_inv hβu, sub_add_cancel]⟩, rfl⟩
  have hvP : v.1 ∈ P := hv ▸ mul_mem hwP (inv_mem huP)
  have hv1 : v ≠ 1 := fun h => hne (by rw [h] at hv; exact (mul_inv_eq_one.1 hv.symm))
  have hvo : orderOf v = ℓ := orderOf_eq_prime (hinj (by
    rw [map_pow, map_one]; exact blockHom_pow_eq_one_of (hF0.pow _ (hcard 0)) hP hvP)) hv1
  have hφo : orderOf (φ v) = ℓ := (orderOf_injective φ hinj v).trans hvo
  have hwe : w = v.1 * u := by rw [hv, inv_mul_cancel_right]
  -- the elements of `K` in `P` are the powers of `v`
  have hQ : ∀ k : blockKer H β, k.1 ∈ P → k ∈ Subgroup.zpowers v := by
    set Q : Subgroup (blockKer H β) := P.comap (blockKer H β).subtype with hQdef
    have hQp : IsPGroup ℓ (Q.map φ) := by
      refine IsPGroup.map (fun g => ?_) φ
      obtain ⟨j, hj⟩ := hP ⟨g.1.1, g.2⟩
      exact ⟨j, Subtype.ext (Subtype.ext ((congrArg Subtype.val hj :)))⟩
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hQp
    have h4 : j < 2 := by
      by_contra h
      have h5 : ℓ ^ 2 ∣ m.factorial := (pow_dvd_pow ℓ (not_lt.1 h)).trans
        (hj ▸ (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, hcard]))
      exact absurd (hℓ.sq_dvd_factorial_iff.mp h5) (by omega)
    have h5 : Subgroup.zpowers v = Q := Subgroup.eq_of_le_of_card_ge
      ((Subgroup.zpowers_le).2 hvP) (by
        rw [Nat.card_zpowers, hvo, ← Subgroup.card_map_of_injective hinj, hj]
        exact (Nat.pow_le_pow_right hℓ.pos (by omega : j ≤ 1)).trans (pow_one ℓ).le)
    exact fun k hk => h5 ▸ hk
  -- `u` and `w` commute with `v`
  have huv : Commute u v.1 := by
    obtain ⟨i, hi⟩ := hQ ⟨_, conj_mem_blockKer (hPH huP) hβu v.2⟩
      (mul_mem (mul_mem huP hvP) (inv_mem huP))
    exact commute_of_conj_mem_zpowers hℓ ((Subgroup.orderOf_coe v).trans hvo) hu
      ⟨i, congrArg Subtype.val hi⟩
  have hwv : Commute w v.1 := by rw [hwe]; exact (Commute.refl _).mul_left huv
  -- each even permutation of the block 0 comes from an element of `K` that commutes with `t`
  have hA : ∀ (t ζ : Equiv.Perm Y) (hζ : ζ ∈ blockKer H β),
      (∀ x y, β x = β y → ζ.SameCycle x y) → Commute t ζ → Commute t v.1 →
      ∀ a ∈ alternatingGroup {x // β x = 0}, ∃ k : blockKer H β, φ k = a ∧ Commute t k.1 := by
    intro t ζ hζ hζc htζ htv a ha
    set L : Subgroup (blockKer H β) := Subgroup.closure {⟨ζ, hζ⟩, v} with hL
    have hvL : v ∈ L := Subgroup.subset_closure (by simp)
    have := isPretransitive_map (i := 0) (L := L) (z := ⟨ζ, hζ⟩)
      (Subgroup.subset_closure (by simp)) hζc
    obtain ⟨k, hk, e⟩ := alternatingGroup_le_of_orderOf (G := L.map φ) hℓ (by rw [hcard]; omega)
      (by rw [hcard]; omega) (Subgroup.mem_map_of_mem _ hvL) hφo ha
    refine ⟨k, e, ?_⟩
    have h5 : L.map (blockKer H β).subtype ≤ Subgroup.centralizer {t} := by
      rw [hL, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨x, rfl | rfl, rfl⟩
      · exact Subgroup.mem_centralizer_singleton_iff.2 htζ.symm.eq
      · exact Subgroup.mem_centralizer_singleton_iff.2 htv.symm.eq
    exact (Subgroup.mem_centralizer_singleton_iff.1 (h5 (Subgroup.mem_map_of_mem _ hk))).symm
  -- so `v` commutes with them on the block 0
  refine hv1 (hinj ((eq_one_of_commute_alternating (by rw [hcard]; omega) fun a ha => ?_).trans
    (map_one φ).symm))
  obtain ⟨k, hk, huk⟩ := hA u z hz hzc hzu huv a ha
  obtain ⟨k', hk', hwk⟩ := hA w z' hz' hzc' hzw hwv a ha
  obtain rfl : k = k' := hinj (hk.trans hk'.symm)
  have h4 : Commute v k := Subtype.ext (by
    have h5 : Commute v.1 k.1 := by rw [hv]; exact hwk.mul_left huk.inv_left
    exact h5.eq)
  exact hk ▸ h4.map φ

/-- **The step on `ℓ` blocks of `m` points**, `ℓ + 3 ≤ m < 2 ℓ`. -/
theorem blockStep_of_large (hℓ : ℓ.Prime) (h3 : ℓ + 3 ≤ m) (h2 : m < 2 * ℓ) : BlockStep ℓ m :=
  fun _ _ _ _ _ hcard hPH hP _ huP _ hwP hu hw hβu hβw _ hz _ hz' hzc hzc' hzu hzw =>
    exists_conj_eq_of_blockFacts hℓ hcard (blockFacts_of_large hℓ h3 h2) hPH hP huP hwP hu hw hβu
      hβw hz hzc
      (eq_of_faithful_of_large hℓ h3 h2 hcard hPH hP huP hwP hu hβu hβw hz hz' hzc hzc' hzu hzw)

end OrbitCover.Squarefree
