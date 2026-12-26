module

public import MusicConjectures.Chords.BCIDegreeAddTwo
public import MusicConjectures.Chords.BCICyclicStepSucc

/-!
# The cyclic step on `ℓ` blocks of `ℓ + 2` points

`blockStep_addTwo : BlockStep ℓ (ℓ + 2)` for an odd prime `ℓ` such that neither `ℓ + 1` nor `ℓ + 2`
is a power of a prime, for instance 13 blocks of 15 points. Two permutations `u` and `w` of order
`ℓ`, in one `ℓ`-subgroup of a group `H`, that both send the block `i` to the block `i + 1`, and that
each commute with an element of `H` that turns every block in one cycle, are conjugate in `H`.

Let `K` be the group of the elements of `H` that keep each block. If some element `≠ 1` of `K` is
the identity on some block, `exists_conj_eq_of_blockFacts` applies, with the facts of
`BCIDegreeAddTwo.lean`. If `K` is faithful on each block, `w = u` (`eq_of_faithful_of_addTwo`):
otherwise `v = w u⁻¹` commutes with `u` and `w`, and two elements `n` and `n'` that normalise `⟨v⟩`
and do not commute with `v`, the first commuting with `u` and the second with `w`, give a
contradiction (`commute_of_normalizers`).

The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, section 8.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- **The computation of the faithful case.** Let `v` have prime order. Let `n` and `n'` normalise
`⟨v⟩`, `u` commute with `n`, `w = v u` commute with `n'` and with the commutator of `n` and `n'`.
Then `n` or `n'` commutes with `v`. -/
theorem commute_of_normalizers {G : Type*} [Group G] {ℓ : ℕ} (hℓ : ℓ.Prime)
    {u v w n n' : G} (hv : orderOf v = ℓ) (hw : w = v * u) (hun : Commute u n)
    (hwn' : Commute w n') (hn : n⁻¹ * v * n ∈ Subgroup.zpowers v)
    (hkv : Commute (n⁻¹ * n' * n * n'⁻¹) v) (hkw : Commute w (n⁻¹ * n' * n * n'⁻¹)) :
    Commute n v ∨ Commute n' v := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set s := n⁻¹ * v * n * v⁻¹ with hs
  set k := n⁻¹ * n' * n * n'⁻¹ with hk
  have hsv : s ∈ Subgroup.zpowers v := mul_mem hn (inv_mem (Subgroup.mem_zpowers v))
  obtain ⟨i, hi⟩ := id hsv
  change v ^ i = s at hi
  by_cases hs1 : s = 1
  · left
    rw [hs, mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul] at hs1
    exact hs1.symm
  right
  -- `w n w⁻¹ = n s`
  have h1 : w * n * w⁻¹ = n * s := by
    have h2 : w * n * w⁻¹ = v * (u * n * u⁻¹) * v⁻¹ := by rw [hw]; group
    rw [h2, hun.eq, mul_inv_cancel_right, hs]
    group
  have h2 : n' * n * n'⁻¹ = n * k := by rw [hk]; group
  have hks : Commute k s := by rw [← hi]; exact hkv.zpow_right i
  -- conjugate by `w`
  have h3 : n' * (n * s) * n'⁻¹ = n * s * k := by
    have h4 := congrArg (MulAut.conj w) h2
    simp only [map_mul, map_inv, MulAut.conj_apply] at h4
    rwa [h1, hwn'.eq, mul_inv_cancel_right, hkw.eq, mul_inv_cancel_right] at h4
  have h4 : n * k * (n' * s * n'⁻¹) = n * k * s := by
    have h5 : n * k * (n' * s * n'⁻¹) = n' * (n * s) * n'⁻¹ := by rw [← h2]; group
    rw [h5, h3, mul_assoc, ← hks.eq, ← mul_assoc]
  have h5 : Commute n' s := mul_inv_eq_iff_eq_mul.1 (mul_left_cancel h4)
  -- `s` generates `⟨v⟩`
  have hso : orderOf s = ℓ := orderOf_eq_prime (by
    rw [← hi, ← zpow_natCast, zpow_comm, zpow_natCast, ← hv, pow_orderOf_eq_one, one_zpow]) hs1
  have hfin : Finite (Subgroup.zpowers v) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers, hv]; exact hℓ.ne_zero)
  have h6 : Subgroup.zpowers s = Subgroup.zpowers v := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.2 hsv) (by rw [Nat.card_zpowers, Nat.card_zpowers, hso, hv])
  obtain ⟨j, hj⟩ : v ∈ Subgroup.zpowers s := h6 ▸ Subgroup.mem_zpowers v
  rw [← hj]
  exact h5.zpow_right j

variable {ℓ m : ℕ}

/-- The facts on one block, for `m = ℓ + 2`. -/
theorem blockFacts_addTwo (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (h1 : HasTwoPrimes (ℓ + 1))
    (h2 : HasTwoPrimes (ℓ + 2)) : BlockFacts ℓ (ℓ + 2) where
  pow _ _ hcard _ _ := pow_eq_one_of_card_lt hℓ (by omega)
  conj _ _ _ _ hcard _ hvG hv _ _ hx hy :=
    exists_not_commute_conj_of_add_two hℓ h3 hcard h2 hvG hv hx hy
  normal _ _ _ _ hcard _ _ _ N _ hN t ht := mem_of_normal_of_add_two hℓ h3 hcard h1 h2 N hN t ht

variable {Y : Type} [Finite Y] {H : Subgroup (Equiv.Perm Y)} {β : Y → ZMod ℓ}

/-- On `ℓ` blocks of fewer than `2 ℓ` points, if `K` is faithful on the block 0, `u` commutes with
`w u⁻¹`. -/
theorem commute_div_of_faithful (hℓ : ℓ.Prime) (h2 : m < 2 * ℓ)
    (hcard : Nat.card {x // β x = 0} = m)
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u : Equiv.Perm Y}
    (huP : u ∈ P) (hu : u ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hinj : Function.Injective (blockHom H β 0)) {v : blockKer H β} (hvP : v.1 ∈ P)
    (hvo : orderOf v = ℓ) : Commute u v.1 := by
  set φ := blockHom H β 0 with hφ
  set Q : Subgroup (blockKer H β) := P.comap (blockKer H β).subtype with hQdef
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hQp : IsPGroup ℓ (Q.map φ) := by
    refine IsPGroup.map (fun g => ?_) φ
    obtain ⟨j, hj⟩ := hP ⟨g.1.1, g.2⟩
    exact ⟨j, Subtype.ext (Subtype.ext ((congrArg Subtype.val hj :)))⟩
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hQp
  have h4 : j < 2 := by
    by_contra h
    exact not_sq_dvd_card_of_card_lt hℓ (hcard ▸ h2) (Q.map φ)
      (hj ▸ pow_dvd_pow ℓ (not_lt.1 h))
  have h5 : Subgroup.zpowers v = Q := Subgroup.eq_of_le_of_card_ge
    ((Subgroup.zpowers_le).2 hvP) (by
      rw [Nat.card_zpowers, hvo, ← Subgroup.card_map_of_injective hinj, hj]
      exact (Nat.pow_le_pow_right hℓ.pos (by omega : j ≤ 1)).trans (pow_one ℓ).le)
  obtain ⟨i, hi⟩ : (⟨_, conj_mem_blockKer (hPH huP) hβu v.2⟩ : blockKer H β) ∈
      Subgroup.zpowers v := h5 ▸ mul_mem (mul_mem huP hvP) (inv_mem huP)
  exact commute_of_conj_mem_zpowers hℓ ((Subgroup.orderOf_coe v).trans hvo) hu
    ⟨i, congrArg Subtype.val hi⟩

/-- **If `K` is faithful on each block, `w = u`.** -/
theorem eq_of_faithful_of_addTwo (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (h1 : HasTwoPrimes (ℓ + 1))
    (h2 : HasTwoPrimes (ℓ + 2)) (hcard : ∀ i, Nat.card {x // β x = i} = ℓ + 2)
    {P : Subgroup (Equiv.Perm Y)} (hPH : P ≤ H) (hP : IsPGroup ℓ P) {u w z z' : Equiv.Perm Y}
    (huP : u ∈ P) (hwP : w ∈ P) (hu : u ^ ℓ = 1) (hβu : ∀ x, β (u x) = β x + 1)
    (hβw : ∀ x, β (w x) = β x + 1) (hz : z ∈ blockKer H β) (hz' : z' ∈ blockKer H β)
    (hzc : ∀ x y, β x = β y → z.SameCycle x y) (hzc' : ∀ x y, β x = β y → z'.SameCycle x y)
    (hzu : Commute u z) (hzw : Commute w z')
    (hF : ∀ k ∈ blockKer H β, ∀ i, (∀ x, β x = i → k x = x) → k = 1) : w = u := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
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
    rw [map_pow, map_one]
    exact blockHom_pow_eq_one_of (fun _ _ => pow_eq_one_of_card_lt hℓ (by rw [hcard]; omega))
      hP hvP)) hv1
  have hφo : orderOf (φ v) = ℓ := (orderOf_injective φ hinj v).trans hvo
  have hvo' : orderOf v.1 = ℓ := (Subgroup.orderOf_coe v).trans hvo
  have hwe : w = v.1 * u := by rw [hv, inv_mul_cancel_right]
  have huv : Commute u v.1 :=
    commute_div_of_faithful hℓ (by omega) (hcard 0) hPH hP huP hu hβu hinj hvP hvo
  have hwv : Commute w v.1 := by rw [hwe]; exact (Commute.refl _).mul_left huv
  -- an element that normalises `⟨v⟩` and does not commute with `v`
  have hM : ∀ (t ζ : Equiv.Perm Y) (hζ : ζ ∈ blockKer H β),
      (∀ x y, β x = β y → ζ.SameCycle x y) → Commute t ζ → Commute t v.1 →
      ∃ n : blockKer H β, n * v * n⁻¹ ∈ Subgroup.zpowers v ∧ ¬ Commute n v ∧ Commute t n.1 := by
    intro t ζ hζ hζc ht1 ht2
    set L : Subgroup (blockKer H β) := Subgroup.closure {⟨ζ, hζ⟩, v} with hL
    have hvL : v ∈ L := Subgroup.subset_closure (by simp)
    have := isPretransitive_map (i := 0) (L := L) (z := ⟨ζ, hζ⟩)
      (Subgroup.subset_closure (by simp)) hζc
    obtain ⟨_, ⟨n, hn, rfl⟩, ⟨i, hi⟩, h4⟩ := exists_normalizes_not_commute_of_add_two
      (G := L.map φ) hℓ h3 (hcard 0) h1 h2 (Subgroup.mem_map_of_mem _ hvL) hφo
    refine ⟨n, ⟨i, hinj ((map_zpow φ v i).trans (hi.trans (by simp [hφ])))⟩,
      fun h => h4 (h.map φ), ?_⟩
    have h5 : L.map (blockKer H β).subtype ≤ Subgroup.centralizer {t} := by
      rw [hL, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨x, rfl | rfl, rfl⟩
      · exact Subgroup.mem_centralizer_singleton_iff.2 ht1.symm.eq
      · exact Subgroup.mem_centralizer_singleton_iff.2 ht2.symm.eq
    exact (Subgroup.mem_centralizer_singleton_iff.1 (h5 (Subgroup.mem_map_of_mem _ hn))).symm
  obtain ⟨n, hnn, hnv, hun⟩ := hM u z hz hzc hzu huv
  obtain ⟨n', hnn', hnv', hwn'⟩ := hM w z' hz' hzc' hzw hwv
  -- `w` commutes with the elements of `K` that commute with `v`
  have hC : ∀ k : blockKer H β, Commute k v → Commute w k.1 := by
    intro k hk
    obtain ⟨i, hi⟩ := sq_mem_zpowers_of_commute hℓ h3 (hcard 0) hφo (hk.map φ)
    have hsq : Commute w (k.1 ^ 2) := by
      have h4 : v ^ i = k ^ 2 := hinj (by rw [map_zpow, map_pow]; exact hi)
      rw [← Subgroup.coe_pow, ← h4]
      exact hwv.zpow_right i
    have hpow : Commute w (k.1 ^ ℓ) := by
      by_cases hk1 : k ^ ℓ = 1
      · rw [← Subgroup.coe_pow, hk1]
        exact Commute.one_right w
      obtain ⟨k₁, hk₁⟩ : ∃ k₁ : blockKer H β, k₁.1 = w * k.1 * w⁻¹ :=
        ⟨⟨_, conj_mem_blockKer (hPH hwP) hβw k.2⟩, rfl⟩
      have h4 : Commute k₁ v := by
        refine Subtype.ext ?_
        change k₁.1 * v.1 = v.1 * k₁.1
        have h5 : Commute (w * k.1 * w⁻¹) v.1 :=
          (hwv.mul_left (show Commute k.1 v.1 from congrArg Subtype.val hk.eq)).mul_left
            hwv.inv_left
        rw [hk₁]
        exact h5.eq
      have h6 : k₁.1 ^ ℓ = w * k.1 ^ ℓ * w⁻¹ := by rw [hk₁, conj_pow]
      have h7 : k₁ ^ ℓ ≠ 1 := fun h => hk1 (Subtype.ext (by
        have h8 := congrArg Subtype.val h
        rw [Subgroup.coe_pow, h6] at h8
        exact conj_eq_one_iff.1 h8))
      have h8 : k₁ ^ ℓ = k ^ ℓ := hinj (by
        rw [map_pow, map_pow]
        exact pow_eq_pow_of_commute hℓ h3 (hcard 0) hφo (h4.map φ) (hk.map φ)
          (fun h => h7 (hinj (by rw [map_pow, map_one]; exact h)))
          (fun h => hk1 (hinj (by rw [map_pow, map_one]; exact h))))
      exact mul_inv_eq_iff_eq_mul.1 (h6.symm.trans (congrArg Subtype.val h8))
    obtain ⟨t, ht⟩ := hℓ.odd_of_ne_two (by omega)
    have h4 : k.1 = k.1 ^ ℓ * ((k.1 ^ 2) ^ t)⁻¹ := by
      rw [← pow_mul, eq_mul_inv_iff_mul_eq, ← pow_succ']
      exact congrArg (k.1 ^ ·) ht.symm
    rw [h4]
    exact hpow.mul_right (hsq.pow_right t).inv_right
  have hkv : Commute (n⁻¹ * n' * n * n'⁻¹) v := by
    have h4 := commute_commutator (g := n⁻¹) (m := n')
      (by simpa using inv_conj_mem_zpowers hnn) hnn'
    simpa using h4
  have h4 := commute_of_normalizers hℓ hvo' hwe hun hwn'
    (by
      obtain ⟨i, hi⟩ := inv_conj_mem_zpowers hnn
      exact ⟨i, congrArg Subtype.val hi⟩)
    (show Commute (n⁻¹ * n' * n * n'⁻¹).1 v.1 from congrArg Subtype.val hkv.eq) (hC _ hkv)
  rcases h4 with h4 | h4
  · exact hnv (Subtype.ext h4.eq)
  · exact hnv' (Subtype.ext h4.eq)

/-- **The step on `ℓ` blocks of `ℓ + 2` points**, `ℓ + 1` and `ℓ + 2` not powers of a prime. -/
theorem blockStep_addTwo (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (h1 : HasTwoPrimes (ℓ + 1))
    (h2 : HasTwoPrimes (ℓ + 2)) : BlockStep ℓ (ℓ + 2) :=
  fun _ _ _ _ _ hcard hPH hP _ huP _ hwP hu hw hβu hβw _ hz _ hz' hzc hzc' hzu hzw =>
    exists_conj_eq_of_blockFacts hℓ hcard (blockFacts_addTwo hℓ h3 h1 h2) hPH hP huP hwP hu hw hβu
      hβw hz hzc
      (eq_of_faithful_of_addTwo hℓ h3 h1 h2 hcard hPH hP huP hwP hu hβu hβw hz hz' hzc hzc' hzu
        hzw)

end OrbitCover.Squarefree
