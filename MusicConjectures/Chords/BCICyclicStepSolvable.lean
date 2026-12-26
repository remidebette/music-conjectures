module

public import KnownResults.GroupTheory.GroupAction.SolvableRegularCyclic
public import MusicConjectures.Chords.BCITwelveMul
public import TauCeti.GroupTheory.Perm.Blocks

/-!
# The cyclic step for solvable groups

`stepIn_of_isSolvable`: the statement of `CyclicStep N` (`BCICyclicStep.lean`) holds for every
**solvable** group of permutations, on any number `N` of points, with no hypothesis.

*Proof.* By induction on `N`. Take a smallest partition that the group `H` keeps, with more than one
point in each part. The group that `H` induces on one part `B` is primitive and solvable, and a
power of the cycle `c` moves the `d` points of `B` in one cycle. So `d` is a prime or 4
(`MulAction.IsPreprimitive.natCard_prime_or_eq_four`). The partition is made of the orbits of
`c ^ M`, and of `c' ^ M`, with `M d = N` (`exists_prime_or_four_blocks`). Let `ℓ` be the largest
prime of `N`.
* If `ℓ` divides `d`, the step is made inside one part after the other, with `CyclicStep d`, `d` a
  prime or 4.
* If not, `ℓ` divides `M`. The step for the solvable group that `H` induces on the `M` parts, and a
  conjugation in `H`, give a common partition in parts of `ℓ d` points. The step is then made inside
  one of them after the other, with `CyclicStep (ℓ d)`: either `d < ℓ`, or `ℓ d = 12`
  (`cyclicStep_twelve`).

Solvability is used twice: for the size `d`, and because it passes to the group induced on the
parts. Paper proof: `notes/problems/bci-4m-dihedral-step.md`, section 10 (a), Proposition G.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm MulAction
open scoped Pointwise

variable {X : Type} [Finite X] {N : ℕ} {H : Subgroup (Equiv.Perm X)} {c c' : Equiv.Perm X}

/-- **The smallest blocks of a solvable group.** A solvable group `H` with two full cycles `c` and
`c'` on `N > 1` points keeps the partition in the orbits of `c ^ M`, which are those of `c' ^ M`,
for some divisor `M` of `N` such that `N / M` is a prime or 4. -/
theorem exists_prime_or_four_blocks [Group.IsSolvable H] (h : IsFullCycle N c)
    (h' : IsFullCycle N c') (hc : c ∈ H) (hc' : c' ∈ H) [Nontrivial X] (hN : N ≠ 0) :
    ∃ M d : ℕ, M * d = N ∧ (d.Prime ∨ d = 4) ∧ H ≤ orbKeep (c ^ M) ∧
      ∀ x y, (c ^ M).SameCycle x y ↔ (c' ^ M).SameCycle x y := by
  obtain ⟨x0⟩ : Nonempty X := inferInstance
  have : IsPretransitive H X := ⟨fun x y => by
    obtain ⟨k, hk⟩ := h.trans x y
    exact ⟨⟨c ^ k, zpow_mem hc k⟩, hk⟩⟩
  -- a smallest block `B` around `x0`
  have : Finite (BlockMem H x0) := Subtype.finite
  obtain ⟨⟨B, hxB, hB⟩, hmin, -⟩ := (eq_bot_or_exists_atom_le (⊤ : BlockMem H x0)).resolve_left
    fun h1 => by
      obtain ⟨y, hy⟩ := exists_ne x0
      have h2 : (Set.univ : Set X) = {x0} := congrArg Subtype.val h1
      exact hy (h2 ▸ Set.mem_univ y : y ∈ ({x0} : Set X))
  have hprim := hB.isPreprimitive_stabilizer_of_isAtom hxB hmin
  have hBn : Nontrivial B := Set.Nontrivial.coe_sort ((Set.nontrivial_iff_ne_singleton hxB).2
    fun h1 => hmin.ne_bot (Subtype.ext h1))
  have hstab : ∀ g ∈ H, ∀ x ∈ B, g x ∈ B → ∀ y, g y ∈ B ↔ y ∈ B := fun g hg x hx hgx y => by
    have h1 : (⟨g, hg⟩ : H) • B = B := isBlock_iff_smul_eq_of_mem.1 hB (g := ⟨g, hg⟩) hx hgx
    conv_lhs => rw [← h1]
    exact Set.smul_mem_smul_set_iff (a := (⟨g, hg⟩ : H))
  -- its partition
  let E : Setoid X := ⟨fun x y => ∀ g ∈ H, g x ∈ B ↔ g y ∈ B, fun _ _ _ => Iff.rfl,
    fun h g hg => (h g hg).symm, fun h h' g hg => (h g hg).trans (h' g hg)⟩
  have hE : ∀ g ∈ H, ∀ x y, E x y ↔ E (g x) (g y) := fun g hg x y =>
    ⟨fun h1 k hk => h1 (k * g) (mul_mem hk hg), fun h1 k hk => by
      simpa using h1 (k * g⁻¹) (mul_mem hk (inv_mem hg))⟩
  have hEB : ∀ y, E x0 y ↔ y ∈ B := fun y =>
    ⟨fun h1 => (h1 1 (one_mem _)).1 hxB, fun hy g hg =>
      ⟨fun h1 => (hstab g hg _ hxB h1 y).2 hy, fun h1 => (hstab g hg _ hy h1 x0).2 hxB⟩⟩
  obtain ⟨M, ⟨d, rfl⟩, e1, e2⟩ := exists_common_dvd hN h h' E (hE c hc) (hE c' hc')
  have hM0 : M ≠ 0 := left_ne_zero_of_mul hN
  refine ⟨M, d, rfl, ?_, fun g hg x y => by rw [← e1, ← e1]; exact hE g hg x y,
    fun x y => (e1 x y).symm.trans (e2 x y)⟩
  -- `c ^ M` moves the points of `B` in one cycle
  have hs : ∀ x ∈ B, ∀ y, (c ^ M).SameCycle x y ↔ y ∈ B := fun x hx y => by
    rw [← hEB, ← e1]
    exact ⟨E.trans ((hEB x).2 hx), E.trans (E.symm ((hEB x).2 hx))⟩
  have hcM := pow_mem hc M
  have hkeep : ∀ y, (c ^ M) y ∈ B ↔ y ∈ B :=
    hstab _ hcM x0 hxB ((hs x0 hxB _).1 ⟨1, by simp⟩)
  have hfull : IsFullCycle d ((c ^ M).subtypePerm hkeep : Equiv.Perm {x // x ∈ B}) :=
    ⟨fun x y => sameCycle_subtypePerm.2 ((hs _ x.2 _).2 y.2), fun x k => by
      rw [← free_pow h.free rfl hM0 x.1 k, Subtype.ext_iff, subtypePerm_pow]; rfl⟩
  have hcard : Nat.card B = d := hfull.card_eq (right_ne_zero_of_mul hN)
  rw [← hcard]
  have hgB : (⟨c ^ M, hcM⟩ : H) ∈ stabilizer H B :=
    isBlock_iff_smul_eq_of_mem.1 hB (g := ⟨c ^ M, hcM⟩) hxB ((hkeep x0).2 hxB)
  refine IsPreprimitive.natCard_prime_or_eq_four (⟨⟨c ^ M, hcM⟩, hgB⟩ : stabilizer H B)
    fun x y => ?_
  obtain ⟨k, hk⟩ := (hs _ x.2 _).2 y.2
  exact ⟨k, Subtype.ext hk⟩

/-- **The cyclic step for solvable groups**, on any number of points and with no hypothesis. -/
theorem stepIn_of_isSolvable (N : ℕ) : ∀ (X : Type) [Finite X] (H : Subgroup (Equiv.Perm X))
    [Group.IsSolvable H], StepIn N H := by
  induction N using Nat.strong_induction_on with | _ N ih
  intro X _ H _ c c' hc hc' ht ht' hf hf' ℓ hℓ hd hmax
  have hN : N ≠ 0 := by
    rintro rfl
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (ℓ + 1)
    have := hmax q hqp (dvd_zero q)
    omega
  have h : IsFullCycle N c := ⟨ht, hf⟩
  have h' : IsFullCycle N c' := ⟨ht', hf'⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_mem _, fun x => (hX.false x).elim⟩
  have hX2 : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [h.card_eq hN]
    exact hℓ.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd))
  obtain ⟨M, d, hMd, hd4, hH, hs⟩ := exists_prime_or_four_blocks h h' hc hc' hN
  have hM0 : M ≠ 0 := by rintro rfl; exact hN (by rw [← hMd, zero_mul])
  have hd2 : 2 ≤ d := hd4.elim (fun h1 => h1.two_le) (by omega)
  by_cases hℓd : ℓ ∣ d
  · -- the step inside the blocks
    have hstep : CyclicStep d := by
      rcases hd4 with h1 | rfl
      · simpa using cyclicStep_prime_pow h1 1
      · exact cyclicStep_prime_pow Nat.prime_two 2
    exact exists_step_partwise h h' hc hc' hMd hM0 hstep hs hℓ hℓd
      fun q hq hqd => hmax q hq (hqd.trans (hMd ▸ dvd_mul_left d M))
  -- the step on the blocks, then inside parts of `ℓ d` points
  obtain ⟨M1, rfl⟩ := ((Nat.Prime.dvd_mul hℓ).1 (hMd ▸ hd)).resolve_right hℓd
  have hMN : ℓ * M1 ∣ N := ⟨d, hMd.symm⟩
  have hlt : ℓ * M1 < N := by
    rw [← hMd]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hM0) hd2
  have hsol : Group.IsSolvable
      ((H.subgroupOf (orbKeep (c ^ (ℓ * M1)))).map (orbMap (c ^ (ℓ * M1)))) := by
    have : Group.IsSolvable (H.subgroupOf (orbKeep (c ^ (ℓ * M1)))) :=
      Group.isSolvable_of_isSolvable_injective
        (f := (Subgroup.subgroupOfEquivOfLe hH).toMonoidHom) (MulEquiv.injective _)
    exact Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective _ _)
  obtain ⟨g, hg, h3⟩ := exists_step_quotient_of_stepIn h h' hc hc' hMN (ih _ hlt _ _) hs hH hℓ
    (dvd_mul_right _ _) fun q hq hqd => hmax q hq (hqd.trans hMN)
  rw [Nat.mul_div_cancel_left _ hℓ.pos] at h3
  have hstep : CyclicStep (ℓ * d) := by
    rcases hd4 with h1 | rfl
    · refine cyclicStep_mul_of_lt hℓ (lt_of_le_of_ne (hmax d h1 (hMd ▸ dvd_mul_left d _)) ?_)
      rintro rfl
      exact hℓd dvd_rfl
    · rcases lt_or_ge 4 ℓ with h1 | h1
      · exact cyclicStep_mul_of_lt hℓ h1
      · have := hℓ.two_le
        interval_cases ℓ
        · exact (hℓd (by norm_num)).elim
        · exact cyclicStep_twelve
        · exact (hℓd (by norm_num)).elim
  obtain ⟨b, hb, h4⟩ := exists_step_partwise (H := H) h (h'.conj_by g) hc
    (mul_mem (mul_mem hg hc') (inv_mem hg)) (M := M1) (d := ℓ * d) (by rw [← hMd]; ring)
    (right_ne_zero_of_mul hM0) hstep h3 hℓ (dvd_mul_right _ _)
    fun q hq hqd => hmax q hq (hqd.trans ⟨M1, by rw [← hMd]; ring⟩)
  refine ⟨b * g, mul_mem hb hg, fun x y => ?_⟩
  rw [h4, show b * g * c' * (b * g)⁻¹ = b * (g * c' * g⁻¹) * b⁻¹ by
    simp only [mul_inv_rev, mul_assoc]]

end OrbitCover.Squarefree
