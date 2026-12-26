module

public import KnownResults.GroupTheory.GroupAction.SolvableRegularCyclic
public import MusicConjectures.Chords.BCICyclicStepBlocks
public import MusicConjectures.Chords.BCICyclicStepTwelve

/-!
# The cyclic step for solvable groups

`stepIn_of_isSolvable`: the statement of `CyclicStep N` (`BCICyclicStep.lean`) holds for every
**solvable** group of permutations, on any number `N` of points, with no hypothesis.

*Proof.* By induction on `N`. Take a smallest partition that the group `H` keeps, with more than one
point in each part. The group that `H` induces on one part `B` is primitive and solvable, and a
power of the cycle `c` moves the `d` points of `B` in one cycle. So `d` is a prime or 4
(`MulAction.IsPreprimitive.natCard_prime_or_eq_four`). The partition is made of the orbits of
`c ^ M`, and of `c' ^ M`, with `M d = N` (`exists_minimal_blocks`). Let `ℓ` be the largest
prime of `N`.
* If `ℓ` divides `d`, the step is made inside one part after the other, with `CyclicStep d`, `d` a
  prime or 4.
* If not, `ℓ` divides `M`. The step for the solvable group that `H` induces on the `M` parts, and a
  conjugation in `H`, give a common partition in parts of `ℓ d` points. The step is then made inside
  one of them after the other, with `CyclicStep (ℓ d)`: either `d < ℓ`, or `ℓ d = 12`
  (`cyclicStep_twelve`).

Solvability is used twice: for the size `d`, and because it passes to the group induced on the
parts. Paper proof: `notes/problems/bci-cyclic-step.md`.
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
  obtain ⟨M, d, hMd, hd, hH, hs, B, hxB, -, hprim, z, hz⟩ :=
    exists_minimal_blocks h h' hc hc' hN (Classical.arbitrary X)
  have : Nonempty B := ⟨⟨_, hxB⟩⟩
  refine ⟨M, d, hMd, ?_, hH, hs⟩
  rw [← hz.card_eq] at hd ⊢
  have : Nontrivial B := Finite.one_lt_card_iff_nontrivial.1 hd
  refine IsPreprimitive.natCard_prime_or_eq_four z fun x y => (hz.trans x y).imp fun k hk => ?_
  rwa [← toPermHom_apply, ← map_zpow] at hk

/-- **The cyclic step for solvable groups**, on any number of points and with no hypothesis. -/
theorem stepIn_of_isSolvable (N : ℕ) : ∀ (X : Type) [Finite X] (H : Subgroup (Equiv.Perm X))
    [Group.IsSolvable H], StepIn N H := by
  induction N using Nat.strong_induction_on with | _ N ih
  intro X _ H _ c hc c' hc' h h' ℓ hℓ
  have hN := hℓ.pos
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_mem _, fun x => (hX.false x).elim⟩
  have hX2 : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [h.card_eq]
    exact hℓ.prime.one_lt.trans_le (Nat.le_of_dvd hN hℓ.dvd))
  obtain ⟨M, d, hMd, hd4, hH, hs⟩ := exists_prime_or_four_blocks h h' hc hc' hN.ne'
  have hM0 : M ≠ 0 := by rintro rfl; omega
  have hd2 : 2 ≤ d := hd4.elim (fun h1 => h1.two_le) (by omega)
  have hdN : d ∣ N := hMd ▸ dvd_mul_left d M
  by_cases hℓd : ℓ ∣ d
  · -- the step inside the blocks
    have hstep : CyclicStep d := by
      rcases hd4 with h1 | rfl
      · simpa using cyclicStep_prime_pow h1 1
      · exact cyclicStep_prime_pow Nat.prime_two 2
    exact exists_step_partwise h h' hc hc' hMd hM0 hstep hs (hℓ.of_dvd hdN hℓd)
  -- the step on the blocks, then inside parts of `ℓ d` points
  obtain ⟨M1, rfl⟩ := ((Nat.Prime.dvd_mul hℓ.prime).1 (hMd ▸ hℓ.dvd)).resolve_right hℓd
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
  obtain ⟨g, hg, h3⟩ := exists_step_quotient h h' hc hc' hMN (ih _ hlt _ _) hs hH
    (hℓ.of_dvd hMN (dvd_mul_right _ _))
  rw [Nat.mul_div_cancel_left _ hℓ.prime.pos] at h3
  have hstep : CyclicStep (ℓ * d) := by
    rcases hd4 with h1 | rfl
    · refine cyclicStep_mul_of_lt hℓ.prime (lt_of_le_of_ne (hℓ.le d h1 hdN) ?_)
      rintro rfl
      exact hℓd dvd_rfl
    · rcases lt_or_ge 4 ℓ with h1 | h1
      · exact cyclicStep_mul_of_lt hℓ.prime h1
      · have := hℓ.prime.two_le
        interval_cases ℓ
        · exact (hℓd (by norm_num)).elim
        · exact cyclicStep_twelve
        · exact (hℓd (by norm_num)).elim
  exact (exists_step_partwise h (h'.conj_by g) hc (conj_mem_of_mem hg hc') (M := M1) (d := ℓ * d)
    (by rw [← hMd]; ring) (right_ne_zero_of_mul hM0) hstep h3
    (hℓ.of_dvd ⟨M1, by rw [← hMd]; ring⟩ (dvd_mul_right _ _))).of_conj hg

end OrbitCover.Squarefree
