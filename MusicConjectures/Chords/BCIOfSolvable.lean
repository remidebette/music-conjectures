module

public import MusicConjectures.Chords.BCICyclicStepSolvable
public import MusicConjectures.Chords.BCIOfCyclicStep

/-!
# The whole conjecture, from a statement on solvable groups

`bciNoteClockConjecture_of_solvableConj`: `BCINoteClockConjecture` holds given `SolvableConj N`,
which says that two cycles through all of `N` points, in one group `H` of permutations, have
conjugates in `H` that generate a **solvable** group. It is a hypothesis here, and the only one
left: the step that the conjecture needs is proved for solvable groups (`stepIn_of_isSolvable`).

`MinimalSolvable N` is the form in which the literature has it. A subgroup `F` of `G` *controls* the
full cycles of `G` when each of them is conjugate in `G` to one in `F`; `G` is *minimal* when no
proper subgroup does. The statement is that minimal groups are solvable: M. Muzychuk, *On the
isomorphism problem for cyclic combinatorial objects*, Discrete Math. 197/198 (1999), 589–606,
Theorem 1.8, p. 593. Its proof uses the classification of finite simple groups, and it is not in
Lean. It gives `SolvableConj N` (`MinimalSolvable.solvableConj`) and the conjecture
(`bciNoteClockConjecture_of_minimalSolvable`). It is taken as a hypothesis, never as an axiom.

The order on groups is defined on the same page of that paper, among groups that contain a regular
cyclic subgroup. M. Muzychuk, I. Ponomarenko, arXiv:1812.06246, p. 3 (and Theorem 2.1, p. 4), fix
one cyclic subgroup `C` inside both groups. Here `F` need not contain a chosen `C`, and the minimal
groups are the same: if a proper subgroup `F` controls `G`, some `g ∈ G` has `g C g⁻¹ ≤ F`, and
`g⁻¹ F g` contains `C`, is proper, and controls `G` too.

Paper proof: `notes/problems/bci-4m-dihedral-step.md`, section 10 (a), Theorem H.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- **The solvability statement** on `N` points (a hypothesis for general `N`). Two full cycles `c`
and `c'` in a group `H` of permutations of `N` points can be moved, each by a conjugation in `H`,
so that they generate a solvable group. -/
def SolvableConj (N : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (H : Subgroup (Equiv.Perm X)) (c c' : Equiv.Perm X), c ∈ H → c' ∈ H →
    IsFullCycle N c → IsFullCycle N c' → ∃ a ∈ H, ∃ b ∈ H,
      Group.IsSolvable (Subgroup.closure {a * c * a⁻¹, b * c' * b⁻¹})

/-- The cyclic step from the solvability statement. -/
theorem SolvableConj.cyclicStep {N : ℕ} (hN : SolvableConj N) : CyclicStep N := by
  intro X _ H c c' hc hc' ht ht' hf hf' ℓ hℓ hd hmax
  obtain ⟨a, ha, b, hb, hsol⟩ := hN X H c c' hc hc' ⟨ht, hf⟩ ⟨ht', hf'⟩
  have h1 := IsFullCycle.conj_by ⟨ht, hf⟩ a
  have h2 := IsFullCycle.conj_by ⟨ht', hf'⟩ b
  obtain ⟨x, hx, hs⟩ := stepIn_of_isSolvable N X
    (Subgroup.closure {a * c * a⁻¹, b * c' * b⁻¹}) _ _
    (Subgroup.subset_closure (Set.mem_insert _ _))
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) h1.trans h2.trans h1.free h2.free
    ℓ hℓ hd hmax
  have hxH : x ∈ H := by
    refine (Subgroup.closure_le H).2 ?_ hx
    rintro y (rfl | rfl)
    · exact mul_mem (mul_mem ha hc) (inv_mem ha)
    · exact mul_mem (mul_mem hb hc') (inv_mem hb)
  refine ⟨a⁻¹ * x * b, mul_mem (mul_mem (inv_mem ha) hxH) hb, fun y z => ?_⟩
  have h3 := hs (a y) (a z)
  rw [conj_pow, sameCycle_conj, ← mul_apply, ← mul_apply, inv_mul_cancel, one_apply,
    one_apply] at h3
  rw [h3, show a⁻¹ * x * b * c' * (a⁻¹ * x * b)⁻¹ =
      a⁻¹ * (x * (b * c' * b⁻¹) * x⁻¹) * a⁻¹⁻¹ by
    simp only [mul_inv_rev, mul_assoc, inv_inv], conj_pow (a := a⁻¹), sameCycle_conj, inv_inv]

/-- **The whole conjecture from the solvability statement**: a note clock is BCI exactly when its
number of notes is 9, `k`, `2 k` or `4 k` with `k` odd and squarefree, given `SolvableConj N` for
the numbers `N` that are neither 1, 4 nor a prime and divide some `4 k` with `k` odd and
squarefree. -/
theorem bciNoteClockConjecture_of_solvableConj
    (hsol : ∀ d k, Odd k → Squarefree k → d ∣ 4 * k → 1 < d → ¬ d.Prime → d ≠ 4 →
      SolvableConj d) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_cyclicStep fun d k h1 h2 h3 h4 h5 h6 =>
    (hsol d k h1 h2 h3 h4 h5 h6).cyclicStep

/-! ### Minimal groups -/

/-- `F` *controls* the full cycles of `G`: it is a subgroup of `G`, and each permutation of `G` with
one cycle, of length `N`, is conjugate in `G` to one in `F`. -/
def ControlsCycles {X : Type*} (N : ℕ) (F G : Subgroup (Equiv.Perm X)) : Prop :=
  F ≤ G ∧ ∀ c ∈ G, IsFullCycle N c → ∃ g ∈ G, g * c * g⁻¹ ∈ F

/-- **Minimal groups are solvable**, on `N` points (a hypothesis for general `N`): a group of
permutations with a full cycle, whose full cycles are controlled by no proper subgroup, is
solvable. -/
def MinimalSolvable (N : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)), (∃ c ∈ G, IsFullCycle N c) →
    (∀ F, ControlsCycles N F G → F = G) → Group.IsSolvable G

/-- The solvability statement, given that minimal groups are solvable. -/
theorem MinimalSolvable.solvableConj {N : ℕ} (hN : MinimalSolvable N) : SolvableConj N := by
  intro X _ H c c' hc hc' h h'
  -- a smallest group that controls the full cycles of `H`
  obtain ⟨M, hM, hmin⟩ := (Set.toFinite {F | ControlsCycles N F H}).exists_minimal
    ⟨H, le_rfl, fun c hc _ => ⟨1, one_mem _, by simpa using hc⟩⟩
  obtain ⟨a, ha, haM⟩ := hM.2 c hc h
  obtain ⟨b, hb, hbM⟩ := hM.2 c' hc' h'
  have hsol : Group.IsSolvable M := hN X M ⟨_, haM, h.conj_by a⟩ fun F hF =>
    le_antisymm hF.1 (hmin ⟨hF.1.trans hM.1, fun e he hfe => by
      obtain ⟨g, hg, hgM⟩ := hM.2 e he hfe
      obtain ⟨x, hx, hxF⟩ := hF.2 _ hgM (hfe.conj_by g)
      refine ⟨x * g, mul_mem (hM.1 hx) hg, ?_⟩
      rwa [show x * g * e * (x * g)⁻¹ = x * (g * e * g⁻¹) * x⁻¹ by
        simp only [mul_inv_rev, mul_assoc]]⟩ hF.1)
  have hle : Subgroup.closure {a * c * a⁻¹, b * c' * b⁻¹} ≤ M := by
    refine (Subgroup.closure_le M).2 ?_
    rintro y (rfl | rfl)
    exacts [haM, hbM]
  exact ⟨a, ha, b, hb, Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective hle)⟩

/-- **The whole conjecture, given that minimal groups are solvable.** -/
theorem bciNoteClockConjecture_of_minimalSolvable (h : ∀ N, MinimalSolvable N) :
    BCINoteClockConjecture :=
  bciNoteClockConjecture_of_solvableConj fun d _ _ _ _ _ _ _ => (h d).solvableConj

end OrbitCover.Squarefree
