module

public import MusicConjectures.Chords.SandpileCurveCounts
public import MusicConjectures.Chords.SandpileCurveModules

/-!
# H₂, the torus types: the inclusion of the level steps

Row T1 of `notes/problems/sandpile-h2-lean.md`. Along the levels `π^a O ⊃ π^(a+1) O`, `a ≥ 1`,
the kernel of `Q_(a+1)(N) → Q_a(N)` is killed by 3, that is `3 I_a N ⊂ I_(a+1) N`, as soon as
`3 x₂' n₀` lies in `x₁' N + xp(3 f₂) N` (torus §4, §4′): E2's `step_level_modules` gives this for
the triads (`n₀ = v`) at every `a ≥ 1` and for the notes (`n₀ = 1`) at odd `a`. The part `z𝔹` of
`N` follows from the step for `𝔹` (D, `colon_three_idealOf_level`).

Ours (elementary).
-/

@[expose] public section

namespace Sandpile

namespace CurveRing

/-- `3 x₂ ∈ (x₁, xp (3 f₂))` in `𝔹`, at the levels. -/
theorem three_mul_xp_mem_level {a : ℕ} (ha : 1 ≤ a) :
    3 * xp (mulPiPow a (1, 0)) ∈
      Ideal.span {xp (mulPiPow a (2, -1)), xp (3 • mulPiPow a (1, 0))} := by
  have h := (colon_three_idealOf_level a ha).2
  rw [level_succ_eq, level_eq, idealOf_closure_pair, idealOf_closure_pair] at h
  have hx : xp (mulPiPow a (1, 0)) ∈ Ideal.span {xp (mulPiPow a (2, -1)), xp (mulPiPow a (1, 0))} :=
    Ideal.subset_span (by simp)
  rw [← h, Submodule.mem_colon] at hx
  have := hx 3 rfl
  rw [smul_eq_mul] at this
  exact (mul_comm (xp (mulPiPow a (1, 0))) 3) ▸ this

/-- **T1: the level step's inclusion** `3 I_a N ⊂ I_(a+1) N`, given the step for the value `n₀`
(E2's `step_level_modules`). -/
theorem three_mul_mem_levelSub_succ {a : ℕ} (ha : 1 ≤ a) {n₀ : CurveRing}
    (hstep : ∃ A B, A ∈ Ideal.span {z} ∧ B - n₀ ∈ Ideal.span {z} ∧
      3 * xp (mulPiPow a (1, 0)) * n₀ =
        xp (mulPiPow a (2, -1)) * A + xp (3 • mulPiPow a (1, 0)) * B)
    {w : CurveRing} (hw : w ∈ levelSub n₀ (level a)) : 3 * w ∈ levelSub n₀ (level (a + 1)) := by
  rw [level_eq, levelSub_closure_pair] at hw
  rw [level_succ_eq, levelSub_closure_pair]
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hw
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub hb₂
  obtain ⟨A, B, hA, hB, hAB⟩ := hstep
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 (three_mul_xp_mem_level ha)
  have h3b : 3 * b₁ ∈ lineSub n₀ := by
    simpa [nsmul_eq_mul] using (lineSub n₀).nsmul_mem hb₁ 3
  refine ⟨3 * b₁ + mk (const l) * A + z * (α * c),
    add_z_mul_mem_lineSub _ ((lineSub n₀).add_mem h3b
      (mem_lineSub_of_mem_span (Ideal.mul_mem_left _ _ hA))),
    mk (const l) * B + z * (β * c),
    add_z_mul_mem_lineSub _ (const_mul_mem_lineSub l (mem_lineSub_of_sub_mem hB)), ?_⟩
  linear_combination (z * mk (const l)) * hAB - (z * z * c) * hαβ

end CurveRing

end Sandpile
