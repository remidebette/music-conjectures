module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Data.Rat.Init
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.RingNF

/-!
# The mixing weights for the dihedral Cayley graphs: the inequalities

The arithmetic of step 3 of `notes/problems/gillibert-fair-traversal.md` ("Every dihedral
Cayley graph"), on paper there; G8 of [lnv-louis/math](https://github.com/lnv-louis/math),
`programs/gillibert/RESULTS.md` (AI-written, not checked by us) has a mixing
step of the same kind, with a separation argument instead of explicit weights.

Notation (all rational): `N = |G| = 2n`; the rotation colours `R` have total size `dR` and
generate `K`, of order `m`, with `a = N / m` cosets; the `l` reflection colours generate `H`,
of order `h`, with `d = N / h` cosets. The target uses each colour `c` `α |c|` times,
`α = (N − 1) / (dR + l)`. The weight `λ` (`lam`) of the rotations-first points is fixed by
`λ (N − a) + (1 − λ) (d − 1) = α dR`.

* `lam_facts`: `0 < λ < 1`, both totals, `λ a ≤ α`, `(1 − λ) d ≤ α`.
* `ineqR`: the rotations-first point is in its polytope, colour set by colour set (`(★)` of the
  note, three cases: the complement has size at least `2`; it is the rotation involution with
  `w = 0`; it is the rotation involution with `w = 1`).
* `ineqS`: the reflections-first point is in its polytope.

Ours (no source): the statements in Lean and the proofs.
-/

@[expose] public section

namespace MusicConjectures.FairDihedral

/-- The hypotheses on the numbers. -/
structure MixData (N a m d h dR l : ℚ) : Prop where
  Nam : N = a * m
  Ndh : N = d * h
  dR1 : 1 ≤ dR
  dRm : dR ≤ m - 1
  l1 : 1 ≤ l
  lh : 2 * l ≤ h
  a1 : 1 ≤ a
  d1 : 1 ≤ d

/-- The weight of the rotations-first points. -/
noncomputable def lam (N a d dR l : ℚ) : ℚ :=
  ((N - 1) / (dR + l) * dR - (d - 1)) / (N - a - d + 1)

theorem lam_facts {N a m d h dR l : ℚ} (D : MixData N a m d h dR l) :
    let α := (N - 1) / (dR + l)
    let lm := lam N a d dR l
    0 < lm ∧ lm < 1 ∧ lm * (N - a) + (1 - lm) * (d - 1) = α * dR ∧
      lm * (a - 1) + (1 - lm) * (N - d) = α * l ∧ lm * a ≤ α ∧ (1 - lm) * d ≤ α ∧ 0 < α := by
  intro α lm
  obtain ⟨hNam, hNdh, hdR1, hdRm, hl1, hlh, ha1, hd1⟩ := D
  have hm : 2 ≤ m := by linarith
  have hh : 2 ≤ h := by linarith
  have hsum : 0 < dR + l := by linarith
  have hNpos : 2 ≤ N := by rw [hNam]; nlinarith
  have hα : α * (dR + l) = N - 1 := by simp only [α]; field_simp
  have hαpos : 0 < α := by simp only [α]; apply div_pos <;> linarith
  -- the two strict inequalities of the note
  have k1 : (d - 1) * l < (N - d) * dR := by
    have : N - d = d * (h - 1) := by rw [hNdh]; ring
    rw [this]
    have h1 : (d - 1) * l ≤ (d - 1) * (h / 2) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (d - 1) * (h / 2) < d * (h - 1) * 1 := by nlinarith
    have h3 : d * (h - 1) * 1 ≤ d * (h - 1) * dR := by
      apply mul_le_mul_of_nonneg_left hdR1; nlinarith
    linarith
  have k2 : (a - 1) * dR < (N - a) * l := by
    have : N - a = a * (m - 1) := by rw [hNam]; ring
    rw [this]
    have h1 : (a - 1) * dR < a * dR := by nlinarith
    have h2 : a * dR ≤ a * (m - 1) := by nlinarith
    have h3 : a * (m - 1) * 1 ≤ a * (m - 1) * l := by
      apply mul_le_mul_of_nonneg_left hl1; nlinarith
    linarith
  have hnum : 0 < α * dR - (d - 1) := by
    have : (α * dR - (d - 1)) * (dR + l) = (N - d) * dR - (d - 1) * l := by
      have := hα; nlinarith
    have hpos : 0 < (α * dR - (d - 1)) * (dR + l) := by rw [this]; linarith
    exact pos_of_mul_pos_left hpos hsum.le
  have hlt : α * dR - (d - 1) < N - a - d + 1 := by
    have : (N - a - d + 1 - (α * dR - (d - 1))) * (dR + l) = (N - a) * l - (a - 1) * dR := by
      have := hα; nlinarith
    have hpos : 0 < (N - a - d + 1 - (α * dR - (d - 1))) * (dR + l) := by rw [this]; linarith
    have := pos_of_mul_pos_left hpos hsum.le
    linarith
  have hden : 0 < N - a - d + 1 := by linarith
  have hlm : lm * (N - a - d + 1) = α * dR - (d - 1) := by
    simp only [lm, lam]; rw [div_mul_cancel₀ _ hden.ne']
  have hlmpos : 0 < lm := by
    simp only [lm, lam]; exact div_pos hnum hden
  have hlm1 : lm < 1 := by
    simp only [lm, lam]; rw [div_lt_one hden]; exact hlt
  have e1 : lm * (N - a) + (1 - lm) * (d - 1) = α * dR := by linarith
  have e2 : lm * (a - 1) + (1 - lm) * (N - d) = α * l := by nlinarith
  refine ⟨hlmpos, hlm1, e1, e2, ?_, ?_, hαpos⟩
  · -- `λ a (m − 1) = λ (N − a) ≤ α dR ≤ α (m − 1)`
    have hNa : N - a = a * (m - 1) := by rw [hNam]; ring
    have : lm * a * (m - 1) ≤ α * (m - 1) := by
      have h1 : lm * (N - a) ≤ α * dR := by nlinarith
      rw [hNa] at h1
      nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  · -- `(1 − λ) d (h − 1) = (1 − λ)(N − d) ≤ α l ≤ α h / 2 ≤ α (h − 1)`
    have hNd : N - d = d * (h - 1) := by rw [hNdh]; ring
    have h1 : (1 - lm) * (N - d) ≤ α * l := by nlinarith
    rw [hNd] at h1
    have h2 : α * l ≤ α * (h - 1) := by
      apply mul_le_mul_of_nonneg_left _ hαpos.le; linarith
    have : (1 - lm) * d * (h - 1) ≤ α * (h - 1) := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)

/-- **The rotation side**, for a nonempty set `A` of rotation colours of total size `p`, whose
complement `T` in `R` has total size `dR − p`, `gA = |⟨A⟩|` and `wT` the use of `T` by `w`:
`λ N / gA + (1 − λ) wT ≤ α (dR − p) + λ a`. -/
theorem ineqR {N a d dR α lm p gA wT m : ℚ} (hlm0 : 0 < lm) (hlm1 : lm < 1)
    (e1 : lm * (N - a) + (1 - lm) * (d - 1) = α * dR) (hlma : lm * a ≤ α)
    (hlmd : (1 - lm) * d ≤ α) (hp : 1 ≤ p) (hgA : p + 1 ≤ gA) (hd1 : 1 ≤ d) (ha : 0 ≤ a)
    (hNam : N = a * m) (hm : 2 ≤ m)
    (hcase : (2 ≤ dR - p ∧ 0 ≤ wT ∧ wT ≤ d - 1) ∨ (dR - p = 1 ∧ wT = 0) ∨
      (dR - p = 1 ∧ wT = 1 ∧ 2 ≤ d ∧ gA * 2 = m)) :
    lm * N / gA + (1 - lm) * wT ≤ α * (dR - p) + lm * a := by
  have hgpos : 0 < gA := by linarith
  have hlmN : lm * N = α * dR - (1 - lm) * (d - 1) + lm * a := by nlinarith
  have hE : (1 - lm) * (d - 1) ≤ α := by nlinarith
  have hE0 : 0 ≤ (1 - lm) * (d - 1) := by nlinarith
  rcases hcase with ⟨hc, hw0, hw1⟩ | ⟨hc, hw⟩ | ⟨hc, hw, hd2, hgm⟩
  · -- the complement has size at least two
    have h1 : lm * N / gA ≤ lm * N / (p + 1) := by
      apply div_le_div_of_nonneg_left _ (by linarith) hgA
      rw [hNam]; nlinarith
    have h2 : (1 - lm) * wT ≤ (1 - lm) * (d - 1) := mul_le_mul_of_nonneg_left hw1 (by linarith)
    have h3 : lm * N / (p + 1) + (1 - lm) * (d - 1) ≤ α * (dR - p) + lm * a := by
      rw [div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith), hlmN]
      have : 0 ≤ lm * a := by nlinarith
      have hα1 : α ≤ α * (dR - p - 1) := by
        have : 0 ≤ α := le_trans hE0 hE
        nlinarith
      have hX : 0 ≤ α * (dR - p - 1) + lm * a - (1 - lm) * (d - 1) := by linarith
      nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ p) hX]
    linarith
  · -- the complement is the rotation involution, unused by `w`
    rw [hw, mul_zero, add_zero, hc, mul_one]
    have h1 : lm * N / gA ≤ lm * N / dR := by
      apply div_le_div_of_nonneg_left _ (by linarith) (by linarith)
      rw [hNam]; nlinarith
    have h2 : lm * N / dR ≤ α + lm * a := by
      rw [div_le_iff₀ (by linarith), hlmN]
      have : 0 ≤ lm * a := by nlinarith
      have : 1 ≤ dR := by linarith
      nlinarith
    linarith
  · -- the complement is the rotation involution, used once by `w`
    rw [hw, mul_one, hc, mul_one]
    have hgA' : gA = m / 2 := by linarith
    have hNg : lm * N / gA = 2 * (lm * a) := by
      rw [hgA', hNam]; field_simp
    rw [hNg]
    -- `α − (1 − λ) ≥ λ a`, from `α dR = λ a (m − 1) + (1 − λ)(d − 1)` and `dR ≤ m / 2`
    have hdRm : dR ≤ m / 2 := by linarith
    have key : (α - (1 - lm)) * (m - 1) ≥ lm * a * (m - 1) := by
      have hNa : lm * (N - a) = lm * a * (m - 1) := by rw [hNam]; ring
      have h1 : lm * a * (m - 1) = α * dR - (1 - lm) * (d - 1) := by linarith
      rw [h1]
      -- `α (m − 1 − dR) ≥ (1 − λ)(m − d)`
      have hαpos : 0 ≤ α := by nlinarith
      have h2 : α * (m - 1 - dR) ≥ α * (m / 2 - 1) := by
        apply mul_le_mul_of_nonneg_left _ hαpos; linarith
      have h3 : (1 - lm) * (m - d) ≤ α * (m / 2 - 1) := by
        rcases le_or_gt d m with hdm | hdm
        · -- `(1 − λ) ≤ α / d`
          have : (1 - lm) * (m - d) * d ≤ α * (m - d) := by nlinarith
          have h4 : α * (m - d) ≤ α * (m / 2 - 1) * d := by
            nlinarith [mul_nonneg (mul_nonneg hαpos (by linarith : (0:ℚ) ≤ m))
              (by linarith : (0:ℚ) ≤ d / 2 - 1)]
          have : (1 - lm) * (m - d) * d ≤ α * (m / 2 - 1) * d := le_trans this h4
          exact le_of_mul_le_mul_right this (by linarith)
        · have : (1 - lm) * (m - d) ≤ 0 := by nlinarith
          have : 0 ≤ α * (m / 2 - 1) := by nlinarith
          linarith
      nlinarith
    have := le_of_mul_le_mul_right key (by linarith)
    linarith

/-- **The reflection side**, for a nonempty set `A` of `p` reflection colours whose complement
`T` has `c = l − p` colours, `gA = |⟨A⟩| ≥ 2p` and `uT` the use of `T` by `u`:
`(1 − λ) N / gA + λ uT ≤ α c + (1 − λ) d`. -/
theorem ineqS {N a d l α lm p gA uT : ℚ} (hlm0 : 0 ≤ lm) (hlm1 : lm < 1)
    (e2 : lm * (a - 1) + (1 - lm) * (N - d) = α * l) (hlma : lm * a ≤ α) (hd0 : 0 ≤ d)
    (hp : 1 ≤ p) (hgA : 2 * p ≤ gA) (hN : 0 ≤ N)
    (hcase : (2 ≤ l - p ∧ 0 ≤ uT ∧ uT ≤ a - 1) ∨ (l - p = 1 ∧ 0 ≤ uT ∧ uT ≤ (a - 1) / 2)) :
    (1 - lm) * N / gA + lm * uT ≤ α * (l - p) + (1 - lm) * d := by
  have hgpos : 0 < gA := by linarith
  have hδ : lm * (a - 1) ≤ α := by nlinarith
  have hD : 0 ≤ (1 - lm) * d := by nlinarith
  have hN' : (1 - lm) * N = α * l - lm * (a - 1) + (1 - lm) * d := by linarith
  have h1 : (1 - lm) * N / gA ≤ (1 - lm) * N / (2 * p) := by
    apply div_le_div_of_nonneg_left _ (by linarith) hgA
    nlinarith
  rcases hcase with ⟨hc, hu0, hu1⟩ | ⟨hc, hu0, hu1⟩
  · have h2 : lm * uT ≤ lm * (a - 1) := mul_le_mul_of_nonneg_left hu1 hlm0
    have h3 : (1 - lm) * N / (2 * p) + lm * (a - 1) ≤ α * (l - p) + (1 - lm) * d := by
      rw [div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith), hN']
      have hα : 0 ≤ α := by nlinarith
      have hp2 : (0:ℚ) ≤ 2 * p - 1 := by linarith
      have hX : 0 ≤ (2 * p - 1) * (l - p - 2) + (p - 1) := by
        nlinarith [mul_nonneg hp2 (by linarith : (0:ℚ) ≤ l - p - 2)]
      nlinarith [mul_nonneg hα hX, mul_nonneg (by linarith : (0:ℚ) ≤ α - lm * (a - 1)) hp2,
        mul_nonneg hD hp2]
    linarith
  · have h2 : lm * uT ≤ lm * (a - 1) / 2 := by
      have := mul_le_mul_of_nonneg_left hu1 hlm0
      linarith
    have h3 : (1 - lm) * N / (2 * p) + lm * (a - 1) / 2 ≤ α * (l - p) + (1 - lm) * d := by
      rw [hc, div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith), hN']
      have hα : 0 ≤ α := by nlinarith
      have hl : l = p + 1 := by linarith
      rw [hl]
      nlinarith
    linarith

end MusicConjectures.FairDihedral
