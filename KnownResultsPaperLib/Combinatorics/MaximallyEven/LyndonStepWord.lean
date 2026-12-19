module

public import KnownResultsPaperLib.Combinatorics.MaximallyEven.ChristoffelScales
public import KnownResults.Combinatorics.MaximallyEven.Mechanical

/-!
# The step word of a maximally even scale is a Lyndon word

A word is a *Lyndon word* when it is nonempty and strictly smaller, in the lexicographic order,
than each of its other rotations (PaperLib's `List.IsLyndon`). Take `d` notes out of a note clock
of `c` notes as evenly as possible, `⌊c i / d⌋` (the J-function of mode index `0`,
`MaximallyEven.jFun c d 0`), and read its `d` steps upward from note `0`. When `c` and `d` are
coprime this step word is a Lyndon word (`isLyndon_modeSteps_jFun_zero`), whatever the sizes of
the steps: for `c ≥ d` the steps are `c / d` and `c / d + 1` notes of the note clock, and for
`c < d` they are `0` and `1`.

The same holds for the lower mechanical word of slope `p / q` and intercept `0`, cut after its
first `q` letters, for any integer `p` coprime to `q ≥ 1` (`isLyndon_lowerMechanical`; letter `n`
is `⌊(n + 1) p / q⌋ - ⌊n p / q⌋`, written out as a floor of reals). This is target 2.5 of the
closed Tau Ceti roadmap https://github.com/TauCetiProject/TauCetiRoadmap/pull/3456
(`isLyndon_christoffel` in `notes/known/roadmap-3456/Suggested.lean`, where the word is the
roadmap's `lowerMechanical (p / q) 0`; here it is unfolded, so the statement needs no new
definition). Negative `p` is allowed.

**Musical reading.** Among the modes of a maximally even scale with coprime sizes, the one read
up from note `0` of `⌊c i / d⌋` is the least: its step pattern comes first in the lexicographic
order, a smaller step before a larger one, against every other mode. For seven notes out of
twelve, with note `0` on B, that mode is Locrian, H W W H W W W (`diatonic_isLyndon`); the
other mode that starts with a half step, Phrygian (H W W W H W W, from E), comes after it at the
fourth step. Read with the larger step first (the order of the letters reversed), the least mode
is Lydian, W W W H W W H, from F (`lydian_isLyndon_neg`, where the steps are negated to reverse
their order).

**Sources.** Christoffel words are Lyndon words: J. Berstel, A. Lauve, C. Reutenauer,
F. Saliola, *Combinatorics on Words: Christoffel Words and Repetitions in Words*, CRM Monograph
Series 27, AMS (2008), Theorem 6.4, p. 50 (a word is a Christoffel word exactly when it is a
balanced Lyndon word; the direction used here, credited there to J. Berstel and A. de Luca, 1997),
and the remark on p. 48 (a lower Christoffel word is the first row of its Burrows–Wheeler matrix,
so the least of its conjugates). The proof here reduces to PaperLib's `List.isLyndon_lowerChristoffel`
(`PaperLib/Combinatorics/Words/Lyndon.lean`, release v4.36.0; AI-written and agent-reviewed only:
for `1 ≤ a`, `1 ≤ b` coprime, `List.IsLyndon (List.lowerChristoffel a b)`)
through `ChristoffelScales.modeSteps_jFun_zero` (the steps are the Christoffel word with its letters
read as `c / d` and `c / d + 1`; `ChristoffelScales.modeSteps_jFun_zero_lex_lt` is the same
fact for one rotation at a time). PaperLib's
`List.IsLyndon` is the roadmap's Tau Ceti `List.IsLyndon` in shape (nonempty, lexicographically
below its nontrivial rotations); our pinned Tau Ceti has no Lyndon words.

The reductions are ours: a map of the letters that keeps their strict order keeps a word Lyndon
(`List.IsLyndon.map_of_lt`), and for `p = k q + r` with `0 ≤ r < q` the mechanical word of
slope `p / q` is that of slope `r / q` with `k` added to each letter (`stepAt_jFun_emod`).
-/

@[expose] public section

namespace ChristoffelScales

open MaximallyEven

/-- A map of the letters that keeps their strict order keeps a word Lyndon. -/
theorem _root_.List.IsLyndon.map_of_lt {α β : Type*} [LT α] [LT β] {f : α → β}
    (hf : ∀ a b, a < b → f a < f b) {w : List α} (hw : w.IsLyndon) : (w.map f).IsLyndon := by
  refine ⟨by simpa using hw.1, fun k hk0 hk ↦ ?_⟩
  rw [← List.map_rotate]
  exact lex_map_of_lt hf (hw.2 k hk0 (by simpa using hk))

/-- **The step word of a maximally even scale is a Lyndon word.** For `c` and `d ≥ 1` coprime,
the `d` steps of `⌊c i / d⌋`, read up from note `0`, form a word that is lexicographically below
each of its other rotations. -/
theorem isLyndon_modeSteps_jFun_zero {c d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime c d) :
    (modeSteps d (jFun (c : ℤ) (d : ℤ) 0) 0).IsLyndon := by
  rw [modeSteps_jFun_zero c d hd]
  rcases Nat.lt_or_ge 1 d with hd1 | hd1
  · obtain ⟨ha, hb, hab⟩ := christoffel_params_of_coprime hd1 hcop
    refine (List.isLyndon_lowerChristoffel ha hb hab).map_of_lt ?_
    rintro (_ | _) (_ | _) h <;> first | exact absurd h (by decide) | simp
  · obtain rfl : d = 1 := by omega
    rw [Nat.mod_one, Nat.sub_zero]
    have h1 : List.lowerChristoffel 1 0 = [false] := by decide
    rw [h1, List.map_singleton]
    exact List.isLyndon_singleton _

/-- Adding `k` notes to every step: the J-function of `k q + r` is that of `r` plus `k i`. -/
theorem jFun_add_mul (k r : ℤ) (q : ℕ) (hq : 0 < q) (i : ℤ) :
    jFun (k * q + r) q 0 i = k * i + jFun r q 0 i := by
  unfold jFun
  rw [add_zero, add_zero, show (k * q + r) * i = r * i + q * (k * i) by ring,
    Int.add_mul_ediv_left _ _ (by exact_mod_cast hq.ne'), add_comm]

/-- The steps of the J-function of `p` are those of `p % q` plus `p / q`. -/
theorem stepAt_jFun_emod (p : ℤ) (q : ℕ) (hq : 0 < q) (i : ℤ) :
    stepAt (jFun p q 0) i = p / q + stepAt (jFun (p % q) q 0) i := by
  have e : p = p / q * q + p % q := by linear_combination -(Int.emod_add_mul_ediv p q)
  unfold stepAt
  conv_lhs => rw [e]
  rw [jFun_add_mul _ _ q hq, jFun_add_mul _ _ q hq]
  ring

/-- Letter `n` of the lower mechanical word of slope `p / q` and intercept `0` is step `n` of the
J-function of `p`. -/
theorem floor_sub_floor_eq_stepAt (p : ℤ) (q : ℕ) (hq : 0 < q) (n : ℕ) :
    ⌊((n : ℝ) + 1) * ((p : ℝ) / q)⌋ - ⌊(n : ℝ) * ((p : ℝ) / q)⌋ = stepAt (jFun p q 0) n := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  unfold stepAt
  rw [jFun_eq_floor hq', jFun_eq_floor hq']
  push_cast
  simp

/-- **Target 2.5 of the Tau Ceti roadmap: Christoffel words are Lyndon words.** For `q ≥ 1` and an
integer `p` coprime to `q`, the first `q` letters of the lower mechanical word of slope `p / q`
and intercept `0`, letter `n` being `⌊(n + 1) p / q⌋ - ⌊n p / q⌋`, form a Lyndon word. -/
theorem isLyndon_lowerMechanical {p : ℤ} {q : ℕ} (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) :
    ((List.range q).map
      fun n : ℕ ↦ ⌊((n : ℝ) + 1) * ((p : ℝ) / q)⌋ - ⌊(n : ℝ) * ((p : ℝ) / q)⌋).IsLyndon := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  set r : ℕ := (p % q).toNat with hr
  have hr' : ((r : ℕ) : ℤ) = p % q := Int.toNat_of_nonneg (Int.emod_nonneg p hq'.ne')
  have hcop : Nat.Coprime r q := by
    have h : IsCoprime (p % q) (q : ℤ) := by
      have e : p = p % q + q * (p / q) := (Int.emod_add_mul_ediv p q).symm
      rw [e] at hpq
      exact hpq.of_add_mul_left_left
    rw [← hr', Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at h
    exact h
  have key := (isLyndon_modeSteps_jFun_zero hq hcop).map_of_lt
    (f := fun x : ℤ ↦ p / q + x) (fun a b h ↦ by simpa using h)
  convert key using 1
  apply List.ext_getElem
  · simp [modeSteps]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, modeSteps, List.getElem_ofFn, zero_add]
    rw [floor_sub_floor_eq_stepAt p q hq, stepAt_jFun_emod p q hq, hr']

/-- Twelve notes, seven: the Locrian steps, H W W H W W W, form a Lyndon word. -/
theorem diatonic_isLyndon : (modeSteps 7 (jFun 12 7 0) 0).IsLyndon :=
  isLyndon_modeSteps_jFun_zero (c := 12) (d := 7) (by norm_num) (by decide)

/-- With the order of the steps reversed (negated), the least mode is Lydian, W W W H W W H, the
scale read from its note `4` (F, when note `0` is B). -/
theorem lydian_isLyndon_neg : ((modeSteps 7 (jFun 12 7 0) 4).map Neg.neg).IsLyndon := by
  decide +kernel

end ChristoffelScales
