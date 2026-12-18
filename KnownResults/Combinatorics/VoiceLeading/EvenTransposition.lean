module

public import KnownResults.Combinatorics.VoiceLeading.Transposition
public import KnownResults.Combinatorics.MaximallyEven.IntervalContent

/-!
# Maximally even chords move least to every transposition, all voices one way (L1)

**In music.** A chord of `d` notes spread as evenly as a note clock of `c` notes allows is
*maximally even* (Clough and Douthett): the diminished seventh on 12 notes, and, on the 7 steps of
a diatonic scale, the triad (steps 0, 2, 4) and the seventh chord (steps 0, 2, 4, 6). Moving such
a chord `x` steps round the note clock, some voice leading without crossings moves the voices
`|d x|` steps in all, where `|y|` is the distance from `0` to `y` the shorter way round: the least
any chord of `d` notes can do (`shortestDistance_nsmul_le_sum`). Moreover every voice of that
voice leading moves the same way: up when `d x`, taken between `-c/2` and `c/2`, is positive,
down when it is negative.

Read on the 7 steps of a scale (scalar transposition), this is the rule behind the circle of
thirds of diatonic harmony:

* triads (`d = 3`): a falling third (`x = -2`) gives `3 x ≡ 1`, one voice up a step; a falling
  fifth (`x = -4`) gives `2`, two voices up; a rising step gives `3`;
* seventh chords (`d = 4`): a falling third gives `4 x ≡ -1`, one voice down a step; a falling
  fifth gives `-2`, two voices down.

So the "strong" progressions of functional harmony (falling thirds and fifths) are realised by
rising voices for triads and by falling voices for seventh chords, as D. Tymoczko observes
(2011, pp. 233 and 235); here both come from one formula, on any scale.

**What is proved.**
* `IsMaximallyEven.exists_rotation_oneWay`: for a maximally even scale `a : ℤ → ℤ` going once
  round `c` notes in `d` steps, and every transposition `x`, a rotation `r` whose voices move
  `voiceStep` steps each, all of the sign of `(d x).valMinAbs`, adding up to it, so the size in
  L1 is its absolute value.
* `IsMaximallyEven.reachesBound`: the statement `MaximallyEvenReachesBound` of
  `Transposition.lean`, for the chord `a 0, …, a (d - 1)` read on the note clock.

## Sources

* D. Tymoczko, *The geometry of musical chords*, Science 313 (2006) 72–74, supporting online
  material, §7, Theorem 2, p. 11, and its Corollary, pp. 11–12 (maximally even chords have the
  smallest voice leading to each of their transpositions). The proof here is ours: the
  displacements of a rotation of a maximally even chord differ by at most one, so they cannot
  take both signs, and their sum can be put at `(d x).valMinAbs` by choosing the rotation.
* D. Tymoczko, *A Geometry of Music* (2011): §4.3, p. 122 (evenness and scalar transposition);
  §7.2, pp. 231–235 (single-step voice leading along the circle of thirds; strong triad
  progressions voice-lead upward, p. 233; strong seventh-chord progressions downward, p. 235).
* J. Clough, J. Douthett, *Maximally even sets*, J. Music Theory 35 (1991) 93–173,
  https://doi.org/10.2307/843811, Def. 1.7 p. 96; Lemma 1.2 p. 103 for the sum of the spans
  (`MaximallyEven.IsCyclic.sum_span` here).
-/

@[expose] public section

namespace VoiceLeading

open Finset MaximallyEven

variable {c d : ℕ} {a : ℤ → ℤ}

/-- The signed step of voice `i` in the rotation by `r` from a chord to its transposition by
`x`: the representative in `(-c/2, c/2]` of the move from note `i` to note `i + r` moved up by
`x`. Its absolute value is `shortestDistance`. -/
def voiceStep {k : ℕ} (b : Fin k → ZMod c) (x : ZMod c) (r i : Fin k) : ℤ :=
  (b (i + r) + x - b i).valMinAbs

theorem natAbs_voiceStep {k : ℕ} (b : Fin k → ZMod c) (x : ZMod c) (r i : Fin k) :
    (voiceStep b x r i).natAbs = shortestDistance (b i) (b (i + r) + x) := rfl

/-- Numbers that differ pairwise by at most one, adding up to a nonnegative total, are all
nonnegative. -/
theorem nonneg_of_close {s : Finset ℕ} (f : ℕ → ℤ) (hclose : ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j + 1)
    (hsum : 0 ≤ ∑ i ∈ s, f i) : ∀ i ∈ s, 0 ≤ f i := by
  intro i hi
  by_contra h
  push Not at h
  have hlt : ∑ j ∈ s, f j < ∑ j ∈ s, (0 : ℤ) :=
    Finset.sum_lt_sum (fun j hj => by have := hclose j hj i hi; omega) ⟨i, hi, h⟩
  simp at hlt
  omega

/-- Going round `m` more turns of the scale is going round the note clock `m` more times. -/
theorem IsCyclic.add_nat_mul {c d : ℤ} {a : ℤ → ℤ} (hc : IsCyclic c d a) (i : ℤ) :
    ∀ m : ℕ, a (i + d * m) = a i + c * m
  | 0 => by simp
  | m + 1 => by
    have e : i + d * ((m + 1 : ℕ) : ℤ) = (i + d * m) + d := by push_cast; ring
    rw [e, hc, IsCyclic.add_nat_mul hc i m]; push_cast; ring

/-- **A maximally even chord reaches every transposition with all voices moving one way.**
For a maximally even scale `a` going once round a note clock of `c` notes in `d` steps, and
every transposition `x`, there is a rotation `r` of the chord `a 0, …, a (d - 1)` whose voices
all move in the direction of `s = (d x).valMinAbs`, by steps adding up to `s`. -/
theorem IsMaximallyEven.exists_rotation_oneWay [NeZero c] (hd : 0 < d)
    (hcyc : IsCyclic c d a) (hme : IsMaximallyEven a) (x : ZMod c) :
    ∃ r : Fin d,
      (0 ≤ ((d : ZMod c) * x).valMinAbs →
        ∀ i : Fin d, 0 ≤ voiceStep (fun j : Fin d => ((a j : ℤ) : ZMod c)) x r i) ∧
      (((d : ZMod c) * x).valMinAbs ≤ 0 →
        ∀ i : Fin d, voiceStep (fun j : Fin d => ((a j : ℤ) : ZMod c)) x r i ≤ 0) ∧
      ∑ i : Fin d, voiceStep (fun j : Fin d => ((a j : ℤ) : ZMod c)) x r i =
        ((d : ZMod c) * x).valMinAbs := by
  set s := ((d : ZMod c) * x).valMinAbs with hs
  set x0 := x.valMinAbs with hx0
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  -- `s - d x0` is a multiple of `c`
  obtain ⟨q, hq⟩ : (c : ℤ) ∣ s - d * x0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hs, hx0, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, sub_self]
  set rz := q % d with hrz
  set y := x0 + c * (q / d) with hy
  have hr0 : 0 ≤ rz := Int.emod_nonneg q hdZ.ne'
  have hrd : rz < d := Int.emod_lt_of_pos q hdZ
  have hsy : s = d * y + c * rz := by
    have := emod_add_mul_ediv' q d
    rw [hy, hrz]
    linear_combination hq - (c : ℤ) * this
  let r : Fin d := ⟨rz.toNat, by omega⟩
  have hrr : ((r : ℕ) : ℤ) = rz := by simp [r, Int.toNat_of_nonneg hr0]
  -- the integer displacements
  let f : ℕ → ℤ := fun i => span a rz i + y
  have hsum : ∑ i ∈ range d, f i = s := by
    simp only [f, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [hcyc.sum_span rz, hsy]; ring
  have hclose : ∀ i ∈ range d, ∀ j ∈ range d, f i ≤ f j + 1 := by
    intro i _ j _; simp only [f]; have := hme rz i j; omega
  have hsmem := ZMod.valMinAbs_mem_Ioc ((d : ZMod c) * x)
  rw [← hs] at hsmem
  obtain ⟨hlo, hhi⟩ := hsmem
  -- each voice moves by `f i` on the note clock
  have hstep : ∀ i : Fin d, voiceStep (fun j : Fin d => ((a j : ℤ) : ZMod c)) x r i = f i := by
    intro i
    have hcast : (((a ((i + r : Fin d) : ℕ) : ℤ) : ZMod c) + x - ((a (i : ℕ) : ℤ) : ZMod c)) =
        ((f i : ℤ) : ZMod c) := by
      have hidx : ((i + r : Fin d) : ℕ) = ((i : ℕ) + (r : ℕ)) % d := Fin.val_add i r
      have hper := IsCyclic.add_nat_mul hcyc (((((i : ℕ) + (r : ℕ)) % d : ℕ)) : ℤ)
        (((i : ℕ) + (r : ℕ)) / d)
      have hdiv : ((((i : ℕ) + (r : ℕ)) % d : ℕ) : ℤ) + (d : ℤ) * (((i : ℕ) + (r : ℕ)) / d : ℕ)
          = (i : ℤ) + rz := by
        rw [← hrr]; push_cast; exact_mod_cast Nat.mod_add_div _ _
      rw [hdiv] at hper
      rw [hidx]
      simp only [f, span]
      have hx : x = ((y : ℤ) : ZMod c) := by
        rw [hy]; push_cast; rw [hx0, ZMod.coe_valMinAbs, ZMod.natCast_self]; ring
      rw [hx, hper]; push_cast; rw [ZMod.natCast_self]; ring
    unfold voiceStep
    simp only
    rw [hcast]
    -- `f i` lies between `0` and `s`, or between `s` and `0`
    have hi : (i : ℕ) ∈ range d := mem_range.mpr i.isLt
    rcases le_total 0 s with h0 | h0
    · have hnn := nonneg_of_close f hclose (hsum ▸ h0)
      have hle : f i ≤ s := by
        rw [← hsum]; exact single_le_sum (fun j hj => hnn j hj) hi
      exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by have := hnn _ hi; omega, by omega⟩
    · have hnp := nonneg_of_close (fun j => -f j)
        (fun j hj k hk => by have := hclose k hk j hj; omega)
        (by rw [sum_neg_distrib, hsum]; omega)
      have hle : s ≤ f i := by
        have := single_le_sum (fun j hj => hnp j hj) hi
        rw [sum_neg_distrib, hsum] at this; simp at this; omega
      exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by have := hnp _ hi; simp at this; omega⟩
  refine ⟨r, fun h0 i => ?_, fun h0 i => ?_, ?_⟩
  · rw [hstep]
    exact nonneg_of_close f hclose (hsum ▸ h0) _ (mem_range.mpr i.isLt)
  · rw [hstep]
    have := nonneg_of_close (fun j => -f j)
      (fun j hj k hk => by have := hclose k hk j hj; omega)
      (by rw [sum_neg_distrib, hsum]; omega) _ (mem_range.mpr i.isLt)
    simp at this
    omega
  · rw [Finset.sum_congr rfl (fun i _ => hstep i)]
    rw [← hsum]
    exact Fin.sum_univ_eq_sum_range f d

/-- Steps all of one sign, adding up to `s`: their absolute values add up to `|s|`. -/
theorem sum_natAbs_of_oneWay {k : ℕ} (g : Fin k → ℤ) (s : ℤ)
    (hsign : (∀ i, 0 ≤ g i) ∨ (∀ i, g i ≤ 0)) (hsum : ∑ i, g i = s) :
    ∑ i, (g i).natAbs = s.natAbs := by
  zify
  rcases hsign with h | h
  · rw [Finset.sum_congr rfl (fun i _ => abs_of_nonneg (h i)), hsum,
      abs_of_nonneg (hsum ▸ Finset.sum_nonneg (fun i _ => h i))]
  · rw [Finset.sum_congr rfl (fun i _ => abs_of_nonpos (h i)), sum_neg_distrib, hsum,
      abs_of_nonpos (hsum ▸ Finset.sum_nonpos (fun i _ => h i))]

/-- **Maximally even chords reach the bound** (`MaximallyEvenReachesBound`, the L1 case of
Tymoczko 2006, SOM Corollary, pp. 11–12), for every maximally even chord on every note clock. -/
theorem IsMaximallyEven.reachesBound [NeZero c] (hd : 0 < d) (hcyc : IsCyclic c d a)
    (hme : IsMaximallyEven a) :
    MaximallyEvenReachesBound (fun j : Fin d => ((a j : ℤ) : ZMod c)) := by
  intro x
  obtain ⟨r, hup, hdown, hsum⟩ := IsMaximallyEven.exists_rotation_oneWay hd hcyc hme x
  refine ⟨r, ?_⟩
  rw [rotationSize_eq_sum]
  rw [Finset.sum_congr rfl (fun i _ =>
    (natAbs_voiceStep (fun j : Fin d => ((a j : ℤ) : ZMod c)) x r i).symm)]
  unfold shortestDistance
  rw [sub_zero]
  apply sum_natAbs_of_oneWay _ _ _ hsum
  rcases le_total 0 ((d : ZMod c) * x).valMinAbs with h0 | h0
  · exact Or.inl (hup h0)
  · exact Or.inr (hdown h0)

/-- Every J-function chord (Clough and Douthett's form of a maximally even chord: `d` notes,
note `i` at `⌊(c i + m) / d⌋`) reaches the bound, on every note clock. -/
theorem jFun_reachesBound [NeZero c] (hd : 0 < d) (m : ℤ) :
    MaximallyEvenReachesBound (fun j : Fin d => ((jFun c d m j : ℤ) : ZMod c)) :=
  IsMaximallyEven.reachesBound hd (isCyclic_jFun (by exact_mod_cast hd) c m)
    (isMaximallyEven_jFun (by exact_mod_cast hd) c m)

/-- The diatonic scale is the J-function chord `jFun 12 7 5`. -/
theorem diatonic_reachesBound : MaximallyEvenReachesBound diatonic := by
  have h : (fun j : Fin 7 => ((jFun 12 7 5 j : ℤ) : ZMod 12)) = diatonic := by decide
  exact h ▸ jFun_reachesBound (by norm_num) 5

/-- The pentatonic scale is the J-function chord `jFun 12 5 0`. -/
theorem pentatonic_reachesBound : MaximallyEvenReachesBound pentatonic := by
  have h : (fun j : Fin 5 => ((jFun 12 5 0 j : ℤ) : ZMod 12)) = pentatonic := by decide
  exact h ▸ jFun_reachesBound (by norm_num) 0

/-- The diminished seventh chord is the J-function chord `jFun 12 4 0`. -/
theorem diminishedSeventh_reachesBound : MaximallyEvenReachesBound diminishedSeventh := by
  have h : (fun j : Fin 4 => ((jFun 12 4 0 j : ℤ) : ZMod 12)) = diminishedSeventh := by decide
  exact h ▸ jFun_reachesBound (by norm_num) 0

/-! ### On the seven steps of a scale

Read on the 7 steps of a diatonic scale, the triad is the J-function chord `jFun 7 3 0`
(steps 0, 2, 4) and the seventh chord `jFun 7 4 3` (steps 0, 2, 4, 6). The total move
`(d x).valMinAbs`, in scale steps, for the progressions by falling third (`x = -2`), falling
fifth (`x = -4`) and rising step (`x = 1`): triads `1, 2, 3` (voices up), seventh chords
`-1, -2, -3` (voices down). -/

theorem diatonicTriad_steps : (fun j : Fin 3 => jFun 7 3 0 j) = ![0, 2, 4] := by decide

theorem diatonicSeventh_steps : (fun j : Fin 4 => jFun 7 4 3 j) = ![0, 2, 4, 6] := by decide

theorem triad_totals :
    ((3 : ZMod 7) * (-2)).valMinAbs = 1 ∧ ((3 : ZMod 7) * (-4)).valMinAbs = 2 ∧
      ((3 : ZMod 7) * 1).valMinAbs = 3 := by decide

theorem seventh_totals :
    ((4 : ZMod 7) * (-2)).valMinAbs = -1 ∧ ((4 : ZMod 7) * (-4)).valMinAbs = -2 ∧
      ((4 : ZMod 7) * 1).valMinAbs = -3 := by decide

/-- **Strong triad progressions voice-lead upward**: on the 7 steps of a scale, the triad
moved down a third, down a fifth or up a step has a smallest voice leading in which no voice
moves down (Tymoczko 2011, p. 233). -/
theorem triad_strong_up (x : ZMod 7) (hx : x = -2 ∨ x = -4 ∨ x = 1) :
    ∃ r : Fin 3, ∀ i, 0 ≤ voiceStep (fun j : Fin 3 => ((jFun 7 3 0 j : ℤ) : ZMod 7)) x r i := by
  obtain ⟨r, hup, -, -⟩ := IsMaximallyEven.exists_rotation_oneWay (c := 7) (d := 3)
    (by norm_num) (isCyclic_jFun (by norm_num) 7 0) (isMaximallyEven_jFun (by norm_num) 7 0) x
  exact ⟨r, hup (by rcases hx with rfl | rfl | rfl <;> decide)⟩

/-- **Strong seventh-chord progressions voice-lead downward**: the same moves of the seventh
chord have a smallest voice leading in which no voice moves up (Tymoczko 2011, p. 235). -/
theorem seventh_strong_down (x : ZMod 7) (hx : x = -2 ∨ x = -4 ∨ x = 1) :
    ∃ r : Fin 4, ∀ i, voiceStep (fun j : Fin 4 => ((jFun 7 4 3 j : ℤ) : ZMod 7)) x r i ≤ 0 := by
  obtain ⟨r, -, hdown, -⟩ := IsMaximallyEven.exists_rotation_oneWay (c := 7) (d := 4)
    (by norm_num) (isCyclic_jFun (by norm_num) 7 3) (isMaximallyEven_jFun (by norm_num) 7 3) x
  exact ⟨r, hdown (by rcases hx with rfl | rfl | rfl <;> decide)⟩

end VoiceLeading
