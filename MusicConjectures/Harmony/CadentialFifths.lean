module

public import MusicConjectures.Harmony.CadentialSets
public import Mathlib.Tactic.LinearCombination

/-!
# Why a major key is settled by the same chords in every tuning

A major key has 5 minimal cadential sets of triads and 3 of chords in fourths
(`CadentialSets.lean`) on 12, 19, 24 and 31 notes alike. Here is the reason, for every tuning with tones of `a` steps and diatonic semitones of `b` steps: 5 tones and 2 semitones, so
`5 * a + 2 * b` notes.

**The seven notes of a major key are seven fifths in a row** (`majorKey_eq_fifths`): F C G D A E B,
the key note being the second. A fifth up in the keys slides this window by one place. So the keys
that hold a given chord are neighbours on the line of fifths. In C major, for the triads
(`keysHolding_tertian`):

* F and Dm leave the keys of B♭, F and C; C and Am those of F, C and G; G and Em those of C, G and
  D;
* B° leaves C alone.

C alone is left exactly when B° is heard, or one of the first pair and one of the third: `1 + 2 * 2`
sets. C and Am never help. For the chords in fourths, the two chords that hold both F and B settle
the key alone, and the two outer chords among the others settle it together: `2 + 1` sets.

* `minimalCadential_tertian` : the five sets, whenever `b ≠ a` and `b ≠ 2 * a`.
* `minimalCadential_quartal` : the three sets, whenever `b ≠ a` and `b ≠ 3 * a`.
* `card_minimalCadential_of_lt` : 5 and 3 in every tuning whose semitone is smaller than its tone.
* `major12_eq_majorKey`, `major19_eq_majorKey`, `major24_eq_majorKey`, `major31_eq_majorKey` : the
  major scales on 12, 19, 24 and 31 notes are the tunings with tones and semitones of 2 and 1, 3
  and 2, 4 and 2, 5 and 3 steps, so the three statements above hold for them.

**Where it stops.** With `b = a` (7 equal steps) there is only one key. With `b = 2 * a` the
diminished triad divides the octave in three equal parts, so it belongs to three keys; with
`b = 3 * a` the two chords in fourths that hold F and B have the same shape. The smallest tuning
of each kind is computed: `minimalCadential_seven`, `card_minimalCadential_nine`,
`card_minimalCadential_eleven`.

Cadential sets are from G. Mazzola, *The Topos of Music*, Birkhäuser, 2002
(doi:10.1007/978-3-0348-8141-8), and D. Flieder, *Mathematical principles of a generalized tonal
practice*, arXiv:2609.22975, Definition 5.3 (p. 51) and Example 5.3 (pp. 52–53). The statements for
every tuning are ours.
-/

@[expose] public section

namespace OrbitCover

open Finset

/-- The major scale with tones of `a` steps and semitones of `b` steps. -/
def majorOf (a b : ℕ) : ZMod 7 → ℕ :=
  ![0, a, 2 * a, 2 * a + b, 3 * a + b, 4 * a + b, 5 * a + b]

/-- The same scale on the note clock. -/
def majorKey (a b : ℕ) : ZMod 7 → ZMod (5 * a + 2 * b) := fun i => (majorOf a b i : ℕ)

/-- The place of each degree on the line of fifths, from the key note: F is one fifth below C, B is
five above. -/
def fifths : ZMod 7 → ℤ := ![0, 2, 4, -1, 1, 3, 5]

/-- **The seven notes of a major key are seven fifths in a row.** -/
theorem majorKey_eq_fifths (a b : ℕ) (i : ZMod 7) :
    majorKey a b i =
      (fifths i : ZMod (5 * a + 2 * b)) * ((3 * a + b : ℕ) : ZMod (5 * a + 2 * b)) := by
  have h : (5 * a + 2 * b : ZMod (5 * a + 2 * b)) = 0 := by
    exact_mod_cast ZMod.natCast_self (5 * a + 2 * b)
  fin_cases i <;> simp [majorKey, majorOf, fifths]
  · linear_combination -h
  · linear_combination -2 * h
  · linear_combination h
  · linear_combination -h
  · linear_combination -2 * h

/-! ### Two chords of three notes that are the same -/

/-- Two chords of three notes, each given by its first note and the two intervals above it, are the
same only in three ways: with the same first note, or as inversions of each other. -/
theorem chord_eq_cases {N x y x' y' : ℕ} {u t : ZMod N} (hx : 0 < x) (hxy : x < y) (hy : y < N)
    (hx' : 0 < x') (hxy' : x' < y') (hy' : y' < N)
    (h : ({u, u + x, u + y} : Finset (ZMod N)) = {t, t + x', t + y'}) :
    (t = u ∧ x = x' ∧ y = y') ∨ (y = x + x' ∧ N = x + y') ∨ (N = y + x' ∧ N + x = y + y') := by
  have mem : ∀ w ∈ ({u, u + x, u + y} : Finset (ZMod N)),
      ∃ p : ℕ, (p = 0 ∨ p = x' ∨ p = y') ∧ w = t + p := by
    intro w hw
    rw [h] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with hw | hw | hw
    · exact ⟨0, by simp, by simpa using hw⟩
    · exact ⟨x', by simp, hw⟩
    · exact ⟨y', by simp, hw⟩
  have e : ∀ {p q z : ℕ}, p < N → q < N → z < N → u = t + p → u + z = t + q →
      p + z = q ∨ p + z = q + N := by
    intro p q z h1 h2 h3 h4 h5
    have h6 : ((p + z : ℕ) : ZMod N) = (q : ℕ) := by
      push_cast; linear_combination h5 - h4
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h2] at h6
    rcases lt_or_ge (p + z) N with h7 | h7
    · rw [Nat.mod_eq_of_lt h7] at h6; exact .inl h6
    · rw [Nat.mod_eq_sub_mod h7, Nat.mod_eq_of_lt (by omega)] at h6
      exact .inr (by omega)
  obtain ⟨p, hp, hu⟩ := mem u (by simp)
  obtain ⟨q, hq, hv⟩ := mem (u + x) (by simp)
  obtain ⟨r, hr, hw⟩ := mem (u + y) (by simp)
  have e1 := e (by omega) (by omega) (by omega) hu hv
  have e2 := e (by omega) (by omega) hy hu hw
  rcases hp with rfl | hp
  · exact .inl ⟨by simpa using hu.symm, by omega, by omega⟩
  · omega

/-! ### The keys that hold a chord -/

variable {a b : ℕ}

/-- The chord on `i` made of the degrees `i`, `i + m` and `i + m'`. -/
theorem chordOn_three {N : ℕ} (σ : ZMod 7 → ZMod N) (m m' i : ZMod 7) :
    chordOn σ {0, m, m'} i = {σ i, σ (i + m), σ (i + m')} := by
  simp [chordOn, translate, image_insert, add_comm]

/-- The shape of the triad on each degree: major, minor or diminished. -/
def triadShape : ZMod 7 → Fin 3 := ![0, 1, 1, 0, 0, 1, 2]

/-- The shape of the chord in fourths on each degree: two equal fourths, or one of the two chords
that hold F and B. -/
def quartalShape : ZMod 7 → Fin 3 := ![0, 1, 1, 2, 1, 1, 1]

theorem majorKey_add {i j : ZMod 7} {z : ℕ}
    (h : majorOf a b i + z = majorOf a b j ∨ majorOf a b i + z = majorOf a b j + (5 * a + 2 * b)) :
    majorKey a b j = majorKey a b i + (z : ℕ) := by
  unfold majorKey
  rw [← Nat.cast_add]
  rcases h with h | h
  · rw [h]
  · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The two intervals of the triad on each degree. -/
def triadSteps (a b : ℕ) : ZMod 7 → ℕ × ℕ :=
  ![(2 * a, 3 * a + b), (a + b, 3 * a + b), (a + b, 3 * a + b), (2 * a, 3 * a + b),
    (2 * a, 3 * a + b), (a + b, 3 * a + b), (a + b, 2 * a + 2 * b)]

/-- The two intervals of the chord in fourths on each degree. -/
def quartalSteps (a b : ℕ) : ZMod 7 → ℕ × ℕ :=
  ![(2 * a + b, 5 * a + b), (2 * a + b, 4 * a + 2 * b), (2 * a + b, 4 * a + 2 * b),
    (3 * a, 5 * a + b), (2 * a + b, 4 * a + 2 * b), (2 * a + b, 4 * a + 2 * b),
    (2 * a + b, 4 * a + 2 * b)]

theorem chordOn_tertian (i : ZMod 7) :
    chordOn (majorKey a b) tertian i = {majorKey a b i,
      majorKey a b i + ((triadSteps a b i).1 : ℕ),
      majorKey a b i + ((triadSteps a b i).2 : ℕ)} := by
  rw [tertian, chordOn_three, majorKey_add (i := i) (j := i + 2) (z := (triadSteps a b i).1),
    majorKey_add (i := i) (j := i + 4) (z := (triadSteps a b i).2)]
  · rw [show i + 4 = (![4, 5, 6, 0, 1, 2, 3] : ZMod 7 → ZMod 7) i by fin_cases i <;> rfl]
    fin_cases i <;> simp [majorOf, triadSteps] <;> omega
  · rw [show i + 2 = (![2, 3, 4, 5, 6, 0, 1] : ZMod 7 → ZMod 7) i by fin_cases i <;> rfl]
    fin_cases i <;> simp [majorOf, triadSteps] <;> omega

theorem chordOn_quartal (i : ZMod 7) :
    chordOn (majorKey a b) quartal i = {majorKey a b i,
      majorKey a b i + ((quartalSteps a b i).1 : ℕ),
      majorKey a b i + ((quartalSteps a b i).2 : ℕ)} := by
  rw [quartal, chordOn_three, majorKey_add (i := i) (j := i + 3) (z := (quartalSteps a b i).1),
    majorKey_add (i := i) (j := i + 6) (z := (quartalSteps a b i).2)]
  · rw [show i + 6 = (![6, 0, 1, 2, 3, 4, 5] : ZMod 7 → ZMod 7) i by fin_cases i <;> rfl]
    fin_cases i <;> simp [majorOf, quartalSteps] <;> omega
  · rw [show i + 3 = (![3, 4, 5, 6, 0, 1, 2] : ZMod 7 → ZMod 7) i by fin_cases i <;> rfl]
    fin_cases i <;> simp [majorOf, quartalSteps] <;> omega

theorem shiftChord_three {N : ℕ} (s u v w : ZMod N) :
    shiftChord s {u, u + v, u + w} = {u + s, u + s + v, u + s + w} := by
  simp only [shiftChord, image_insert, image_singleton, add_right_comm]

/-- A key holds the triad on `i`, as its triad on `j`, exactly when the two triads have the same
shape and the same first note. -/
theorem holds_tertian (ha : 0 < a) (hb : 0 < b) (h1 : b ≠ a) (h2 : b ≠ 2 * a)
    (s : ZMod (5 * a + 2 * b)) (i j : ZMod 7) :
    chordOn (majorKey a b) tertian i = shiftChord s (chordOn (majorKey a b) tertian j) ↔
      triadShape i = triadShape j ∧ majorKey a b j + s = majorKey a b i := by
  rw [chordOn_tertian, chordOn_tertian, shiftChord_three]
  constructor
  · intro h
    have hs : ∀ k, 0 < (triadSteps a b k).1 ∧ (triadSteps a b k).1 < (triadSteps a b k).2 ∧
        (triadSteps a b k).2 < 5 * a + 2 * b := by
      intro k; fin_cases k <;> simp [triadSteps] <;> omega
    have hc := chord_eq_cases (hs i).1 (hs i).2.1 (hs i).2.2 (hs j).1 (hs j).2.1 (hs j).2.2 h
    have key : (triadSteps a b i = triadSteps a b j → triadShape i = triadShape j) ∧
        ¬ ((triadSteps a b i).2 = (triadSteps a b i).1 + (triadSteps a b j).1 ∧
          5 * a + 2 * b = (triadSteps a b i).1 + (triadSteps a b j).2) ∧
        ¬ (5 * a + 2 * b = (triadSteps a b i).2 + (triadSteps a b j).1 ∧
          5 * a + 2 * b + (triadSteps a b i).1 = (triadSteps a b i).2 + (triadSteps a b j).2) := by
      clear h hc hs
      fin_cases i <;> fin_cases j <;> simp [triadSteps, triadShape] <;> omega
    rcases hc with ⟨h3, h4, h5⟩ | h3 | h3
    · exact ⟨key.1 (Prod.ext h4 h5), h3⟩
    · exact absurd h3 key.2.1
    · exact absurd h3 key.2.2
  · rintro ⟨h3, h4⟩
    have : triadSteps a b i = triadSteps a b j := by
      revert h3; clear h4
      fin_cases i <;> fin_cases j <;> simp [triadSteps, triadShape]
    rw [h4, this]

theorem holds_quartal (ha : 0 < a) (hb : 0 < b) (h1 : b ≠ a) (h2 : b ≠ 3 * a)
    (s : ZMod (5 * a + 2 * b)) (i j : ZMod 7) :
    chordOn (majorKey a b) quartal i = shiftChord s (chordOn (majorKey a b) quartal j) ↔
      quartalShape i = quartalShape j ∧ majorKey a b j + s = majorKey a b i := by
  rw [chordOn_quartal, chordOn_quartal, shiftChord_three]
  constructor
  · intro h
    have hs : ∀ k, 0 < (quartalSteps a b k).1 ∧ (quartalSteps a b k).1 < (quartalSteps a b k).2 ∧
        (quartalSteps a b k).2 < 5 * a + 2 * b := by
      intro k; fin_cases k <;> simp [quartalSteps] <;> omega
    have hc := chord_eq_cases (hs i).1 (hs i).2.1 (hs i).2.2 (hs j).1 (hs j).2.1 (hs j).2.2 h
    have key : (quartalSteps a b i = quartalSteps a b j → quartalShape i = quartalShape j) ∧
        ¬ ((quartalSteps a b i).2 = (quartalSteps a b i).1 + (quartalSteps a b j).1 ∧
          5 * a + 2 * b = (quartalSteps a b i).1 + (quartalSteps a b j).2) ∧
        ¬ (5 * a + 2 * b = (quartalSteps a b i).2 + (quartalSteps a b j).1 ∧
          5 * a + 2 * b + (quartalSteps a b i).1 =
            (quartalSteps a b i).2 + (quartalSteps a b j).2) := by
      clear h hc hs
      fin_cases i <;> fin_cases j <;> simp [quartalSteps, quartalShape] <;> omega
    rcases hc with ⟨h3, h4, h5⟩ | h3 | h3
    · exact ⟨key.1 (Prod.ext h4 h5), h3⟩
    · exact absurd h3 key.2.1
    · exact absurd h3 key.2.2
  · rintro ⟨h3, h4⟩
    have : quartalSteps a b i = quartalSteps a b j := by
      revert h3; clear h4
      fin_cases i <;> fin_cases j <;> simp [quartalSteps, quartalShape]
    rw [h4, this]

/-! ### From the keys to the line of fifths -/

/-- The keys that hold the chord on `i`, as a number of fifths up from the key on 0. -/
def keysHolding (shape : ZMod 7 → Fin 3) (i : ZMod 7) : Finset ℤ :=
  (univ.filter fun j => shape i = shape j).image fun j => fifths i - fifths j

/-- In C major: B♭, F, C hold F and Dm; F, C, G hold C and Am; C, G, D hold G and Em; C alone holds
the diminished triad on B. -/
theorem keysHolding_tertian :
    keysHolding triadShape 3 = {-2, -1, 0} ∧ keysHolding triadShape 1 = {-2, -1, 0} ∧
    keysHolding triadShape 0 = {-1, 0, 1} ∧ keysHolding triadShape 5 = {-1, 0, 1} ∧
    keysHolding triadShape 4 = {0, 1, 2} ∧ keysHolding triadShape 2 = {0, 1, 2} ∧
    keysHolding triadShape 6 = {0} := by
  decide

/-- Fewer than nine fifths up never come back to the first note, unless the steps are all equal. -/
theorem fifths_ne_zero (ha : 0 < a) (hb : 0 < b) (h1 : b ≠ a) {k : ℤ} (hk : k.natAbs ≤ 8)
    (h : (k : ZMod (5 * a + 2 * b)) * ((3 * a + b : ℕ) : ZMod (5 * a + 2 * b)) = 0) : k = 0 := by
  have h' : ((k * (3 * a + b : ℕ) : ℤ) : ZMod (5 * a + 2 * b)) = 0 := by push_cast at h ⊢; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  obtain ⟨c, hc⟩ := h'
  push_cast at hc
  have hk1 : -8 ≤ k := by omega
  have hk2 : k ≤ 8 := by omega
  have hc1 : -6 < c := by by_contra! H; interval_cases k <;> nlinarith
  have hc2 : c < 6 := by by_contra! H; interval_cases k <;> nlinarith
  interval_cases k <;> interval_cases c <;> omega

/-- **Cadential on the line of fifths**: a set of chords settles the key when the keys that hold
them have only the key itself in common. -/
theorem cadentialDegrees_iff {A : Finset (ZMod 7)} {shape : ZMod 7 → Fin 3}
    (ha : 0 < a) (hb : 0 < b) (h1 : b ≠ a)
    (hA : ∀ (s : ZMod (5 * a + 2 * b)) (i j : ZMod 7),
      chordOn (majorKey a b) A i = shiftChord s (chordOn (majorKey a b) A j) ↔
        shape i = shape j ∧ majorKey a b j + s = majorKey a b i)
    (hsmall : ∀ i, ∀ k ∈ keysHolding shape i, -4 ≤ k ∧ k ≤ 4)
    (hone : ∀ k, (∀ i, k ∈ keysHolding shape i) → k = 0) (S : Finset (ZMod 7)) :
    CadentialDegrees (majorKey a b) A S ↔
      S.Nonempty ∧ ∀ k ∈ Icc (-4 : ℤ) 4, (∀ i ∈ S, k ∈ keysHolding shape i) → k = 0 := by
  -- a key that holds the chord on `i` is some fifths away
  have hold : ∀ (s : ZMod (5 * a + 2 * b)) (i : ZMod 7),
      (∃ j, chordOn (majorKey a b) A i = shiftChord s (chordOn (majorKey a b) A j)) ↔
        ∃ k ∈ keysHolding shape i, s = (k : ZMod (5 * a + 2 * b)) * ((3 * a + b : ℕ) : _) := by
    intro s i
    simp only [hA, keysHolding, mem_image, mem_filter, mem_univ, true_and, exists_exists_and_eq_and]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    rw [majorKey_eq_fifths, majorKey_eq_fifths]
    push_cast
    constructor <;> intro h <;> linear_combination h
  have inj : ∀ {k l : ℤ}, (-4 ≤ k ∧ k ≤ 4) → (-4 ≤ l ∧ l ≤ 4) →
      (k : ZMod (5 * a + 2 * b)) * ((3 * a + b : ℕ) : ZMod (5 * a + 2 * b)) =
        (l : ZMod (5 * a + 2 * b)) * ((3 * a + b : ℕ) : ZMod (5 * a + 2 * b)) → k = l := by
    intro k l hk hl h
    have := fifths_ne_zero ha hb h1 (k := k - l) (by omega)
      (by push_cast at h ⊢; linear_combination h)
    omega
  have hzero : ∀ i, (0 : ℤ) ∈ keysHolding shape i := fun i =>
    mem_image.mpr ⟨i, by simp, sub_self _⟩
  unfold CadentialDegrees
  simp only [hold]
  constructor
  · intro h
    have back : ∀ k : ℤ, (-4 ≤ k ∧ k ≤ 4) → (∀ i ∈ S, k ∈ keysHolding shape i) → k = 0 := by
      intro k hk hS
      refine hone k fun i => ?_
      obtain ⟨l, hl, e⟩ := h _ (fun i hi => ⟨k, hS i hi, rfl⟩) i
      rwa [inj hk (hsmall i l hl) e]
    refine ⟨?_, fun k hk => back k (mem_Icc.mp hk)⟩
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    exact one_ne_zero (back 1 (by norm_num) (by simp [hS]))
  · rintro ⟨⟨i₀, hi₀⟩, h⟩ s hs i
    obtain ⟨k, hk, rfl⟩ := hs i₀ hi₀
    have : k = 0 := by
      refine h k (mem_Icc.mpr (hsmall i₀ k hk)) fun j hj => ?_
      obtain ⟨l, hl, e⟩ := hs j hj
      rwa [inj (hsmall i₀ k hk) (hsmall j l hl) e]
    exact ⟨0, hzero i, by rw [this]⟩

/-! ### The counts -/

/-- **The triads that settle a major key, in every tuning**: the one on the seventh degree alone, or
one of those on 4 and 2 with one of those on 5 and 3 (degrees counted from 0 in the statement). -/
theorem minimalCadential_tertian (ha : 0 < a) (hb : 0 < b) (h1 : b ≠ a) (h2 : b ≠ 2 * a)
    [NeZero (5 * a + 2 * b)] :
    minimalCadential (majorKey a b) tertian = {{6}, {3, 4}, {3, 2}, {1, 4}, {1, 2}} := by
  have hone : ∀ k, (∀ i, k ∈ keysHolding triadShape i) → k = 0 := fun k h => by
    simpa [keysHolding_tertian] using h 6
  rw [minimalCadential_eq]
  simp only [cadentialDegrees_iff ha hb h1 (holds_tertian ha hb h1 h2) (by decide) hone]
  decide +kernel

/-- **The chords in fourths that settle a major key, in every tuning**: each of the two that hold
the fourth and the seventh degree alone, or the two on degrees 4 and 6 together. -/
theorem minimalCadential_quartal (ha : 0 < a) (hb : 0 < b) (h1 : b ≠ a) (h2 : b ≠ 3 * a)
    [NeZero (5 * a + 2 * b)] :
    minimalCadential (majorKey a b) quartal = {{0}, {3}, {4, 6}} := by
  have h0 : keysHolding quartalShape 0 = {0} := by decide
  have hone : ∀ k, (∀ i, k ∈ keysHolding quartalShape i) → k = 0 := fun k h => by
    simpa [h0] using h 0
  rw [minimalCadential_eq]
  simp only [cadentialDegrees_iff ha hb h1 (holds_quartal ha hb h1 h2) (by decide) hone]
  decide +kernel

/-- **5 and 3 in every tuning whose semitone is smaller than its tone.** -/
theorem card_minimalCadential_of_lt (hb : 0 < b) (h : b < a) [NeZero (5 * a + 2 * b)] :
    (minimalCadential (majorKey a b) tertian).card = 5 ∧
      (minimalCadential (majorKey a b) quartal).card = 3 := by
  rw [minimalCadential_tertian (by omega) hb (by omega) (by omega),
    minimalCadential_quartal (by omega) hb (by omega) (by omega)]
  decide

/-! ### The tunings of `ChordVocabulary.lean` and `CadentialSets.lean` -/

/-- The major scale on 12 notes: tones of 2 steps, semitones of 1. -/
theorem major12_eq_majorKey : major12 = majorKey 2 1 := by
  funext i; fin_cases i <;> rfl

/-- The major scale on 19 notes: tones of 3 steps, semitones of 2. -/
theorem major19_eq_majorKey : major19 = majorKey 3 2 := by
  funext i; fin_cases i <;> rfl

/-- The major scale on 24 notes: tones of 4 steps, semitones of 2. -/
theorem major24_eq_majorKey : major24 = majorKey 4 2 := by
  funext i; fin_cases i <;> rfl

/-- The major scale on 31 notes: tones of 5 steps, semitones of 3. -/
theorem major31_eq_majorKey : major31 = majorKey 5 3 := by
  funext i; fin_cases i <;> rfl

/-! ### Where it stops -/

/-- Seven equal steps: there is only one key, and nothing has to be heard to settle it. -/
theorem minimalCadential_seven : minimalCadential (majorKey 1 1) tertian = {∅} := by
  rw [minimalCadential_eq]; decide +kernel

/-- Nine notes, the semitone twice the tone: the diminished triad divides the octave in three. -/
theorem card_minimalCadential_nine : (minimalCadential (majorKey 1 2) tertian).card = 10 := by
  rw [minimalCadential_eq]; decide +kernel

/-- Eleven notes, the semitone three times the tone: the two chords in fourths that hold the
fourth and seventh degrees have the same shape. -/
theorem card_minimalCadential_eleven : (minimalCadential (majorKey 1 3) quartal).card = 12 := by
  rw [minimalCadential_eq]; decide +kernel

end OrbitCover
