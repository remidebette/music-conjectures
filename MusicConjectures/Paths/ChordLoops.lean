module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Function
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Loops of notes that spell every chord of a family once

Play a closed line of single notes and read every `k` neighbouring notes as a chord. The line
*spells* a family of chords when each chord of the family is read exactly once (`Spells`): it is a
universal cycle for the family, in the sense of Chung, Diaconis and Graham.

## Main statements

* `spells_of_slide`: if every note comes back `m` notes later moved by `u`, a unit of the note
  clock (`ZMod n`, `n` notes to the octave), then the line closes after `m * n` notes and spells its
  first `m` chords in all `n` keys, as soon as these are of different kinds and none is symmetric.
  Lowering the notes of a chord in turn by one step is the case `m = k`, `u = -1`.
* `spells_slide_iff`: that condition is also necessary.
* `spells_diatonic`: on 12 notes, take any shape of 3 to 6 degrees of the major scale
  (1-3-5, 1-3-5-7, 1-4-5, ...). One line spells every chord that this shape takes, on every degree
  of every major key, each once. The line moves the notes of the shape up a semitone in turn, in
  the order of the chain of fifths: changing key by a fifth moves one note by a semitone.
  `spells_triads` and `spells_sevenths` name the kinds: major, minor, diminished; and `maj7`, `7`,
  `m7`, `m7♭5`.

Ours: the statements. The kinds of a shape are as many as its notes by "cardinality equals
variety", `MaximallyEven.IsMaximallyEven.ncard_range_stepRun` for neighbouring degrees; here they
are compared by the kernel.

## Sources

* F. Chung, P. Diaconis, R. Graham, "Universal cycles for combinatorial structures", *Discrete
  Math.* 110 (1992) 43–59 (universal cycles).
* D. V. Feldman, "The Missing Zigzag: Cycles of Semitone Trichords and a Conservation Law in Equal
  Temperament", [arXiv:2609.26114](https://arxiv.org/abs/2609.26114): loops that read each kind of
  chord with a semitone once, in any key (Definition 4.1); patterns of steps that close only after
  several rounds (§5.1).
* J. Clough, G. Myerson, "Variety and multiplicity in diatonic systems", *J. Music Theory* 29
  (1985) 249–270, Theorem 1, p. 260.
-/

@[expose] public section

namespace ChordLoops

variable {n : ℕ}

/-- The chord read at place `i` of a line of notes: the notes `i, i + 1, …, i + k - 1`. -/
def window (x : ℕ → ZMod n) (k i : ℕ) : Finset (ZMod n) :=
  (Finset.range k).image fun j => x (i + j)

/-- A chord moved up by `r`. -/
def up (r : ZMod n) (S : Finset (ZMod n)) : Finset (ZMod n) := S.image (· + r)

/-- The line `x`, closed after `N` notes, spells the family `C`: read `k` notes at a time, it gives
every chord of `C` once, and no other. -/
structure Spells (x : ℕ → ZMod n) (k N : ℕ) (C : Set (Finset (ZMod n))) : Prop where
  /-- The line closes after `N` notes. -/
  periodic : ∀ i, x (i + N) = x i
  /-- Each chord of the family is read at one place. -/
  bijOn : Set.BijOn (window x k) (Set.Iio N) C

@[simp] theorem up_zero (S : Finset (ZMod n)) : up 0 S = S := by simp [up]

theorem up_up (r s : ZMod n) (S : Finset (ZMod n)) : up r (up s S) = up (s + r) S := by
  simp only [up, Finset.image_image]
  congr 1
  funext a
  simp [add_assoc]

theorem up_injective (r : ZMod n) : Function.Injective (up r) :=
  Finset.image_injective (add_left_injective r)

/-- A line whose notes come back moved by `u`, `m` notes later, after `q` rounds. -/
theorem slide_mul {x : ℕ → ZMod n} {m : ℕ} {u : ZMod n} (hx : ∀ i, x (i + m) = x i + u)
    (i q : ℕ) : x (i + m * q) = x i + (q : ZMod n) * u := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc, hx, ih]
    push_cast
    ring

theorem window_slide {x : ℕ → ZMod n} {m : ℕ} {u : ZMod n} (hx : ∀ i, x (i + m) = x i + u)
    (k i q : ℕ) : window x k (i + m * q) = up ((q : ZMod n) * u) (window x k i) := by
  simp only [window, up, Finset.image_image]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [← slide_mul hx]
  congr 1
  omega

/-- The first `m` chords of a line, in all keys. -/
def firstChords (x : ℕ → ZMod n) (k m : ℕ) : Set (Finset (ZMod n)) :=
  {t | ∃ j < m, ∃ r : ZMod n, t = up r (window x k j)}

/-- **Sliding loops.** If each note comes back `m` notes later moved by a unit `u`, and the first
`m` chords are of different kinds, none of them symmetric, then the line closes after `m * n` notes
and spells these chords in all `n` keys. -/
theorem spells_of_slide [NeZero n] {x : ℕ → ZMod n} {k m : ℕ} {u : ZMod n} (hm : 0 < m)
    (hu : IsUnit u) (hx : ∀ i, x (i + m) = x i + u)
    (hkinds : ∀ i < m, ∀ j < m, ∀ r : ZMod n,
      window x k i = up r (window x k j) → i = j ∧ r = 0) :
    Spells x k (m * n) (firstChords x k m) := by
  refine ⟨fun i => by rw [slide_mul hx]; simp, ?_, ?_, ?_⟩
  · intro i _
    refine ⟨i % m, Nat.mod_lt _ hm, ((i / m : ℕ) : ZMod n) * u, ?_⟩
    rw [← window_slide hx, Nat.mod_add_div]
  · intro i hi j hj hij
    have hi' : i / m < n := Nat.div_lt_of_lt_mul hi
    have hj' : j / m < n := Nat.div_lt_of_lt_mul hj
    rw [← Nat.mod_add_div i m, ← Nat.mod_add_div j m, window_slide hx, window_slide hx] at hij
    have h := hkinds (i % m) (Nat.mod_lt _ hm) (j % m) (Nat.mod_lt _ hm)
      (((j / m : ℕ) : ZMod n) * u - ((i / m : ℕ) : ZMod n) * u)
      (up_injective (((i / m : ℕ) : ZMod n) * u) (by rw [hij, up_up, sub_add_cancel]))
    have hq : ((j / m : ℕ) : ZMod n) = ((i / m : ℕ) : ZMod n) :=
      hu.mul_right_cancel (sub_eq_zero.1 h.2)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hq
    rw [← Nat.mod_add_div i m, ← Nat.mod_add_div j m, h.1, hq]
  · rintro _ ⟨j, hj, r, rfl⟩
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    refine ⟨j + m * (r * v).val, ?_, ?_⟩
    · have hlt : (r * v).val < n := ZMod.val_lt _
      calc j + m * (r * v).val < m + m * (r * v).val := by omega
        _ = m * ((r * v).val + 1) := by ring
        _ ≤ m * n := Nat.mul_le_mul_left _ hlt
    · rw [window_slide hx, ZMod.natCast_zmod_val, mul_assoc, hv, mul_one]

/-- For a sliding line, different kinds without symmetry are also necessary. -/
theorem spells_slide_iff [NeZero n] {x : ℕ → ZMod n} {k m : ℕ} {u : ZMod n} (hm : 0 < m)
    (hu : IsUnit u) (hx : ∀ i, x (i + m) = x i + u) :
    Spells x k (m * n) (firstChords x k m) ↔ ∀ i < m, ∀ j < m, ∀ r : ZMod n,
      window x k i = up r (window x k j) → i = j ∧ r = 0 := by
  refine ⟨fun h i hi j hj r hr => ?_, spells_of_slide hm hu hx⟩
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hlt : (r * v).val < n := ZMod.val_lt _
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hw : window x k (j + m * (r * v).val) = up r (window x k j) := by
    rw [window_slide hx, ZMod.natCast_zmod_val, mul_assoc, hv, mul_one]
  have hmem : j + m * (r * v).val < m * n :=
    calc j + m * (r * v).val < m + m * (r * v).val := by omega
      _ = m * ((r * v).val + 1) := by ring
      _ ≤ m * n := Nat.mul_le_mul_left _ hlt
  have hi' : i < m * n := lt_of_lt_of_le hi (Nat.le_mul_of_pos_right _ hn)
  have he : i = j + m * (r * v).val := h.bijOn.injOn hi' hmem (hr.trans hw.symm)
  have hz : (r * v).val = 0 := by
    by_contra h0
    have : m * 1 ≤ m * (r * v).val := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero h0)
    omega
  refine ⟨by simpa [hz] using he, ?_⟩
  rw [ZMod.val_eq_zero] at hz
  calc r = r * v * u := by rw [mul_assoc, hv, mul_one]
    _ = 0 := by rw [hz, zero_mul]

/-- The line that starts with the notes of `l` and moves them in turn by `u`. -/
def slide (l : List (ZMod n)) (u : ZMod n) (i : ℕ) : ZMod n :=
  l.getD (i % l.length) 0 + ((i / l.length : ℕ) : ZMod n) * u

theorem slide_add_length {l : List (ZMod n)} (hl : 0 < l.length) (u : ZMod n) (i : ℕ) :
    slide l u (i + l.length) = slide l u i + u := by
  simp only [slide, Nat.add_mod_right, Nat.add_div_right _ hl, Nat.cast_succ]
  ring

/-! ### Chords of the major scale, on 12 notes -/

/-- The notes of C major, by degree: C D E F G A B. -/
def major : ZMod 7 → ZMod 12 := ![0, 2, 4, 5, 7, 9, 11]

/-- The chord that the shape `D` (a set of degrees) takes from degree `i` of the major scale on
`r`. -/
def degreeChord (D : Finset (ZMod 7)) (r : ZMod 12) (i : ZMod 7) : Finset (ZMod 12) :=
  D.image fun e => r + major (i + e)

/-- Every chord that the shape `D` takes, on every degree of every major key. -/
def diatonicChords (D : Finset (ZMod 7)) : Set (Finset (ZMod 12)) :=
  {t | ∃ r i, t = degreeChord D r i}

/-- The notes of the shape in C major, in the order of the chain of fifths F C G D A E B. -/
def fifthsOrder (D : Finset (ZMod 7)) : List (ZMod 12) :=
  ((List.range 7).filter fun p : ℕ => (3 + 4 * p : ZMod 7) ∈ D).map fun p : ℕ => 5 + 7 * p

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- The finite facts on the 98 shapes of 3 to 6 degrees, checked by the kernel. -/
theorem diatonic_check : ∀ D : Finset (ZMod 7), 3 ≤ D.card → D.card ≤ 6 →
    (fifthsOrder D).length = D.card ∧
    (∀ i < D.card, ∀ j < D.card, ∀ r : ZMod 12,
      slide (fifthsOrder D) 1 j + r ∈ window (slide (fifthsOrder D) 1) D.card i →
      window (slide (fifthsOrder D) 1) D.card i =
        up r (window (slide (fifthsOrder D) 1) D.card j) → i = j ∧ r = 0) ∧
    (∀ i < D.card, ∃ s d, window (slide (fifthsOrder D) 1) D.card i = degreeChord D s d) ∧
    ∀ d, ∃ j < D.card, ∃ s, degreeChord D 0 d =
      up s (window (slide (fifthsOrder D) 1) D.card j) := by
  decide +kernel

theorem up_degreeChord (D : Finset (ZMod 7)) (r s : ZMod 12) (i : ZMod 7) :
    up s (degreeChord D r i) = degreeChord D (r + s) i := by
  simp only [up, degreeChord, Finset.image_image]
  congr 1
  funext e
  simp only [Function.comp_apply]
  ring

/-- **The chords of the major scale.** For every shape of 3 to 6 degrees, one closed line spells
all the chords this shape takes, on every degree of every major key, each once. -/
theorem spells_diatonic (D : Finset (ZMod 7)) (h3 : 3 ≤ D.card) (h6 : D.card ≤ 6) :
    Spells (slide (fifthsOrder D) 1) D.card (D.card * 12) (diatonicChords D) := by
  obtain ⟨hl, hk, h1, h2⟩ := diatonic_check D h3 h6
  have hx : ∀ i, slide (fifthsOrder D) 1 (i + D.card) = slide (fifthsOrder D) 1 i + 1 := by
    intro i
    have := slide_add_length (l := fifthsOrder D) (by omega) 1 i
    rwa [hl] at this
  have hs := spells_of_slide (by omega) isUnit_one hx fun i hi j hj r hr =>
    hk i hi j hj r (hr ▸ Finset.mem_image_of_mem _
      (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩)) hr
  have he : firstChords (slide (fifthsOrder D) 1) D.card D.card = diatonicChords D := by
    ext t
    constructor
    · rintro ⟨j, hj, r, rfl⟩
      obtain ⟨s, d, hd⟩ := h1 j hj
      exact ⟨s + r, d, by rw [hd, up_degreeChord]⟩
    · rintro ⟨r, d, rfl⟩
      obtain ⟨j, hj, s, hs⟩ := h2 d
      refine ⟨j, hj, s + r, ?_⟩
      rw [← up_up, ← hs, up_degreeChord, zero_add]
  rwa [he] at hs

/-- The chords of the kinds `K` in all 12 keys. -/
def inAllKeys (K : List (Finset (ZMod 12))) : Set (Finset (ZMod 12)) :=
  {t | ∃ S ∈ K, ∃ r, t = up r S}

theorem diatonicChords_eq {D : Finset (ZMod 7)} {K : List (Finset (ZMod 12))}
    (h1 : ∀ d, ∃ S ∈ K, ∃ r, degreeChord D 0 d = up r S)
    (h2 : ∀ S ∈ K, ∃ r d, S = degreeChord D r d) : diatonicChords D = inAllKeys K := by
  ext t
  constructor
  · rintro ⟨r, d, rfl⟩
    obtain ⟨S, hS, s, hs⟩ := h1 d
    exact ⟨S, hS, s + r, by rw [← up_up, ← hs, up_degreeChord, zero_add]⟩
  · rintro ⟨S, hS, r, rfl⟩
    obtain ⟨s, d, rfl⟩ := h2 S hS
    exact ⟨s + r, d, up_degreeChord D s r d⟩

set_option maxRecDepth 100000 in
/-- A line of 36 notes spells every major, minor and diminished triad once. -/
theorem spells_triads : Spells (slide (fifthsOrder {0, 2, 4}) 1) 3 36
    (inAllKeys [{0, 4, 7}, {0, 3, 7}, {0, 3, 6}]) := by
  rw [← diatonicChords_eq (D := {0, 2, 4}) (by decide +kernel) (by decide +kernel)]
  exact spells_diatonic {0, 2, 4} (by decide) (by decide)

set_option maxRecDepth 100000 in
/-- A line of 48 notes spells every major, dominant, minor and half-diminished seventh once. -/
theorem spells_sevenths : Spells (slide (fifthsOrder {0, 2, 4, 6}) 1) 4 48
    (inAllKeys [{0, 4, 7, 11}, {0, 4, 7, 10}, {0, 3, 7, 10}, {0, 3, 6, 10}]) := by
  rw [← diatonicChords_eq (D := {0, 2, 4, 6}) (by decide +kernel) (by decide +kernel)]
  exact spells_diatonic {0, 2, 4, 6} (by decide) (by decide)

end ChordLoops
