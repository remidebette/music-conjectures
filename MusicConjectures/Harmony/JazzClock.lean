module

public import MusicConjectures.Harmony.EndingsByOrder
public import MusicConjectures.Grammar.Ambiguity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Guide tones, Coltrane's cycle and the pentatonic window on any note clock

Three jazz facts read as places on the chain of a generator `g` (`ProgressionClock.iv`):

* **Guide tones** (the third and seventh of a seventh chord). When the root falls one place (a
  fifth down), the seventh of the first chord moves 5 places to the third of the next, a diatonic
  half step down; in ii⁷–V⁷ the third of ii⁷ stays as the seventh of V⁷, and in V⁷–Imaj⁷ the third
  of V⁷ stays as the seventh of Imaj⁷ (`guideTones`). These hold on every clock and for every
  generator: they are identities between places.
* **Coltrane's cycle.** Key centres a major third apart (4 places down each time) come back home
  after `k` moves exactly when the order of `g` divides `4k` (`coltrane_returns`); after three
  moves exactly when the order divides 12 (`coltrane_three`). So the cycle closes in three on 12
  notes and does not on 19 or 31 notes with their meantone fifths (`coltrane_clocks`).
* **The pentatonic window.** The minor pentatonic scale is 5 adjacent places on the chain
  (♭3, ♭7, 4, 1, 5: places −3 … 1), and the minor pentatonic a minor third below a chord's root
  (3 places up) is that root's major pentatonic, places 0 … 4 (`pentatonic_shortcut`).
* **Upper structures.** Levine's nine triads over V⁷ are the triads of three scales holding an
  altered tension; on 19 and 31 notes, with his spellings, only II is left
  (`upperStructures_clocks`).
* **The blue third.** Between the minor and the major third there is no note on 12 or 19 notes,
  and one on 31 notes, the neutral third, far out on the chain (`blueThird_clocks`).

Sources: M. Levine, *The Jazz Theory Book*, Sher Music 1995, ch. 10, pp. 219 (the blues scale)
and 236 (the minor-third shortcut); M. Levine, *The Jazz Piano Book*, Sher Music 1989, ch. 14,
pp. 109–124 (guide tones); D. Tymoczko, *A Geometry of Music*, Oxford UP 2011, p. 353 (guide
tones in ii⁷–V⁷–Imaj⁷); D. Temperley, *The Musical Language of Rock*, Oxford UP 2018, §5.4, p. 105
(blue notes between ♭3 and 3); *Open Music Theory*, version 2, pp. 569–575.
-/

@[expose] public section

namespace ProgressionClock

variable {n : ℕ} (g : ZMod n)

/-- **Guide tones, on every clock.** With roots `r` then `r - 1` (down a fifth): the seventh of a
dominant or minor seventh chord moves to the major third of the next chord by `iv g 5`, a
diatonic half step down; the minor third of ii⁷ is the seventh of V⁷; the major third of V⁷ is
the seventh of Imaj⁷. -/
theorem guideTones (r : ℤ) :
    iv g ((r - 1) + 4) - iv g (r - 2) = iv g 5 ∧
      iv g (r + -3) = iv g ((r - 1) - 2) ∧
      iv g (r + 4) = iv g ((r - 1) + 5) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [iv] <;> push_cast <;> ring

/-- On 12 notes a diatonic half step down is one step: `iv 7 5 = -1`. On 19 notes it is two steps
(the chromatic half step is one), on 31 notes three (the chromatic one is two). -/
theorem halfStep_clocks :
    iv (7 : ZMod 12) 5 = -1 ∧ iv (11 : ZMod 19) 5 = -2 ∧ iv (18 : ZMod 31) 5 = -3 ∧
      iv (11 : ZMod 19) 7 = 1 ∧ iv (18 : ZMod 31) 7 = 2 := by
  decide

/-- **Coltrane's cycle returns after `k` moves of a major third down exactly when the order of
the generator divides `4k`.** -/
theorem coltrane_returns (k : ℕ) :
    iv g (-4 * k) = 0 ↔ (addOrderOf g : ℤ) ∣ 4 * k := by
  rw [iv_eq_zero]
  constructor
  · intro h; have := h.neg_right; simpa using this
  · intro h; have := h.neg_right; simpa using this

theorem coltrane_three : iv g (-12) = 0 ↔ addOrderOf g ∣ 12 := by
  have := coltrane_returns g 3
  norm_num at this
  rw [this]
  exact_mod_cast Iff.rfl

/-- On 12 notes the cycle C, A♭, E closes in three moves; on 19 and 31 notes with their fifths it
does not. -/
theorem coltrane_clocks :
    iv (7 : ZMod 12) (-12) = 0 ∧ iv (11 : ZMod 19) (-12) ≠ 0 ∧ iv (18 : ZMod 31) (-12) ≠ 0 := by
  decide

/-- The minor pentatonic scale, as places above its tonic. -/
def minorPentatonic : List ℤ := [-3, -2, -1, 0, 1]

/-- The major pentatonic scale, as places above its tonic. -/
def majorPentatonic : List ℤ := [0, 1, 2, 3, 4]

/-- **Levine's shortcut, on the chain.** The minor pentatonic a minor third below a root (3 places
up) is that root's major pentatonic: the same window of 5 places. -/
theorem pentatonic_shortcut : minorPentatonic.map (· + 3) = majorPentatonic := by decide

/-- The notes strictly between the minor and the major third above a root, counted in steps of the
clock. -/
def between (g : ZMod n) : List ℕ :=
  (List.range n).filter fun k => (iv g (-3)).val < k ∧ k < (iv g 4).val

/-- **The blue third.** On 12 and 19 notes nothing lies between the minor and the major third; on
31 notes one step does, the neutral third (9 steps), which is place 16 of the chain of fifths
(equally, place −15). -/
theorem blueThird_clocks :
    between (7 : ZMod 12) = [] ∧ between (11 : ZMod 19) = [] ∧ between (18 : ZMod 31) = [9] ∧
      iv (18 : ZMod 31) 16 = 9 ∧ iv (18 : ZMod 31) (-15) = 9 := by
  decide

/-! ## The pile on jazz and blues forms -/

open Progression (Quality Mode) in
/-- The forms, in C, as places on the chain (after Levine, *The Jazz Theory Book*, ch. 10–11,
pp. 219–243): a jazz blues with the passing ♯iv°⁷; the minor blues with ♭VI⁷–V⁷–i⁷; the
descending ("bird") blues with its chain of ii–Vs; rhythm changes, A section and bridge; and
Coltrane's changes. What the pile makes of them, with the pop rules, the same on 12, 19 and 31
notes:

* the rhythm-changes A section closes; the bridge closes with one derivation;
* the minor blues ends with only i⁷ left (the pile's tonic is the triad, so it does not count as
  `Closes`);
* the jazz blues leaves IV⁷ and ♯iv°⁷ waiting: no rule lets IV⁷ wait for ♯iv°⁷, nor ♯iv°⁷ for I;
* the bird blues leaves B♭⁷ and A⁷ waiting: no rule covers a dominant moving to the ii⁷ a half
  step below its root's fifth (B♭⁷ → Em⁷, A⁷ → E♭m⁷);
* Coltrane's changes leave the major seventh chords on A♭ and E waiting: they are tonics of
  their own keys, and the pile reads one key.

So the rules miss three jazz moves (passing diminished, the chromatic ii–V chain, key changes by
thirds); the failures are those of the rules, not of the tuning. `JazzRules.lean` adds them. -/
def jazzFormsHold (g : ZMod n) : Prop :=
  let c := fun (p : ℤ) (q : Quality) => ch g p q
  let cM : Key n := ⟨0, .major⟩
  Closes g true cM [c 0 .maj, c 3 .min7, c 2 .min7, c 1 .dom7, c 0 .maj, c 3 .min7, c 2 .min7,
      c 1 .dom7, c 0 .maj, c 0 .dom7, c (-1) .maj, c (-1) .min, c 0 .maj, c 1 .dom7, c 0 .maj] ∧
    Closes g true cM [c 4 .dom7, c 3 .dom7, c 2 .dom7, c 1 .dom7, c 0 .maj] ∧
    Pile.count (waits g true cM) (c 0 .maj) [c 4 .dom7, c 3 .dom7, c 2 .dom7, c 1 .dom7, c 0 .maj]
      = 1 ∧
    pileOf g true ⟨0, .minor⟩ [c 0 .min7, c (-1) .min7, c 0 .min7, c 0 .min7, c (-1) .min7,
      c (-1) .min7, c 0 .min7, c 0 .min7, c (-4) .dom7, c 1 .dom7, c 0 .min7] = [c 0 .min7] ∧
    pileOf g true cM [c 0 .dom7, c (-1) .dom7, c 0 .dom7, c 1 .min7, c 0 .dom7, c (-1) .dom7,
      c 6 .dim7, c 0 .dom7, c 3 .dom7, c 2 .min7, c 1 .dom7, c 0 .maj] =
      [c 0 .maj, c 6 .dim7, c (-1) .dom7] ∧
    pileOf g true cM [c 0 .maj7, c 5 .hdim, c 4 .dom7, c 3 .min7, c 2 .dom7, c 1 .min7, c 0 .dom7,
      c (-1) .dom7, c (-1) .min7, c (-2) .dom7, c 4 .min7, c 3 .dom7, c (-3) .min7, c (-4) .dom7,
      c 2 .min7, c 1 .dom7, c 0 .maj] = [c 0 .maj, c 3 .dom7, c (-2) .dom7] ∧
    pileOf g true cM [c 0 .maj7, c (-3) .dom7, c (-4) .maj7, c 5 .dom7, c 4 .maj7, c 1 .dom7,
      c 0 .maj7] = [c 0 .maj7, c 4 .maj7, c (-4) .maj7, c 0 .maj7]

instance (g : ZMod n) : Decidable (jazzFormsHold g) := by unfold jazzFormsHold; infer_instance

theorem jazzForms_twelve : jazzFormsHold (7 : ZMod 12) := by decide +kernel

theorem jazzForms_nineteen : jazzFormsHold (11 : ZMod 19) := by decide +kernel

theorem jazzForms_thirtyOne : jazzFormsHold (18 : ZMod 31) := by decide +kernel

/-! ## Avoid notes -/

open Progression (Mode) in
/-- The tensions of a mode's tonic seventh chord (its 9th, 11th and 13th, as places) that lie a
half step above a chord tone. Inside a mode such a half step is always diatonic, 5 places down
the chain (B → C is place 5 → 0). -/
def avoidNotes (m : Mode) : List ℤ :=
  let s := Mode.chain m
  let chord := [0, 2, 4, 6].map fun i => s.getD i 0
  ([1, 3, 5].map fun i => s.getD i 0).filter fun t => chord.any fun c => c - 5 = t

open Progression (Mode) in
/-- **The avoid notes of the modes**, as places, hence the same on every clock: the 11th (F) in
major and Mixolydian, the ♭9 and ♭13 in Phrygian, the ♭13 in minor, none in Dorian and Lydian. -/
theorem avoidNotes_modes :
    avoidNotes .major = [-1] ∧ avoidNotes .mixolydian = [-1] ∧ avoidNotes .phrygian = [-5, -4] ∧
      avoidNotes .minor = [-4] ∧ avoidNotes .dorian = [] ∧ avoidNotes .lydian = [] := by
  decide

/-- **Inside a mode the half step never splits.** Two places of a window of 7 consecutive places
are never 7 apart, so a chromatic half step (7 places) never joins two notes of one mode; on
19 and 31 notes, where the chromatic and diatonic half steps differ, the avoid notes of a mode are
still only the diatonic ones. -/
theorem window_no_chromatic (low a b : ℤ) (ha : low ≤ a ∧ a < low + 7) (hb : low ≤ b ∧ b < low + 7) :
    a - b ≠ 7 := by
  omega

/-! ## Upper structures -/

/-- The three scales of Levine's upper structures over a dominant seventh on C, as places: the
Lydian dominant (C D E F♯ G A B♭), the altered scale (C D♭ D♯ E F♯ A♭ B♭: ♭9, ♯9, ♯11, ♭13) and the
half-step/whole-step diminished scale (C D♭ D♯ E F♯ G A B♭), spelled as Levine labels them
(*The Jazz Piano Book*, Fig. 14-15, p. 121). -/
def upperScales : List (List ℤ) := [[0, 2, 4, 6, 1, 3, -2], [0, -5, 9, 4, 6, -4, -2],
  [0, -5, 9, 4, 6, 1, 3, -2]]

/-- The altered tensions ♭9, ♯9, ♯11, ♭13, as places. -/
def alteredTensions : List ℤ := [-5, 9, 6, -4]

/-- The upper structures over C⁷ on a clock: the major and minor triads (root as a step of the
clock, `true` for major) whose notes lie in one of the three scales and include an altered
tension. -/
def upperStructures [NeZero n] (g : ZMod n) : List (ℕ × Bool) :=
  let sc := upperScales.map (·.map (iv g))
  let al := alteredTensions.map (iv g)
  (List.finRange n).flatMap fun x =>
    let r : ZMod n := (x : ℕ)
    [(true, [r, r + iv g 4, r + iv g 1]), (false, [r, r + iv g (-3), r + iv g 1])].filterMap
      fun p => if sc.any (fun s => p.2.all (· ∈ s)) ∧ p.2.any (· ∈ al) then some (r.val, p.1)
        else none

/-- **Levine's nine upper structures on 12 notes**: the minor triads on C, D♭, E♭, F♯ and the
major triads on D, E♭, F♯, A♭, A (Fig. 14-14, p. 119), exactly the triads of the three scales
that hold an altered tension. **On 19 and 31 notes only II (D major) is left**: the others need
two spellings of one note to be the same (♯9 and ♭3, ♭13 and ♯5, …), which holds on 12 notes only.
-/
theorem upperStructures_clocks :
    upperStructures (7 : ZMod 12) =
        [(0, false), (1, false), (2, true), (3, true), (3, false), (6, true), (6, false), (8, true),
          (9, true)] ∧
      upperStructures (11 : ZMod 19) = [(iv (11 : ZMod 19) 2 |>.val, true)] ∧
      upperStructures (18 : ZMod 31) = [(iv (18 : ZMod 31) 2 |>.val, true)] := by
  decide +kernel

end ProgressionClock
