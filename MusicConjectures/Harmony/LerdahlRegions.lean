module

public import MusicConjectures.Harmony.EndingsByOrder

/-!
# Lerdahl's regional distance, as shortest paths, on any note clock

Lerdahl measures the distance between keys ("regions") by the distance of their tonic chords
(F. Lerdahl, "Tonal pitch space", *Music Perception* 5(3) (1988) 315–349, "Regional proximity",
pp. 331–336). From a major region, six regions are one *pivot* step away, with the chord distance
`d` of their tonic: V and IV (7), vi (7), the parallel minor i (7), iii (9) and ii (10)
(Fig. 20a, p. 334, and the example `D(v) = d1(i) + d2(v)`, p. 335). From a minor region: v and
iv (7), ♭III (7), the parallel major (7), ♭VI (9) and ♭VII (10) (Fig. 20b). The distance `D`
between regions is a sum `d1 + d2 + … + dn` along such steps, and Fig. 22a (p. 336) lists the
smallest value from I for the 24 regions of 12 notes.

Here a region is a tonic, a place on the chain of the generator `g`, and a mode; a pivot step
moves the tonic by places (V: `+1`, IV: `-1`, vi: `+3`, iii: `+4`, ii: `+2`, ♭III: `-3`, ♭VI:
`-4`, ♭VII: `-2`). `regionalDist` is the smallest sum, computed by relaxing all steps as many
times as the clock has steps.

**Statements.**
* `regional_twelve`: on 12 notes, 23 of the 24 values of Fig. 22a. The exception is ♯IV (F♯
  major): the printed value is 30, and the smallest sum is 28, through ♯iv (21) and then its
  parallel major (7).
* `regional_meantone`: on 19 and 31 notes the enharmonic regions split, as Lerdahl's two
  readings of the same region on p. 335 do. C♯ minor (read as ♯i, through iii, III and vi:
  9 + 7 + 7) is 23 and D♭ minor (read as ♭ii, through i, ♭VI, IV and iv: 7 + 9 + 7 + 7) is 30.
  Likewise D♭ major (♭II) is 23 and C♯ major is 30. On 12 notes each pair is one region, at
  23.
-/

@[expose] public section

namespace ProgressionClock

variable {n : ℕ}

/-- The pivot steps: from a minor region?, to a minor region?, move of the tonic in places, and
the distance `d` of the step (Lerdahl 1988, Fig. 20, p. 334). -/
def pivotSteps : List (Bool × Bool × ℤ × ℕ) :=
  [(false, true, 2, 10), (false, true, 4, 9), (false, false, -1, 7), (false, false, 1, 7),
    (false, true, 3, 7), (false, true, 0, 7),
    (true, true, -1, 7), (true, true, 1, 7), (true, false, -3, 7), (true, false, -4, 9),
    (true, false, -2, 10), (true, false, 0, 7)]

/-- The smaller of two distances, `none` standing for not reached yet. -/
def minDist : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- One round of relaxation on a table (entry `2x` is the major region on step `x`, `2x + 1` the
minor one). -/
def regionRound [NeZero n] (g : ZMod n) (T : List (Option ℕ)) : List (Option ℕ) :=
  let D := fun (v : ZMod n) (m : Bool) => T.getD (2 * v.val + if m then 1 else 0) none
  (List.range (2 * n)).map fun i =>
    let v : ZMod n := ((i / 2 : ℕ) : ZMod n)
    let m := i % 2 == 1
    pivotSteps.foldl (fun acc s => if s.2.1 = m then
      minDist acc ((D (v - iv g s.2.2.1) s.1).map (· + s.2.2.2)) else acc) (D v m)

/-- The smallest distances from the major region on step 0, after `n` rounds. -/
def regionTable [NeZero n] (g : ZMod n) : List (Option ℕ) :=
  (List.range n).foldl (fun T _ => regionRound g T)
    ((List.range (2 * n)).map fun i => if i = 0 then some 0 else none)

/-- **Lerdahl's regional distance** from I to the region on place `p`, minor if `m`. -/
def regionalDist [NeZero n] (g : ZMod n) (p : ℤ) (m : Bool) : Option ℕ :=
  (regionTable g).getD (2 * (iv g p).val + if m then 1 else 0) none

/-- **Fig. 22a on 12 notes**, by half steps above C: for each, the major region then the minor
one. All 24 values are Lerdahl's except ♯IV, 28 here against 30 printed. -/
theorem regional_twelve :
    (List.range 12).map (fun x => ((regionTable (7 : ZMod 12)).getD (2 * x) none,
        (regionTable (7 : ZMod 12)).getD (2 * x + 1) none)) =
      [(some 0, some 7), (some 23, some 23), (some 14, some 10), (some 14, some 21),
        (some 16, some 9), (some 7, some 14), (some 28, some 21), (some 7, some 14),
        (some 16, some 23), (some 14, some 7), (some 14, some 21), (some 23, some 16)] := by
  decide +kernel

/-- **On 19 and 31 notes the enharmonic regions split**: C♯ minor 23 and D♭ minor 30, D♭ major
23 and C♯ major 30 (places 7 and −5), while the nearer regions keep their 12-note values (II 14,
ii 10, ♭III 14, iii 9, ♭VI 16, ♯iv 21, ♯IV 28). -/
theorem regional_meantone :
    [(7 : ℤ), -5, 2, -3, 4, -4, 6].map (fun p => (regionalDist (11 : ZMod 19) p false,
        regionalDist (11 : ZMod 19) p true)) =
      [(some 30, some 23), (some 23, some 30), (some 14, some 10), (some 14, some 21),
        (some 16, some 9), (some 16, some 23), (some 28, some 21)] ∧
    [(7 : ℤ), -5, 2, -3, 4, -4, 6].map (fun p => (regionalDist (18 : ZMod 31) p false,
        regionalDist (18 : ZMod 31) p true)) =
      [(some 30, some 23), (some 23, some 30), (some 14, some 10), (some 14, some 21),
        (some 16, some 9), (some 16, some 23), (some 28, some 21)] := by
  decide +kernel

end ProgressionClock
