module

public import MusicConjectures.Harmony.LerdahlClock

/-!
# Lerdahl's distance with sevenths and borrowed chords, on the chain

`LerdahlClock.lean` covers triads of a region. Two more cases of Lerdahl's article, read on the
chain in the same way:

* **Sevenths.** A seventh, when it counts as a chord note, joins the triadic level of the basic
  space (Fig. 16i).
* **Borrowed chords** (mixture). The region does not change: `i` and `j` are those of the
  diatonic chord on the same degree, and the borrowed notes replace, at the region's level, the
  notes a chromatic half step (7 places on the chain) away (Fig. 16l, iv in major; Fig. 16m,
  the Neapolitan ♭II).

F. Lerdahl, "Tonal pitch space", *Music Perception* 5(3) (1988) 315–349, pp. 329–330, Fig. 16i,
16l, 16m. On 12 notes this gives his values; on 19, 31 and 53 notes the same values
(`more_twelve`, `more_nineteen`, `more_thirtyOne`, `more_fiftyThree`).
-/

@[expose] public section

namespace LerdahlClock

open ProgressionClock (iv)

/-- A chord with an optional seventh, given as a place above the root (`-2` minor seventh,
`5` major seventh). -/
structure Ch7 where
  root : ℤ
  q : Q
  seventh : Option ℤ
  deriving DecidableEq, Repr

/-- The chord's notes as places. -/
def Ch7.tones (y : Ch7) : List ℤ :=
  [y.root, y.root + y.q.third, y.root + y.q.fifth] ++
    (match y.seventh with | some s => [y.root + s] | none => [])

def Ch7.triad (y : Ch7) : Ch := ⟨y.root, y.q⟩

/-- The region's notes under `y`: a note of the region a chromatic half step from one of `y`'s
notes gives way to it. -/
def regionUnder (R : Region) (y : Ch7) : List ℤ :=
  (R.places y.triad).map fun p =>
    if y.tones.contains (p - 7) then p - 7 else if y.tones.contains (p + 7) then p + 7 else p

/-- The degree of the region a root stands on: the root itself, or the root moved by a chromatic
half step into the region. -/
def degreeOf (R : Region) (r : ℤ) : ℤ :=
  if R.low ≤ r ∧ r < R.low + 7 then r else if R.low ≤ r + 7 ∧ r + 7 < R.low + 7 then r + 7
  else r - 7

variable {n : ℕ} (g : ZMod n)

def levels7 (R : Region) (y : Ch7) : List (List (ZMod n)) :=
  [[iv g y.root], [iv g y.root, iv g (y.root + y.q.fifth)], y.tones.map (iv g),
   (regionUnder R y).map (iv g)]

def newNotes7 (Rx : Region) (x : Ch7) (Ry : Region) (y : Ch7) : ℕ :=
  ((levels7 g Ry y).zip (levels7 g Rx x)).foldl
    (fun s p => s + (p.1.dedup.filter (· ∉ p.2)).length) 0

/-- Lerdahl's `i + j + k` with sevenths and borrowed chords. -/
def dist7 (Rx : Region) (x : Ch7) (Ry : Region) (y : Ch7) : Option ℕ := do
  let j₁ ← chordSteps Rx (degreeOf Rx x.root) Ry.tonic
  let j₂ ← chordSteps Ry Ry.tonic (degreeOf Ry y.root)
  return (Rx.low - Ry.low).natAbs + (j₁ + j₂) + newNotes7 g Rx x Ry y

/-- Fig. 16i, l, m from `I/I`, with the triad cases of `LerdahlClock` checked again through the
new definition (Fig. 10). -/
def moreHolds (g : ZMod n) : Prop :=
  let C : Region := ⟨0, false⟩
  let I : Ch7 := ⟨0, .maj, none⟩
  dist7 g C I ⟨-1, false⟩ ⟨0, .maj, some (-2)⟩ = some 5 ∧   -- (i) V⁷/IV = 1 + (1 + 1) + 2
    dist7 g C I C ⟨-1, .min, none⟩ = some 6 ∧               -- (l) iv/I = 0 + 1 + 5
    dist7 g C I C ⟨-5, .maj, none⟩ = some 10 ∧              -- (m) ♭II/I = 0 + 2 + 8
    ([⟨0, .maj, none⟩, ⟨2, .min, none⟩, ⟨4, .min, none⟩, ⟨-1, .maj, none⟩, ⟨1, .maj, none⟩,
        ⟨3, .min, none⟩, ⟨5, .dim, none⟩].map (dist7 g C I C)) =
      [some 0, some 8, some 7, some 5, some 5, some 7, some 8]

instance (g : ZMod n) : Decidable (moreHolds g) := by unfold moreHolds; infer_instance

theorem more_twelve : moreHolds (7 : ZMod 12) := by decide +kernel

theorem more_nineteen : moreHolds (11 : ZMod 19) := by decide +kernel

theorem more_thirtyOne : moreHolds (18 : ZMod 31) := by decide +kernel

theorem more_fiftyThree : moreHolds (31 : ZMod 53) := by decide +kernel

end LerdahlClock
