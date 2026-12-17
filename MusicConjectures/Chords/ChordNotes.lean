module

public import MusicConjectures.Harmony.ClockReading
public import KnownResults.GroupTheory.SpecificGroups.ChordDuality
public import MusicConjectures.Chords.CoverCategory
public import MusicConjectures.VoiceLeading.VoiceTours
public import MusicConjectures.Regions.PadsAndTriads

/-!
# One chord, several encodings: the notes they all have

The library writes a chord in several ways, each suited to what its files prove:

* `ProgressionClock.Chord n`: a root and a quality, read on the chain of a generator `g` of a note
  clock of `n` notes (the harmony files);
* `ChordDuality.Chord n = ZMod n × Bool`: the `2 n` chords of one shape and its inversion, as
  coordinates for transpositions and inversions (the triads of `Paths/` are these);
* `OrbitCover.Chord n`: a set of notes, as an object of the category of chords;
* `VoiceTours.Chord n k`: a set of exactly `k` notes, the voices of a voice leading;
* `Regions.Periodic.Triad`: a triangle of the unrolled Tonnetz, a cell of `ℤ²` and a flag.

What they share is the set of notes a chord sounds. `ProgressionClock.Chord.notes` gives it for
the first encoding, and this file proves that the others agree with it:

* `notes_maj`, `notes_min`: a major or minor triad has the notes `ChordDuality.notes` gives it, for
  the shape `{0, 4, 1}` places of the chain (root, major third, fifth). A minor triad is the
  inverted shape `a - S`, so `ChordDuality` labels it by its **fifth** `a = r + g`, not its root.
* `Chord.toOrbit`: a chord as an object of the category of chords; `Chord.voices`: on 12 notes,
  a major or minor triad as a chord of three voices.
* `foldTriad`, `notes_foldTriad`: a triangle of the plane folds onto the note clock: the cell
  `(a, b)` sounds `a` major thirds and `b` minor thirds, `a · 4g − b · 3g` (on 12 notes `4a + 3b`,
  the note grid of `PadsAndTriads`), and the triangle's three cells sound the triad's notes;
  folding commutes with translation (`foldTriad_tr`).

## Sources

* A. S. Crans, T. M. Fiore, R. Satyendra, "Musical actions of dihedral groups", *Amer. Math.
  Monthly* 116 (2009) 479–495, arXiv:0711.1873 (pages of the arXiv version): the major and minor
  triads as pitch-class sets and their numbering, Figure 3 p. 7.

Ours: the agreement of the encodings, and the folding of the triangles of `PadsAndTriads`.
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality)

variable {n : ℕ} (g : ZMod n)

/-- The notes a chord sounds: its root moved by each place of its quality on the chain. -/
def Chord.notes (c : Chord n) : Finset (ZMod n) :=
  ((Quality.chain c.q).map fun p => c.root + iv g p).toFinset

/-- Transposing a chord moves its notes. -/
theorem Chord.notes_transpose (t : ZMod n) (c : Chord n) :
    (c.transpose t).notes g = (c.notes g).image (· + t) := by
  ext y
  simp only [Chord.notes, Chord.transpose, List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, by ring⟩

/-- The shape of a major triad on the chain: root, major third (4 generators), fifth (1). -/
def triadShape : Finset (ZMod n) := {0, iv g 4, iv g 1}

/-- **A major triad has the notes of `ChordDuality`**, at its root. -/
theorem notes_maj (r : ZMod n) :
    Chord.notes g ⟨r, .maj⟩ = ChordDuality.notes (triadShape g) (r, false) := by
  ext y
  simp [Chord.notes, Quality.chain, triadShape, ChordDuality.notes, iv]

/-- **A minor triad has the notes of `ChordDuality`**, labelled by its fifth `r + g`. -/
theorem notes_min (r : ZMod n) :
    Chord.notes g ⟨r, .min⟩ = ChordDuality.notes (triadShape g) (r + iv g 1, true) := by
  ext y
  simp [Chord.notes, Quality.chain, triadShape, ChordDuality.notes, iv]
  grind

/-- A chord as an object of the category of chords (`CoverCategory`). -/
def Chord.toOrbit (c : Chord n) : OrbitCover.Chord n := ⟨c.notes g⟩

/-- On 12 notes, a major or minor triad sounds three notes. -/
theorem card_notes_triad (c : Chord 12) (h : c.q = .maj ∨ c.q = .min) :
    (c.notes 7).card = 3 := by
  obtain ⟨r, q⟩ := c
  rcases h with h | h <;> simp only at h <;> subst h <;> revert r <;> decide

/-- On 12 notes, a major or minor triad as a chord of three voices (`VoiceTours`). -/
def Chord.voices (c : Chord 12) (h : c.q = .maj ∨ c.q = .min) : VoiceTours.Chord 12 3 :=
  ⟨c.notes 7, card_notes_triad c h⟩

/-! ## Folding the Tonnetz plane onto the note clock -/

open Regions.Periodic

/-- The note of the cell `(a, b)` of the plane: `a` major thirds up and `b` minor thirds up. On
12 notes with the fifth of 7 it is `4 a + 3 b`, the note grid of `PadsAndTriads`. -/
def cellNote (v : Fin 2 → ℤ) : ZMod n := (v 0 : ZMod n) * iv g 4 + (v 1 : ZMod n) * iv g (-3)

/-- The three cells of a triangle (`PadsAndTriads`): `p`, `p + (1, 0)`, `p + (1, 1)` for the major
one, `p`, `p + (0, 1)`, `p + (1, 1)` for the minor one. -/
def triadCells (x : Triad) : Finset (Fin 2 → ℤ) :=
  if x.minor then {x.pos, x.pos + Pi.single 1 1, x.pos + Pi.single 0 1 + Pi.single 1 1}
  else {x.pos, x.pos + Pi.single 0 1, x.pos + Pi.single 0 1 + Pi.single 1 1}

/-- A triangle of the plane, folded onto the note clock: the major or minor triad on its first
cell. -/
def foldTriad (x : Triad) : Chord n := ⟨cellNote g x.pos, if x.minor then .min else .maj⟩

/-- **The three cells of a triangle sound the notes of the folded triad.** -/
theorem notes_foldTriad (x : Triad) :
    (foldTriad g x).notes g = (triadCells x).image (cellNote g) := by
  obtain ⟨p, _ | _⟩ := x <;> ext y <;>
    simp [foldTriad, triadCells, Chord.notes, Quality.chain, cellNote, iv] <;>
    grind

/-- **Folding commutes with translation**: moving a triangle by `v` transposes its triad by the
note of `v`. -/
theorem foldTriad_tr (v : Fin 2 → ℤ) (x : Triad) :
    foldTriad g (tr v x) = (foldTriad g x).transpose (cellNote g v) := by
  simp only [foldTriad, tr, Chord.transpose, cellNote, Pi.add_apply]
  push_cast
  congr 1
  ring

end ProgressionClock
