module

public import KnownResults.GroupTheory.SpecificGroups.NeoRiemannian
import Mathlib.Tactic.LinearCombination

/-!
# Lewin duality on any note clock, for any three-note chord shape

In music: take a note clock `ZMod n` (12 semitones, 24 quarter tones, ...) and one chord shape `S`
(the major triad `{0, 4, 7}` of the 12-note clock, or `{0, 8, 14}` of the 24-note clock). The
chords of that shape are its transpositions `a + S` and inversions `a - S`. When the shape has no
symmetry (for three notes: no inversion maps it to itself, `notes_injective_of_card_three`), there
are `2 n` of them. Transpositions and inversions (T/I) move them; so do Hook's *Schritte* and
*Wechsel*, which move the chords of `S` one way and their mirror images the other way. Each family
is a dihedral group of order `2 n`, each takes any chord to any chord in exactly one way, and each
is the whole centralizer of the other (Lewin's *dual* groups). The *contextual inversions*, which
keep two notes of a chord and mirror it about them (P, L, R for the 12-note triads), are Wechsel;
the three of a shape `{x, y, z}` generate the dual group exactly when the intervals `y - x`, `z - x`
generate the note clock. That holds for the 12-note major triad and for `{0, 9, 14}` in 24 notes,
and fails for the 24-note major triad `{0, 8, 14}` (all its intervals are even) and for the
12-note `{0, 4, 10}`.

## Coordinates

`Chord n := ZMod n × Bool` for every shape: `(a, false)` is the chord `a + S`, `(a, true)` the chord
`a - S`; `notes S` gives the notes. The maps are defined on the coordinates and checked on the notes:
`notes_transpose` (`T m` adds `m` to every note), `notes_invert` (`I m` sends `y` to `m - y`),
`notes_wechsel` (`wechsel (u + v)` mirrors each chord about the sum of its notes in the places
`u`, `v` of the shape, which it keeps: `noteAt_wechsel`). `notes_injective` says when the
coordinates are faithful. On `ZMod 12` with `S = {0, 4, 7}`, `toTriad` is the change of
coordinates to `NeoRiemannian.Triad` (the minor triad `a - S` has root `a - 7`), and through it
`transpose`, `invert` and the Wechsel `7`, `11`, `4` are `NeoRiemannian`'s `T`, `I`, `P`, `L`, `R`
(`toTriad_transpose`, `toTriad_invert`, `toTriad_wechsel_seven`, ...), and the dual group is
the P, L, R group (`map_dualGroup_twelve`): the theorems of `NeoRiemannian` are the case `n = 12`.

## Statements here

* `Equiv.Perm.centralizer_range_eq_of_commute`: two actions on the same set that commute
  elementwise and are both transitive are each other's centralizer in the permutations (from
  `Equiv.Perm.eq_of_commute_of_apply_eq` of `NeoRiemannian`; compare Lewin, Appendix B p. 253,
  and Berry and Fiore, Prop. 3.1).
* `tiHom`, `dualHom : DihedralGroup n →* Perm (Chord n)`, injective (`r m ↦ T m`,
  `sr j ↦ I (-j)`; `r k ↦ schritt k`, `sr k ↦ wechsel k`), commuting elementwise
  (`tiHom_mul_dualHom`). `tiGroup n`, `dualGroup n` their ranges, `tiGroupEquiv`,
  `dualGroupEquiv : DihedralGroup n ≃* _`, `nat_card_tiGroup`, `nat_card_dualGroup` (`2 n`).
* `existsUnique_tiGroup_apply_eq`, `existsUnique_dualGroup_apply_eq`: simply transitive.
* `centralizer_tiGroup`, `centralizer_dualGroup`: the duality, every `n`.
* `notes_injective`, `eq_zero_of_image_add_eq_of_card_three`, `notes_injective_of_card_three`:
  faithfulness; a three-note shape fixed by a transposition `≠ T 0` is fixed by an inversion.
* `closure_wechsel_eq_dualGroup_iff`: Wechsel `wechsel k`, `k ∈ K`, generate the dual group iff
  the differences `k - k₀` generate `ZMod n` (for two of them: iff their difference generates `ZMod n`, Hook's condition);
  `closure_contextual_eq_dualGroup_iff`: the three contextual inversions of `{x, y, z}` generate
  it iff `y - x` and `z - x` generate `ZMod n`.
* Instances, by `decide +kernel` on finite facts only: `notes_injective_major12`,
  `major12_closure_contextual` (P, L, R generate: Crans, Fiore, Satyendra, Thm 5.1),
  `notes_injective_major24`, `major24_closure_contextual_ne`, `notes_injective_wideThird24`,
  `wideThird24_closure_contextual`, `closure_contextual_ne_zero_four_ten` (the sources'
  counterexample), `not_notes_injective_neutral24` (the 24-note neutral triad `{0, 7, 14}` is
  its own inversion: its orbit has 24 chords, so it is outside these theorems).

## Sources

* A. S. Crans, T. M. Fiore, R. Satyendra, "Musical actions of dihedral groups", *Amer. Math.
  Monthly* 116 (2009) 479–495, arXiv:0711.1873 (pages of the arXiv version): `T_n`, `I_n` p. 5,
  contextual inversions equations (3)–(5) p. 10, Thm 5.1 p. 11, Thm 6.1 p. 18 (the case
  `n = 12`, major and minor triads); general segments and other chords only pointed to, §7 p. 23.
* T. M. Fiore, T. Noll, "Voicing transformations of triads", *SIAM J. Appl. Algebra Geom.* 2
  (2018), arXiv:1603.09636 (there titled "Voicing transformations and a linear representation of
  uniform triadic transformations"; pages of the arXiv version): Thm 4.6.1 p. 35
  (on the T/I orbit of an ordered triple `(x, y, z)` of `ZMod 12` with `z - x` a generator, a
  group generated by two contextual inversions and T/I are dual), Ex. 4.6.2 p. 35 (the triads; the
  hypothesis is needed: `(0, 4, 10)`), §4.4 p. 32 (nothing used is special to 12, so `ZMod n`
  is claimed, not proved).
* T. M. Fiore, T. Noll, R. Satyendra, "Morphisms of generalized interval systems and PR-groups",
  *J. Math. Music* 7 (2013), arXiv:1204.5531: pp. 14–15, the contextual group of any
  pitch-class segment in `ZMod m` under the "tritone condition" (two entries not half the note clock
  apart), dual to T/I and dihedral of order `2 m` (cited there to Fiore and Satyendra 2005,
  Thm 4.2, Cor. 4.3–4.4: below); footnote 11 pp. 15–16 (the analogues of P, L, R need not generate:
  for `(0, 4, 10)` they keep every note's parity; the authors credit M. Catanzaro, "Generalized
  Tonnetze", *J. Math. Music* 5 (2011) 117–139, with first observing that the Tonnetz of an
  entirely even chord falls into several pieces);
  Thm 3.2 p. 16 (contextual inversions commute with every affine map).
* C. Berry, T. M. Fiore, "Hexatonic systems and dual groups in mathematical music theory",
  *Involve* 11 (2018) 253–270, doi:10.2140/involve.2018.11.253: Lewin duality defined p. 259,
  Prop. 3.1 pp. 259–260 (simply transitive, transitive and commuting elementwise give dual
  groups), Prop. 3.2 p. 260 (the centralizer of a simply transitive group is simply transitive,
  and the double centralizer is the group).
* J. Hook, "Uniform triadic transformations", *J. Music Theory* 46 (2002) 57–126: §5.5
  pp. 110–111 (on the 12-note triads, the Schritte and Wechsel and T/I are each the centralizer
  of the other inside his group of 1152 transformations), §5.6 p. 111 (the whole theory applies
  to the 24 forms of any set class without inversional symmetry), §5.10 pp. 114–115 (on `n`
  notes, with any such set class as "triad": the Schritte and Wechsel form a dihedral group of
  order `2 n`, and `W_j`, `W_k` generate it when `j - k` is prime to `n`; stated, not proved).
* T. M. Fiore, R. Satyendra, "Generalized contextual groups", *Music Theory Online* 11(3) (2005)
  (pages of the article): Thm 4.2 p. 8 (for an ordered segment of `ZMod 12` under the tritone
  condition, the centralizer of T/I on its 24 forms is generated by `Q₁` and one contextual
  inversion `K`, by counting), Cor. 4.3–4.4 p. 8 (dihedral of order 24; any pair of places gives
  the same group), Cor. 4.6 p. 9 (simply transitive); Thm 7.1 p. 24 (any `ZMod m`: if two entries
  `x_q`, `x_r` have `2 (x_q - x_r) ≠ 0`, the segment has `2 m` forms, T/I acts simply
  transitively, and `K`, `Q₁` generate its centralizer, dihedral of order `2 m`; the proof of the
  12-note case carried over, p. 25), Thm 7.2 p. 25.
* D. Lewin, *Generalized Musical Intervals and Transformations* (Yale 1987; OUP 2007 reissue, same
  pages): Thm 3.4.10 p. 50 (transpositions commute with interval-preserving operations), §7.1.1
  p. 157 (a simply transitive group of operations on a set makes it a GIS), Appendix B
  pp. 251–253 (p. 252: two groups of eight operations on the octatonic triads, each exactly the
  operations commuting with the other; p. 253: for any simply transitive group, the operations
  commuting with all of it form a simply transitive group whose commutant is the first, stated
  without proof).
* T. M. Fiore, T. Noll, "Commuting groups and the topos of triads", *Mathematics and Computation
  in Music* (MCM 2011), LNCS 6726 (2011) 69–83: Def. 2.1 p. 70 (dual groups), Example 2.2 p. 70
  (the left and right regular representations are dual, with proof), Construction 2.3
  pp. 70–71 (the dual of a simply transitive group, by right multiplication once a base point is
  chosen), Example 2.4 p. 71 (for T/I on the triads it gives P, L, R as right multiplication by
  `I 7`, `I 11`, `I 4`); `dualHom` is this construction in coordinates. Thm 3.1 p. 71 (sub dual
  groups) is not used here.
* R. Cohn, "Neo-Riemannian operations, parsimonious trichords, and their *Tonnetz*
  representations", *J. Music Theory* 41 (1997) 1–66: §2.4 pp. 19–21 (on `c` notes, an axis of
  the Tonnetz generated by an interval `q` splits the notes into `gcd(c, q)` cycles).

What differs from the sources: they work with *ordered* segments (so a symmetric chord can be
used, ordered), and with the tritone condition or one generating interval; here chords are sets,
so the hypothesis is that the shape has no symmetry, and the generation criterion is an
equivalence for the three contextual inversions together (Fiore and Satyendra, Thm 7.1, generate
with one contextual inversion and the Schritt `Q₁`, which always suffices). For a set without
symmetry, any ordering of it meets the tritone condition and its ordered forms are its forms as a
set, so the duality itself (`centralizer_tiGroup`, `centralizer_dualGroup`) is Fiore and
Satyendra's Thm 7.1 with Lewin's p. 253 (proved as Berry and Fiore, Prop. 3.2); Hook states it
without proof (§5.5 for the 12-note triads, inside his 1152-element group; §5.6 and §5.10 carry
his theory to any set class without inversional symmetry and any `n`). The generation criterion:
its "if" half for two Wechsel is Hook's, its "only if" half for an all-even chord is the parity
argument of Fiore, Noll, Satyendra (footnote 11), and Cohn (§2.4, §3.2) counts the cycles behind
it. For triads the whole criterion is Catanzaro's: in M. Catanzaro, "Generalized Tonnetze", *J. Math. Music* 5(2) (2011) 117–139, doi:10.1080/17459737.2011.614448, arXiv:1612.03519 (arXiv
pages), the complex `C(n₁, n₂, n₃)` whose triangles are the transpositions and inversions of a
triad with steps `n₁, n₂, n₃` has `H₀ = ℤ/gcd(n₁, n₂, n₃)` (Thm 14 p. 11), so it is connected
exactly when the steps generate the note clock (Cor 15 p. 11), and it falls into `d` copies
otherwise (Thm 16); p. 11 notes that the analogues of P, L, R are then not simply transitive.
Read through the duality (neighbouring triangles differ by one contextual inversion, and a
transitive subgroup of the simply transitive dual group is all of it), Cor 15 is
`closure_contextual_eq_dualGroup_iff`. Ours: the Lean statements and proofs, the coordinates
`ZMod n × Bool`, and `closure_wechsel_eq_dualGroup_iff` as stated.
-/

@[expose] public section

namespace Equiv.Perm

variable {α G H : Type*} [Group G] [Group H]

/-- **Two commuting transitive actions are each other's centralizer.** If `φ` and `ψ` both move
one point `x₀` anywhere and every `φ g` commutes with every `ψ k`, then the permutations commuting
with all of `φ` are exactly the `ψ k`. -/
theorem centralizer_range_eq_of_commute (φ : G →* Perm α) (ψ : H →* Perm α) (x₀ : α)
    (hφ : ∀ y, ∃ g, φ g x₀ = y) (hψ : ∀ y, ∃ k, ψ k x₀ = y)
    (hc : ∀ g k, φ g * ψ k = ψ k * φ g) :
    Subgroup.centralizer (φ.range : Set (Perm α)) = ψ.range := by
  apply le_antisymm
  · intro h hh
    rw [Subgroup.mem_centralizer_iff] at hh
    obtain ⟨k, hk⟩ := hψ (h x₀)
    have key : h = ψ k := by
      refine eq_of_commute_of_apply_eq (S := (φ.range : Set (Perm α))) (x₀ := x₀) ?_ hh ?_
        hk.symm
      · intro y
        obtain ⟨g, hg⟩ := hφ y
        exact ⟨φ g, MonoidHom.mem_range.2 ⟨g, rfl⟩, hg⟩
      · intro f hf
        obtain ⟨g, rfl⟩ := MonoidHom.mem_range.1 hf
        exact hc g k
    rw [key]
    exact MonoidHom.mem_range.2 ⟨k, rfl⟩
  · intro f hf
    obtain ⟨k, rfl⟩ := MonoidHom.mem_range.1 hf
    rw [Subgroup.mem_centralizer_iff]
    intro f' hf'
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.1 hf'
    exact hc g k

end Equiv.Perm

namespace ChordDuality

open DihedralGroup Equiv

variable {n : ℕ}

/-- Coordinates for the chords of one shape `S` on the note clock `ZMod n`: `(a, false)` is the
chord `a + S`, `(a, true)` the chord `a - S` (its mirror image). -/
abbrev Chord (n : ℕ) := ZMod n × Bool

/-- The base point `S` itself. -/
def base : Chord n := (0, false)

/-! ### Transpositions, inversions, and the two families that commute with them -/

/-- The transposition `T m`: every note up by `m`. -/
def transpose (m : ZMod n) : Perm (Chord n) where
  toFun x := (x.1 + m, x.2)
  invFun x := (x.1 - m, x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The inversion `I m`: every note `y` to `m - y`; it takes `a + S` to `(m - a) - S`. -/
def invert (m : ZMod n) : Perm (Chord n) :=
  Function.Involutive.toPerm (fun x => (m - x.1, !x.2)) fun x => by simp

/-- Hook's *Schritt* `k` in these coordinates: `a + S` to `(a + k) + S`, `a - S` to
`(a - k) - S`. -/
def schritt (k : ZMod n) : Perm (Chord n) where
  toFun x := (if x.2 then x.1 - k else x.1 + k, x.2)
  invFun x := (if x.2 then x.1 + k else x.1 - k, x.2)
  left_inv := by rintro ⟨a, _ | _⟩ <;> simp
  right_inv := by rintro ⟨a, _ | _⟩ <;> simp

/-- Hook's *Wechsel* `k` in these coordinates: `a + S` to `(a + k) - S` and back. An involution;
the contextual inversions are among them (`notes_wechsel`). -/
def wechsel (k : ZMod n) : Perm (Chord n) :=
  Function.Involutive.toPerm (fun x => if x.2 then (x.1 - k, false) else (x.1 + k, true))
    (by rintro ⟨a, _ | _⟩ <;> simp)

@[simp] theorem transpose_apply (m : ZMod n) (x : Chord n) : transpose m x = (x.1 + m, x.2) := rfl

@[simp] theorem invert_apply (m : ZMod n) (x : Chord n) : invert m x = (m - x.1, !x.2) := rfl

@[simp] theorem schritt_false (k a : ZMod n) : schritt k (a, false) = (a + k, false) := rfl

@[simp] theorem schritt_true (k a : ZMod n) : schritt k (a, true) = (a - k, true) := rfl

@[simp] theorem wechsel_false (k a : ZMod n) : wechsel k (a, false) = (a + k, true) := rfl

@[simp] theorem wechsel_true (k a : ZMod n) : wechsel k (a, true) = (a - k, false) := rfl

/-- The T/I action: `r m ↦ T m`, `sr j ↦ I (-j)`. -/
def tiHom : DihedralGroup n →* Perm (Chord n) where
  toFun
    | r m => transpose m
    | sr j => invert (-j)
  map_one' := by
    rw [DihedralGroup.one_def]
    refine Equiv.ext ?_
    rintro ⟨a, b⟩
    simp
  map_mul' := by
    rintro (i | i) (j | j) <;> refine Equiv.ext ?_ <;> rintro ⟨a, b⟩ <;>
      simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> ring

/-- The dual action: `r k ↦ schritt k`, `sr k ↦ wechsel k`. -/
def dualHom : DihedralGroup n →* Perm (Chord n) where
  toFun
    | r k => schritt k
    | sr k => wechsel k
  map_one' := by
    rw [DihedralGroup.one_def]
    refine Equiv.ext ?_
    rintro ⟨a, _ | _⟩ <;> simp
  map_mul' := by
    rintro (i | i) (j | j) <;> refine Equiv.ext ?_ <;> rintro ⟨a, _ | _⟩ <;>
      simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> ring

@[simp] theorem tiHom_r (m : ZMod n) : tiHom (r m) = transpose m := rfl

@[simp] theorem tiHom_sr (j : ZMod n) : tiHom (sr j) = invert (-j) := rfl

@[simp] theorem dualHom_r (k : ZMod n) : dualHom (r k) = schritt k := rfl

@[simp] theorem dualHom_sr (k : ZMod n) : dualHom (sr k) = wechsel k := rfl

/-- **Every transposition and inversion commutes with every Schritt and Wechsel.** -/
theorem tiHom_mul_dualHom (g k : DihedralGroup n) : tiHom g * dualHom k = dualHom k * tiHom g := by
  rcases g with i | i <;> rcases k with j | j <;> refine Equiv.ext ?_ <;> rintro ⟨a, _ | _⟩ <;>
    simp <;> ring

/-- Each chord is reached from each chord by a T/I map. -/
theorem exists_tiHom_apply_eq' (x y : Chord n) : ∃ g, tiHom g x = y := by
  rcases x with ⟨a, _ | _⟩ <;> rcases y with ⟨c, _ | _⟩
  · exact ⟨r (c - a), by simp⟩
  · exact ⟨sr (-c - a), by simp⟩
  · exact ⟨sr (-c - a), by simp⟩
  · exact ⟨r (c - a), by simp⟩

/-- Each chord is reached from each chord by a Schritt or a Wechsel. -/
theorem exists_dualHom_apply_eq' (x y : Chord n) : ∃ k, dualHom k x = y := by
  rcases x with ⟨a, _ | _⟩ <;> rcases y with ⟨c, _ | _⟩
  · exact ⟨r (c - a), by simp⟩
  · exact ⟨sr (c - a), by simp⟩
  · exact ⟨sr (a - c), by simp⟩
  · exact ⟨r (a - c), by simp⟩

theorem exists_tiHom_apply_eq (y : Chord n) : ∃ g, tiHom g base = y :=
  exists_tiHom_apply_eq' base y

theorem exists_dualHom_apply_eq (y : Chord n) : ∃ k, dualHom k base = y :=
  exists_dualHom_apply_eq' base y

/-- A T/I map is determined by the image of any one chord. -/
theorem tiHom_apply_injective (x : Chord n) : Function.Injective fun g => tiHom g x := by
  rcases x with ⟨a, _ | _⟩ <;> rintro (i | i) (j | j) h <;> simp_all

/-- A Schritt or Wechsel is determined by the image of any one chord. -/
theorem dualHom_apply_injective (x : Chord n) : Function.Injective fun k => dualHom k x := by
  rcases x with ⟨a, _ | _⟩ <;> rintro (i | i) (j | j) h <;> simp_all

theorem tiHom_injective : Function.Injective (tiHom (n := n)) := fun _ _ h =>
  tiHom_apply_injective base (congrArg (fun f : Perm (Chord n) => f base) h)

theorem dualHom_injective : Function.Injective (dualHom (n := n)) := fun _ _ h =>
  dualHom_apply_injective base (congrArg (fun f : Perm (Chord n) => f base) h)

/-! ### The two groups and the duality -/

/-- The T/I group on the chords of one shape: transpositions and inversions. -/
def tiGroup (n : ℕ) : Subgroup (Perm (Chord n)) := (tiHom (n := n)).range

/-- The dual group: the Schritte and Wechsel. -/
def dualGroup (n : ℕ) : Subgroup (Perm (Chord n)) := (dualHom (n := n)).range

theorem wechsel_mem_dualGroup (k : ZMod n) : wechsel k ∈ dualGroup n :=
  MonoidHom.mem_range.2 ⟨sr k, rfl⟩

theorem schritt_mem_dualGroup (k : ZMod n) : schritt k ∈ dualGroup n :=
  MonoidHom.mem_range.2 ⟨r k, rfl⟩

/-- The T/I group is dihedral of order `2 n`. -/
noncomputable def tiGroupEquiv : DihedralGroup n ≃* tiGroup n := MonoidHom.ofInjective tiHom_injective

/-- The dual group is dihedral of order `2 n`. -/
noncomputable def dualGroupEquiv : DihedralGroup n ≃* dualGroup n :=
  MonoidHom.ofInjective dualHom_injective

theorem nat_card_tiGroup : Nat.card (tiGroup n) = 2 * n := by
  rw [← Nat.card_congr tiGroupEquiv.toEquiv, DihedralGroup.nat_card]

theorem nat_card_dualGroup : Nat.card (dualGroup n) = 2 * n := by
  rw [← Nat.card_congr dualGroupEquiv.toEquiv, DihedralGroup.nat_card]

/-- **The T/I group acts simply transitively on the chords.** -/
theorem existsUnique_tiGroup_apply_eq (x y : Chord n) : ∃! g, g ∈ tiGroup n ∧ g x = y := by
  obtain ⟨a, ha⟩ := exists_tiHom_apply_eq' x y
  refine ⟨tiHom a, ⟨MonoidHom.mem_range.2 ⟨a, rfl⟩, ha⟩, ?_⟩
  rintro g ⟨hg, hgy⟩
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.1 hg
  exact congrArg tiHom (tiHom_apply_injective x (hgy.trans ha.symm))

/-- **The dual group acts simply transitively on the chords.** -/
theorem existsUnique_dualGroup_apply_eq (x y : Chord n) : ∃! g, g ∈ dualGroup n ∧ g x = y := by
  obtain ⟨a, ha⟩ := exists_dualHom_apply_eq' x y
  refine ⟨dualHom a, ⟨MonoidHom.mem_range.2 ⟨a, rfl⟩, ha⟩, ?_⟩
  rintro g ⟨hg, hgy⟩
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.1 hg
  exact congrArg dualHom (dualHom_apply_injective x (hgy.trans ha.symm))

/-- **The permutations of the chords commuting with every transposition and inversion are exactly
the Schritte and Wechsel** (Lewin duality, any note clock). -/
theorem centralizer_tiGroup :
    Subgroup.centralizer (tiGroup n : Set (Perm (Chord n))) = dualGroup n :=
  Perm.centralizer_range_eq_of_commute tiHom dualHom base exists_tiHom_apply_eq
    exists_dualHom_apply_eq tiHom_mul_dualHom

/-- **The permutations of the chords commuting with every Schritt and Wechsel are exactly the
transpositions and inversions.** -/
theorem centralizer_dualGroup :
    Subgroup.centralizer (dualGroup n : Set (Perm (Chord n))) = tiGroup n :=
  Perm.centralizer_range_eq_of_commute dualHom tiHom base exists_dualHom_apply_eq
    exists_tiHom_apply_eq fun k g => (tiHom_mul_dualHom g k).symm

/-! ### The chords as sets of notes

`Chord n` are coordinates: the chord `(a, b)` of shape `S` is the set `notes S (a, b)`. The maps
above are the source's on these sets (`notes_transpose`, `notes_invert`, `notes_wechsel`), and the
coordinates are faithful exactly when no transposition other than `T 0` and no inversion fixes `S`
(`notes_injective`): then the T/I orbit of `S` has `2 n` chords. -/

/-- The notes of the chord `x` of shape `S`: `a + S` or `a - S`. -/
def notes (S : Finset (ZMod n)) (x : Chord n) : Finset (ZMod n) :=
  if x.2 then S.image (x.1 - ·) else S.image (x.1 + ·)

/-- The note of the chord `x` that plays the role of the note `u` of the shape. -/
def noteAt (x : Chord n) (u : ZMod n) : ZMod n := if x.2 then x.1 - u else x.1 + u

variable {S : Finset (ZMod n)}

theorem noteAt_mem_notes {u : ZMod n} (hu : u ∈ S) (x : Chord n) : noteAt x u ∈ notes S x := by
  rcases x with ⟨a, _ | _⟩ <;> simp only [notes, noteAt] <;> exact Finset.mem_image_of_mem _ hu

private theorem image_comp_eq {f g : ZMod n → ZMod n} (h : S.image f = S.image g)
    (k : ZMod n → ZMod n) : S.image (k ∘ f) = S.image (k ∘ g) := by
  rw [← Finset.image_image, h, Finset.image_image]

/-- `T m` adds `m` to every note. -/
theorem notes_transpose (m : ZMod n) (x : Chord n) :
    notes S (transpose m x) = (notes S x).image (· + m) := by
  rcases x with ⟨a, _ | _⟩ <;>
    simp only [notes, transpose_apply, Bool.false_eq_true, ↓reduceIte] <;>
    rw [Finset.image_image] <;> congr 1 <;> funext y <;>
    simp only [Function.comp_apply] <;> ring

/-- `I m` sends every note `y` to `m - y`. -/
theorem notes_invert (m : ZMod n) (x : Chord n) :
    notes S (invert m x) = (notes S x).image (m - ·) := by
  rcases x with ⟨a, _ | _⟩ <;>
    simp only [notes, invert_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] <;>
    rw [Finset.image_image] <;> congr 1 <;> funext y <;>
    simp only [Function.comp_apply] <;> ring

/-- **`wechsel (u + v)` is the contextual inversion fixing the notes `u` and `v` of the chord**: it
inverts every chord about the sum of its own notes in the places `u` and `v` (Crans, Fiore,
Satyendra, equations (3)–(5) p. 10, there for the major and minor triads). -/
theorem notes_wechsel (u v : ZMod n) (x : Chord n) :
    notes S (wechsel (u + v) x) = (notes S x).image (noteAt x u + noteAt x v - ·) := by
  rcases x with ⟨a, _ | _⟩ <;>
    simp only [notes, noteAt, wechsel_false, wechsel_true, Bool.false_eq_true, ↓reduceIte] <;>
    rw [Finset.image_image] <;> congr 1 <;> funext y <;>
    simp only [Function.comp_apply] <;> ring

/-- The contextual inversion `wechsel (u + v)` swaps the notes in places `u` and `v`: the two notes
are kept, as a set. -/
theorem noteAt_wechsel (u v : ZMod n) (x : Chord n) :
    noteAt (wechsel (u + v) x) u = noteAt x v := by
  rcases x with ⟨a, _ | _⟩ <;> simp [noteAt] <;> ring

/-- **The coordinates are faithful when the shape has no symmetry**: if the only transposition
fixing `S` is `T 0` and no inversion fixes `S`, the `2 n` coordinates give `2 n` different chords
(the T/I orbit of `S` has `2 n` elements). -/
theorem notes_injective (ht : ∀ t : ZMod n, S.image (t + ·) = S → t = 0)
    (hi : ∀ m : ZMod n, S.image (m - ·) ≠ S) : Function.Injective (notes S) := by
  have hid : S.image (fun y => y) = S := Finset.image_id'
  rintro ⟨a, _ | _⟩ ⟨c, _ | _⟩ h <;> simp only [notes, Bool.false_eq_true, ↓reduceIte] at h
  · have := image_comp_eq h (· - c)
    have e1 : ((· - c) ∘ (a + ·)) = fun y => (a - c) + y := by funext y; simp; ring
    have e2 : ((· - c) ∘ (c + ·)) = fun y => y := by funext y; simp
    rw [e1, e2, hid] at this
    have := ht _ this
    simp [sub_eq_zero.1 this]
  · have := image_comp_eq h (· - a)
    have e1 : ((· - a) ∘ (a + ·)) = fun y => y := by funext y; simp
    have e2 : ((· - a) ∘ (c - ·)) = fun y => (c - a) - y := by funext y; simp; ring
    rw [e1, e2, hid] at this
    exact absurd this.symm (hi _)
  · have := image_comp_eq h (· - c)
    have e1 : ((· - c) ∘ (a - ·)) = fun y => (a - c) - y := by funext y; simp; ring
    have e2 : ((· - c) ∘ (c + ·)) = fun y => y := by funext y; simp
    rw [e1, e2, hid] at this
    exact absurd this (hi _)
  · have := image_comp_eq h (c - ·)
    have e1 : ((c - ·) ∘ (a - ·)) = fun y => (c - a) + y := by funext y; simp; ring
    have e2 : ((c - ·) ∘ (c - ·)) = fun y => y := by funext y; simp
    rw [e1, e2, hid] at this
    have := ht _ this
    simp [(sub_eq_zero.1 this).symm]

/-- **A three-note shape fixed by a transposition other than `T 0` is fixed by an inversion.**
If `t + S = S` with `t ≠ 0`, then `3 t = 0` (sum the notes), so `t + t ≠ 0` and
`S = {x, x + t, x + 2 t}`, which the inversion about `x + (x + 2 t)` fixes. (In `ZMod 12`: the
augmented triads.) -/
theorem eq_zero_of_image_add_eq_of_card_three (hS : S.card = 3)
    (hi : ∀ m : ZMod n, S.image (m - ·) ≠ S) (t : ZMod n) (ht : S.image (t + ·) = S) : t = 0 := by
  have mem : ∀ s ∈ S, t + s ∈ S := fun s hs => ht ▸ Finset.mem_image_of_mem _ hs
  have h3 : (3 : ZMod n) * t = 0 := by
    have := congrArg (fun T => ∑ s ∈ T, s) ht
    rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h), Finset.sum_add_distrib,
      Finset.sum_const, hS] at this
    have h' : 3 • t = 0 := by simpa using this
    rwa [nsmul_eq_mul, Nat.cast_ofNat] at h'
  by_contra h0
  have h2 : t + t ≠ 0 := fun h => h0 (by linear_combination h3 - h)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have hx1 := mem x hx
  have hx2 := mem _ hx1
  have hsub : ({x, t + x, t + (t + x)} : Finset (ZMod n)) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard : ({x, t + x, t + (t + x)} : Finset (ZMod n)).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h; exact h0 (by linear_combination -h)
    · intro h; exact h2 (by linear_combination -h)
    · intro h; exact h0 (by linear_combination -h)
  have heq : S = {x, t + x, t + (t + x)} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hS, hcard])).symm
  apply hi (x + (t + (t + x)))
  rw [heq]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [show x + (t + (t + x)) - x = t + (t + x) by ring,
    show x + (t + (t + x)) - (t + x) = t + x by ring,
    show x + (t + (t + x)) - (t + (t + x)) = x by ring]
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **For a three-note shape that is not inversion-symmetric, the coordinates are faithful**: its
T/I orbit has `2 n` chords, and every theorem above is about the chords of that shape. -/
theorem notes_injective_of_card_three (hS : S.card = 3)
    (hi : ∀ m : ZMod n, S.image (m - ·) ≠ S) : Function.Injective (notes S) :=
  notes_injective (eq_zero_of_image_add_eq_of_card_three hS hi) hi

/-! ### The contextual inversions generate the dual group when the intervals allow -/

/-- An additive subgroup of `ZMod n` containing `1` is everything. -/
theorem _root_.AddSubgroup.eq_top_of_one_mem_zmod [NeZero n] {D : AddSubgroup (ZMod n)}
    (h1 : (1 : ZMod n) ∈ D) : D = ⊤ := by
  have hnat : ∀ k : ℕ, (k : ZMod n) ∈ D := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; exact add_mem ih h1
  refine eq_top_iff.2 fun x _ => ?_
  rw [← ZMod.natCast_zmod_val x]
  exact hnat _

/-- The elements `r t` with `t ∈ D` and `sr j` with `j - k₀ ∈ D`: a subgroup of the dihedral group
for any additive subgroup `D` (used to bound what some Wechsel generate). -/
def coset (D : AddSubgroup (ZMod n)) (k₀ : ZMod n) : Subgroup (DihedralGroup n) where
  carrier := {g | match g with
    | r t => t ∈ D
    | sr j => j - k₀ ∈ D}
  one_mem' := by rw [DihedralGroup.one_def]; exact D.zero_mem
  mul_mem' := by
    rintro (i | i) (j | j) hi hj <;> simp only [Set.mem_ofPred_eq, r_mul_r, r_mul_sr, sr_mul_r,
      sr_mul_sr] at hi hj ⊢
    · exact add_mem hi hj
    · rw [show j - i - k₀ = (j - k₀) - i by ring]; exact sub_mem hj hi
    · rw [show i + j - k₀ = (i - k₀) + j by ring]; exact add_mem hi hj
    · rw [show j - i = (j - k₀) - (i - k₀) by ring]; exact sub_mem hj hi
  inv_mem' := by
    rintro (i | i) hi <;> simp only [Set.mem_ofPred_eq, inv_r, inv_sr] at hi ⊢
    · exact neg_mem hi
    · exact hi

/-- **Some Wechsel generate the whole dual group exactly when their differences generate the note
clock.** For a set `K` of indices containing `k₀`, the Wechsel `wechsel k`, `k ∈ K`, generate the
dual group if and only if the differences `k - k₀` generate `ZMod n`. -/
theorem closure_wechsel_eq_dualGroup_iff [NeZero n] {K : Set (ZMod n)} {k₀ : ZMod n}
    (hk₀ : k₀ ∈ K) :
    Subgroup.closure (wechsel '' K) = dualGroup n ↔
      AddSubgroup.closure ((· - k₀) '' K) = ⊤ := by
  set D := AddSubgroup.closure ((· - k₀) '' K)
  constructor
  · intro h
    have hle : Subgroup.closure (wechsel '' K) ≤ (coset D k₀).map dualHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨sr k, AddSubgroup.subset_closure ⟨k, hk, rfl⟩, rfl⟩
    rw [h] at hle
    obtain ⟨g, hg, hg1⟩ := hle (schritt_mem_dualGroup 1)
    have : g = r 1 := dualHom_injective (hg1.trans rfl)
    subst this
    exact AddSubgroup.eq_top_of_one_mem_zmod hg
  · intro hD
    set H := Subgroup.closure (wechsel '' K)
    have hw : ∀ k ∈ K, wechsel k ∈ H := fun k hk => Subgroup.subset_closure ⟨k, hk, rfl⟩
    have hs : ∀ t ∈ D, schritt t ∈ H := by
      intro t ht
      induction ht using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        have : schritt (k - k₀) = wechsel k₀ * wechsel k := by
          rw [← dualHom_r, ← dualHom_sr, ← dualHom_sr, ← map_mul, sr_mul_sr]
        rw [this]
        exact mul_mem (hw _ hk₀) (hw _ hk)
      | zero =>
        rw [← dualHom_r, ← DihedralGroup.one_def, map_one]
        exact one_mem _
      | add x y _ _ hx hy =>
        rw [← dualHom_r, ← r_mul_r, map_mul]
        exact mul_mem hx hy
      | neg x _ hx =>
        rw [← dualHom_r, ← inv_r, map_inv]
        exact inv_mem hx
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨k, -, rfl⟩
      exact wechsel_mem_dualGroup k
    · rintro _ ⟨g, rfl⟩
      rcases g with t | j
      · exact hs t (hD ▸ AddSubgroup.mem_top t)
      · have : dualHom (sr j) = schritt (k₀ - j) * wechsel k₀ := by
          rw [← dualHom_r, ← dualHom_sr, ← map_mul, r_mul_sr]
          congr 2
          ring
        rw [this]
        exact mul_mem (hs _ (hD ▸ AddSubgroup.mem_top _)) (hw _ hk₀)

/-- The three contextual inversions of the shape `{x, y, z}`: each keeps two notes of the chord
and inverts it about their sum (`notes_wechsel`). For the major triad `{0, 4, 7}` of the 12-note
clock they are `R = wechsel 4`, `P = wechsel 7`, `L = wechsel 11` (`toTriad_wechsel_seven` and
the next two). -/
def contextual (x y z : ZMod n) : Set (Perm (Chord n)) :=
  {wechsel (x + y), wechsel (x + z), wechsel (y + z)}

theorem contextual_subset_dualGroup (x y z : ZMod n) :
    contextual x y z ⊆ (dualGroup n : Set (Perm (Chord n))) := by
  rintro _ (rfl | rfl | rfl) <;> exact wechsel_mem_dualGroup _

/-- **The contextual inversions of a three-note shape generate the dual group exactly when the
intervals of the shape generate the note clock**: `{x, y, z}` with `y - x`, `z - x` generating
`ZMod n` (for `n = 12` and the major triad, `4` and `7`; it fails for the major triad
`{0, 8, 14}` of the 24-note clock, `major24_closure_contextual_ne`). This is Catanzaro's
Cor 15 (arXiv:1612.03519, p. 11: the generalized Tonnetz is connected iff the steps have
gcd 1) read through the duality; see the module docstring. -/
theorem closure_contextual_eq_dualGroup_iff [NeZero n] (x y z : ZMod n) :
    Subgroup.closure (contextual x y z) = dualGroup n ↔
      AddSubgroup.closure {y - x, z - x} = ⊤ := by
  have hK : contextual x y z = wechsel '' {x + y, x + z, y + z} := by
    simp [contextual, Set.image_insert_eq]
  rw [hK, closure_wechsel_eq_dualGroup_iff (k₀ := x + y) (by simp)]
  have : AddSubgroup.closure ((· - (x + y)) '' ({x + y, x + z, y + z} : Set (ZMod n))) =
      AddSubgroup.closure {y - x, z - x} := by
    simp only [Set.image_insert_eq, Set.image_singleton, sub_self]
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      have hy : y - x ∈ AddSubgroup.closure ({y - x, z - x} : Set (ZMod n)) :=
        AddSubgroup.subset_closure (by simp)
      have hz : z - x ∈ AddSubgroup.closure ({y - x, z - x} : Set (ZMod n)) :=
        AddSubgroup.subset_closure (by simp)
      rintro _ (rfl | rfl | rfl)
      · exact zero_mem _
      · rw [show x + z - (x + y) = (z - x) - (y - x) by ring]; exact sub_mem hz hy
      · rw [show y + z - (x + y) = z - x by ring]; exact hz
    · rw [AddSubgroup.closure_le]
      have h2 : x + z - (x + y) ∈ AddSubgroup.closure
          ({0, x + z - (x + y), y + z - (x + y)} : Set (ZMod n)) :=
        AddSubgroup.subset_closure (by simp)
      have h3 : y + z - (x + y) ∈ AddSubgroup.closure
          ({0, x + z - (x + y), y + z - (x + y)} : Set (ZMod n)) :=
        AddSubgroup.subset_closure (by simp)
      rintro _ (rfl | rfl)
      · rw [show y - x = (y + z - (x + y)) - (x + z - (x + y)) by ring]; exact sub_mem h3 h2
      · rw [show z - x = y + z - (x + y) by ring]; exact h3
  rw [this]

/-! ### Instances: the 12-note and 24-note clocks -/

/-- The major triad of the 12-note clock, `{0, 4, 7}`. -/
def major12 : Finset (ZMod 12) := {0, 4, 7}

/-- The major triad of the 24-note clock (quarter tones), `{0, 8, 14}`. -/
def major24 : Finset (ZMod 24) := {0, 8, 14}

/-- A triad of the 24-note clock with a third of 9 quarter tones (between the major third, 8, and
the fourth, 10): `{0, 9, 14}`. -/
def wideThird24 : Finset (ZMod 24) := {0, 9, 14}

/-- The neutral triad of the 24-note clock, `{0, 7, 14}`: two equal thirds of 7 quarter tones. -/
def neutral24 : Finset (ZMod 24) := {0, 7, 14}

theorem notes_injective_major12 : Function.Injective (notes major12) :=
  notes_injective (by decide +kernel) (by decide +kernel)

theorem notes_injective_major24 : Function.Injective (notes major24) :=
  notes_injective (by decide +kernel) (by decide +kernel)

theorem notes_injective_wideThird24 : Function.Injective (notes wideThird24) :=
  notes_injective (by decide +kernel) (by decide +kernel)

/-- The neutral triad is its own inversion (`I 14`), so its T/I orbit has only 24 chords and the
coordinates are not faithful: the theorems above do not describe it. -/
theorem not_notes_injective_neutral24 : ¬ Function.Injective (notes neutral24) := fun h =>
  absurd (h (show notes neutral24 (0, false) = notes neutral24 (14, true) by decide +kernel))
    (by decide)

/-- For the 12-note major triad, P, L, R generate the dual group (Crans, Fiore, Satyendra,
Thm 5.1 p. 11; Hook, Thm 2.5 (b) p. 76): `4` and `7` generate `ZMod 12`. -/
theorem major12_closure_contextual :
    Subgroup.closure (contextual (0 : ZMod 12) 4 7) = dualGroup 12 := by
  rw [closure_contextual_eq_dualGroup_iff]
  apply AddSubgroup.eq_top_of_one_mem_zmod
  have h4 : (4 : ZMod 12) ∈ AddSubgroup.closure ({4 - 0, 7 - 0} : Set (ZMod 12)) :=
    AddSubgroup.subset_closure (by simp)
  have h7 : (7 : ZMod 12) ∈ AddSubgroup.closure ({4 - 0, 7 - 0} : Set (ZMod 12)) :=
    AddSubgroup.subset_closure (by simp)
  rw [show (1 : ZMod 12) = 4 - (7 - 4) by decide]
  exact sub_mem h4 (sub_mem h7 h4)

/-- **For the 24-note major triad, the contextual inversions do not generate the dual group**:
`8` and `14` are even, so they reach only half of the 48 Schritte and Wechsel (the parity argument
of Fiore, Noll, Satyendra, footnote 11 pp. 15–16, for `(0, 4, 10)` on 12 notes). -/
theorem major24_closure_contextual_ne :
    Subgroup.closure (contextual (0 : ZMod 24) 8 14) ≠ dualGroup 24 := by
  rw [Ne, closure_contextual_eq_dualGroup_iff]
  intro h
  have hle : AddSubgroup.closure ({8 - 0, 14 - 0} : Set (ZMod 24)) ≤
      (ZMod.castHom (show 2 ∣ 24 by norm_num) (ZMod 2)).toAddMonoidHom.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, AddMonoidHom.mem_ker] <;> decide
  have h1 := hle (h ▸ AddSubgroup.mem_top (1 : ZMod 24))
  rw [AddMonoidHom.mem_ker] at h1
  exact absurd h1 (by decide)

/-- For the triad `{0, 9, 14}` of the 24-note clock, the contextual inversions generate the dual
group: `14 - 9 = 5` and `5 * 5 = 1` in `ZMod 24`. -/
theorem wideThird24_closure_contextual :
    Subgroup.closure (contextual (0 : ZMod 24) 9 14) = dualGroup 24 := by
  rw [closure_contextual_eq_dualGroup_iff]
  apply AddSubgroup.eq_top_of_one_mem_zmod
  have h9 : (9 : ZMod 24) ∈ AddSubgroup.closure ({9 - 0, 14 - 0} : Set (ZMod 24)) :=
    AddSubgroup.subset_closure (by simp)
  have h14 : (14 : ZMod 24) ∈ AddSubgroup.closure ({9 - 0, 14 - 0} : Set (ZMod 24)) :=
    AddSubgroup.subset_closure (by simp)
  rw [show (1 : ZMod 24) = 5 • (14 - 9) by decide]
  exact nsmul_mem (sub_mem h14 h9) 5

/-- **The sources' counterexample**: for the 12-note shape `{0, 4, 10}` the contextual
inversions do not generate the dual group, `4` and `10` being even (Fiore and Noll, Ex. 4.6.2
p. 35; Fiore, Noll, Satyendra, footnote 11 pp. 15–16). -/
theorem closure_contextual_ne_zero_four_ten :
    Subgroup.closure (contextual (0 : ZMod 12) 4 10) ≠ dualGroup 12 := by
  rw [Ne, closure_contextual_eq_dualGroup_iff]
  intro h
  have hle : AddSubgroup.closure ({4 - 0, 10 - 0} : Set (ZMod 12)) ≤
      (ZMod.castHom (show 2 ∣ 12 by norm_num) (ZMod 2)).toAddMonoidHom.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, AddMonoidHom.mem_ker] <;> decide
  have h1 := hle (h ▸ AddSubgroup.mem_top (1 : ZMod 12))
  rw [AddMonoidHom.mem_ker] at h1
  exact absurd h1 (by decide)

/-! ### The 12-note case is `NeoRiemannian` -/

/-- From these coordinates to those of `NeoRiemannian.Triad` (root and mode): the chord `a - S` of
the major triad `S = {0, 4, 7}` is the minor triad on the root `a - 7`. -/
def toTriad : Chord 12 ≃ NeoRiemannian.Triad where
  toFun x := if x.2 then (x.1 - 7, true) else (x.1, false)
  invFun x := if x.2 then (x.1 + 7, true) else (x.1, false)
  left_inv := by rintro ⟨a, _ | _⟩ <;> simp
  right_inv := by rintro ⟨a, _ | _⟩ <;> simp

theorem toTriad_transpose (m : ZMod 12) :
    toTriad.permCongr (transpose m) = NeoRiemannian.transpose m := by
  revert m; decide +kernel

theorem toTriad_invert (m : ZMod 12) :
    toTriad.permCongr (invert m) = NeoRiemannian.invert m := by
  revert m; decide +kernel

/-- `wechsel 7` (keep the notes `0` and `7` of the major triad) is `P`. -/
theorem toTriad_wechsel_seven : toTriad.permCongr (wechsel 7) = NeoRiemannian.P := by
  decide +kernel

/-- `wechsel 11` (keep the notes `4` and `7`) is `L`. -/
theorem toTriad_wechsel_eleven : toTriad.permCongr (wechsel 11) = NeoRiemannian.L := by
  decide +kernel

/-- `wechsel 4` (keep the notes `0` and `4`) is `R`. -/
theorem toTriad_wechsel_four : toTriad.permCongr (wechsel 4) = NeoRiemannian.R := by
  decide +kernel

/-- Through `toTriad`, the dual group here is the P, L, R group of `NeoRiemannian`. -/
theorem map_dualGroup_twelve :
    (dualGroup 12).map toTriad.permCongrHom.toMonoidHom = NeoRiemannian.plrGroup := by
  rw [← major12_closure_contextual, MonoidHom.map_closure, NeoRiemannian.plrGroup]
  congr 1
  simp only [contextual, Set.image_insert_eq, Set.image_singleton]
  have h1 : (0 : ZMod 12) + 4 = 4 := by decide
  have h2 : (0 : ZMod 12) + 7 = 7 := by decide
  have h3 : (4 : ZMod 12) + 7 = 11 := by decide
  rw [h1, h2, h3]
  have happ : ∀ f, toTriad.permCongrHom.toMonoidHom f = toTriad.permCongr f := fun _ => rfl
  simp only [happ, toTriad_wechsel_four,
    toTriad_wechsel_seven, toTriad_wechsel_eleven]
  ext f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.elim (Or.inr ∘ Or.inr) (Or.imp_right Or.inl),
    fun h => h.elim (Or.inr ∘ Or.inl) (Or.elim · (Or.inr ∘ Or.inr) Or.inl)⟩

end ChordDuality
