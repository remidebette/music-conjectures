module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy

/-!
# Which chord loops drift out of tune

On a keyboard of twelve notes, a progression that comes back to its first chord is a loop. Sung
or played in pure tuning, where each fifth is `3/2` and each major third `5/4`, the same loop
may come back a little higher or lower: it *drifts*. This file says which loops drift, and by
how much.

**The unrolled Tonnetz.** A note is a point `(a, b)` of `ℤ²`: `a` pure fifths and `b` pure major
thirds above a reference, with pure ratio `3^a · 5^b` up to octaves (`pureRatio`). Its pitch
class on a note clock of `n` notes is `f·a + t·b` (`pitch`; on twelve notes `f = 7`, `t = 4`).
Unlike the Tonnetz of twelve notes, which closes up into a torus, the unrolled plane never
meets itself: two of its notes with the same pitch class differ by a vector of the *lattice* of
the note clock (`lattice`, the kernel of `pitch`). A triad of the plane (`UTriad`) is a position
and a mode: the major triad at `v` holds `v`, `v + (1, 0)`, `v + (0, 1)`, the minor triad holds
`v`, `v + (1, 0)`, `v + (1, -1)` (`notes`). Folding (`fold`) sends it to its chord on the note
clock.

**Unrolling** (`exists_lift`, `lift_unique`). Take any rule of moves between triads of the
plane, the same everywhere (`TransInv`), and fold it onto the note clock (`folded`). If folding
keeps apart the neighbours of each triad (`LocInj`), every progression of chords unrolls, from
any triad over its first chord, to exactly one path of the plane. The **drift** of a progression
(`drift`) is the displacement from the start of that path to its end (`drift_of_lift`). It is
the holonomy (`SimpleGraph.Walk.holonomy` of Tau Ceti) of the displacement of each move
(`dispCochain`), so it adds up along a concatenation (`drift_append`), changes sign on the way
back (`drift_reverse`), does not depend on the chord where a loop starts (`drift_rotate`), on the
triad it is unrolled from, or on a transposition (`drift_transpose`). A loop drifts by a vector
of the lattice (`drift_mem_lattice`).

**Pure tuning** (`eq_zero_of_pureRatio_eq_zpow`): `3^a · 5^b` is a power of two only when
`a = b = 0`, so a loop comes home in pure tuning exactly when its drift is zero
(`pureRatio_drift_eq_zpow_iff`).

**Twelve notes** (`mem_lattice_twelve_iff_exists`, `comma_unique`). The lattice of twelve notes
is spanned by two small intervals, each a whole number of times uniquely: the **syntonic comma**
`(4, -1)`, four fifths against a major third (`81/80`, `syntonic`), and the **diesis** `(0, 3)`,
three major thirds (`125/128` of an octave, so ending `128/125` short of it; `diesis`).

**Two move rules on twelve notes.**
* `plr`, the moves P, L, R (`Move`), keeping two notes. No loop of fewer than six moves drifts
  (`drift_plr_eq_zero`); among those of six, the only drift is a diesis (`drift_plr_six`), and
  from any triad exactly two words of moves give it (`words_six_drift`): the hexatonic cycle
  C, Cm, A♭, G♯m, E, Em, C and its reverse. It ends three major thirds lower, `128/125` higher
  in pitch (`drift_hexatonic`). No loop of fewer than eight moves drifts by a syntonic comma
  (`drift_plr_ne_syntonic`), and C, Am, F, Dm, B♭, Gm, E♭, Cm, C does (`drift_eight_syntonic`).
* `common`, any move keeping at least one note, held where it is. The comma pump C, Am, Dm, G, C
  ends a syntonic comma lower (`drift_commaPump`).

The counts of loops and of drifting loops (for P, L, R from C: of 15, 95 and 697 loops of 4, 6
and 8 moves, 0, 2 and 58 drift; for moves keeping a note, of 74 and 944 loops of 3 and 4 moves,
8 and 212 drift) are computed by `scripts/comma_drift.py`, not proved here.

**Sources.**
* The unrolled plane and its folding onto the torus: J. Hook, *Exploring Musical Spaces: A
  Synthesis of Mathematical Approaches* (Oxford
  University Press, 2023), §1.4, Figs. 1.4.3–1.4.4, p. 24, and Fig. 1.4.14, p. 28; R. Cohn,
  "Neo-Riemannian operations, parsimonious trichords, and their Tonnetz representations",
  *Journal of Music Theory* 41/1 (1997), pp. 7–8, 12, 17.
* The two commas as unison vectors, and the determinant `12` of the syntonic comma and the
  diesis: A. D. Fokker, "Unison vectors and periodicity blocks in the three-dimensional
  (3-5-7-)harmonic lattice of notes", *Proceedings of the KNAW* B 72 (1969), 153–168, sections
  "Unison vectors" and "Periodicity blocks"
  (https://www.huygens-fokker.org/docs/fokkerpb.html).
* The comma pump: P. Erlich, "A middle path between just intonation and the equal temperaments,
  part 1", *Xenharmonikôn* 18 (2006), p. 161; Hook, Exercise 1.4.16, p. 28, and note 60, p. 37.
* The hexatonic cycle and the diesis: R. Cohn, "Maximally smooth cycles, hexatonic systems, and
  the analysis of late-Romantic triadic progressions", *Music Analysis* 15/1 (1996), p. 11;
  Hook, note 33, p. 163, and note 27, p. 162.
-/

@[expose] public section

namespace CommaDrift

/-- A triad of the unrolled Tonnetz: its position `(a, b)` and whether it is minor. -/
abbrev UTriad := (ℤ × ℤ) × Bool

section General

variable (n : ℕ) (f t : ℤ)

/-- The pitch class of the note `(a, b)` on a note clock of `n` notes: `f·a + t·b`. -/
def pitch : ℤ × ℤ →+ ZMod n where
  toFun v := ((f * v.1 + t * v.2 : ℤ) : ZMod n)
  map_zero' := by simp
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- The positions that fold to the same pitch class: the lattice of the note clock. -/
def lattice : AddSubgroup (ℤ × ℤ) := (pitch n f t).ker

/-- Folding a triad onto the note clock. -/
def fold (x : UTriad) : ZMod n × Bool := (pitch n f t x.1, x.2)

/-- Translating a triad. -/
def tr (v : ℤ × ℤ) (x : UTriad) : UTriad := (x.1 + v, x.2)

variable {n f t}

theorem fold_tr (v : ℤ × ℤ) (x : UTriad) :
    fold n f t (tr v x) = (pitch n f t x.1 + pitch n f t v, x.2) := by
  simp [fold, tr]

theorem fold_tr_of_mem {v : ℤ × ℤ} (hv : v ∈ lattice n f t) (x : UTriad) :
    fold n f t (tr v x) = fold n f t x := by
  rw [fold_tr, show pitch n f t v = 0 from hv, add_zero]; rfl

theorem eq_tr_of_fold_eq {x x' : UTriad} (h : fold n f t x = fold n f t x') :
    x.1 - x'.1 ∈ lattice n f t ∧ x = tr (x.1 - x'.1) x' := by
  simp only [fold, Prod.mk.injEq] at h
  refine ⟨?_, ?_⟩
  · show pitch n f t (x.1 - x'.1) = 0
    rw [map_sub, h.1, sub_self]
  · ext <;> simp [tr, h.2]

variable (n f t) (G : SimpleGraph UTriad)

/-- The graph of moves is the same everywhere in the plane. -/
def TransInv : Prop := ∀ v x y, G.Adj x y → G.Adj (tr v x) (tr v y)

/-- Folding keeps apart the neighbours of a triad. -/
def LocInj : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → fold n f t y = fold n f t z → y = z

/-- The folded graph: two triads of the note clock are joined when some of their unrolled
triads are. -/
def folded : SimpleGraph (ZMod n × Bool) :=
  SimpleGraph.fromRel fun a b => ∃ x y, G.Adj x y ∧ fold n f t x = a ∧ fold n f t y = b

variable {n f t G}

theorem exists_of_folded {a b : ZMod n × Bool} (h : (folded n f t G).Adj a b) :
    ∃ x y, G.Adj x y ∧ fold n f t x = a ∧ fold n f t y = b := by
  obtain ⟨-, h | ⟨x, y, hxy, hx, hy⟩⟩ := h
  · exact h
  · exact ⟨y, x, hxy.symm, hy, hx⟩

theorem exists_adj (hG : TransInv G) {x : UTriad} {b : ZMod n × Bool}
    (h : (folded n f t G).Adj (fold n f t x) b) : ∃ y, G.Adj x y ∧ fold n f t y = b := by
  obtain ⟨x', y', hxy, hx, hy⟩ := exists_of_folded h
  obtain ⟨hl, he⟩ := eq_tr_of_fold_eq hx.symm
  refine ⟨tr (x.1 - x'.1) y', ?_, by rw [fold_tr_of_mem hl, hy]⟩
  have := hG (x.1 - x'.1) _ _ hxy
  rwa [← he] at this

theorem disp_eq (hG : TransInv G) (hinj : LocInj n f t G) {x y x' y' : UTriad}
    (h : G.Adj x y) (h' : G.Adj x' y') (hx : fold n f t x = fold n f t x')
    (hy : fold n f t y = fold n f t y') : y.1 - x.1 = y'.1 - x'.1 := by
  obtain ⟨hl, he⟩ := eq_tr_of_fold_eq hx
  have h'' := hG (x.1 - x'.1) _ _ h'
  rw [← he] at h''
  have := hinj _ _ _ h h'' (by rw [fold_tr_of_mem hl, hy])
  rw [this]
  simp only [tr]
  abel

variable (n f t G) in
/-- The displacement of a move of the folded graph: how far one of its unrolled moves goes, as
a multiplicative value (a cochain in the sense of `SimpleGraph.oneCochains`). -/
noncomputable def disp (d : (folded n f t G).Dart) : Multiplicative (ℤ × ℤ) :=
  let h := exists_of_folded d.adj
  Multiplicative.ofAdd (h.choose_spec.choose.1 - h.choose.1)

theorem disp_spec (hG : TransInv G) (hinj : LocInj n f t G) (d : (folded n f t G).Dart)
    {x y : UTriad} (hxy : G.Adj x y) (hx : fold n f t x = d.fst) (hy : fold n f t y = d.snd) :
    disp n f t G d = Multiplicative.ofAdd (y.1 - x.1) := by
  have h := exists_of_folded d.adj
  obtain ⟨h1, h2, h3⟩ := (exists_of_folded d.adj).choose_spec.choose_spec
  simp only [disp]
  rw [disp_eq hG hinj h1 hxy (h2.trans hx.symm) (h3.trans hy.symm)]

variable (n f t G) in
/-- The displacements, as a cochain of the folded graph. -/
noncomputable def dispCochain (hG : TransInv G) (hinj : LocInj n f t G) :
    (folded n f t G).oneCochains (Multiplicative (ℤ × ℤ)) :=
  ⟨disp n f t G, SimpleGraph.mem_oneCochains_iff.2 fun d => by
    obtain ⟨x, y, hxy, hx, hy⟩ := exists_of_folded d.adj
    rw [disp_spec hG hinj d hxy hx hy, disp_spec hG hinj d.symm hxy.symm hy hx, ← ofAdd_neg,
      neg_sub]⟩

variable (hG : TransInv G) (hinj : LocInj n f t G)
include hG hinj

omit hG hinj in
private theorem head?_support {u v : UTriad} (p : G.Walk u v) : p.support.head? = some u := by
  cases p <;> simp

omit hG hinj in
private theorem head?_support' {u v : ZMod n × Bool} (p : (folded n f t G).Walk u v) :
    p.support.head? = some u := by
  cases p <;> simp

omit hG hinj in
theorem dispCochain_apply (hG : TransInv G) (hinj : LocInj n f t G) (d : (folded n f t G).Dart) :
    (dispCochain n f t G hG hinj : (folded n f t G).Dart → _) d = disp n f t G d :=
  rfl

/-- **The drift of a walk of the folded graph**: the sum of the displacements of its moves, the
holonomy of `dispCochain`. -/
noncomputable def drift {a b : ZMod n × Bool} (q : (folded n f t G).Walk a b) : ℤ × ℤ :=
  Multiplicative.toAdd (q.holonomy (dispCochain n f t G hG hinj))

theorem drift_nil (a : ZMod n × Bool) : drift hG hinj (SimpleGraph.Walk.nil : (folded n f t G).Walk a a) = 0 := by
  simp [drift]

/-- Drift adds up along a concatenation. -/
theorem drift_append {a b c : ZMod n × Bool} (p : (folded n f t G).Walk a b)
    (q : (folded n f t G).Walk b c) : drift hG hinj (p.append q) = drift hG hinj p + drift hG hinj q := by
  simp [drift]

/-- Drift changes sign when the walk is reversed. -/
theorem drift_reverse {a b : ZMod n × Bool} (p : (folded n f t G).Walk a b) :
    drift hG hinj p.reverse = -drift hG hinj p := by
  simp [drift]

/-- **Starting at another chord of the loop**: the drift of a loop does not change when it starts
at another of its chords. -/
theorem drift_rotate {a b : ZMod n × Bool} (p : (folded n f t G).Walk a b)
    (q : (folded n f t G).Walk b a) : drift hG hinj (p.append q) = drift hG hinj (q.append p) := by
  rw [drift_append, drift_append, add_comm]

/-- **A lift and its drift**: an unrolled walk over a walk of the folded graph ends where the
drift says. -/
theorem drift_of_lift {x y : UTriad} (p : G.Walk x y) {a b : ZMod n × Bool}
    (q : (folded n f t G).Walk a b) (h : p.support.map (fold n f t) = q.support) :
    drift hG hinj q = y.1 - x.1 := by
  induction p generalizing a with
  | nil =>
    cases q with
    | nil => simp [drift]
    | cons _ q => simp [SimpleGraph.Walk.support_ne_nil] at h
  | @cons x z y hxz p ih =>
    cases q with
    | nil => simp [SimpleGraph.Walk.support_ne_nil] at h
    | @cons _ c _ hac q =>
      simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at h
      have hz : fold n f t z = c := by
        have := congrArg List.head? h.2
        rw [List.head?_map, head?_support p, head?_support' q] at this
        simpa using this
      have := ih q h.2
      simp only [drift, SimpleGraph.Walk.holonomy_cons] at this ⊢
      rw [toAdd_mul, this]
      rw [dispCochain_apply, disp_spec hG hinj _ hxz h.1 hz, toAdd_ofAdd]
      abel

omit hinj in
/-- **Unrolling**: every walk of the folded graph lifts to an unrolled walk from any triad over
its start, ending over its end. -/
theorem exists_lift {a b : ZMod n × Bool} (q : (folded n f t G).Walk a b) (x : UTriad)
    (hx : fold n f t x = a) :
    ∃ y, ∃ p : G.Walk x y, fold n f t y = b ∧ p.support.map (fold n f t) = q.support := by
  induction q generalizing x with
  | nil => exact ⟨x, .nil, hx, by simp [hx]⟩
  | cons hac q ih =>
    subst hx
    obtain ⟨z, hxz, hz⟩ := exists_adj hG hac
    obtain ⟨y, p, hy, hp⟩ := ih z hz
    exact ⟨y, .cons hxz p, hy, by simp [hp]⟩

omit hG in
/-- **The lift is unique**: two unrolled walks from the same triad over the same walk of the
folded graph pass through the same triads. -/
theorem lift_unique {x y y' : UTriad} (p : G.Walk x y) (p' : G.Walk x y') {a b : ZMod n × Bool}
    (q : (folded n f t G).Walk a b) (h : p.support.map (fold n f t) = q.support)
    (h' : p'.support.map (fold n f t) = q.support) : p.support = p'.support := by
  induction p generalizing a with
  | nil =>
    cases p' with
    | nil => rfl
    | cons _ p' =>
      rw [← h'] at h
      simp [SimpleGraph.Walk.support_ne_nil] at h
  | @cons x z y hxz p ih =>
    cases p' with
    | nil =>
      rw [← h'] at h
      simp [SimpleGraph.Walk.support_ne_nil] at h
    | @cons _ z' _ hxz' p' =>
      cases q with
      | nil => simp [SimpleGraph.Walk.support_ne_nil] at h
      | cons hac q =>
        simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at h h' ⊢
        have hz : fold n f t z = fold n f t z' := by
          have e := congrArg List.head? (h.2.trans h'.2.symm)
          rw [List.head?_map, List.head?_map, head?_support p,
            head?_support p'] at e
          simpa using e
        obtain rfl := hinj _ _ _ hxz hxz' hz
        exact ⟨trivial, ih p' q h.2 h'.2⟩

/-- **A loop drifts by a vector of the lattice**: a closed walk of the folded graph unrolls to a
walk whose ends differ by a translation of the lattice. -/
theorem drift_mem_lattice {a : ZMod n × Bool} (q : (folded n f t G).Walk a a) :
    drift hG hinj q ∈ lattice n f t := by
  cases q with
  | nil => rw [drift_nil]; exact zero_mem _
  | cons h q =>
    obtain ⟨x, -, -, hx, -⟩ := exists_of_folded h
    obtain ⟨y, p, hy, hp⟩ := exists_lift hG (.cons h q) x hx
    rw [drift_of_lift hG hinj p _ hp]
    exact (eq_tr_of_fold_eq (hy.trans hx.symm)).1

variable (n f t) in
/-- The folded translation by `v`: transposing a chord by the interval of `v`. -/
def ftr (v : ℤ × ℤ) (a : ZMod n × Bool) : ZMod n × Bool := (a.1 + pitch n f t v, a.2)

omit hG hinj in
theorem fold_tr_eq (v : ℤ × ℤ) (x : UTriad) : fold n f t (tr v x) = ftr n f t v (fold n f t x) :=
  fold_tr v x

omit hinj in
variable (n f t G) in
/-- Transposing, as a map of the folded graph. -/
def transpose (v : ℤ × ℤ) : folded n f t G →g folded n f t G where
  toFun := ftr n f t v
  map_rel' {a b} h := by
    obtain ⟨x, y, hxy, rfl, rfl⟩ := exists_of_folded h
    refine ⟨fun e => h.ne ?_, Or.inl ⟨_, _, hG v _ _ hxy, fold_tr_eq v x, fold_tr_eq v y⟩⟩
    simp only [ftr, Prod.mk.injEq, add_left_inj] at e
    exact Prod.ext e.1 e.2

/-- **Transposing a loop does not change its drift.** -/
theorem drift_transpose (v : ℤ × ℤ) {a b : ZMod n × Bool} (q : (folded n f t G).Walk a b) :
    drift hG hinj (q.map (transpose n f t G hG v)) = drift hG hinj q := by
  cases q with
  | nil => simp [drift]
  | cons h q =>
    obtain ⟨x, -, -, hx, -⟩ := exists_of_folded h
    obtain ⟨y, p, -, hp⟩ := exists_lift hG (.cons h q) x hx
    let φ : G →g G := ⟨tr v, hG v _ _⟩
    rw [drift_of_lift hG hinj p _ hp, drift_of_lift hG hinj (p.map φ)]
    · simp [φ, tr]
    · rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map, ← hp, List.map_map,
        List.map_map]
      congr 1
      funext z
      exact fold_tr_eq v z

omit hG hinj in
variable (n f t G) in
/-- Folding as a map of graphs, when no move joins two triads over the same chord. -/
def foldHom (hne : ∀ x y, G.Adj x y → fold n f t x ≠ fold n f t y) : G →g folded n f t G where
  toFun := fold n f t
  map_rel' {x y} h := ⟨hne x y h, Or.inl ⟨x, y, h, rfl, rfl⟩⟩

/-- The drift of a folded unrolled walk, closed up by `copy`, is the displacement of its ends. -/
theorem drift_foldHom (hne : ∀ x y, G.Adj x y → fold n f t x ≠ fold n f t y) {x y : UTriad}
    (p : G.Walk x y) {a b : ZMod n × Bool} (ha : foldHom n f t G hne x = a)
    (hb : foldHom n f t G hne y = b) :
    drift hG hinj ((p.map (foldHom n f t G hne)).copy ha hb) = y.1 - x.1 :=
  drift_of_lift hG hinj p _ (by subst ha hb; simp only [SimpleGraph.Walk.copy_rfl_rfl, SimpleGraph.Walk.support_map]; rfl)

end General

/-! ### Pure tuning -/

/-- The pure ratio of the interval `(a, b)` (`a` fifths and `b` major thirds), up to octaves:
`3^a · 5^b`. -/
noncomputable def pureRatio (v : ℤ × ℤ) : ℚ := 3 ^ v.1 * 5 ^ v.2

private theorem padicValRat_three : padicValRat 3 (3 : ℚ) = 1 := by
  exact_mod_cast padicValRat.self (p := 3) (by norm_num)

private theorem padicValRat_five : padicValRat 5 (5 : ℚ) = 1 := by
  exact_mod_cast padicValRat.self (p := 5) (by norm_num)

private theorem padicValRat_of_not_dvd {p m : ℕ} (h : ¬ p ∣ m) : padicValRat p (m : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  exact_mod_cast multiplicity_eq_zero_of_not_dvd h

/-- **Pure intervals never meet an octave**: `3^a · 5^b` is a power of two only for the unison. -/
theorem eq_zero_of_pureRatio_eq_zpow {v : ℤ × ℤ} {k : ℤ} (h : pureRatio v = 2 ^ k) : v = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h3 := congrArg (padicValRat 3) h
  have h5 := congrArg (padicValRat 5) h
  simp only [pureRatio] at h3 h5
  rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)), padicValRat.zpow, padicValRat.zpow,
    padicValRat.zpow] at h3 h5
  have e35 : padicValRat 3 (5 : ℚ) = 0 := by exact_mod_cast padicValRat_of_not_dvd (by decide)
  have e32 : padicValRat 3 (2 : ℚ) = 0 := by exact_mod_cast padicValRat_of_not_dvd (by decide)
  have e53 : padicValRat 5 (3 : ℚ) = 0 := by exact_mod_cast padicValRat_of_not_dvd (by decide)
  have e52 : padicValRat 5 (2 : ℚ) = 0 := by exact_mod_cast padicValRat_of_not_dvd (by decide)
  rw [padicValRat_three, e35, e32] at h3
  rw [padicValRat_five, e53, e52] at h5
  simp at h3 h5
  exact Prod.ext h3 h5

theorem pureRatio_zero : pureRatio 0 = 1 := by simp [pureRatio]

/-- **A loop comes home in pure tuning exactly when its unrolled path closes**: its pure ratio
is a whole number of octaves only when it does not drift. -/
theorem pureRatio_drift_eq_zpow_iff {G : SimpleGraph UTriad} {n : ℕ} {f t : ℤ}
    (hG : TransInv G) (hinj : LocInj n f t G) {a : ZMod n × Bool} (q : (folded n f t G).Walk a a) :
    (∃ k : ℤ, pureRatio (drift hG hinj q) = 2 ^ k) ↔ drift hG hinj q = 0 :=
  ⟨fun ⟨_, h⟩ => eq_zero_of_pureRatio_eq_zpow h, fun h => ⟨0, by rw [h, pureRatio_zero]; rfl⟩⟩

/-! ### Twelve notes: the syntonic comma and the diesis -/

/-- The syntonic comma, four fifths down a major third: `81/80` up to octaves. -/
def syntonic : ℤ × ℤ := (4, -1)

/-- Three major thirds: the diesis `128/125` below an octave. -/
def diesis : ℤ × ℤ := (0, 3)

theorem pureRatio_syntonic : pureRatio syntonic = 81 / 80 * 2 ^ (4 : ℤ) := by
  norm_num [pureRatio, syntonic]

theorem pureRatio_diesis : pureRatio diesis = 125 / 128 * 2 ^ (7 : ℤ) := by
  norm_num [pureRatio, diesis]

theorem mem_lattice_twelve_iff {v : ℤ × ℤ} : v ∈ lattice 12 7 4 ↔ (12 : ℤ) ∣ 7 * v.1 + 4 * v.2 := by
  show pitch 12 7 4 v = 0 ↔ _
  simp only [pitch, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd (7 * v.1 + 4 * v.2) 12

/-- **The lattice of twelve notes is spanned by the two commas**: a displacement folds to the
unison exactly when it is a whole number of syntonic commas and dieses (unique by
`comma_unique`). Fokker (1969, "Periodicity blocks") computes the determinant `12` of the two. -/
theorem mem_lattice_twelve_iff_exists {v : ℤ × ℤ} :
    v ∈ lattice 12 7 4 ↔ ∃ m k : ℤ, v = m • syntonic + k • diesis := by
  rw [mem_lattice_twelve_iff]
  constructor
  · intro h
    refine ⟨v.1 / 4, (v.2 + v.1 / 4) / 3, ?_⟩
    ext <;> simp [syntonic, diesis] <;> omega
  · rintro ⟨m, k, rfl⟩
    simp [syntonic, diesis]
    omega

theorem comma_unique {m k m' k' : ℤ} (h : m • syntonic + k • diesis = m' • syntonic + k' • diesis) :
    m = m' ∧ k = k' := by
  simp only [syntonic, diesis, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h
  omega

/-! ### P, L, R -/

/-- The three moves of neo-Riemannian theory, each keeping two notes of the triad: `P` (parallel,
same root and fifth), `L` (leading-tone exchange, the third becomes the root of a minor triad or
the reverse) and `R` (relative). -/
inductive Move
  | P
  | L
  | R
  deriving DecidableEq, Repr, Fintype

/-- How far a move goes on the unrolled Tonnetz, from a major (`false`) or minor (`true`)
triad. -/
def Move.disp : Move → Bool → ℤ × ℤ
  | .P, _ => 0
  | .L, false => (0, 1)
  | .L, true => (0, -1)
  | .R, false => (-1, 1)
  | .R, true => (1, -1)

/-- A move applied to an unrolled triad. -/
def Move.step (m : Move) (x : UTriad) : UTriad := (x.1 + m.disp x.2, !x.2)

theorem Move.step_step (m : Move) (x : UTriad) : m.step (m.step x) = x := by
  obtain ⟨v, b⟩ := x
  cases m <;> cases b <;> ext <;> simp [Move.step, Move.disp]

theorem Move.step_tr (m : Move) (v : ℤ × ℤ) (x : UTriad) : m.step (tr v x) = tr v (m.step x) := by
  ext <;> simp [Move.step, tr] <;> abel

/-- The unrolled P, L, R graph. -/
def plr : SimpleGraph UTriad where
  Adj x y := ∃ m : Move, y = m.step x
  symm := ⟨fun x y ⟨m, h⟩ => ⟨m, by rw [h, Move.step_step]⟩⟩
  loopless := ⟨fun x ⟨m, h⟩ => by
    have := congrArg Prod.snd h
    simp [Move.step] at this⟩

theorem transInv_plr : TransInv plr := fun v x _ ⟨m, h⟩ => ⟨m, by rw [h, Move.step_tr]⟩

theorem locInj_plr : LocInj 12 7 4 plr := by
  rintro x _ _ ⟨m, rfl⟩ ⟨m', rfl⟩ h
  have key : ∀ m m' : Move, ∀ b, pitch 12 7 4 (m.disp b) = pitch 12 7 4 (m'.disp b) → m = m' := by
    decide
  simp only [fold, Move.step, map_add, Prod.mk.injEq, add_right_inj] at h
  rw [key m m' x.2 h.1]

theorem fold_ne_plr : ∀ x y, plr.Adj x y → fold 12 7 4 x ≠ fold 12 7 4 y := by
  rintro x _ ⟨m, rfl⟩ h
  have := congrArg Prod.snd h
  simp [fold, Move.step] at this

/-- The P, L, R moves applied in turn. -/
def run (x : UTriad) (w : List Move) : UTriad := w.foldl (fun x m => m.step x) x

theorem run_tr (v : ℤ × ℤ) (x : UTriad) (w : List Move) : run (tr v x) w = tr v (run x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons m w ih => simp only [run, List.foldl_cons] at ih ⊢; rw [Move.step_tr, ih]

/-- The unrolled walk of a word of moves. -/
def walkOf : (x : UTriad) → (w : List Move) → plr.Walk x (run x w)
  | _, [] => .nil
  | x, m :: w => .cons ⟨m, rfl⟩ (walkOf (m.step x) w)

theorem exists_word {x y : UTriad} (p : plr.Walk x y) :
    ∃ w : List Move, w.length = p.length ∧ y = run x w := by
  induction p with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons h p ih =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨w, hw, rfl⟩ := ih
    exact ⟨m :: w, by rw [List.length_cons, hw]; rfl, rfl⟩

/-- All words of `k` moves. -/
def words : ℕ → List (List Move)
  | 0 => [[]]
  | k + 1 => (words k).flatMap fun w => [Move.P, Move.L, Move.R].map (· :: w)

theorem mem_words (w : List Move) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons m w ih =>
    simp only [words, List.length_cons, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨w, ih, m, by cases m <;> simp⟩

/-- The end of a word from the major (`false`) or minor (`true`) triad at the origin. -/
def runFrom (b : Bool) (w : List Move) : UTriad := run ((0, 0), b) w

/-- Whether a word, from the triad at the origin, comes back over the same chord. -/
def closes (b : Bool) (w : List Move) : Bool :=
  (runFrom b w).2 == b && (7 * (runFrom b w).1.1 + 4 * (runFrom b w).1.2) % 12 == 0

/-- **Every P, L, R loop is a word**: its drift is the end of a closing word of the same length
from the triad at the origin. -/
theorem exists_closes {a : ZMod 12 × Bool} (q : (folded 12 7 4 plr).Walk a a) :
    ∃ b, ∃ w ∈ words q.length, closes b w = true ∧
      drift transInv_plr locInj_plr q = (runFrom b w).1 := by
  cases q with
  | nil => exact ⟨a.2, [], by simp [words], by simp [closes, runFrom, run], by
      rw [drift_nil]; rfl⟩
  | cons h q =>
    obtain ⟨x, -, -, hx, -⟩ := exists_of_folded h
    obtain ⟨y, p, hy, hp⟩ := exists_lift transInv_plr (.cons h q) x hx
    obtain ⟨w, hw, rfl⟩ := exists_word p
    have hlen : p.length = (SimpleGraph.Walk.cons h q).length := by
      have := congrArg List.length hp
      simpa using this
    have hx0 : x = tr x.1 ((0, 0), x.2) := by ext <;> simp [tr]
    have hr : run x w = tr x.1 (runFrom x.2 w) := by rw [runFrom, ← run_tr, ← hx0]
    refine ⟨x.2, w, by rw [← hlen, ← hw]; exact mem_words w, ?_, ?_⟩
    · have e := hy.trans hx.symm
      rw [hr, fold_tr] at e
      simp only [fold, Prod.mk.injEq, add_eq_right] at e
      have e1 := (mem_lattice_twelve_iff (v := (runFrom x.2 w).1)).1 e.1
      simp only [closes, e.2, beq_self_eq_true, Bool.true_and, beq_iff_eq]
      omega
    · rw [drift_of_lift transInv_plr locInj_plr p _ hp, hr]
      simp [tr]

theorem check_lt_six : ∀ k < 6, ((words k).all fun w =>
    [false, true].all fun b => !closes b w || (runFrom b w).1 == 0) = true := by
  decide +kernel

/-- **No P, L, R loop of fewer than six moves drifts.** -/
theorem drift_plr_eq_zero {a : ZMod 12 × Bool} (q : (folded 12 7 4 plr).Walk a a)
    (hq : q.length < 6) : drift transInv_plr locInj_plr q = 0 := by
  obtain ⟨b, w, hw, hc, hd⟩ := exists_closes q
  have := List.all_eq_true.1 (check_lt_six _ hq) w hw
  cases b <;> simp_all

theorem check_six : ((words 6).all fun w => [false, true].all fun b =>
    !closes b w || (runFrom b w).1 == 0 || (runFrom b w).1 == diesis ||
      (runFrom b w).1 == -diesis) = true := by
  decide +kernel

/-- **Six moves: the only drift is a diesis.** A P, L, R loop of six moves either comes home or
drifts by three major thirds, up or down. -/
theorem drift_plr_six {a : ZMod 12 × Bool} (q : (folded 12 7 4 plr).Walk a a) (hq : q.length = 6) :
    drift transInv_plr locInj_plr q = 0 ∨ drift transInv_plr locInj_plr q = diesis ∨
      drift transInv_plr locInj_plr q = -diesis := by
  obtain ⟨b, w, hw, hc, hd⟩ := exists_closes q
  rw [hq] at hw
  have := List.all_eq_true.1 check_six w hw
  rw [hd]
  cases b <;> simp_all [or_assoc]

/-- **Exactly two loops of six moves drift**, from a major or a minor triad: `P L P L P L`
(from C major: C, Cm, A♭, G♯m, E, Em, C, the hexatonic cycle) and its reverse. -/
theorem words_six_drift (b : Bool) :
    (words 6).filter (fun w => closes b w && (runFrom b w).1 != 0) =
      [[.L, .P, .L, .P, .L, .P], [.P, .L, .P, .L, .P, .L]] := by
  cases b <;> decide +kernel

theorem check_lt_eight : ∀ k < 8, ((words k).all fun w => [false, true].all fun b =>
    !closes b w || ((runFrom b w).1 != syntonic && (runFrom b w).1 != -syntonic)) = true := by
  decide +kernel

/-- **No P, L, R loop of fewer than eight moves drifts by a syntonic comma.** -/
theorem drift_plr_ne_syntonic {a : ZMod 12 × Bool} (q : (folded 12 7 4 plr).Walk a a)
    (hq : q.length < 8) :
    drift transInv_plr locInj_plr q ≠ syntonic ∧ drift transInv_plr locInj_plr q ≠ -syntonic := by
  obtain ⟨b, w, hw, hc, hd⟩ := exists_closes q
  have := List.all_eq_true.1 (check_lt_eight _ hq) w hw
  rw [hd]
  cases b <;> simp_all

/-- C major on the unrolled Tonnetz. -/
def cMajor : UTriad := ((0, 0), false)

/-- The loop of a word of moves from C major, on the note clock of twelve notes. -/
def plrLoop (w : List Move) (h : fold 12 7 4 (run cMajor w) = fold 12 7 4 cMajor) :
    (folded 12 7 4 plr).Walk (fold 12 7 4 cMajor) (fold 12 7 4 cMajor) :=
  ((walkOf cMajor w).map (foldHom 12 7 4 plr fold_ne_plr)).copy rfl h

/-- **The hexatonic cycle drifts by a diesis**: C, Cm, A♭, G♯m, E, Em, C (`P L P L P L`) ends
three pure major thirds below its start, a diesis (`128/125`) higher than C (Cohn 1996, p. 11;
Hook 2023, note 33, p. 163). -/
theorem drift_hexatonic :
    drift transInv_plr locInj_plr (plrLoop [.P, .L, .P, .L, .P, .L] (by decide)) = -diesis := by
  rw [plrLoop]
  exact (drift_foldHom transInv_plr locInj_plr fold_ne_plr _ _ _).trans (by decide)

/-- **Eight moves drift by a syntonic comma**: C, Am, F, Dm, B♭, Gm, E♭, Cm, C
(`R L R L R L R P`) ends a syntonic comma (`81/80`) lower. -/
theorem drift_eight_syntonic :
    drift transInv_plr locInj_plr (plrLoop [.R, .L, .R, .L, .R, .L, .R, .P] (by decide)) =
      -syntonic := by
  rw [plrLoop]
  exact (drift_foldHom transInv_plr locInj_plr fold_ne_plr _ _ _).trans (by decide)

/-! ### Moves keeping a common note -/

/-- The notes of the triad at the origin: root, fifth, and the major or the minor third. -/
def offsets (b : Bool) : List (ℤ × ℤ) := [0, (1, 0), if b then (1, -1) else (0, 1)]

/-- The notes of an unrolled triad. -/
def notes (x : UTriad) : List (ℤ × ℤ) := (offsets x.2).map (x.1 + ·)

/-- Moves that keep at least one note, held where it is on the unrolled Tonnetz. -/
def common : SimpleGraph UTriad where
  Adj x y := x ≠ y ∧ ∃ p ∈ notes x, p ∈ notes y
  symm := ⟨fun _ _ ⟨h, p, hx, hy⟩ => ⟨Ne.symm h, p, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel common.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ∃ p ∈ notes x, p ∈ notes y))

theorem transInv_common : TransInv common := by
  rintro v x y ⟨hne, p, hx, hy⟩
  refine ⟨fun e => hne ?_, p + v, ?_, ?_⟩
  · simp only [tr, Prod.mk.injEq, add_left_inj] at e
    exact Prod.ext e.1 e.2
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨o, ho, by simp [tr]; abel⟩
  · obtain ⟨o, ho, e⟩ := List.mem_map.1 hy
    exact List.mem_map.2 ⟨o, ho, by simp only [tr]; rw [← e]; abel⟩

/-- The displacements of moves keeping a common note, from a triad of mode `b` to one of
mode `c`. -/
def diffs (b c : Bool) : List (ℤ × ℤ) := (offsets b).flatMap fun o => (offsets c).map (o - ·)

theorem mem_diffs {x y : UTriad} (h : common.Adj x y) : y.1 - x.1 ∈ diffs x.2 y.2 := by
  obtain ⟨-, p, hx, hy⟩ := h
  obtain ⟨o, ho, hox⟩ := List.mem_map.1 hx
  obtain ⟨o', ho', hoy⟩ := List.mem_map.1 hy
  refine List.mem_flatMap.2 ⟨o, ho, List.mem_map.2 ⟨o', ho', ?_⟩⟩
  rw [eq_comm, sub_eq_sub_iff_add_eq_add, hoy, add_comm, hox]

theorem locInj_common : LocInj 12 7 4 common := by
  intro x y z hy hz h
  have key : ∀ b c : Bool, ∀ d ∈ diffs b c, ∀ d' ∈ diffs b c,
      pitch 12 7 4 d = pitch 12 7 4 d' → d = d' := by decide
  simp only [fold, Prod.mk.injEq] at h
  have dy := mem_diffs hy
  have dz := mem_diffs hz
  rw [← h.2] at dz
  have e := key _ _ _ dy _ dz (by rw [map_sub, map_sub, h.1])
  ext
  · simpa using congrArg Prod.fst e
  · simpa using congrArg Prod.snd e
  · exact h.2

theorem fold_ne_common : ∀ x y, common.Adj x y → fold 12 7 4 x ≠ fold 12 7 4 y := by
  intro x y h e
  have key : ∀ b : Bool, ∀ d ∈ diffs b b, pitch 12 7 4 d = 0 → d = 0 := by decide
  simp only [fold, Prod.mk.injEq] at e
  have d := mem_diffs h
  rw [← e.2] at d
  have := key _ _ d (by rw [map_sub, e.1, sub_self])
  exact h.1 (Prod.ext (sub_eq_zero.1 this).symm e.2)

/-- The comma pump C, Am, Dm, G, C, each chord keeping a note of the one before where it is:
C holds C for Am, Am holds A for Dm, Dm holds D for G, G holds G for C. -/
def commaPump : (folded 12 7 4 common).Walk (fold 12 7 4 cMajor) (fold 12 7 4 cMajor) :=
  ((SimpleGraph.Walk.cons (by decide : common.Adj cMajor ((-1, 1), true))
    (.cons (by decide : common.Adj ((-1, 1), true) ((-2, 1), true))
    (.cons (by decide : common.Adj ((-2, 1), true) ((-3, 1), false))
    (.cons (by decide : common.Adj ((-3, 1), false) ((-4, 1), false)) .nil)))).map
    (foldHom 12 7 4 common fold_ne_common)).copy rfl (by decide)

/-- **The comma pump drifts by a syntonic comma**: holding the common notes, C, Am, Dm, G, C
ends a syntonic comma (`81/80`) lower (Erlich 2006, p. 161; Hook 2023, Exercise 1.4.16, p. 28,
and note 60, p. 37). -/
theorem drift_commaPump : drift transInv_common locInj_common commaPump = -syntonic := by
  rw [commaPump]
  exact (drift_foldHom transInv_common locInj_common fold_ne_common _ _ _).trans (by decide)

end CommaDrift
