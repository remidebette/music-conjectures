module

public import KnownResults.GroupTheory.SpecificGroups.ChordDuality
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.LinearCombination

/-!
# Flip distance is twice the note distance on the folded Tonnetz

**In music.** On a note clock of `n` notes, take the chords of one shape and their mirror
images (the 24 major and minor triads on 12 notes), and the flips that keep two notes of a chord
and mirror the third (P, L, R). How many flips does it take to go from one chord to another?
Count instead on the notes: join two notes when they differ by an interval of the shape (on 12
notes and the major triad: a minor third, a major third or a fifth, both ways: the Tonnetz,
folded onto the note clock). Then the fewest flips between two chords of the same kind is
**twice** the fewest steps between their roots on that note graph. On 12 notes every root is
within two steps of every other, so two major triads are at most four flips apart
(`major_flipDist_le_four`); one more flip changes kind, which gives Hearsight's
`every_triad_within_5` (there by `decide`) for every pair of triads (`flipDist_le_five`). Between
chords of the two kinds the count is one more than twice the note distance to the nearest root
of a chord one flip away (`exists_flipGraph_dist_false_true`), and between two minor triads it
is twice the note distance again (`flipGraph_dist_true_true`). The equalities hold on every note
clock at once, 24 quarter tones included.

**Statement.** In the coordinates of `ChordDuality` (`Chord n = ZMod n × Bool`, `(a, false)` the
chord `a + S`, `(a, true)` its mirror `a - S`) the flips are Hook's Wechsel `wechsel k`, `k ∈ K`;
for the shape `{x, y, z}` the contextual inversions are `K = {x + y, x + z, y + z}`
(`ChordDuality.contextual`). `flipGraph K` joins two chords one Wechsel of `K` apart;
`noteGraph K` joins two notes differing by `k₁ - k₂` with `k₁, k₂ ∈ K` (for the contextual
inversions: `±(y - x)`, `±(z - x)`, `±(z - y)`, the intervals of the shape).
`flipGraph_dist_false_false`: `dist (a, false) (b, false) = 2 · dist a b`, for every `n` and
every set `K`.

## Sources

The flips and their group: A. S. Crans, T. M. Fiore, R. Satyendra, *Musical actions of dihedral
groups*, Amer. Math. Monthly 116 (2009), arXiv:0711.1873, equations (3)–(5) p. 10 and Thm 5.1
p. 11; J. Hook, *Uniform triadic transformations*, J. Music Theory 46 (2002), Wechsel p. 64.
The counts of flips on 12 notes: Hearsight's `MusicSpec/Change.lean` after D. Tymoczko, *A
Geometry of Music* (2011), p. 412. The Tonnetz folded on the note clock as the place of the
roots: E. Gollin, *Some aspects of three-dimensional Tonnetze*, J. Music Theory 42(2) (1998);
D. Tymoczko, *The generalized Tonnetz*, J. Music Theory 56(1) (2012). The statement for every
note clock and every shape, and its proof by pairing flips, are ours; we did not find it in these
sources (a search of the literature is still to do).
-/

@[expose] public section

namespace FlipDistance

open ChordDuality SimpleGraph

variable {n : ℕ} (K : Set (ZMod n))

/-- Two chords one flip of `K` apart. -/
def flipGraph : SimpleGraph (Chord n) where
  Adj x y := x.2 ≠ y.2 ∧ ∃ k ∈ K, wechsel k x = y
  symm := ⟨by
    rintro x y ⟨hne, k, hk, rfl⟩
    refine ⟨hne.symm, k, hk, ?_⟩
    rcases x with ⟨a, _ | _⟩ <;> simp⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Two notes one interval of the shape apart: `v - u = k₁ - k₂` with `k₁, k₂ ∈ K`. -/
def noteGraph : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, v - u = k₁ - k₂
  symm := ⟨by
    rintro u v ⟨hne, k₁, h₁, k₂, h₂, e⟩
    exact ⟨hne.symm, k₂, h₂, k₁, h₁, by linear_combination -e⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

variable {K}

@[simp] theorem flipGraph_adj_false {a : ZMod n} {y : Chord n} :
    (flipGraph K).Adj (a, false) y ↔ ∃ k ∈ K, y = (a + k, true) := by
  constructor
  · rintro ⟨-, k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨by simp, k, hk, rfl⟩

@[simp] theorem flipGraph_adj_true {c : ZMod n} {y : Chord n} :
    (flipGraph K).Adj (c, true) y ↔ ∃ k ∈ K, y = (c - k, false) := by
  constructor
  · rintro ⟨-, k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨by simp, k, hk, rfl⟩

/-- A walk of flips ending on a chord `b + S` gives a walk of notes about half as long: from
`a` when it starts on `a + S`, and from `c - k` for some `k ∈ K` when it starts on `c - S`. -/
theorem exists_noteWalk_aux {x y : Chord n} (w : (flipGraph K).Walk x y) (hy : y.2 = false) :
    (x.2 = false → ∃ p : (noteGraph K).Walk x.1 y.1, 2 * p.length ≤ w.length) ∧
    (x.2 = true → ∃ k ∈ K, ∃ p : (noteGraph K).Walk (x.1 - k) y.1, 2 * p.length + 1 ≤ w.length) := by
  induction w with
  | nil =>
    refine ⟨fun _ => ⟨.nil, by simp⟩, fun hx => ?_⟩
    rw [hx] at hy; exact absurd hy (by simp)
  | @cons x v y h w ih =>
    have hl : (Walk.cons h w).length = w.length + 1 := rfl
    obtain ⟨ih₁, ih₂⟩ := ih hy
    obtain ⟨a, b⟩ := x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only at hx; subst hx
      obtain ⟨k₁, hk₁, rfl⟩ := flipGraph_adj_false.mp h
      obtain ⟨k₂, hk₂, p, hp⟩ := ih₂ rfl
      simp only at p hp ⊢
      by_cases he : a = a + k₁ - k₂
      · exact ⟨p.copy he.symm rfl, by rw [Walk.length_copy]; omega⟩
      · have hadj : (noteGraph K).Adj a (a + k₁ - k₂) := ⟨he, k₁, hk₁, k₂, hk₂, by ring⟩
        exact ⟨.cons hadj p, by rw [Walk.length_cons]; omega⟩
    · simp only at hx; subst hx
      obtain ⟨k, hk, rfl⟩ := flipGraph_adj_true.mp h
      obtain ⟨p, hp⟩ := ih₁ rfl
      exact ⟨k, hk, p, by omega⟩

/-- A walk of flips from a chord `a + S` to a chord `b + S` gives a walk of notes from `a` to
`b` at most half as long. -/
theorem exists_noteWalk {x y : Chord n} (w : (flipGraph K).Walk x y) (hx : x.2 = false)
    (hy : y.2 = false) : ∃ p : (noteGraph K).Walk x.1 y.1, 2 * p.length ≤ w.length :=
  (exists_noteWalk_aux w hy).1 hx

/-- A walk of notes gives a walk of flips between the chords `a + S`, twice as long. -/
theorem exists_flipWalk :
    ∀ {u v : ZMod n} (p : (noteGraph K).Walk u v),
      ∃ w : (flipGraph K).Walk (u, false) (v, false), w.length = 2 * p.length
  | _, _, .nil => ⟨.nil, by simp⟩
  | u, v, .cons (v := t) h p => by
    have hl : (Walk.cons h p).length = p.length + 1 := rfl
    obtain ⟨-, k₁, hk₁, k₂, hk₂, e⟩ := id h
    obtain ⟨w, hw⟩ := exists_flipWalk p
    have h₁ : (flipGraph K).Adj (u, false) (u + k₁, true) := flipGraph_adj_false.mpr ⟨k₁, hk₁, rfl⟩
    have h₂ : (flipGraph K).Adj (u + k₁, true) (t, false) :=
      flipGraph_adj_true.mpr ⟨k₂, hk₂, by congr 1; linear_combination e⟩
    exact ⟨.cons h₁ (.cons h₂ w), by rw [Walk.length_cons, Walk.length_cons, hw, hl]; ring⟩

/-- **Flip distance is twice the note distance**: between two chords of the same kind `a + S`
and `b + S`, the fewest flips of `K` is twice the fewest steps from `a` to `b` on the note
graph (both `0` when unreachable). -/
theorem flipGraph_dist_false_false (a b : ZMod n) :
    (flipGraph K).dist (a, false) (b, false) = 2 * (noteGraph K).dist a b := by
  by_cases hr : (noteGraph K).Reachable a b
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨w, hw⟩ := exists_flipWalk p
    have hfr : (flipGraph K).Reachable (a, false) (b, false) := ⟨w⟩
    obtain ⟨w', hw'⟩ := hfr.exists_walk_length_eq_dist
    obtain ⟨p', hp'⟩ := exists_noteWalk w' rfl rfl
    have h1 := dist_le w
    have h2 := dist_le p'
    simp only at h2
    omega
  · have hfr : ¬ (flipGraph K).Reachable (a, false) (b, false) := by
      rintro ⟨w⟩
      obtain ⟨p, -⟩ := exists_noteWalk w rfl rfl
      exact hr ⟨p⟩
    rw [dist_eq_zero_of_not_reachable hr, dist_eq_zero_of_not_reachable hfr]

/-- Two notes whose difference is a sum of two intervals of `K - K` are at most two steps
apart. -/
theorem noteGraph_dist_le_two {u v : ZMod n} {k₁ k₂ k₃ k₄ : ZMod n} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K)
    (h₃ : k₃ ∈ K) (h₄ : k₄ ∈ K) (e : v - u = (k₁ - k₂) + (k₃ - k₄)) :
    (noteGraph K).dist u v ≤ 2 := by
  -- a walk of at most two steps, through `t = u + (k₁ - k₂)`
  have step : ∀ {x y : ZMod n} {l₁ l₂ : ZMod n}, l₁ ∈ K → l₂ ∈ K → y - x = l₁ - l₂ →
      ∃ q : (noteGraph K).Walk x y, q.length ≤ 1 := by
    intro x y l₁ l₂ hl₁ hl₂ hxy
    by_cases h : x = y
    · subst h; exact ⟨.nil, by simp⟩
    · have hadj : (noteGraph K).Adj x y := ⟨h, l₁, hl₁, l₂, hl₂, hxy⟩
      exact ⟨hadj.toWalk, by simp⟩
  obtain ⟨q₁, hq₁⟩ := step (x := u) (y := u + (k₁ - k₂)) h₁ h₂ (by ring)
  obtain ⟨q₂, hq₂⟩ := step (x := u + (k₁ - k₂)) (y := v) h₃ h₄ (by linear_combination e)
  have := dist_le (q₁.append q₂)
  rw [Walk.length_append] at this
  omega

/-! ### On 12 notes

The major triad `{0, 4, 7}`: its contextual inversions are `R = wechsel 4`, `P = wechsel 7`,
`L = wechsel 11` (`ChordDuality.toTriad_wechsel_seven` and the next two), and the note graph
joins notes a minor third, a major third or a fifth apart. Every note is the sum of two such
intervals, so two major triads are at most four flips apart. -/

/-- The contextual inversions of the 12-note major triad: `R`, `P`, `L`. -/
def plr : Set (ZMod 12) := {4, 7, 11}

theorem sum_of_two_intervals (d : ZMod 12) :
    ∃ k₁ ∈ ({4, 7, 11} : Finset (ZMod 12)), ∃ k₂ ∈ ({4, 7, 11} : Finset (ZMod 12)),
    ∃ k₃ ∈ ({4, 7, 11} : Finset (ZMod 12)), ∃ k₄ ∈ ({4, 7, 11} : Finset (ZMod 12)),
      d = (k₁ - k₂) + (k₃ - k₄) := by
  revert d; decide

/-- **Two major triads on 12 notes are at most four flips of P, L, R apart.** -/
theorem major_flipDist_le_four (a b : ZMod 12) :
    (flipGraph plr).dist (a, false) (b, false) ≤ 4 := by
  rw [flipGraph_dist_false_false]
  obtain ⟨k₁, h₁, k₂, h₂, k₃, h₃, k₄, h₄, e⟩ := sum_of_two_intervals (b - a)
  have := noteGraph_dist_le_two (K := plr) (u := a) (v := b)
    (by simpa [plr] using h₁) (by simpa [plr] using h₂) (by simpa [plr] using h₃)
    (by simpa [plr] using h₄) e
  omega

/-! ### Chords of the other kind, and two mirrors -/

/-- Mirroring the notes and swapping the kinds, `(x, b) ↦ (-x, !b)`, keeps the flips: it is a
symmetry of the flip graph. -/
def negSwap : flipGraph K ≃g flipGraph K where
  toFun x := (-x.1, !x.2)
  invFun x := (-x.1, !x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' {x y} := by
    obtain ⟨a, _ | _⟩ := x <;> obtain ⟨b, _ | _⟩ := y <;>
      simp [flipGraph_adj_false, flipGraph_adj_true, sub_eq_add_neg, neg_eq_iff_eq_neg, add_comm]

/-- Mirroring the notes keeps the note graph. -/
def noteNeg : noteGraph K ≃g noteGraph K where
  toFun u := -u
  invFun u := -u
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hne, k₁, h₁, k₂, h₂, e⟩
      exact ⟨fun h => hne (by rw [h]), k₂, h₂, k₁, h₁, by linear_combination -e⟩
    · rintro ⟨hne, k₁, h₁, k₂, h₂, e⟩
      exact ⟨fun h => hne (neg_inj.mp h), k₂, h₂, k₁, h₁, by linear_combination -e⟩

/-- **Between two mirrors** `c - S` and `d - S` the fewest flips is also twice the note distance. -/
theorem flipGraph_dist_true_true (c d : ZMod n) :
    (flipGraph K).dist (c, true) (d, true) = 2 * (noteGraph K).dist c d := by
  have h := (negSwap (K := K)).dist_eq (-c, false) (-d, false)
  have h' := (noteNeg (K := K)).dist_eq (-c) (-d)
  simp only [negSwap, noteNeg, RelIso.coe_fn_mk, Equiv.coe_fn_mk, neg_neg, Bool.not_false] at h h'
  rw [h, flipGraph_dist_false_false, h']

/-- One flip more than a walk of notes: from `a + S` to the mirror `c - S` through `(c - k) + S`. -/
theorem flipGraph_dist_false_true_le {a c k : ZMod n} (hk : k ∈ K)
    (hr : (noteGraph K).Reachable a (c - k)) :
    (flipGraph K).dist (a, false) (c, true) ≤ 2 * (noteGraph K).dist a (c - k) + 1 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨w, hw⟩ := exists_flipWalk p
  have hlast : (flipGraph K).Adj (c - k, false) (c, true) :=
    flipGraph_adj_false.mpr ⟨k, hk, by simp⟩
  have := dist_le (w.concat hlast)
  rw [Walk.length_concat] at this
  omega

/-- **Flip distance between chords of the two kinds**: from `a + S` to the mirror `c - S`, the
fewest flips is one more than twice the fewest steps from `a` to some `c - k`, `k ∈ K` (the
note of a chord `(c - k) + S` one flip from `c - S`), and no `k` does better. -/
theorem exists_flipGraph_dist_false_true {a c : ZMod n}
    (hr : (flipGraph K).Reachable (a, false) (c, true)) :
    ∃ k ∈ K, (noteGraph K).Reachable a (c - k) ∧
      (flipGraph K).dist (a, false) (c, true) = 2 * (noteGraph K).dist a (c - k) + 1 := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨k, hk, p, hp⟩ := (exists_noteWalk_aux w.reverse rfl).2 rfl
  simp only [Walk.length_reverse] at hp
  have hr' : (noteGraph K).Reachable a (c - k) := ⟨p.reverse⟩
  have h1 := dist_le p.reverse
  rw [Walk.length_reverse] at h1
  simp only at h1
  have h2 := flipGraph_dist_false_true_le hk hr'
  exact ⟨k, hk, hr', by omega⟩

/-- Two notes whose difference is a sum of two intervals of `K - K` are joined by a walk of at
most two steps. -/
theorem exists_noteWalk_le_two {u v : ZMod n} {k₁ k₂ k₃ k₄ : ZMod n} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K)
    (h₃ : k₃ ∈ K) (h₄ : k₄ ∈ K) (e : v - u = (k₁ - k₂) + (k₃ - k₄)) :
    ∃ q : (noteGraph K).Walk u v, q.length ≤ 2 := by
  have step : ∀ {x y : ZMod n} {l₁ l₂ : ZMod n}, l₁ ∈ K → l₂ ∈ K → y - x = l₁ - l₂ →
      ∃ q : (noteGraph K).Walk x y, q.length ≤ 1 := by
    intro x y l₁ l₂ hl₁ hl₂ hxy
    by_cases h : x = y
    · subst h; exact ⟨.nil, by simp⟩
    · exact ⟨(show (noteGraph K).Adj x y from ⟨h, l₁, hl₁, l₂, hl₂, hxy⟩).toWalk, by simp⟩
  obtain ⟨q₁, hq₁⟩ := step (x := u) (y := u + (k₁ - k₂)) h₁ h₂ (by ring)
  obtain ⟨q₂, hq₂⟩ := step (x := u + (k₁ - k₂)) (y := v) h₃ h₄ (by linear_combination e)
  exact ⟨q₁.append q₂, by rw [Walk.length_append]; omega⟩

/-- **A major and a minor triad on 12 notes are at most five flips of P, L, R apart.** -/
theorem mixed_flipDist_le_five (a c : ZMod 12) :
    (flipGraph plr).dist (a, false) (c, true) ≤ 5 := by
  obtain ⟨k₁, h₁, k₂, h₂, k₃, h₃, k₄, h₄, e⟩ := sum_of_two_intervals (c - 4 - a)
  obtain ⟨q, hq⟩ := exists_noteWalk_le_two (K := plr) (u := a) (v := c - 4)
    (by simpa [plr] using h₁) (by simpa [plr] using h₂) (by simpa [plr] using h₃)
    (by simpa [plr] using h₄) e
  have := flipGraph_dist_false_true_le (K := plr) (a := a) (c := c) (k := 4) (by simp [plr]) ⟨q⟩
  have := dist_le q
  omega

/-- **Every triad on 12 notes is at most five flips of P, L, R from every other** (Hearsight's
`every_triad_within_5`, there by `decide`): four between two of the same kind, five between a
major and a minor one. -/
theorem flipDist_le_five (x y : Chord 12) : (flipGraph plr).dist x y ≤ 5 := by
  obtain ⟨a, _ | _⟩ := x <;> obtain ⟨b, _ | _⟩ := y
  · have := major_flipDist_le_four a b; omega
  · exact mixed_flipDist_le_five a b
  · rw [dist_comm]; exact mixed_flipDist_le_five b a
  · rw [flipGraph_dist_true_true, ← flipGraph_dist_false_false]
    have := major_flipDist_le_four a b; omega

end FlipDistance
