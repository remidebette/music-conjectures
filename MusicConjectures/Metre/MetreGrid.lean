module

public import MusicConjectures.Metre.Metre
public import MusicConjectures.Harmony.ProgressionClock
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# The metrical grid as nested cyclic groups, and where the home chord arrives

`Metre.lean` counts the dots of the metrical grid on plain numbers (`Metre.weightIn`). This file
gives the grid its group structure, the facts Hearsight's metre code relies on, uneven bars
(5/4 as 3+2, 7/4 as 2+2+3), and the arrival test of the key path.

**Words.**
* A metre is given by its **groupings**, from the smallest level up: each level's time-span is
  that many time-spans of the level below. Four bars of 4/4 counted in quarter notes are
  `[2, 2, 2, 2]` (half bar, bar, two bars, four bars); four bars of 3/4 are `[3, 2, 2]`; a bar of
  6/8 counted in eighths is `[3, 2]` and a bar of 3/4 counted in eighths `[2, 3]`.
* The product N of the groupings is the length of the **pulse cycle**, and a beat is a point of
  `ZMod N`. **Level j** is the set of beats `level fs j`: the multiples of its time-span, a
  subgroup of `ZMod N`. The levels are nested cyclic groups, the bars a copy of `ZMod p` inside
  `ZMod N`, the beat in its bar the quotient `ZMod b` (`ker_castHom`). They do not split as a
  product in general: two bars of 2/4 are `ZMod 4`, not `ZMod 2 × ZMod 2`.
* The **strength** of a beat is the number of levels above the smallest it belongs to: the
  height of its column of dots in Lerdahl and Jackendoff's notation, less one (`strength`).
* An **uneven bar** is split into groups of 2 and 3 beats (`barStrength`): the start of each
  group is a level of its own, equally spaced only when the groups are equal.
* An **arrival** is the tonic triad of a key starting, on a beat of at least a given level,
  right after V, IV, iv or ♭VII (`arrivals`).

**Statements.**
* `le_strength_iff`: the computed strength is the column of dots: `j ≤ strength fs i` exactly
  when the time-span of level `j` divides `i`. On `ZMod N`: `le_strength_iff_mem`.
* `level_antitone`, `card_level`: the levels are nested (Lerdahl and Jackendoff's MWFR 2) and
  level `j` holds `N / span j` beats, equally spaced (MWFR 4).
* `strength_zero`, `strength_lt_length`: the start of the cycle is its one strongest beat.
* `strength_add_of_dvd`, `strength_add_period`: shifting by whole bars keeps every level up to
  the bar; shifting by the whole cycle keeps everything.
* `strength_append`: the grid of a product of cycles: inside each bar the bar's grid, on the
  downbeats the grid of the bars.
* `ker_castHom`: the beat in its bar is a quotient of the pulse cycle, with kernel the bar lines.
* `barStrength_add_period` and examples: 5/4 as 3+2, 7/4 as 2+2+3 or 4+3; an even split gives
  back the cyclic grid.
* `hearsight_strength`: Hearsight's `Heard.strength` (0 off the bar line, then 3, 1, 2, 1 on the
  bars of a four-bar group) is this strength with the phrase grouped `[2, 2]`, on every metre.
* `arrivals_transpose`: transposing the chords and the key together keeps the arrivals.
* `arrivalsFrom_rotate`: starting the loop on another chord, the chords staying on their beats,
  keeps the arrivals on the same places of the cycle.
* `cadence_bar_four`, `arrival_not_mass`: in vi–IV–V–I the arrival of I falls on the downbeat
  of bar 4, the bar level but not the 2-bar level, so a threshold above the bar line misses it;
  in vi–IV–I–V both C major (IV–I, bar 3) and A minor (♭VII–i, bar 1) have an arrival.

## Sources

* F. Lerdahl, R. Jackendoff, *A Generative Theory of Tonal Music*, MIT Press 1983: section 2.2,
  pp. 18–21 (beats as points, dots for levels, the metrical grid; time-spans two or three times
  those of the level below, 3/4 and 6/8 on p. 20); section 2.4, pp. 30–32 (structural against
  metrical accent; figure 2.19, hypothesis A: the cadence on the downbeat of bar 4 falls on a
  relatively weak bar); section 4.1, pp. 69–72 (metrical well-formedness rules MWFR 1–4 and
  their revised forms); MPR 7 (cadence), p. 88; section 4.4, p. 97 (MWFRs 3 and 4 vary with the
  idiom: an idiom with strong beats unevenly two or three apart).
* M. Gotham et al., *Open Music Theory*, version 2: "Simple meter and time signatures",
  pp. 76–79; "Other rhythmic essentials", pp. 96–97 (hypermeter).
-/

@[expose] public section

namespace Metre

/-! ## Strength -/

/-- The **strength** of beat `i` for groupings `fs` (innermost first): the number of levels above
the smallest that `i` belongs to. Mixed-radix: `i` is on the next level when the first grouping
divides it, and then it is counted again one level up, as `i / f`. -/
def strength : List ℕ → ℕ → ℕ
  | [], _ => 0
  | f :: fs, i => if i % f = 0 then strength fs (i / f) + 1 else 0

/-- The time-span of level `j`, in beats of the smallest level. -/
def span (fs : List ℕ) (j : ℕ) : ℕ := (fs.take j).prod

theorem span_dvd_span (fs : List ℕ) {k j : ℕ} (hk : k ≤ j) : span fs k ∣ span fs j := by
  have := List.prod_take_mul_prod_drop (fs.take j) k
  rw [List.take_take, Nat.min_eq_left hk] at this
  exact Dvd.intro _ this

theorem span_dvd_prod (fs : List ℕ) (j : ℕ) : span fs j ∣ fs.prod :=
  Dvd.intro _ (List.prod_take_mul_prod_drop fs j)

theorem span_length (fs : List ℕ) : span fs fs.length = fs.prod := by
  simp [span]

theorem strength_le_length (fs : List ℕ) (i : ℕ) : strength fs i ≤ fs.length := by
  induction fs generalizing i with
  | nil => simp [strength]
  | cons f fs ih =>
    unfold strength
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

/-- **The strength is the column of dots**: `j ≤ strength fs i` exactly when `j` is a level and
the time-span of level `j` divides `i`. -/
theorem le_strength_iff {fs : List ℕ} {j i : ℕ} :
    j ≤ strength fs i ↔ j ≤ fs.length ∧ span fs j ∣ i := by
  induction fs generalizing i j with
  | nil => simp [strength, span]
  | cons f fs ih =>
    cases j with
    | zero => simp [span]
    | succ j =>
      simp only [strength, span, List.take_succ_cons, List.prod_cons, List.length_cons]
      split
      · rename_i h
        rw [Nat.succ_le_succ_iff, ih, span, Nat.succ_le_succ_iff,
          Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mod_eq_zero h)]
      · rename_i h
        simp only [Nat.le_zero, Nat.succ_ne_zero, false_iff, not_and]
        intro _ hd
        exact h (Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl).trans hd))

theorem eq_of_le_iff {a b : ℕ} (h : ∀ j, j ≤ a ↔ j ≤ b) : a = b :=
  Nat.le_antisymm ((h a).1 le_rfl) ((h b).2 le_rfl)

/-- The start of the cycle belongs to every level. -/
theorem strength_zero (fs : List ℕ) : strength fs 0 = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [strength, ih]

/-- Every other beat of the cycle is weaker than its start. -/
theorem strength_lt_length {fs : List ℕ} {i : ℕ} (h0 : 0 < i) (hi : i < fs.prod) :
    strength fs i < fs.length := by
  by_contra h
  have := (le_strength_iff (fs := fs)).1 (Nat.le_of_not_lt h)
  rw [span_length] at this
  exact absurd (Nat.le_of_dvd h0 this.2) (Nat.not_le_of_lt hi)

/-- **Shifting by whole bars.** A shift by a multiple of the time-span of level `j` keeps every
level up to `j`: the pattern inside the bar does not move. -/
theorem strength_add_of_dvd (fs : List ℕ) {j s : ℕ} (hs : span fs j ∣ s) (i : ℕ) :
    min j (strength fs (i + s)) = min j (strength fs i) := by
  apply eq_of_le_iff
  intro k
  simp only [le_min_iff, le_strength_iff]
  constructor
  · rintro ⟨hk, hl, hd⟩
    exact ⟨hk, hl, (Nat.dvd_add_left ((span_dvd_span fs hk).trans hs)).1 hd⟩
  · rintro ⟨hk, hl, hd⟩
    exact ⟨hk, hl, (Nat.dvd_add_left ((span_dvd_span fs hk).trans hs)).2 hd⟩

/-- **Shifting by the whole cycle** keeps every strength. -/
theorem strength_add_period (fs : List ℕ) (i : ℕ) : strength fs (i + fs.prod) = strength fs i := by
  have := strength_add_of_dvd fs (j := fs.length) (s := fs.prod) (by rw [span_length]) i
  rwa [Nat.min_eq_right (strength_le_length _ _), Nat.min_eq_right (strength_le_length _ _)] at this

/-- **The grid of a product of cycles**: groupings `fs` then `gs` (a bar, then bars in a phrase).
Off the downbeats it is the grid of the bar; on them, all the bar's levels and the grid of the
bars. -/
theorem strength_append (fs gs : List ℕ) (i : ℕ) :
    strength (fs ++ gs) i =
      if fs.prod ∣ i then fs.length + strength gs (i / fs.prod) else strength fs i := by
  induction fs generalizing i with
  | nil => simp
  | cons f fs ih =>
    by_cases h : f ∣ i
    · have h0 : i % f = 0 := Nat.mod_eq_zero_of_dvd h
      simp only [strength, List.cons_append, List.prod_cons, List.length_cons, h0, ite_true, ih,
        Nat.dvd_div_iff_mul_dvd h, Nat.div_div_eq_div_mul]
      split_ifs <;> omega
    · have h0 : i % f ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
      have h1 : ¬ f * fs.prod ∣ i := fun hd => h ((Dvd.intro _ rfl).trans hd)
      simp [strength, h0, h1]

/-- The same dots as `Metre.weightIn`, one fewer: four bars of 4/4 and of 3/4. -/
theorem strength_eq_weightIn :
    (List.range 16).map (strength [2, 2, 2, 2]) = (List.range 16).map (weightIn [2, 2, 2, 2] · - 1) ∧
      (List.range 12).map (strength [3, 2, 2]) = (List.range 12).map (weightIn [3, 2, 2] · - 1) := by
  decide

/-- On 16 beats of 4/4: 16, 8, 4, 2, 1 beats of strength at least 0, 1, 2, 3, 4. -/
theorem count_strength_ge :
    (List.range 5).map (fun j => ((List.range 16).filter fun i => j ≤ strength [2, 2, 2, 2] i).length) =
      [16, 8, 4, 2, 1] := by
  decide

/-- **6/8 and 3/4** have six eighths a bar but not the same grid. -/
theorem six_eight_ne_three_four :
    (List.range 6).map (strength [3, 2]) = [2, 0, 0, 1, 0, 0] ∧
      (List.range 6).map (strength [2, 3]) = [2, 0, 1, 0, 1, 0] := by
  decide

/-! ## The levels as nested cyclic groups -/

/-- **Level j** of the grid: the beats of the pulse cycle `ZMod N` that are multiples of the
time-span of level `j` (Lerdahl and Jackendoff's row `j` of dots). -/
def level (fs : List ℕ) (j : ℕ) : AddSubgroup (ZMod fs.prod) :=
  AddSubgroup.zmultiples ((span fs j : ℕ) : ZMod fs.prod)

section Groups

variable {fs : List ℕ} [NeZero fs.prod]

theorem castHom_eq_zero_iff (j : ℕ) (i : ZMod fs.prod) :
    ZMod.castHom (span_dvd_prod fs j) (ZMod (span fs j)) i = 0 ↔ span fs j ∣ i.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem mem_level_iff (j : ℕ) (i : ZMod fs.prod) : i ∈ level fs j ↔ span fs j ∣ i.val := by
  rw [← castHom_eq_zero_iff]
  constructor
  · rintro ⟨k, rfl⟩
    simp only [map_zsmul, map_natCast, ZMod.natCast_self, smul_zero]
  · intro h
    rw [castHom_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [← ZMod.natCast_zmod_val i, hm]
    show ((m : ℤ) • ((span fs j : ℕ) : ZMod fs.prod)) = ((span fs j * m : ℕ) : ZMod fs.prod)
    rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, mul_comm]

/-- **The beat in its bar is a quotient**: the beats that `ZMod.castHom` sends to the downbeat of
`ZMod (span j)` are exactly level `j`. -/
theorem ker_castHom (j : ℕ) :
    (ZMod.castHom (span_dvd_prod fs j) (ZMod (span fs j))).toAddMonoidHom.ker = level fs j := by
  ext i
  rw [AddMonoidHom.mem_ker, mem_level_iff]
  exact castHom_eq_zero_iff j i

/-- On the pulse cycle: `j ≤ strength` exactly on level `j`. -/
theorem le_strength_iff_mem {j : ℕ} (hj : j ≤ fs.length) (i : ZMod fs.prod) :
    j ≤ strength fs i.val ↔ i ∈ level fs j := by
  rw [le_strength_iff, mem_level_iff]
  exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩

/-- **The levels are nested** (MWFR 2): a beat of a level is a beat of every level below. -/
theorem level_antitone {j k : ℕ} (hjk : j ≤ k) : level fs k ≤ level fs j := by
  rw [level, AddSubgroup.zmultiples_le, mem_level_iff, ZMod.val_natCast,
    Nat.dvd_mod_iff (span_dvd_prod fs j)]
  exact span_dvd_span fs hjk

/-- **Level j holds `N / span j` beats**, one every `span j` (MWFR 4). -/
theorem card_level (j : ℕ) : Nat.card (level fs j) = fs.prod / span fs j := by
  rw [level, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne _),
    Nat.gcd_eq_right (span_dvd_prod fs j)]

end Groups

/-! ## Uneven bars -/

/-- Where the groups of an uneven bar start: `[2, 2, 3] ↦ [0, 2, 4]`. -/
def starts : List ℕ → List ℕ
  | [] => []
  | p :: ps => 0 :: (starts ps).map (· + p)

/-- The strength of beat `t` in bars split into the groups `parts` (`[3, 2]` for 5/4, `[2, 2, 3]`
for 7/4), the bars grouped by `gs` in a phrase. A group start that is not a bar line has
strength 1; a bar line has one more than the group starts (none when the bar is one group), plus
the strength of its bar in the phrase. -/
def barStrength (parts gs : List ℕ) (t : ℕ) : ℕ :=
  if t % parts.sum = 0 then (if 2 ≤ parts.length then 2 else 1) + strength gs (t / parts.sum)
  else if t % parts.sum ∈ starts parts then 1 else 0

/-- Uneven bars repeat with the phrase. -/
theorem barStrength_add_period (parts gs : List ℕ) (hb : 0 < parts.sum) (t : ℕ) :
    barStrength parts gs (t + parts.sum * gs.prod) = barStrength parts gs t := by
  simp only [barStrength, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hb,
    strength_add_period]

/-- An even split gives back the cyclic grid: four bars of 4/4 as 2+2, of 3/4 as one group. -/
theorem barStrength_even :
    (List.range 16).map (barStrength [2, 2] [2, 2]) = (List.range 16).map (strength [2, 2, 2, 2]) ∧
      (List.range 12).map (barStrength [3] [2, 2]) = (List.range 12).map (strength [3, 2, 2]) := by
  decide

/-- Two bars of 5/4 as 3+2, and of 7/4 (the metre of Pink Floyd's "Money" and of most of Peter
Gabriel's "Solsbury Hill") as 2+2+3 and as 4+3. Which split a song is heard in is the
listener's, and is not claimed here for either song. -/
theorem barStrength_examples :
    (List.range 10).map (barStrength [3, 2] [2]) = [3, 0, 0, 1, 0, 2, 0, 0, 1, 0] ∧
      (List.range 14).map (barStrength [2, 2, 3] [2]) =
        [3, 0, 1, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0] ∧
      (List.range 7).map (barStrength [4, 3] []) = [2, 0, 0, 0, 1, 0, 0] := by
  decide

/-! ## Hearsight's strength -/

/-- Hearsight's `Heard.strength` (`scripts/keypath_eval.py`, `strength`): 0 off the bar line;
3 on the first bar of a four-bar group, 2 on the third, 1 on the second and fourth. -/
def hearsightStrength (perBar i : ℕ) : ℕ :=
  if i % perBar = 0 then
    (if i / perBar % 4 = 0 then 3 else if i / perBar % 2 = 0 then 2 else 1)
  else 0

/-- **Hearsight's strength is the metrical strength** of the metre `fs ++ [2, 2]` (the bar, then
two levels of bars), less the levels inside the bar, plus one, on the bar lines; for every bar
`fs` with a positive length. So thresholds 1, 2, 3 are the bar, two-bar and four-bar levels. -/
theorem hearsight_strength (fs : List ℕ) (i : ℕ) :
    hearsightStrength fs.prod i =
      if fs.prod ∣ i then strength (fs ++ [2, 2]) i + 1 - fs.length else 0 := by
  rw [strength_append, hearsightStrength]
  by_cases h : i % fs.prod = 0
  · have hd : fs.prod ∣ i := Nat.dvd_of_mod_eq_zero h
    simp only [h, hd, ite_true, strength]
    split_ifs <;> omega
  · have hd : ¬ fs.prod ∣ i := fun e => h (Nat.mod_eq_zero_of_dvd e)
    simp [h, hd]

/-! ## Arrivals of the home chord -/

open ProgressionClock

variable {n : ℕ}

/-- The chords that lead to the home `k`: V, IV, iv and ♭VII, the generator `g` being the
fifth (one generator up for V, one down for IV and iv, two down for ♭VII). -/
def leadsTo (g : ZMod n) (k : Key n) (c : Chord n) : Bool :=
  c == ⟨k.tonic + iv g 1, .maj⟩ || c == ⟨k.tonic + iv g (-1), .maj⟩ ||
    c == ⟨k.tonic + iv g (-1), .min⟩ || c == ⟨k.tonic + iv g (-2), .maj⟩

/-- Whether the chord `x.1.1`, after `x.1.2`, at onset `x.2`, is an arrival of the home `k` on
level `j` or above; if so its onset. -/
def arrivalAt (g : ZMod n) (fs : List ℕ) (j : ℕ) (k : Key n) (x : (Chord n × Chord n) × ℕ) :
    Option ℕ :=
  if x.1.1 == k.tonicChord && leadsTo g k x.1.2 && decide (j ≤ strength fs x.2)
    then some x.2 else none

/-- The arrivals of the home `k` among chords `cs` of durations `ds`, the first chord starting on
beat `s`: the onsets where the tonic triad of `k` starts, on level `j` or above, right after a
chord that `leadsTo` it. The chords are read round: the first follows the last. -/
def arrivalsFrom (g : ZMod n) (fs : List ℕ) (j : ℕ) (k : Key n) (s : ℕ) (cs : List (Chord n))
    (ds : List ℕ) : List ℕ :=
  ((cs.zip (cs.rotate (cs.length - 1))).zip (onsets s ds)).filterMap (arrivalAt g fs j k)

/-- The arrivals from the start of the cycle (`arrivalsFrom` at beat 0). -/
def arrivalsOf (g : ZMod n) (fs : List ℕ) (j : ℕ) (k : Key n) (cs : List (Chord n))
    (ds : List ℕ) : List ℕ :=
  arrivalsFrom g fs j k 0 cs ds

/-- The **arrivals** of the home `k` in a loop of chords with durations, on the metre `fs`
(`arrivalsOf`). -/
def arrivals (g : ZMod n) (fs : List ℕ) (j : ℕ) (k : Key n) (loop : List (Chord n × ℕ)) :
    List ℕ :=
  arrivalsOf g fs j k (loop.map Prod.fst) (loop.map Prod.snd)

theorem transpose_beq (t : ZMod n) (a b : Chord n) :
    (a.transpose t == b.transpose t) = (a == b) := by
  cases a; cases b
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp [Chord.transpose]

theorem leadsTo_transpose (g t : ZMod n) (k : Key n) (c : Chord n) :
    leadsTo g (k.transpose t) (c.transpose t) = leadsTo g k c := by
  have e : ∀ x q, (⟨k.tonic + t + x, q⟩ : Chord n) = Chord.transpose t ⟨k.tonic + x, q⟩ := by
    intro x q
    simp [Chord.transpose, add_right_comm]
  simp only [leadsTo, Key.transpose, e, transpose_beq]

theorem tonicChord_transpose (t : ZMod n) (k : Key n) :
    (k.transpose t).tonicChord = k.tonicChord.transpose t := rfl

theorem arrivalsOf_transpose (g t : ZMod n) (fs : List ℕ) (j : ℕ) (k : Key n)
    (cs : List (Chord n)) (ds : List ℕ) :
    arrivalsOf g fs j (k.transpose t) (cs.map (Chord.transpose t)) ds = arrivalsOf g fs j k cs ds := by
  simp only [arrivalsOf, arrivalsFrom, List.length_map, ← List.map_rotate]
  rw [List.zip_map, List.zip_map_left, List.filterMap_map]
  congr 1
  funext x
  simp only [arrivalAt, Function.comp_def, Prod.map, id, tonicChord_transpose, transpose_beq,
    leadsTo_transpose]

/-- **Pitch does not move the arrivals**: transposing the chords and the key together on the
note clock gives the same arrivals. -/
theorem arrivals_transpose (g t : ZMod n) (fs : List ℕ) (j : ℕ) (k : Key n)
    (loop : List (Chord n × ℕ)) :
    arrivals g fs j (k.transpose t) (loop.map fun p => (p.1.transpose t, p.2)) =
      arrivals g fs j k loop := by
  have h1 : (loop.map fun p => (p.1.transpose t, p.2)).map Prod.fst =
      (loop.map Prod.fst).map (Chord.transpose t) := by
    simp [List.map_map, Function.comp_def]
  have h2 : (loop.map fun p => (p.1.transpose t, p.2)).map Prod.snd = loop.map Prod.snd := by
    simp [List.map_map, Function.comp_def]
  rw [arrivals, h1, h2, arrivalsOf_transpose, arrivals]

/-! ## Starting the loop on another chord -/

/-- The strength depends only on the place in the cycle. -/
theorem strength_mod_prod (fs : List ℕ) (t : ℕ) : strength fs (t % fs.prod) = strength fs t := by
  apply eq_of_le_iff
  intro k
  simp only [le_strength_iff]
  constructor <;> rintro ⟨hk, hd⟩ <;> refine ⟨hk, ?_⟩
  · exact (Nat.dvd_mod_iff (span_dvd_prod fs k)).1 hd
  · exact (Nat.dvd_mod_iff (span_dvd_prod fs k)).2 hd

theorem onsets_append (s : ℕ) (ds : List ℕ) (d : ℕ) :
    onsets s (ds ++ [d]) = onsets s ds ++ [s + ds.sum] := by
  induction ds generalizing s with
  | nil => simp [onsets]
  | cons e ds ih => simp [onsets, ih, Nat.add_assoc]

theorem length_onsets (s : ℕ) (ds : List ℕ) : (onsets s ds).length = ds.length := by
  induction ds generalizing s with
  | nil => rfl
  | cons e ds ih => simp [onsets, ih]

/-- **Starting the loop on another chord.** Take the first chord of a loop (`c`, lasting `d`) and
play it last, the others starting `d` beats later as before. When the loop fills whole cycles
of the metre, it has the same arrivals, on the same places of the cycle (onsets taken in the
cycle, in another order). So the arrival test reads where the chords sit in the metre, not
which chord is written first. -/
theorem arrivalsFrom_rotate (g : ZMod n) (fs : List ℕ) (j : ℕ) (k : Key n) (s : ℕ)
    (c : Chord n) (cs : List (Chord n)) (d : ℕ) (ds : List ℕ) (hlen : cs.length = ds.length)
    (hT : fs.prod ∣ d + ds.sum) :
    ((arrivalsFrom g fs j k (s + d) (cs ++ [c]) (ds ++ [d])).map (· % fs.prod)).Perm
      ((arrivalsFrom g fs j k s (c :: cs) (d :: ds)).map (· % fs.prod)) := by
  set P := fs.prod
  -- the arrival test, read in the cycle
  let red : (Chord n × Chord n) × ℕ → (Chord n × Chord n) × ℕ := fun x => (x.1, x.2 % P)
  let F : (Chord n × Chord n) × ℕ → Option ℕ := fun x => (arrivalAt g fs j k x).map (· % P)
  have hF : ∀ x, (arrivalAt g fs j k x).map (· % P) = F (red x) := by
    rintro ⟨y, t⟩
    have h : strength fs (t % P) = strength fs t := strength_mod_prod fs t
    simp only [F, red, arrivalAt, h]
    split_ifs <;> simp
  have hmap : ∀ l : List ((Chord n × Chord n) × ℕ),
      (l.filterMap (arrivalAt g fs j k)).map (· % P) = (l.map red).filterMap F := by
    intro l
    rw [List.map_filterMap, List.filterMap_map]
    congr 1
    funext x
    exact hF x
  -- the chord before each chord
  obtain ⟨q, qs, hq⟩ : ∃ q qs, (c :: cs).rotate cs.length = q :: qs :=
    List.exists_cons_of_ne_nil (by simp)
  have hqs : qs ++ [q] = c :: cs := by
    have := congrArg (List.rotate · 1) hq
    simp only [List.rotate_rotate] at this
    rw [show cs.length + 1 = (c :: cs).length by simp, List.rotate_length] at this
    rw [this, List.rotate_cons_succ, List.rotate_zero]
  have hlq : qs.length = cs.length := by
    have := congrArg List.length hqs
    simp at this
    omega
  have hprev : (cs ++ [c]).rotate ((cs ++ [c]).length - 1) = c :: cs := by
    simp [List.rotate_append_length_eq]
  unfold arrivalsFrom
  rw [hprev.trans hqs.symm, hmap, hmap, List.zip_append (by simp [hlq]), onsets_append,
    List.zip_append (by simp [List.length_zip, hlq, hlen, length_onsets])]
  simp only [List.length_cons, Nat.add_sub_cancel, hq, onsets, List.zip_cons_cons,
    List.map_append, List.map_cons, List.map_nil]
  have hs : (s + d + ds.sum) % P = s % P := by
    rw [Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hT, Nat.add_zero, Nat.mod_mod]
  simp only [red, hs]
  have := (List.rotate_perm ((((cs.zip qs).zip (onsets (s + d) ds)).map red).cons
    ((c, q), s % P)) 1).filterMap F
  simpa [List.rotate_cons_succ, red] using this

section Examples

def cC : Chord 12 := ⟨0, .maj⟩
def cF : Chord 12 := ⟨5, .maj⟩
def cG : Chord 12 := ⟨7, .maj⟩
def cAm : Chord 12 := ⟨9, .min⟩
def kC : Key 12 := ⟨0, .major⟩
def kAm : Key 12 := ⟨9, .minor⟩

/-- **The cadence on bar 4.** In vi–IV–V–I (Am F G C), one bar each in four bars of 4/4, C major
arrives once, after G on the downbeat of bar 4 (beat 12). That beat is on the bar level (2) but
not the two-bar level (3), where Hearsight's present threshold sits (`hearsight_strength`): the
threshold misses the commonest cadence, Lerdahl and Jackendoff's hypothesis A (pp. 31–32).
A minor has no arrival. -/
theorem cadence_bar_four :
    arrivals 7 [2, 2, 2, 2] 2 kC [(cAm, 4), (cF, 4), (cG, 4), (cC, 4)] = [12] ∧
      arrivals 7 [2, 2, 2, 2] 3 kC [(cAm, 4), (cF, 4), (cG, 4), (cC, 4)] = [] ∧
      arrivals 7 [2, 2, 2, 2] 2 kAm [(cAm, 4), (cF, 4), (cG, 4), (cC, 4)] = [] := by
  decide

/-- **Arrivals alone do not settle vi–IV–I–V** (Am F C G). The metric mass of `Form.lean` hears
A minor (`Form.metreHome_examples`). C major arrives after F (IV–I) on bar 3, but A minor also
arrives after G (♭VII–i) as the loop comes round, on bar 1, the strongest beat. -/
theorem arrival_not_mass :
    arrivals 7 [2, 2, 2, 2] 2 kC [(cAm, 4), (cF, 4), (cC, 4), (cG, 4)] = [8] ∧
      arrivals 7 [2, 2, 2, 2] 2 kAm [(cAm, 4), (cF, 4), (cC, 4), (cG, 4)] = [0] := by
  decide

end Examples

end Metre
