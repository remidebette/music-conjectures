module

public import MusicConjectures.VoiceLeading.VoiceToursTokens
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.LinearCombination

/-!
# Enns's theorems: the half that says no, and one or two voices

T. C. Enns, "Hamiltonian circuits and paths in subset graphs with circular adjacency",
*Discrete Math.* 122 (1993) 153–165, settles which chords can all be played once each, one voice
a half step at a time (`VoiceTours`): Thm 1 p. 154 for closed tours, Thm 2 p. 164 for tours.
Here, for every note clock:

* **`not_hasClosedTour_two`**: on 6 notes or more, the 2-note chords have no closed tour. This is
  Enns's Lemma 2 p. 154, stated there after J. Joichi, D. White, "Gray codes in graphs of
  subsets", *Discrete Math.* 31 (1980) 29–41, with no proof, and printed without the bound on
  `n` that his Fig. 1 p. 155 (a closed tour on 5 notes) shows it needs. The proof is ours. A dyad
  of two neighbouring notes `{a, a + 1}` has only two moves (`adj_step_one`), so a closed tour
  takes both; then each dyad of span 2, `{a, a + 2}`, is reached from `{a, a + 1}` and from
  `{a + 1, a + 2}`, which uses up its two steps in the tour. So from a dyad of span 1 or 2 the
  tour only ever goes to a dyad of span 1 or 2 (`near_closed`), and never reaches `{0, 3}`. By
  complements (`hasClosedTour_compl_iff`) the same holds for `n - 2` notes
  (`not_hasClosedTour_sub_two`).
* **`HasClosedTour.conditions`**: the "only if" of Enns's Thm 1, every case. A closed tour gives
  a tour (`HasClosedTour.hasTour`), so `n` and `k` are not both even (`HasTour.not_even`), and
  `k` is not `2` or `n - 2` on 7 notes or more.
* **`hasClosedTour_one`**, **`hasClosedTour_sub_one`**: one voice walks round the note clock,
  and so does the one note left out of an `(n - 1)`-note chord: closed tours for `k = 1` and
  `k = n - 1`, `n ≥ 3` (the base circuits of Enns's Lemma 5 p. 157); `hasTour_one`,
  `hasTour_sub_one` for tours, `n ≥ 2`.
* **`hasTour_two_of_odd`**: on an odd note clock `n = 2M + 1` the dyads have a tour, by Enns's
  construction (end of the proof of Thm 2, pp. 164–165; his Fig. 8 p. 165 is the case `n = 7`,
  step for step): block `j` plays the dyads of spans `2j + 1` and `2j + 2`, moving the upper and
  the lower voice up in turn, and ends one move before the next block (`twoTour`). Our proof
  checks it in arithmetic on the step number. With complements (`hasTour_sub_two_of_odd`):
  **`ennsTours_of_small`**, Enns's Thm 2 for `k ≤ 2` or `k ≥ n - 2`.

`VoiceToursSmall` proves both theorems for `n ≤ 9`; `VoiceToursInduction` the rest for every even
`n`, and reduces the odd `n` to closed tours of the four-note chords (what is not done, and why:
`notes/problems/voice-leading-tours.md`).
-/

@[expose] public section

namespace VoiceTours

open Finset SimpleGraph

/-! ### Moves read backwards -/

/-- **A move read backwards is a move**: if `x` went to `x ± 1`, then `x ± 1` comes back to `x`. -/
theorem MoveRel.symm {n : ℕ} {s t : Finset (ZMod n)} (h : MoveRel s t) : MoveRel t s := by
  obtain ⟨x, hx, ⟨hy, rfl⟩ | ⟨hy, rfl⟩⟩ := h
  · have hxy : x ≠ x + 1 := fun h => hy (h ▸ hx)
    refine ⟨x + 1, mem_insert_self _ _, Or.inr ⟨?_, ?_⟩⟩
    · rw [add_sub_cancel_right]
      exact fun h => (mem_insert.1 h).elim hxy (fun h' => (mem_erase.1 h').1 rfl)
    · rw [add_sub_cancel_right, erase_insert (fun h => hy (mem_of_mem_erase h)),
        insert_erase hx]
  · have hxy : x ≠ x - 1 := fun h => hy (h ▸ hx)
    refine ⟨x - 1, mem_insert_self _ _, Or.inl ⟨?_, ?_⟩⟩
    · rw [sub_add_cancel]
      exact fun h => (mem_insert.1 h).elim hxy (fun h' => (mem_erase.1 h').1 rfl)
    · rw [sub_add_cancel, erase_insert (fun h => hy (mem_of_mem_erase h)), insert_erase hx]

theorem voiceGraph_adj_iff {n k : ℕ} {s t : Chord n k} :
    (voiceGraph n k).Adj s t ↔ s ≠ t ∧ MoveRel s.1 t.1 := by
  simp only [voiceGraph, fromRel_adj]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'.elim id MoveRel.symm⟩, fun ⟨h, h'⟩ => ⟨h, Or.inl h'⟩⟩

/-! ### Closed tours give tours -/

/-- A closed tour, left before its last step, is a tour. -/
theorem HasClosedTour.hasTour {n k : ℕ} (h : HasClosedTour n k) : HasTour n k := by
  obtain ⟨a, p, hp⟩ := h
  exact ⟨_, _, _, hp.isHamiltonian_dropLast⟩

/-! ### Small numbers on the note clock -/

theorem natCast_ne_zero {n c : ℕ} (h0 : 0 < c) (hc : c < n) : (c : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hc

/-! ### One voice -/

/-- The one-note chord `{x}`. -/
def single {n : ℕ} (x : ZMod n) : Chord n 1 :=
  ⟨{x}, card_singleton x⟩

/-- One voice a half step up. -/
theorem adj_single {n : ℕ} (hn : 2 ≤ n) (x : ZMod n) :
    (voiceGraph n 1).Adj (single x) (single (x + 1)) := by
  have hx : x + 1 ≠ x := fun h =>
    natCast_ne_zero (n := n) (c := 1) Nat.one_pos (by omega) (by push_cast; linear_combination h)
  refine voiceGraph_adj_iff.2 ⟨fun h => hx ?_, x, mem_singleton_self x, Or.inl ⟨?_, ?_⟩⟩
  · have := congrArg Subtype.val h
    simp only [single, singleton_inj] at this
    exact this.symm
  · simpa [single] using hx
  · simp [single]

/-- **One voice walks round the note clock**: the `n` one-note chords have a closed tour,
`n ≥ 3` (Enns 1993, Lemma 5 p. 157). -/
theorem hasClosedTour_one {n : ℕ} (hn : 3 ≤ n) : HasClosedTour n 1 := by
  have : NeZero n := ⟨by omega⟩
  let f : ℕ → Chord n 1 := fun i => single (i : ZMod n)
  have hne : (List.range n).map f ≠ [] := by simp; omega
  refine hasClosedTour_of_list ((List.range n).map f) hne ?_ ?_ (by simp; omega) ?_ ?_
  · refine (List.nodup_range).map_on fun i hi j hj hij => ?_
    have := congrArg Subtype.val hij
    simp only [f, single, singleton_inj] at this
    have h := congrArg ZMod.val this
    rwa [ZMod.val_cast_of_lt (List.mem_range.1 hi),
      ZMod.val_cast_of_lt (List.mem_range.1 hj)] at h
  · rw [List.length_map, List.length_range, Fintype.card_finset_len, ZMod.card,
      Nat.choose_one_right]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [List.isChain_map, List.isChain_range_succ]
    intro i _
    have := adj_single (n := m + 1) (by omega) (i : ZMod (m + 1))
    simpa [f] using this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := adj_single (n := m + 1) (by omega) (m : ZMod (m + 1))
    have h2 : (m : ZMod (m + 1)) + 1 = ((0 : ℕ) : ZMod (m + 1)) := by
      rw [Nat.cast_zero]; exact_mod_cast ZMod.natCast_self (m + 1)
    rw [h2] at h1
    simpa [f, List.getLast_map, List.head_map, List.getLast_range, List.head_range] using h1

/-- **The note left out walks round the note clock**: the `(n - 1)`-note chords have a closed
tour, `n ≥ 3`. -/
theorem hasClosedTour_sub_one {n : ℕ} (hn : 3 ≤ n) : HasClosedTour n (n - 1) :=
  (hasClosedTour_compl_iff (by omega) (by omega)).1 (hasClosedTour_one hn)

/-! ### Two voices: no closed tour on 6 notes or more -/

section Two

variable {n : ℕ}

/-- The dyad `{a, b}`. -/
def dyad (a b : ZMod n) (h : a ≠ b) : Chord n 2 :=
  ⟨{a, b}, card_pair h⟩

/-- A dyad of span 1 or 2: two neighbouring notes, or two notes a whole step apart. -/
def Near (c : Chord n 2) : Prop :=
  ∃ a : ZMod n, c.1 = {a, a + 1} ∨ c.1 = {a, a + 2}

theorem ne_add_nat (a : ZMod n) {c : ℕ} (h0 : 0 < c) (hc : c < n) : a ≠ a + c := fun h =>
  natCast_ne_zero h0 hc (by linear_combination -h)

variable [NeZero n] (hn : 6 ≤ n)
include hn

omit [NeZero n] in
theorem one_ne (a : ZMod n) : a ≠ a + 1 := by
  simpa using ne_add_nat a (c := 1) (by omega) (by omega)

omit [NeZero n] in
theorem two_ne (a : ZMod n) : a ≠ a + 2 := by
  simpa using ne_add_nat a (c := 2) (by omega) (by omega)

omit [NeZero n] in
/-- **A dyad of neighbouring notes has two moves**: `{a, a + 1}` goes only to `{a - 1, a + 1}` or
to `{a, a + 2}`. -/
theorem adj_step_one (a : ZMod n) (t : Chord n 2)
    (h : (voiceGraph n 2).Adj (dyad a (a + 1) (one_ne hn a)) t) :
    t.1 = {a - 1, a + 1} ∨ t.1 = {a, a + 2} := by
  obtain ⟨-, x, hx, ⟨hy, ht⟩ | ⟨hy, ht⟩⟩ := voiceGraph_adj_iff.1 h <;>
    simp only [dyad, mem_insert, mem_singleton] at hx hy ht <;>
    rcases hx with hx | hx <;> rw [hx] at ht hy
  · exact absurd (Or.inr rfl) hy
  · right
    rw [ht, pair_comm a, erase_insert (by simpa using (one_ne hn a).symm), pair_comm,
      show a + 1 + 1 = a + 2 by ring]
  · left
    rw [ht, erase_insert (by simpa using one_ne hn a)]
  · exact absurd (Or.inl (by ring)) hy

/-- In a closed tour, the steps from `{a, a + 1}` are its only two moves. -/
theorem toSubgraph_adj_step_one {u : Chord n 2} {p : (voiceGraph n 2).Walk u u}
    (hp : p.IsHamiltonianCycle) (a : ZMod n) (t : Chord n 2) (ht : t.1 = {a, a + 2} ∨
      t.1 = {a - 1, a + 1}) : p.toSubgraph.Adj (dyad a (a + 1) (one_ne hn a)) t := by
  set d := dyad a (a + 1) (one_ne hn a)
  have hn1 : a - 1 ≠ a + 1 := fun h =>
    natCast_ne_zero (n := n) (c := 2) (by omega) (by omega) (by push_cast; linear_combination -h)
  set x1 := dyad (a - 1) (a + 1) hn1
  set x2 := dyad a (a + 2) (two_ne hn a)
  have hsub : p.toSubgraph.neighborSet d ⊆ {x1, x2} := by
    intro t ht
    rcases adj_step_one hn a t (p.toSubgraph.adj_sub ht) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Set.mem_singleton_iff.2 (Subtype.ext h))
  have heq : p.toSubgraph.neighborSet d = {x1, x2} :=
    Set.eq_of_subset_of_ncard_le hsub
      (by rw [hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support d)]
          exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
      (Set.toFinite _)
  have : t ∈ ({x1, x2} : Set (Chord n 2)) := by
    rcases ht with h | h
    · exact Or.inr (Set.mem_singleton_iff.2 (Subtype.ext h))
    · exact Or.inl (Subtype.ext h)
  rw [← heq] at this
  exact this

/-- **In a closed tour, from a dyad of span 1 or 2 the next dyad has span 1 or 2.** -/
theorem near_closed {u : Chord n 2} {p : (voiceGraph n 2).Walk u u}
    (hp : p.IsHamiltonianCycle) {c t : Chord n 2} (hc : Near c) (h : p.toSubgraph.Adj c t) :
    Near t := by
  obtain ⟨a, ha | ha⟩ := hc
  · have : c = dyad a (a + 1) (one_ne hn a) := Subtype.ext ha
    subst this
    rcases adj_step_one hn a t (p.toSubgraph.adj_sub h) with h | h
    · exact ⟨a - 1, Or.inr (by rw [h]; ring_nf)⟩
    · exact ⟨a, Or.inr h⟩
  · -- `{a, a + 2}` is a step of the tour from `{a, a + 1}` and from `{a + 1, a + 2}`: those
    -- are its two steps.
    set w1 := dyad a (a + 1) (one_ne hn a)
    set w2 := dyad (a + 1) (a + 1 + 1) (one_ne hn (a + 1))
    have h1 : p.toSubgraph.Adj c w1 :=
      (toSubgraph_adj_step_one hn hp a c (Or.inl ha)).symm
    have h2 : p.toSubgraph.Adj c w2 :=
      (toSubgraph_adj_step_one hn hp (a + 1) c (Or.inr (by rw [ha]; ring_nf))).symm
    have hw : w1 ≠ w2 := by
      intro h
      have : a ∈ w2.1 := h ▸ (mem_insert_self _ _ : a ∈ w1.1)
      simp only [w2, dyad, mem_insert, mem_singleton] at this
      rcases this with h' | h'
      · exact one_ne hn a h'
      · exact two_ne hn a (by linear_combination h')
    have heq : p.toSubgraph.neighborSet c = {w1, w2} :=
      (Set.eq_of_subset_of_ncard_le (by
          intro x hx
          rcases hx with rfl | hx
          · exact h1
          · rw [Set.mem_singleton_iff.1 hx]; exact h2)
        (by rw [hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support c),
              Set.ncard_pair hw])
        (Set.toFinite _)).symm
    have : t ∈ p.toSubgraph.neighborSet c := h
    rw [heq] at this
    rcases this with rfl | ht
    · exact ⟨a, Or.inl rfl⟩
    · rw [Set.mem_singleton_iff.1 ht]; exact ⟨a + 1, Or.inl rfl⟩

omit [NeZero n] in
/-- `{0, 3}` has span 3 (and `n - 3` the other way round): neither 1 nor 2. -/
theorem not_near_zero_three (h03 : (0 : ZMod n) ≠ 3) :
    ¬ Near (dyad 0 3 h03) := by
  have h : ∀ c : ℕ, 0 < c → c ≤ 5 → (c : ZMod n) ≠ 0 := fun c h0 hc =>
    natCast_ne_zero h0 (by omega)
  rintro ⟨a, ha | ha⟩ <;>
  · have h0 : (0 : ZMod n) ∈ ({0, 3} : Finset (ZMod n)) := mem_insert_self _ _
    have h3 : (3 : ZMod n) ∈ ({0, 3} : Finset (ZMod n)) := by simp
    simp only [dyad] at ha
    rw [ha] at h0 h3
    simp only [mem_insert, mem_singleton] at h0 h3
    rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3
    all_goals first
      | exact h 3 (by omega) (by omega) (by push_cast; linear_combination h3 - h0)
      | exact h 2 (by omega) (by omega) (by push_cast; linear_combination h3 - h0)
      | exact h 1 (by omega) (by omega) (by push_cast; linear_combination h3 - h0)
      | exact h 4 (by omega) (by omega) (by push_cast; linear_combination h3 - h0)
      | exact h 5 (by omega) (by omega) (by push_cast; linear_combination h3 - h0)

/-- **Two voices on 6 notes or more have no closed tour** (Enns 1993, Lemma 2 p. 154, from
Joichi–White 1980; our proof). -/
theorem not_hasClosedTour_two : ¬ HasClosedTour n 2 := by
  rintro ⟨u, p, hp⟩
  have h01 := one_ne hn (0 : ZMod n)
  rw [zero_add] at h01
  set c0 := dyad 0 1 h01
  have hc0 : Near c0 := ⟨0, Or.inl (by simp [c0, dyad])⟩
  -- Start the tour at `{0, 1}` and follow it.
  have hq := (Walk.isHamiltonianCycle_rotate (hp.mem_support c0)).2 hp
  set q := p.rotate c0 (hp.mem_support c0)
  have hall : ∀ i, Near (q.getVert i) := by
    intro i
    induction i with
    | zero => simpa using hc0
    | succ i ih =>
      rcases Nat.lt_or_ge i q.length with hi | hi
      · exact near_closed hn hq ih (q.toSubgraph_adj_getVert hi)
      · rw [q.getVert_of_length_le (by omega)]
        simpa using hc0
  have h03 : (0 : ZMod n) ≠ 3 := fun h =>
    natCast_ne_zero (n := n) (c := 3) (by omega) (by omega) (by push_cast; exact h.symm)
  obtain ⟨i, hi, -⟩ := q.mem_support_iff_exists_getVert.1 (hq.mem_support (dyad 0 3 h03))
  exact not_near_zero_three hn h03 (hi ▸ hall i)

/-- **Nor do the chords of all notes but two**, on 6 notes or more: complements of dyads. -/
theorem not_hasClosedTour_sub_two : ¬ HasClosedTour n (n - 2) := fun h =>
  not_hasClosedTour_two hn <| by
    have := (hasClosedTour_compl_iff (n := n) (k := 2) (by omega) (by omega)).2 h
    exact this

end Two

/-- **Enns's Thm 1, the "only if"** (p. 154; the Lean wording and the proof ours): a closed tour
of the `k`-note chords on `n` notes, `1 ≤ k ≤ n - 1`, needs `n` or `k` odd, and `k` other than
`2` and `n - 2` once `n ≥ 7`. -/
theorem HasClosedTour.conditions {n k : ℕ} (h : HasClosedTour n k) (h1 : 1 ≤ k)
    (h2 : k + 1 ≤ n) : ¬ (Even n ∧ Even k) ∧ ¬ (7 ≤ n ∧ (k = 2 ∨ k + 2 = n)) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨h.hasTour.not_even h1 h2, ?_⟩
  rintro ⟨h7, rfl | hk⟩
  · exact not_hasClosedTour_two (by omega) h
  · obtain rfl : k = n - 2 := by omega
    exact not_hasClosedTour_sub_two (by omega) h

/-! ### Tours from printed lists -/

/-- **A tour from a list**: a list of the chords, each once, as many as there are chords,
consecutive ones joined by a move (PaperLib's `exists_walk_isHamiltonian_of_chain`, module
`PaperLib.Combinatorics.SimpleGraph.HypercubeGray`, google-deepmind/formal-papers v4.36.0;
AI-written, reviewed only by agents). -/
theorem hasTour_of_list {n k : ℕ} [NeZero n] (l : List (Chord n k)) (hne : l ≠ [])
    (hnd : l.Nodup) (hlen : l.length = Fintype.card (Chord n k))
    (hch : l.IsChain (voiceGraph n k).Adj) : HasTour n k := by
  have hmem : ∀ v, v ∈ l := by
    have : l.toFinset = Finset.univ := Finset.eq_univ_of_card _
      (by rw [List.toFinset_card_of_nodup hnd, hlen])
    intro v
    rw [← List.mem_toFinset, this]
    exact Finset.mem_univ v
  exact ⟨_, _, PaperLib.SimpleGraph.exists_walk_isHamiltonian_of_chain hne hnd hch hmem⟩

/-- **One voice, a tour** on every note clock of 2 notes or more. -/
theorem hasTour_one {n : ℕ} (hn : 2 ≤ n) : HasTour n 1 := by
  have : NeZero n := ⟨by omega⟩
  let f : ℕ → Chord n 1 := fun i => single (i : ZMod n)
  refine hasTour_of_list ((List.range n).map f) (by simp; omega) ?_ ?_ ?_
  · refine (List.nodup_range).map_on fun i hi j hj hij => ?_
    have := congrArg Subtype.val hij
    simp only [f, single, singleton_inj] at this
    have h := congrArg ZMod.val this
    rwa [ZMod.val_cast_of_lt (List.mem_range.1 hi),
      ZMod.val_cast_of_lt (List.mem_range.1 hj)] at h
  · rw [List.length_map, List.length_range, Fintype.card_finset_len, ZMod.card,
      Nat.choose_one_right]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [List.isChain_map, List.isChain_range_succ]
    intro i _
    have := adj_single (n := m + 1) (by omega) (i : ZMod (m + 1))
    simpa [f] using this

/-- **The note left out, a tour**, on 2 notes or more. -/
theorem hasTour_sub_one {n : ℕ} (hn : 2 ≤ n) : HasTour n (n - 1) :=
  (hasTour_compl_iff (by omega) (by omega)).1 (hasTour_one hn)

/-! ### Two voices on an odd note clock: a tour -/

section TwoTour

/-- Two numbers below `3n` that are the same note differ by `0`, `n` or `2n`. -/
theorem natCast_eq_cases {n a b : ℕ} (h : (a : ZMod n) = b) (ha : a < 3 * n) (hb : b < 3 * n) :
    a = b ∨ a = b + n ∨ b = a + n ∨ a = b + 2 * n ∨ b = a + 2 * n := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.div_add_mod b n
  have hq1 : a / n < 3 := Nat.div_lt_of_lt_mul (by linarith)
  have hq2 : b / n < 3 := Nat.div_lt_of_lt_mul (by linarith)
  generalize a / n = q1 at *
  generalize b / n = q2 at *
  interval_cases q1 <;> interval_cases q2 <;> omega

theorem natCast_ne {n a b : ℕ} (ha : a < 3 * n) (hb : b < 3 * n)
    (h : ¬ (a = b ∨ a = b + n ∨ b = a + n ∨ a = b + 2 * n ∨ b = a + 2 * n)) :
    (a : ZMod n) ≠ b := fun h' => h (natCast_eq_cases h' ha hb)

theorem natCast_add_self {n : ℕ} (a : ℕ) : ((a + n : ℕ) : ZMod n) = a := by
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

variable {n : ℕ}

/-- The dyad `{x, y}`, or `d` when `x = y` (never used so). -/
def pairOf (d : Chord n 2) (x y : ZMod n) : Chord n 2 :=
  if h : x = y then d else ⟨{x, y}, card_pair h⟩

theorem pairOf_val (d : Chord n 2) {x y : ZMod n} (h : x ≠ y) : (pairOf d x y).1 = {x, y} := by
  simp [pairOf, h]

/-- The upper voice of `{x, y}` a half step up. -/
theorem adj_pairOf_right (d : Chord n 2) {x y : ZMod n} (h1 : x ≠ y) (h2 : x ≠ y + 1)
    (h3 : y + 1 ≠ y) : (voiceGraph n 2).Adj (pairOf d x y) (pairOf d x (y + 1)) := by
  rw [voiceGraph_adj_iff, pairOf_val d h1, pairOf_val d h2]
  refine ⟨fun h => ?_, y, by simp, Or.inl ⟨by simp [h3, Ne.symm h2], ?_⟩⟩
  · have : y ∈ (pairOf d x (y + 1)).1 := h ▸ (by simp [pairOf_val d h1])
    rw [pairOf_val d h2] at this
    simp only [mem_insert, mem_singleton] at this
    exact this.elim (fun h => h1 h.symm) (fun h => h3 h.symm)
  · rw [pair_comm x y, erase_insert (by simpa using Ne.symm h1), pair_comm]

/-- The lower voice of `{x, y}` a half step up. -/
theorem adj_pairOf_left (d : Chord n 2) {x y : ZMod n} (h1 : x ≠ y) (h2 : x + 1 ≠ y)
    (h3 : x + 1 ≠ x) : (voiceGraph n 2).Adj (pairOf d x y) (pairOf d (x + 1) y) := by
  rw [voiceGraph_adj_iff, pairOf_val d h1, pairOf_val d h2]
  refine ⟨fun h => ?_, x, by simp, Or.inl ⟨by simp [h3, h2], ?_⟩⟩
  · have : x ∈ (pairOf d (x + 1) y).1 := h ▸ (by simp [pairOf_val d h1])
    rw [pairOf_val d h2] at this
    simp only [mem_insert, mem_singleton] at this
    exact this.elim (fun h => h3 h.symm) (fun h => h1 h)
  · rw [erase_insert (by simpa using h1)]

/-- **The tour of the dyads on `n = 2M + 1` notes**, step `t` (Enns 1993, end of the proof of
Thm 2, pp. 164–165, his Fig. 8 for `n = 7`). Write `t = 2n·j + 2i + p` (`p ∈ {0, 1}`): block `j`
plays the dyads of spans `2j + 1` and `2j + 2` (cyclic distances), alternately moving the upper
voice and the lower voice up, so the dyad is `{i - j, i + j + 1 + p}`. Each block ends one move
away from the start of the next one; if `M` is odd the last block, half as long, plays the
dyads of span `M`. -/
def twoTour (n : ℕ) (d : Chord n 2) (t : ℕ) : Chord n 2 :=
  pairOf d ((t % (2 * n) / 2 + n - t / (2 * n) : ℕ) : ZMod n)
    ((t % (2 * n) / 2 + t / (2 * n) + 1 + t % (2 * n) % 2 : ℕ) : ZMod n)

theorem twoTour_eq (d : Chord n 2) {j i p : ℕ} (hi : i < n) (hp : p < 2) :
    twoTour n d (2 * n * j + (2 * i + p)) =
      pairOf d ((i + n - j : ℕ) : ZMod n) ((i + j + 1 + p : ℕ) : ZMod n) := by
  have hr : 2 * i + p < 2 * n := by omega
  have h1 : (2 * n * j + (2 * i + p)) / (2 * n) = j := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  have h2 : (2 * n * j + (2 * i + p)) % (2 * n) = 2 * i + p := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [twoTour, h1, h2, show (2 * i + p) / 2 = i by omega,
    show (2 * i + p) % 2 = p by omega]

theorem exists_decomp (hn : 0 < n) (t : ℕ) :
    ∃ j i p, i < n ∧ p < 2 ∧ t = 2 * n * j + (2 * i + p) := by
  refine ⟨t / (2 * n), t % (2 * n) / 2, t % (2 * n) % 2, ?_, by omega, ?_⟩
  · have := Nat.mod_lt t (show 0 < 2 * n by omega); omega
  · have := Nat.div_add_mod t (2 * n); omega

/-- **Two voices on an odd note clock have a tour** (Enns 1993, Thm 2 p. 164, the case `k = 2`,
`n` odd, by his construction; the Lean proof ours). -/
theorem hasTour_two_of_odd {M : ℕ} (hM : 1 ≤ M) : HasTour (2 * M + 1) 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * M + 1 := ⟨_, rfl⟩
  rw [← hn]
  have : NeZero n := ⟨by omega⟩
  have h01 : (0 : ZMod n) ≠ 1 := fun h =>
    natCast_ne_zero (n := n) (c := 1) (by omega) (by omega) (by push_cast; exact h.symm)
  set d : Chord n 2 := dyad 0 1 h01
  -- The two notes of step `2n·j + 2i + p` differ.
  have hxy : ∀ j i p, i < n → p < 2 → 2 * j < M →
      ((i + n - j : ℕ) : ZMod n) ≠ ((i + j + 1 + p : ℕ) : ZMod n) := fun j i p hi hp hj =>
    natCast_ne (by omega) (by omega) (by omega)
  -- Where step `t < n·M` lies.
  have hblk : ∀ j i p, 2 * n * j + (2 * i + p) < n * M → 2 * j < M ∧
      (2 * j + 1 = M → 2 * i + p < n) := by
    intro j i p ht
    refine ⟨?_, fun h => ?_⟩
    · by_contra hc
      have : n * M ≤ n * (2 * j) := Nat.mul_le_mul_left n (by omega)
      nlinarith
    · rw [← h] at ht; nlinarith
  have hlen : n * M = Fintype.card (Chord n 2) := by
    rw [Fintype.card_finset_len, ZMod.card, Nat.choose_two_right,
      show n - 1 = 2 * M by omega, show n * (2 * M) = 2 * (n * M) by ring]
    omega
  refine hasTour_of_list ((List.range (n * M)).map (twoTour n d))
    (by simp; exact ⟨by omega, by omega⟩) ?_
    (by rw [List.length_map, List.length_range, hlen]) ?_
  · -- No dyad twice.
    refine (List.nodup_range).map_on fun t ht t' ht' heq => ?_
    rw [List.mem_range] at ht ht'
    obtain ⟨j, i, p, hi, hp, rfl⟩ := exists_decomp (by omega : 0 < n) t
    obtain ⟨j', i', p', hi', hp', rfl⟩ := exists_decomp (by omega : 0 < n) t'
    obtain ⟨hj, hl⟩ := hblk j i p ht
    obtain ⟨hj', hl'⟩ := hblk j' i' p' ht'
    rw [twoTour_eq d hi hp, twoTour_eq d hi' hp'] at heq
    have heq := congrArg Subtype.val heq
    rw [pairOf_val d (hxy j i p hi hp hj), pairOf_val d (hxy j' i' p' hi' hp' hj')] at heq
    have hx : ((i + n - j : ℕ) : ZMod n) ∈ ({((i' + n - j' : ℕ) : ZMod n),
        ((i' + j' + 1 + p' : ℕ) : ZMod n)} : Finset (ZMod n)) := heq ▸ mem_insert_self _ _
    have hy : ((i + j + 1 + p : ℕ) : ZMod n) ∈ ({((i' + n - j' : ℕ) : ZMod n),
        ((i' + j' + 1 + p' : ℕ) : ZMod n)} : Finset (ZMod n)) := heq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hx hy
    have key : j = j' ∧ i = i' ∧ p = p' := by
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hx.trans hy.symm) (hxy j i p hi hp hj)
      · have := natCast_eq_cases hx (by omega) (by omega)
        have := natCast_eq_cases hy (by omega) (by omega)
        omega
      · have := natCast_eq_cases hx (by omega) (by omega)
        have := natCast_eq_cases hy (by omega) (by omega)
        omega
      · exact absurd (hx.trans hy.symm) (hxy j i p hi hp hj)
    obtain ⟨rfl, rfl, rfl⟩ := key
    rfl
  · -- Each step a move.
    obtain ⟨N, hN⟩ : ∃ N, n * M = N + 1 := ⟨n * M - 1, by
      have : 1 ≤ n * M := Nat.one_le_iff_ne_zero.2 (by simp; omega); omega⟩
    rw [hN, List.isChain_map, List.isChain_range_succ]
    intro t ht
    obtain ⟨j, i, p, hi, hp, rfl⟩ := exists_decomp (by omega : 0 < n) t
    obtain ⟨hj, hl⟩ := hblk j i p (by omega)
    rw [twoTour_eq d hi hp]
    have h3 : ∀ x : ZMod n, x + 1 ≠ x := fun x h =>
      natCast_ne_zero (n := n) (c := 1) (by omega) (by omega) (by push_cast; linear_combination h)
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · -- The upper voice moves up.
      rw [Nat.succ_eq_add_one, show 2 * n * j + (2 * i + 0) + 1 = 2 * n * j + (2 * i + 1) by ring, twoTour_eq d hi
        (by omega), show i + j + 1 + 1 = (i + j + 1 + 0) + 1 by ring, Nat.cast_succ (i + j + 1 + 0)]
      exact adj_pairOf_right d (hxy j i 0 hi hp hj)
        (by rw [← Nat.cast_succ]; exact natCast_ne (by omega) (by omega) (by omega)) (h3 _)
    · rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1
      · -- The lower voice moves up.
        rw [Nat.succ_eq_add_one, show 2 * n * j + (2 * i + 1) + 1 = 2 * n * j + (2 * (i + 1) + 0) by ring,
          twoTour_eq d hi1 (by omega), show i + 1 + n - j = (i + n - j) + 1 by omega,
          show i + 1 + j + 1 + 0 = i + j + 1 + 1 by ring, Nat.cast_succ (i + n - j)]
        exact adj_pairOf_left d (hxy j i 1 hi hp hj)
          (by rw [← Nat.cast_succ]; exact natCast_ne (by omega) (by omega) (by omega)) (h3 _)
      · -- From the end of block `j` to the start of block `j + 1`.
        obtain rfl : i = n - 1 := by omega
        have e : 2 * n * (j + 1) = 2 * n * j + 2 * n := by ring
        have hj1 := (hblk (j + 1) 0 0 (by omega)).1
        rw [Nat.succ_eq_add_one, show 2 * n * j + (2 * (n - 1) + 1) + 1 =
            2 * n * (j + 1) + (2 * 0 + 0) by omega,
          twoTour_eq d (by omega) (by omega),
          show n - 1 + n - j = (n - (j + 1)) + n by omega,
          show n - 1 + j + 1 + 1 = (j + 1) + n by omega, natCast_add_self, natCast_add_self,
          show 0 + (j + 1) + 1 + 0 = (j + 1) + 1 by ring, show 0 + n - (j + 1) = n - (j + 1) by
            omega, Nat.cast_succ (j + 1)]
        exact adj_pairOf_right d (natCast_ne (by omega) (by omega) (by omega))
          (by rw [← Nat.cast_succ]; exact natCast_ne (by omega) (by omega) (by omega)) (h3 _)

/-- **Two voices and all notes but two, a tour on an odd note clock.** -/
theorem hasTour_sub_two_of_odd {M : ℕ} (hM : 1 ≤ M) : HasTour (2 * M + 1) (2 * M + 1 - 2) :=
  (hasTour_compl_iff (by omega) (by omega)).1 (hasTour_two_of_odd hM)

end TwoTour

/-- **Enns's Thm 2 for one or two voices, or all notes but one or two** (p. 164; the Lean proof
ours): for `1 ≤ k ≤ n - 1` with `k ≤ 2` or `k ≥ n - 2`, the `k`-note chords on `n` notes have a
tour iff `n` and `k` are not both even. -/
theorem ennsTours_of_small (n k : ℕ) (h1 : 1 ≤ k) (h2 : k + 1 ≤ n) (hk : k ≤ 2 ∨ n ≤ k + 2) :
    HasTour n k ↔ ¬ (Even n ∧ Even k) := by
  refine ⟨fun h => h.not_even h1 h2, fun h => ?_⟩
  rcases Nat.lt_or_ge k 2 with hk1 | hk1
  · obtain rfl : k = 1 := by omega
    exact hasTour_one (by omega)
  rcases Nat.lt_or_ge (n - k) 2 with hk2 | hk2
  · obtain rfl : k = n - 1 := by omega
    exact hasTour_sub_one (by omega)
  rcases Nat.even_or_odd n with hn | ⟨M, rfl⟩
  · -- `k` is `2` or `n - 2`, even with `n`.
    exact absurd ⟨hn, by rcases hk with hk | hk
                         · obtain rfl : k = 2 := by omega
                           exact even_two
                         · obtain ⟨m, rfl⟩ := hn
                           exact ⟨m - 1, by omega⟩⟩ h
  · rcases hk with hk | hk
    · obtain rfl : k = 2 := by omega
      exact hasTour_two_of_odd (by omega)
    · obtain rfl : k = 2 * M + 1 - 2 := by omega
      exact hasTour_sub_two_of_odd (by omega)

end VoiceTours
