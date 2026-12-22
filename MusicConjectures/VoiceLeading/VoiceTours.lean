module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF

/-!
# Voice-leading tours: every chord once, one voice a half step at a time

A **chord** of `k` notes on the `n`-note clock is a set of `k` notes of `ZMod n`
(`Chord n k`; voices do not double). A **move** takes one note `x` of the chord to `x + 1` or
`x - 1`, onto a note not already in it (`MoveRel`). The graph of chords and moves is `voiceGraph n k`:
the `k`-token graph `F_k(C_n)` of the cycle of `n` vertices, a name from R. Fabila-Monroy,
D. Flores-Peñaloza, C. Huemer, F. Hurtado, J. Urrutia, D. R. Wood, "Token graphs", *Graphs
Combin.* 28 (2012) 365–380, §1. A **tour** plays every chord once (a Hamiltonian path,
`HasTour`); a **closed tour** comes back to its first chord (a Hamiltonian cycle,
`HasClosedTour`).

The question is solved by T. C. Enns, "Hamiltonian circuits and paths in subset graphs with
circular adjacency", *Discrete Math.* 122 (1993) 153–165: Thm 1 p. 154 (closed tours), Thm 2
p. 164 (tours), Lemma 1 p. 154 (the case `n`, `k` both even, by the parity imbalance;
`notes/problems/voice-leading-tours.md`). The statements are recorded below as definitions of
propositions (`EnnsTours`, `EnnsClosedTours`), proved in full in
`MusicConjectures.VoiceToursFour` (`ennsTours`, `ennsClosedTours`): their "only if" halves are
proved (here and in `MusicConjectures.VoiceToursEnns`), their "if" halves for one or two voices
and their complements (`VoiceToursEnns`), for every note clock of at most 9 notes
(`MusicConjectures.VoiceToursSmall`) and for every even note clock
(`MusicConjectures.VoiceToursInduction`); on odd note clocks both come down to closed tours of
the four-note chords (`ennsClosedTours_iff_four`, `ennsTours_of_four`), Enns's Lemma 6, built
in `VoiceToursFour` (`hasClosedTour_four_add_two`).

What is proved here is the **parity half**, for every note clock:

* `neg_one_pow_adj`: when `n` is even, the sign `(-1) ^ (sum of the notes as numbers in [0, n))`
  changes at every move (the sum changes by `1` or by `n - 1`); so the graph is bipartite.
* `sum_eq_zero_or_of_isHamiltonian`: on any graph with such a sign, the signs along a Hamiltonian
  path add up to `0` or to the sign of its first vertex: the two sides differ by at most one.
* `sum_sign_two_mul`, `sum_sign_two_mul_add_one`: on `2m` notes the sides of the `2j`-note chords
  differ by `C(m, j)` (with the sign `(-1) ^ j`), those of the `(2j+1)`-note chords not at all.
  The count goes through the recurrence `signedCount_succ_succ`, by Pascal's rule on subsets of
  `{0, …, n - 1}`. It is the Gaussian binomial `[n choose k]` at `q = -1` (the `q = -1`
  evaluation is classical); the number `C(n/2, k/2)` is also in Enns's Lemma 1 (p. 154), as the
  bound `C(n/2, k/2) - 1` on the extra steps of any list of the chords. The proof here is ours.
* **`no_tour_of_even`**: when `n` and `k` are both even and `2 ≤ k ≤ n - 2`, there is no tour.
  This is Enns's Lemma 1 (p. 154); the proof is ours. `HasTour.not_even` says it as the "only if"
  of Enns's Thm 2.

On 12 notes the four-note chords split 255 / 240 (the imbalance `C(6, 2) = 15`), so the 495
four-note chords have no tour; likewise for 2, 6, 8 and 10 notes.

The other direction on one case, a closed tour of the 220 three-note chords on 12 notes checked
by the kernel, is in `MusicConjectures.VoiceToursTwelve` (and the 792 five-note chords in
`MusicConjectures.VoiceToursTwelveFive`), through `hasClosedTour_of_list` here.
-/

@[expose] public section

namespace VoiceTours

open Finset

/-! ### Chords and moves -/

/-- A chord of `k` distinct notes on the `n`-note clock. -/
abbrev Chord (n k : ℕ) := {s : Finset (ZMod n) // s.card = k}

/-- **One voice moves a half step**: a note `x` of `s` goes to `x + 1` or to `x - 1`, which was
not in `s`, giving `t`. -/
def MoveRel {n : ℕ} (s t : Finset (ZMod n)) : Prop :=
  ∃ x ∈ s, (x + 1 ∉ s ∧ t = insert (x + 1) (s.erase x)) ∨
    (x - 1 ∉ s ∧ t = insert (x - 1) (s.erase x))

instance {n : ℕ} (s t : Finset (ZMod n)) : Decidable (MoveRel s t) := by
  unfold MoveRel; infer_instance

/-- **The voice-leading graph** of the `k`-note chords on `n` notes: the `k`-token graph of the
cycle `C_n` (Fabila-Monroy et al., "Token graphs", 2012), the graph of Enns (1993). A move read
backwards is a move, so `fromRel` only adds the reverse direction that is already there. -/
def voiceGraph (n k : ℕ) : SimpleGraph (Chord n k) :=
  SimpleGraph.fromRel fun s t => MoveRel s.1 t.1

instance (n k : ℕ) : DecidableRel (voiceGraph n k).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∨ _)))

/-- A **tour**: every chord once, each step a move (a Hamiltonian path). -/
def HasTour (n k : ℕ) : Prop :=
  ∃ a b, ∃ p : (voiceGraph n k).Walk a b, p.IsHamiltonian

/-- A **closed tour**: a tour that comes back to its first chord (a Hamiltonian cycle). -/
def HasClosedTour (n k : ℕ) : Prop :=
  ∃ a, ∃ p : (voiceGraph n k).Walk a a, p.IsHamiltonianCycle

/-! ### Enns's theorems, as statements (proved in `VoiceToursFour`) -/

/-- **Enns, Thm 2 p. 164** (the Lean wording ours; proved, `ennsTours`): for `1 ≤ k ≤ n - 1`, the
`k`-note chords on `n` notes have a tour iff `n` and `k` are not both even. The "only if" is
`HasTour.not_even`; the "if" is proved for `k ≤ 2` or `k ≥ n - 2` (`ennsTours_of_small`,
`VoiceToursEnns`), for `n ≤ 9` (`ennsTours_of_le_nine`, `VoiceToursSmall`) and for every even
`n` (`hasTour_of_even`, `VoiceToursInduction`); for odd `n` it follows from closed tours of the
four-note chords on odd note clocks of 11 notes or more (`ennsTours_of_four`), proved in
`VoiceToursFour`. -/
def EnnsTours : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n → (HasTour n k ↔ ¬ (Even n ∧ Even k))

/-- **Enns, Thm 1 p. 154** (the Lean wording ours; proved, `ennsClosedTours`): for `1 ≤ k ≤ n - 1` and
`n ≥ 3`, a closed tour exists iff `n` and `k` are not both even, and not `n ≥ 7` with `k = 2` or
`k = n - 2`. The "only if" is `HasClosedTour.conditions` (`VoiceToursEnns`); the "if" is proved
for `k = 1` and `k = n - 1` (`hasClosedTour_one`, `hasClosedTour_sub_one`), for `k = 2`
(`hasClosedTour_two_iff`), for `n ≤ 9` (`ennsClosedTours_of_le_nine`, `VoiceToursSmall`) and for
every even `n` (`hasClosedTour_of_even`, `VoiceToursInduction`); the whole statement is
equivalent to closed tours of the four-note chords on odd note clocks of 11 notes or more
(`ennsClosedTours_iff_four`), proved in `VoiceToursFour`. -/
def EnnsClosedTours : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 1 ≤ n → 3 ≤ n →
    (HasClosedTour n k ↔ ¬ (Even n ∧ Even k) ∧ ¬ (7 ≤ n ∧ (k = 2 ∨ k + 2 = n)))

/-! ### A sign that changes along every edge -/

section Bipartite

variable {V : Type*} {G : SimpleGraph V}

/-- Along a walk on which the sign `g` changes at every step, the signs add up to `0` or to the
sign of the first vertex. -/
theorem sum_support_eq_zero_or (g : V → ℤ) (hg : ∀ u v, G.Adj u v → g v = -g u) :
    ∀ {a b : V} (p : G.Walk a b), (p.support.map g).sum = 0 ∨ (p.support.map g).sum = g a
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    rw [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons]
    rcases sum_support_eq_zero_or g hg p with h1 | h1
    · right; rw [h1, add_zero]
    · left; rw [h1, hg _ _ h, add_neg_cancel]

/-- **A bipartite graph with a Hamiltonian path has sides differing by at most one**: if the sign
`g` changes along every edge, its sum over all vertices is `0` or the sign of the path's first
vertex. -/
theorem sum_eq_zero_or_of_isHamiltonian [Fintype V] [DecidableEq V] (g : V → ℤ)
    (hg : ∀ u v, G.Adj u v → g v = -g u) {a b : V} (p : G.Walk a b) (hp : p.IsHamiltonian) :
    ∑ v, g v = 0 ∨ ∑ v, g v = g a := by
  have : ∑ v, g v = (p.support.map g).sum := by
    rw [← List.sum_toFinset g hp.isPath.support_nodup, hp.toFinset_support]
  rw [this]
  exact sum_support_eq_zero_or g hg p

end Bipartite

/-! ### A closed tour from a printed list -/

/-- **A closed tour is a Hamiltonian cycle of the voice-leading graph**: `HasClosedTour n k` is
Mathlib's `SimpleGraph.IsHamiltonian` of `voiceGraph n k`, as soon as there is more than one chord
(Mathlib counts a one-vertex graph as Hamiltonian, `HasClosedTour` does not ask for it). -/
theorem hasClosedTour_iff_isHamiltonian {n k : ℕ} [NeZero n]
    (h : Fintype.card (Chord n k) ≠ 1) : HasClosedTour n k ↔ (voiceGraph n k).IsHamiltonian :=
  ⟨fun hc _ => hc, fun hG => hG h⟩

/-- A list of all the vertices, each once, consecutive ones adjacent, is a Hamiltonian walk
(Mathlib's `SimpleGraph.Walk.ofSupport`). -/
theorem _root_.SimpleGraph.Walk.isHamiltonian_ofSupport {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {l : List V} (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj) (hmem : ∀ v, v ∈ l) :
    (SimpleGraph.Walk.ofSupport l hne hch).IsHamiltonian := by
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support, SimpleGraph.Walk.isPath_def,
    SimpleGraph.Walk.support_ofSupport]
  exact ⟨hnd, hmem⟩

/-- Such a list, at least 3 long and with its last vertex adjacent to its first, makes the graph
Hamiltonian. -/
theorem _root_.SimpleGraph.isHamiltonian_of_cyclic_chain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : List V} (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : ∀ v, v ∈ l) (h3 : 3 ≤ l.length) (hla : G.Adj (l.getLast hne) (l.head hne)) :
    G.IsHamiltonian := by
  let p := SimpleGraph.Walk.ofSupport l hne hch
  let c : G.Walk (l.getLast hne) (l.getLast hne) := SimpleGraph.Walk.cons hla p
  have htail : c.tail = p.copy (by simp [c]) rfl := by simp [c]
  have hc : c.IsHamiltonianCycle := by
    refine ⟨SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [htail, SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
      exact hnd
    · have := congrArg List.length (SimpleGraph.Walk.support_ofSupport hne hch)
      simp only [SimpleGraph.Walk.length_support] at this
      show 3 ≤ (SimpleGraph.Walk.ofSupport l hne hch).length + 1
      omega
    · rw [htail, SimpleGraph.Walk.isHamiltonian_copy]
      exact SimpleGraph.Walk.isHamiltonian_ofSupport hne hnd hch hmem
  exact hc.isHamiltonian

/-- **A closed tour from a printed list**: a list of the chords, each once, as many as there are
chords (at least 3), consecutive ones joined by a move and the last joined to the first. The list
becomes a cycle through `SimpleGraph.isHamiltonian_of_cyclic_chain`, on Mathlib's
`SimpleGraph.Walk.ofSupport` (a lemma of PaperLib v4.36.0, `HypercubeGray.lean`, AI-written and
agent-reviewed, rewritten here since PaperLib dropped it). Every hypothesis can
be checked by `decide` on a concrete list. -/
theorem hasClosedTour_of_list {n k : ℕ} [NeZero n] (l : List (Chord n k)) (hne : l ≠ [])
    (hnd : l.Nodup) (hlen : l.length = Fintype.card (Chord n k)) (h3 : 3 ≤ l.length)
    (hch : l.IsChain (voiceGraph n k).Adj)
    (hla : (voiceGraph n k).Adj (l.getLast hne) (l.head hne)) : HasClosedTour n k := by
  have hmem : ∀ v, v ∈ l := by
    have : l.toFinset = Finset.univ := Finset.eq_univ_of_card _
      (by rw [List.toFinset_card_of_nodup hnd, hlen])
    intro v
    rw [← List.mem_toFinset, this]
    exact Finset.mem_univ v
  exact (hasClosedTour_iff_isHamiltonian (by omega)).2
    (SimpleGraph.isHamiltonian_of_cyclic_chain hne hnd hch hmem h3 hla)


/-! ### The parity of a chord -/

/-- The sum of the notes of a chord, each read as a number in `[0, n)`. -/
def sumVal {n : ℕ} (s : Finset (ZMod n)) : ℕ :=
  ∑ x ∈ s, x.val

/-- The side of a chord: `(-1) ^ sumVal`. -/
def sign {n k : ℕ} (c : Chord n k) : ℤ :=
  (-1) ^ sumVal c.1

/-- On an even note clock, a note and the next one add up to an odd number: `2a + 1`, or `n - 1` at
the wrap-around. -/
theorem odd_val_add_one_add_val {n : ℕ} [NeZero n] (hn : Even n) (a : ZMod n) :
    Odd ((a + 1).val + a.val) := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 1 ≤ m := by
    have := NeZero.ne (m + m); omega
  have h1 : (1 : ZMod (m + m)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have ha := ZMod.val_lt a
  rw [ZMod.val_add, h1]
  rcases Nat.lt_or_ge (a.val + 1) (m + m) with h | h
  · rw [Nat.mod_eq_of_lt h]; exact ⟨a.val, by omega⟩
  · rw [show a.val + 1 = m + m by omega, Nat.mod_self]; exact ⟨m - 1, by omega⟩

theorem neg_one_pow_of_add {A B a b : ℕ} (h : A + a = B + b) (ho : Odd (a + b)) :
    (-1 : ℤ) ^ A = -(-1) ^ B := by
  obtain ⟨r, hr⟩ := ho
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := B)]
  rcases Nat.mod_two_eq_zero_or_one A with hA | hA <;>
    rcases Nat.mod_two_eq_zero_or_one B with hB | hB
  · omega
  · rw [hA, hB]; norm_num
  · rw [hA, hB]; norm_num
  · omega

/-- Moving `x` to `y`: the sum of the notes loses `x` and gains `y`. -/
theorem sumVal_move {n : ℕ} {s : Finset (ZMod n)} {x y : ZMod n} (hx : x ∈ s) (hy : y ∉ s) :
    sumVal (insert y (s.erase x)) + x.val = sumVal s + y.val := by
  unfold sumVal
  rw [sum_insert (fun h => hy (mem_of_mem_erase h)), ← sum_erase_add s _ hx]
  ring

/-- **Every move changes the side** when `n` is even. -/
theorem neg_one_pow_move {n : ℕ} [NeZero n] (hn : Even n) {s t : Finset (ZMod n)}
    (h : MoveRel s t) : (-1 : ℤ) ^ sumVal t = -(-1) ^ sumVal s := by
  obtain ⟨x, hx, ⟨hy, rfl⟩ | ⟨hy, rfl⟩⟩ := h
  · refine neg_one_pow_of_add (sumVal_move hx hy) ?_
    rw [add_comm]; exact odd_val_add_one_add_val hn x
  · refine neg_one_pow_of_add (sumVal_move hx hy) ?_
    have := odd_val_add_one_add_val hn (x - 1)
    rwa [sub_add_cancel] at this

theorem neg_one_pow_adj {n k : ℕ} [NeZero n] (hn : Even n) (c d : Chord n k)
    (h : (voiceGraph n k).Adj c d) : sign d = -sign c := by
  obtain ⟨-, h | h⟩ := h
  · exact neg_one_pow_move hn h
  · unfold sign; rw [neg_one_pow_move hn h, neg_neg]

/-! ### Counting the two sides -/

/-- The signed count of the `k`-subsets of `{0, …, n - 1}`, each counted with the sign of the
parity of its sum. -/
def signedCount (n k : ℕ) : ℤ :=
  ∑ s ∈ powersetCard k (range n), (-1) ^ (∑ x ∈ s, x)

theorem signedCount_zero_right (n : ℕ) : signedCount n 0 = 1 := by
  simp [signedCount]

theorem signedCount_zero_succ (k : ℕ) : signedCount 0 (k + 1) = 0 := by
  rw [signedCount, powersetCard_eq_empty.2 (by simp), sum_empty]

/-- **Pascal's rule, signed**: a `(k+1)`-subset of `{0, …, n}` leaves out `n`, or is a `k`-subset
of `{0, …, n - 1}` with `n` added. -/
theorem signedCount_succ_succ (n k : ℕ) :
    signedCount (n + 1) (k + 1) = signedCount n (k + 1) + (-1) ^ n * signedCount n k := by
  unfold signedCount
  have hdisj : Disjoint (powersetCard (k + 1) (range n))
      ((powersetCard k (range n)).image (insert n)) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, -, rfl⟩ := mem_image.1 ht'
    exact notMem_range_self ((mem_powersetCard.1 ht).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (insert n) (powersetCard k (range n) : Set (Finset ℕ)) :=
    insert_erase_invOn.2.injOn.mono fun t ht =>
      notMem_mono (mem_powersetCard.1 ht).1 notMem_range_self
  rw [range_add_one, powersetCard_succ_insert notMem_range_self, sum_union hdisj,
    sum_image hinj, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [sum_insert (notMem_mono (mem_powersetCard.1 ht).1 notMem_range_self), pow_add]

theorem signedCount_even_succ (m k : ℕ) :
    signedCount (2 * m + 1) (k + 1) = signedCount (2 * m) (k + 1) + signedCount (2 * m) k := by
  rw [signedCount_succ_succ, (even_two_mul m).neg_one_pow, one_mul]

theorem signedCount_odd_succ (m k : ℕ) :
    signedCount (2 * m + 2) (k + 1) =
      signedCount (2 * m + 1) (k + 1) - signedCount (2 * m + 1) k := by
  rw [signedCount_succ_succ, (odd_two_mul_add_one m).neg_one_pow, neg_one_mul, sub_eq_add_neg]

theorem signedCount_step_one (m : ℕ) : signedCount (2 * m + 2) 1 = signedCount (2 * m) 1 := by
  rw [signedCount_odd_succ, signedCount_even_succ, signedCount_zero_right,
    signedCount_zero_right]
  ring

theorem signedCount_step (m k : ℕ) :
    signedCount (2 * m + 2) (k + 2) = signedCount (2 * m) (k + 2) - signedCount (2 * m) k := by
  rw [signedCount_odd_succ, signedCount_even_succ, signedCount_even_succ]
  ring

/-- **The imbalance on an even note clock**: `(-1) ^ j * C(m, j)` for `2j` notes out of `2m`, and `0`
for `2j + 1` notes (the Gaussian binomial at `q = -1`; our proof). -/
theorem signedCount_two_mul (m : ℕ) :
    ∀ j, signedCount (2 * m) (2 * j) = (-1) ^ j * m.choose j ∧
      signedCount (2 * m) (2 * j + 1) = 0 := by
  induction m with
  | zero =>
    intro j
    rcases j with _ | j
    · simp [signedCount_zero_right, signedCount_zero_succ]
    · simp [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, signedCount_zero_succ]
  | succ m ih =>
    intro j
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    rcases j with _ | j
    · simp only [mul_zero, signedCount_zero_right, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, zero_add, true_and]
      rw [signedCount_step_one]
      simpa using (ih 0).2
    · obtain ⟨h1, h2⟩ := ih j
      obtain ⟨h3, h4⟩ := ih (j + 1)
      rw [show 2 * (j + 1) = 2 * j + 2 by ring] at h3 h4 ⊢
      rw [show 2 * j + 2 + 1 = (2 * j + 1) + 2 by ring] at h4 ⊢
      rw [signedCount_step, signedCount_step, h1, h2, h3, h4, Nat.choose_succ_succ]
      push_cast
      constructor <;> first | ring | simp

/-- The sum of the signs of the chords is the signed count of subsets of `{0, …, n - 1}`. -/
theorem sum_sign_eq (n k : ℕ) [NeZero n] :
    ∑ c : Chord n k, sign c = signedCount n k := by
  let e : ZMod n ↪ ℕ := ⟨ZMod.val, ZMod.val_injective n⟩
  have hu : (univ : Finset (ZMod n)).map e = range n := by
    ext m
    simp only [mem_map, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨a, rfl⟩; exact ZMod.val_lt a
    · intro h; exact ⟨(m : ZMod n), ZMod.val_cast_of_lt h⟩
  unfold sign signedCount
  rw [← sum_subtype (powersetCard k univ) (fun s => mem_powersetCard_univ)
    (fun s => (-1 : ℤ) ^ sumVal s), ← hu, powersetCard_map, sum_map]
  refine sum_congr rfl fun s _ => ?_
  simp [sumVal, e]

/-- **The sides of the even chords on an even note clock differ by `C(m, j)`**: on `2m` notes, the
signs of the `2j`-note chords add up to `(-1) ^ j * C(m, j)`. -/
theorem sum_sign_two_mul (m j : ℕ) [NeZero (2 * m)] :
    ∑ c : Chord (2 * m) (2 * j), sign c = (-1) ^ j * m.choose j := by
  rw [sum_sign_eq, (signedCount_two_mul m j).1]

/-- On `2m` notes the two sides of the `(2j+1)`-note chords have the same size. -/
theorem sum_sign_two_mul_add_one (m j : ℕ) [NeZero (2 * m)] :
    ∑ c : Chord (2 * m) (2 * j + 1), sign c = 0 := by
  rw [sum_sign_eq, (signedCount_two_mul m j).2]

/-- The sum of the signs is the size of the even side minus the size of the odd side. -/
theorem sum_sign_eq_card_sub (n k : ℕ) [NeZero n] :
    ∑ c : Chord n k, sign c =
      (#{c : Chord n k | Even (sumVal c.1)} : ℤ) - #{c : Chord n k | Odd (sumVal c.1)} := by
  have : ∀ c : Chord n k, sign c = if Even (sumVal c.1) then 1 else -1 := by
    intro c
    split_ifs with h
    · exact h.neg_one_pow
    · exact (Nat.not_even_iff_odd.mp h).neg_one_pow
  simp_rw [this, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg, mul_one,
    Nat.not_even_iff_odd]
  ring

/-! ### No tour when `n` and `k` are both even -/

theorem two_le_choose {m j : ℕ} (h1 : 1 ≤ j) (h2 : j + 1 ≤ m) : 2 ≤ m.choose j := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have := Nat.choose_pos (show j' ≤ m' by omega)
  have := Nat.choose_pos (show j' + 1 ≤ m' by omega)
  omega

/-- **No tour of the even chords on an even note clock** (Enns 1993, Lemma 1 p. 154; our proof): when
`n` and `k` are both even and `2 ≤ k ≤ n - 2`, the `k`-note chords on `n` notes cannot all be
played once each, one voice moving a half step at a time. -/
theorem no_tour_of_even (n k : ℕ) (hn : Even n) (hk : Even k) (h2 : 2 ≤ k) (h3 : k ≤ n - 2) :
    ¬ ∃ a b, ∃ p : (voiceGraph n k).Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  obtain ⟨m, hm⟩ := hn
  obtain ⟨j, hj⟩ := hk
  have hc : 2 ≤ m.choose j := two_le_choose (by omega) (by omega)
  have hm' : n = 2 * m := by omega
  have hj' : k = 2 * j := by omega
  subst hm' hj'
  have : NeZero (2 * m) := ⟨by omega⟩
  have hs := sum_eq_zero_or_of_isHamiltonian sign (neg_one_pow_adj (even_two_mul m)) p hp
  rw [sum_sign_two_mul] at hs
  unfold sign at hs
  rcases neg_one_pow_eq_or ℤ j with h | h <;>
    rcases neg_one_pow_eq_or ℤ (sumVal a.1) with h' | h' <;>
    rw [h, h'] at hs <;> omega

/-- The "only if" of Enns's Thm 2 (p. 164): a tour of the `k`-note chords on `n` notes, with
`1 ≤ k ≤ n - 1`, needs `n` or `k` odd. -/
theorem HasTour.not_even {n k : ℕ} (h : HasTour n k) (h1 : 1 ≤ k) (h2 : k + 1 ≤ n) :
    ¬ (Even n ∧ Even k) := by
  rintro ⟨hn, hk⟩
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨j, rfl⟩ := hk
  exact no_tour_of_even _ _ ⟨m, rfl⟩ ⟨j, rfl⟩ (by omega) (by omega) h

end VoiceTours
