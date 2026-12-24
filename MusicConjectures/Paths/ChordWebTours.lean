module

public import KnownResults.Combinatorics.Graph.CyclicHaarAll
public import KnownResults.Combinatorics.Graph.CyclicHaarHamiltonian
public import MusicConjectures.Paths.MoveGraph

/-!
# Tours of the web of a chord

Take a chord `S` on a note clock of `n` notes (the notes of an equal division of the octave,
numbered round a circle: `ZMod n`). Its **web** joins each of its `n` transpositions to the notes it
holds: the chord moved up by `r`, `(r, false)`, is joined to the note `r + s`, `(r + s, true)`, for
each `s ∈ S`. It is the graph of moves `FairMoves.graph S` of `MoveGraph` (for three notes, the triad
graph of `FairClock`, by `FairClock.triad_eq`), and the cyclic Haar graph of `S` (`webIsoCyclicHaar`).

A **tour** of the web goes through every transposition and every note once and comes back to its
start: each chord is reached by a note it shares with the chord before, and no note is used twice.

* **`web_isHamiltonian`**: if `n` has at most three distinct prime factors and the web is connected,
  it has a tour. `web_isHamiltonian_of_lt`: so on every note clock of fewer than 210 notes;
  `web_isHamiltonian_twelve`, `web_isHamiltonian_twentyFour`.
* **`web_isHamiltonian_of_connected`**: every connected web has a tour, on any number of notes.
* `isTour_seventh`: a tour for the dominant seventh chord `{0, 4, 7, 10}` on 12 notes, and
  `isTour_neutralSeventh`: one for `{0, 7, 14, 20}` on 24 notes (a neutral third, a fifth and a
  minor seventh). Both repeat a pattern of four chords and use every interval of the chord; found by
  `scripts/web_tours.py` and checked here by the kernel.

**Sources.** The theorem is Proposition 5.1, p. 17 of S. Bonvicini, T. Pisanski and A. Žitnik, "All
generalized rose window graphs are hamiltonian",
[arXiv:2504.16205](https://arxiv.org/abs/2504.16205) (v3), formalized in
`KnownResults/Combinatorics/Graph/CyclicHaarHamiltonian.lean` from B. Alspach and C.-Q. Zhang, Ars
Combin. 28 (1989), Theorem 3.1, p. 105; for even `n` it also follows from B. Alspach, C. C. Chen and
M. Dean, Ars Math. Contemp. 3 (2010), Theorem 1.8, p. 31. It is a case of their Conjecture 1, p. 2
(`notes/problems/arxiv-2504.16205.md`). With no condition on `n` it follows J. Chen, J. Ou, Y.-L. Qin,
B. Xia and K. Yuan, preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3), Theorem 4.2,
pp. 17–18, formalized in `KnownResults/Combinatorics/Graph/CyclicHaarAll.lean`. Ours (no source): reading it on chords, and the two tours.
-/

@[expose] public section

namespace ChordWeb

open SimpleGraph

variable {n : ℕ}

section

variable [NeZero n]

/-- The web of a chord is its cyclic Haar graph: the transpositions are the first copy of the note
clock, the notes the second. -/
def webIsoCyclicHaar (S : Finset (ZMod n)) :
    FairMoves.graph S ≃g cyclicHaar (S : Set (ZMod n)) where
  toFun
    | (r, false) => .inl r
    | (r, true) => .inr r
  invFun
    | .inl r => (r, false)
    | .inr r => (r, true)
  left_inv := by rintro ⟨r, _ | _⟩ <;> rfl
  right_inv := by rintro (r | r) <;> rfl
  map_rel_iff' := by
    rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ <;>
      simp [FairMoves.graph, fromRel_adj, FairMoves.rel, cyclicHaar]

/-- **The connected web of a chord has a tour, on a note clock whose number of notes has at most
three distinct prime factors.** -/
theorem web_isHamiltonian (hn : 2 ≤ n) (hcard : n.primeFactors.card ≤ 3) {S : Finset (ZMod n)}
    (hconn : (FairMoves.graph S).Connected) : (FairMoves.graph S).IsHamiltonian := by
  have e := webIsoCyclicHaar S
  obtain ⟨u, w, hw⟩ := isHamiltonian_cyclicHaar hn hcard (e.connected_iff.1 hconn)
    (by rw [Fintype.card_sum, ZMod.card]; omega)
  exact (hw.map (f := e.symm.toHom) e.symm.bijective).isHamiltonian

/-- **On fewer than 210 notes, every connected web has a tour.** -/
theorem web_isHamiltonian_of_lt (hn : 2 ≤ n) (h210 : n < 210) {S : Finset (ZMod n)}
    (hconn : (FairMoves.graph S).Connected) : (FairMoves.graph S).IsHamiltonian :=
  web_isHamiltonian hn (Nat.card_primeFactors_le_three_of_lt n h210) hconn

/-- **Every connected web of chords has a tour**, on any number of notes. -/
theorem web_isHamiltonian_of_connected (hn : 2 ≤ n) {S : Finset (ZMod n)}
    (hconn : (FairMoves.graph S).Connected) : (FairMoves.graph S).IsHamiltonian := by
  have e := webIsoCyclicHaar S
  obtain ⟨u, w, hw⟩ := isHamiltonian_cyclicHaar_of_connected hn (e.connected_iff.1 hconn)
    (by rw [Fintype.card_sum, ZMod.card]; omega)
  exact (hw.map (f := e.symm.toHom) e.symm.bijective).isHamiltonian

end

/-- On 12 notes, every connected web has a tour. -/
theorem web_isHamiltonian_twelve {S : Finset (ZMod 12)}
    (hconn : (FairMoves.graph S).Connected) : (FairMoves.graph S).IsHamiltonian :=
  web_isHamiltonian_of_lt (by norm_num) (by norm_num) hconn

/-- On 24 notes (quarter tones), every connected web has a tour. -/
theorem web_isHamiltonian_twentyFour {S : Finset (ZMod 24)}
    (hconn : (FairMoves.graph S).Connected) : (FairMoves.graph S).IsHamiltonian :=
  web_isHamiltonian_of_lt (by norm_num) (by norm_num) hconn

/-! ### Two tours written out -/

instance (S : Finset (ZMod n)) : DecidableRel (FairMoves.graph S).Adj := by
  unfold FairMoves.graph FairMoves.rel
  infer_instance

/-- A **tour** of the web of `S`, as a list: every transposition and every note once, each joined to
the next and the last to the first. -/
def IsTour (S : Finset (ZMod n)) (L : List (ZMod n × Bool)) : Prop :=
  L.Nodup ∧ L.length = 2 * n ∧ ∀ p ∈ L.zip (L.rotate 1), (FairMoves.graph S).Adj p.1 p.2

instance (S : Finset (ZMod n)) (L : List (ZMod n × Bool)) : Decidable (IsTour S L) := by
  unfold IsTour
  infer_instance

/-- A web with a tour is Hamiltonian. -/
theorem IsTour.isHamiltonian [NeZero n] (hn : 2 ≤ n) {S : Finset (ZMod n)}
    {L : List (ZMod n × Bool)} (h : IsTour S L) : (FairMoves.graph S).IsHamiltonian :=
  DihedralHamiltonian.isHamiltonian_of_cyclicList L h.1
    (by simp [h.2.1, ZMod.card, mul_comm]) (by rw [h.2.1]; omega) h.2.2

/-- A tour for the dominant seventh chord: chord, shared note, chord, shared note, … The chords'
roots are 0 5 11 2 4 9 3 6 8 1 7 10. -/
def seventhTour : List (ZMod 12 × Bool) :=
  [(0, false), (0, true), (5, false), (3, true), (11, false), (9, true), (2, false), (2, true),
    (4, false), (4, true), (9, false), (7, true), (3, false), (1, true), (6, false), (6, true),
    (8, false), (8, true), (1, false), (11, true), (7, false), (5, true), (10, false), (10, true)]

/-- A tour for the neutral seventh chord `{0, 7, 14, 20}` on 24 notes. -/
def neutralSeventhTour : List (ZMod 24 × Bool) :=
  [(0, false), (0, true), (17, false), (7, true), (11, false), (1, true), (18, false), (18, true),
    (4, false), (4, true), (21, false), (11, true), (15, false), (5, true), (22, false),
    (22, true), (8, false), (8, true), (1, false), (15, true), (19, false), (9, true), (2, false),
    (2, true), (12, false), (12, true), (5, false), (19, true), (23, false), (13, true),
    (6, false), (6, true), (16, false), (16, true), (9, false), (23, true), (3, false),
    (17, true), (10, false), (10, true), (20, false), (20, true), (13, false), (3, true),
    (7, false), (21, true), (14, false), (14, true)]

theorem isTour_seventh : IsTour {0, 4, 7, 10} seventhTour := by
  decide +kernel

theorem isTour_neutralSeventh : IsTour {0, 7, 14, 20} neutralSeventhTour := by
  decide +kernel

end ChordWeb
