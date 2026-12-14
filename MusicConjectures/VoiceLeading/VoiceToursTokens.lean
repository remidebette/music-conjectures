module

public import MusicConjectures.VoiceLeading.VoiceTours
public import PaperLib.Combinatorics.SimpleGraph.TokenGraph

/-!
# The voice-leading graph is PaperLib's token graph of the note clock

`voiceGraph n k` (`MusicConjectures.VoiceTours`) was defined by its moves: one note of the chord
goes a half step up or down, onto a note not in the chord. That is the `k`-token graph `F_k(C_n)`
of the cycle `C_n` (R. Fabila-Monroy, D. Flores-Peñaloza, C. Huemer, F. Hurtado, J. Urrutia,
D. R. Wood, "Token graphs", *Graphs Combin.* 28 (2012) 365–380, §1;
see `VoiceTours`). Here the two are shown equal (`voiceGraph_eq_tokenGraph`), with the token graph
taken from Google DeepMind's PaperLib (`SimpleGraph.tokenGraph`, module
`PaperLib.Combinatorics.SimpleGraph.TokenGraph`, google-deepmind/formal-papers v4.36.0;
AI-written, reviewed only by agents: its statements were read for this file; the proofs here
rely on `tokenGraph_adj_iff_exists_insert_erase`, `tokenGraphIso` and `tokenGraphComplIso`).

`voiceGraph` keeps its own definition, because the kernel-checked closed tour of
`MusicConjectures.VoiceToursTwelve` decides adjacency through `MoveRel`. What PaperLib proves
about token graphs (isomorphisms from those of the base graph, the complement, two-token graphs)
now applies to the voice-leading graph through this equality. Two uses:
`voiceGraphIsoOfClock`, every symmetry of the note clock moves chords to chords along moves; and
**`hasTour_compl_iff`, `hasClosedTour_compl_iff`**: the `k`-note chords have a tour (a closed
tour) exactly when the `(n - k)`-note chords do, by taking each chord's complement (the notes
left out move the other way), through `tokenGraphComplIso` and Mathlib's
`Walk.isHamiltonian_map` and `Walk.IsHamiltonianCycle.map`. Enns's theorems (`EnnsTours`,
`EnnsClosedTours`) are symmetric in `k` and `n - k` accordingly.
-/

@[expose] public section

namespace MusicConjectures.VoiceTours

open Finset

/-- **The note clock** of `n` notes: each note joined to the next one, a half step up. For `n ≥ 3`
it is the cycle `C_n`; on 2 notes a single edge; on 1 note no edge. -/
def clock (n : ℕ) : SimpleGraph (ZMod n) :=
  SimpleGraph.fromRel fun x y => y = x + 1

theorem clock_adj {n : ℕ} {x y : ZMod n} :
    (clock n).Adj x y ↔ x ≠ y ∧ (y = x + 1 ∨ x = y + 1) := by
  simp only [clock, SimpleGraph.fromRel_adj]

/-- **The voice-leading graph is the token graph of the note clock**: two `k`-note chords differ by
one voice moving a half step exactly when one token slides along an edge of the note clock. -/
theorem voiceGraph_eq_tokenGraph (n k : ℕ) : voiceGraph n k = (clock n).tokenGraph k := by
  ext s t
  rw [SimpleGraph.tokenGraph_adj_iff_exists_insert_erase]
  simp only [voiceGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · obtain ⟨x, hx, ⟨hx1, ht⟩ | ⟨hx1, ht⟩⟩ := h
      · exact ⟨x, x + 1, clock_adj.2 ⟨fun h => hx1 (h ▸ hx), Or.inl rfl⟩, hx, hx1, ht⟩
      · exact ⟨x, x - 1, clock_adj.2 ⟨fun h => hx1 (h ▸ hx), Or.inr (sub_add_cancel x 1).symm⟩,
          hx, hx1, ht⟩
    · -- `t` to `s` is a move of `x` to `y`: read backwards, `y` goes back to `x`.
      obtain ⟨x, hx, ⟨hx1, hs⟩ | ⟨hx1, hs⟩⟩ := h
      · have hne : x ≠ x + 1 := fun h => hx1 (by rwa [← h])
        have hxs : x ∉ s.1 := by
          rw [hs]; exact fun h => (mem_insert.1 h).elim hne fun h' => (mem_erase.1 h').1 rfl
        refine ⟨x + 1, x, clock_adj.2 ⟨fun h => hxs (h ▸ ?_), Or.inr rfl⟩, ?_, hxs, ?_⟩
        · rw [hs]; exact mem_insert_self _ _
        · rw [hs]; exact mem_insert_self _ _
        · rw [hs, erase_insert (fun h => hx1 (mem_of_mem_erase h)), insert_erase hx]
      · have hne : x ≠ x - 1 := fun h => hx1 (by rwa [← h])
        have hxs : x ∉ s.1 := by
          rw [hs]; exact fun h => (mem_insert.1 h).elim hne fun h' => (mem_erase.1 h').1 rfl
        refine ⟨x - 1, x, clock_adj.2 ⟨fun h => hxs (h ▸ ?_), Or.inl (sub_add_cancel x 1).symm⟩,
          ?_, hxs, ?_⟩
        · rw [hs]; exact mem_insert_self _ _
        · rw [hs]; exact mem_insert_self _ _
        · rw [hs, erase_insert (fun h => hx1 (mem_of_mem_erase h)), insert_erase hx]
  · rintro ⟨u, v, huv, hu, hv, ht⟩
    obtain ⟨-, hvu | huv'⟩ := clock_adj.1 huv
    · refine ⟨fun h => hv ?_, Or.inl ⟨u, hu, Or.inl ⟨hvu ▸ hv, hvu ▸ ht⟩⟩⟩
      rw [h, ht]; exact mem_insert_self _ _
    · have hvu : v = u - 1 := eq_sub_of_add_eq huv'.symm
      refine ⟨fun h => hv ?_, Or.inl ⟨u, hu, Or.inr ⟨hvu ▸ hv, hvu ▸ ht⟩⟩⟩
      rw [h, ht]; exact mem_insert_self _ _

/-- **Symmetries of the note clock move chords along moves**: an automorphism of the note clock (a
transposition `x ↦ x + a`, or an inversion `x ↦ a - x`) gives one of the voice-leading graph,
from PaperLib's `SimpleGraph.tokenGraphIso`. -/
def voiceGraphIsoOfClock {n : ℕ} (σ : clock n ≃g clock n) (k : ℕ) :
    voiceGraph n k ≃g voiceGraph n k :=
  voiceGraph_eq_tokenGraph n k ▸ SimpleGraph.tokenGraphIso σ k

/-- **A chord and the notes it leaves out**: taking complements is an isomorphism from the
`k`-note chords to the `(n - k)`-note chords, moves to moves (PaperLib's `tokenGraphComplIso`). -/
def voiceGraphComplIso (n k : ℕ) [NeZero n] (hk : k ≤ n) :
    voiceGraph n k ≃g voiceGraph n (n - k) := by
  have e := SimpleGraph.tokenGraphComplIso (clock n) (k := k) (by rw [ZMod.card]; exact hk)
  rw [ZMod.card] at e
  rw [voiceGraph_eq_tokenGraph, voiceGraph_eq_tokenGraph]
  exact e

theorem HasTour.compl {n k : ℕ} [NeZero n] (hk : k ≤ n) (h : HasTour n k) :
    HasTour n (n - k) := by
  obtain ⟨a, b, p, hp⟩ := h
  let f := voiceGraphComplIso n k hk
  exact ⟨f a, f b, p.map f.toHom, (SimpleGraph.Walk.isHamiltonian_map f.bijective).2 hp⟩

theorem HasClosedTour.compl {n k : ℕ} [NeZero n] (hk : k ≤ n) (h : HasClosedTour n k) :
    HasClosedTour n (n - k) := by
  obtain ⟨a, p, hp⟩ := h
  let f := voiceGraphComplIso n k hk
  exact ⟨f a, p.map f.toHom, hp.map f.bijective⟩

/-- **Tours of `k` notes and of `n - k` notes go together.** -/
theorem hasTour_compl_iff {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) :
    HasTour n k ↔ HasTour n (n - k) := by
  have : NeZero n := ⟨hn⟩
  refine ⟨HasTour.compl hk, fun h => ?_⟩
  have := h.compl (Nat.sub_le n k)
  rwa [Nat.sub_sub_self hk] at this

/-- **Closed tours of `k` notes and of `n - k` notes go together.** -/
theorem hasClosedTour_compl_iff {n k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) :
    HasClosedTour n k ↔ HasClosedTour n (n - k) := by
  have : NeZero n := ⟨hn⟩
  refine ⟨HasClosedTour.compl hk, fun h => ?_⟩
  have := h.compl (Nat.sub_le n k)
  rwa [Nat.sub_sub_self hk] at this

end MusicConjectures.VoiceTours
