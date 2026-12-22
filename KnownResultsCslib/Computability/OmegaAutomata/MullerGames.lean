module

public import KnownResultsCslib.Computability.OmegaAutomata.MemoryDeterminacy
public import KnownResults.Computability.OmegaAutomata.LatestAppearance
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Muller games are determined with a memory of at most `(card V)!` elements

**`OmegaAutomata.Arena.exists_determinacy_muller`** (target 2.3 of the Tau Ceti roadmap 3371,
`notes/known/roadmap-3371/`). On a finite arena, let player `0` win a play when the set of vertices
it visits infinitely often belongs to a family `F`, and player `1` otherwise. Then there is a
memory with at most `(card V)!` elements with which, from every vertex, one of the players wins.

The memory is the latest appearance record of the vertices (an ordering of all of them, the most
recently visited first: `(card V)!` orderings); with the priorities of
`OmegaAutomata.parityWins_latestAppearance_iff` the Muller condition becomes a parity condition
on the product of the arena with the memory, and
`OmegaAutomata.Arena.exists_determinacy_memory` (which rests on cslib-frontier's positional determinacy
of parity games) gives the strategies.

## Source

T. Wilke, *ω-Automata*, https://arxiv.org/abs/1609.03062, §4.5 p. 12 (the latest appearance
record), as the roadmap cites it; E. Grädel, *Logic and Games*, lecture notes, RWTH Aachen, summer 2009,
https://www.logic.rwth-aachen.de/files/LS/LS-chapter5.pdf, Theorem 3.40 p. 65 and Corollary 3.41
p. 66 (there the *least* priority decides, here the *largest*). Grädel's bound is `(|C| + 1)!`
for a game coloured by `C`, with a record that also stores a marker; here the colours are the
vertices themselves and the position read in the record is recomputed from the current vertex
rather than stored, so the memory is the `(card V)!` orderings alone. The statement is the roadmap's (Brett Koonce, Apache-2.0); the
proof is ours.
-/

@[expose] public section

open Filter

namespace OmegaAutomata

namespace Arena

universe u

/-- **Target 2.3 of roadmap 3371.** Muller games on a finite arena: for a family `F` of sets of
vertices, where player `0` wins a play when the set of vertices it visits infinitely often belongs
to `F` and player `1` wins otherwise, there is a memory with at most `(card V)!` elements with
which, from every vertex, one of the players wins. -/
theorem exists_determinacy_muller {V : Type u} [Finite V] (G : Arena V) (F : Set (Set V)) :
    ∃ (M : Type u) (_ : Finite M), Nat.card M ≤ (Nat.card V).factorial ∧
      ∃ (m₀ : M) (upd : M → V → M) (nxt₀ nxt₁ : M → V → V), ∀ v,
        G.WinsFromWithMemory {π | {u | ∃ᶠ n in atTop, π n = u} ∈ F} 0 m₀ upd nxt₀ v ∨
          G.WinsFromWithMemory {π | {u | ∃ᶠ n in atTop, π n = u} ∈ F}ᶜ 1 m₀ upd nxt₁ v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let L : List V := Finset.univ.toList
  let S : Finset (List V) := L.permutations.toFinset
  have memS : ∀ r, r ∈ S ↔ r.Perm L := fun r => by simp [S, List.mem_permutations]
  have memr : ∀ r, r ∈ S → ∀ q, q ∈ r := fun r hr q =>
    (List.Perm.mem_iff ((memS r).1 hr)).2 (by simp [L])
  -- the latest appearance record of the vertices, and its priorities
  let m₀ : S := ⟨L, (memS L).2 (List.Perm.refl L)⟩
  let upd : S → V → S := fun r v => ⟨v :: r.1.erase v, (memS _).2
    ((List.perm_cons_erase (memr _ r.2 v)).symm.trans ((memS _).1 r.2))⟩
  let pr : V → S → ℕ := fun v r =>
    if {b | b ∈ r.1.take (r.1.idxOf v + 1)} ∈ F then 2 * r.1.idxOf v + 2
    else 2 * r.1.idxOf v + 1
  refine ⟨S, inferInstance, ?_, m₀, upd, ?_⟩
  · rw [Nat.card_eq_fintype_card (α := S), Fintype.card_coe]
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_permutations, Finset.length_toList, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hW : {π | ParityWins 0 fun n ↦ pr (π n) (memRun m₀ upd π n)} =
      {π | {u | ∃ᶠ n in atTop, π n = u} ∈ F} := by
    ext π
    let r : ℕ → List V := fun n => (memRun m₀ upd π n).1
    have hr₀ : (r 0).Nodup ∧ ∀ b, b ∈ r 0 := ⟨Finset.nodup_toList _, fun b => by simp [r, m₀,
      memRun, L]⟩
    have hr : ∀ k, r (k + 1) = π k :: (r k).erase (π k) := fun k => rfl
    exact parityWins_latestAppearance_iff F π r hr₀ hr
  obtain ⟨nxt₀, nxt₁, h⟩ := G.exists_determinacy_memory m₀ upd pr (Set.finite_range _).bddAbove
  rw [hW] at h
  exact ⟨nxt₀, nxt₁, h⟩

end Arena

end OmegaAutomata
