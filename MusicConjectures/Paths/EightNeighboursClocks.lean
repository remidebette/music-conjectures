module

public import MusicConjectures.Paths.ClockLists.Notes9To65
public import MusicConjectures.Paths.ClockLists.Notes66To72
public import MusicConjectures.Paths.ClockLists.Notes73To78
public import MusicConjectures.Paths.ClockLists.Notes79To83
public import MusicConjectures.Paths.ClockLists.Notes84To89
public import MusicConjectures.Paths.ClockLists.Notes90
public import MusicConjectures.Paths.ClockLists.Notes91
public import MusicConjectures.Paths.ClockLists.Notes92To96
public import MusicConjectures.Paths.ClockLists.Notes97To98
public import MusicConjectures.Paths.ClockLists.Notes99To100


/-!
# Eight neighbours on note clocks of at most 100 notes

* **`EightSteps.isHamiltonDecomposableInto_of_note_clock`**: a set of eight steps of a note clock of
  at most 100 notes, without 0, holds the opposite of each of its steps, and the steps reach all
  notes. Then the graph that joins each note with the eight others at these steps splits into four
  Hamilton cycles: four closed tours that each meet every note once, and that share out all edges.
* `EightSteps.isHamiltonDecomposableInto_of_small_cyclic_group`: the same for every cyclic group
  with at most 100 elements. `isHamiltonDecomposableInto_of_zmod` takes such a theorem from a note
  clock to the cyclic groups of the same size.

Nothing else is asked of the steps, but the number of notes is bounded: this is a finite check, not
a proof for every size. On 20 notes, the steps 2, 4, 5 and 6 are such a set, which no theorem of
`EightNeighbours.lean` settles.

The choices of steps that split into two pairs which each reach all notes, or that have a step
which does so alone, are settled for every size by `EightNeighbours.lean`. The kernel goes through
the others, up to multiplication by a unit, and checks a list of squares for each one
(`ClockSquares.lean`); `scripts/alspach_note_clocks.py` writes the lists.

This is the case of eight neighbours, on these note clocks, of a question of B. Alspach (Research
problem 59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4);
`EightNeighbours.lean` says what else is claimed. The method is our own.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ClockSquares

/-- **Eight neighbours on a note clock of at most 100 notes.** Every choice of steps that reaches
all notes gives four Hamilton cycles that share out the edges. -/
theorem isHamiltonDecomposableInto_of_note_clock {n : ℕ} [NeZero n] (big : n ≤ 100)
    {S : Finset (ZMod n)} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set (ZMod n)) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod n))) 4 := by
  have small : 9 ≤ n := by
    have := Finset.card_lt_univ_of_notMem zero
    rw [ZMod.card] at this
    omega
  have C : Settled n := by
    interval_cases n
    · exact settled9
    · exact settled10
    · exact settled11
    · exact settled12
    · exact settled13
    · exact settled14
    · exact settled15
    · exact settled16
    · exact settled17
    · exact settled18
    · exact settled19
    · exact settled20
    · exact settled21
    · exact settled22
    · exact settled23
    · exact settled24
    · exact settled25
    · exact settled26
    · exact settled27
    · exact settled28
    · exact settled29
    · exact settled30
    · exact settled31
    · exact settled32
    · exact settled33
    · exact settled34
    · exact settled35
    · exact settled36
    · exact settled37
    · exact settled38
    · exact settled39
    · exact settled40
    · exact settled41
    · exact settled42
    · exact settled43
    · exact settled44
    · exact settled45
    · exact settled46
    · exact settled47
    · exact settled48
    · exact settled49
    · exact settled50
    · exact settled51
    · exact settled52
    · exact settled53
    · exact settled54
    · exact settled55
    · exact settled56
    · exact settled57
    · exact settled58
    · exact settled59
    · exact settled60
    · exact settled61
    · exact settled62
    · exact settled63
    · exact settled64
    · exact settled65
    · exact settled66
    · exact settled67
    · exact settled68
    · exact settled69
    · exact settled70
    · exact settled71
    · exact settled72
    · exact settled73
    · exact settled74
    · exact settled75
    · exact settled76
    · exact settled77
    · exact settled78
    · exact settled79
    · exact settled80
    · exact settled81
    · exact settled82
    · exact settled83
    · exact settled84
    · exact settled85
    · exact settled86
    · exact settled87
    · exact settled88
    · exact settled89
    · exact settled90
    · exact settled91
    · exact settled92
    · exact settled93
    · exact settled94
    · exact settled95
    · exact settled96
    · exact settled97
    · exact settled98
    · exact settled99
    · exact settled100
  exact C.isHamiltonDecomposableInto (by omega) eight zero neg gen

/-- A theorem on eight neighbours for the note clock of `Nat.card A` notes holds in each cyclic
group `A` of this size. -/
theorem isHamiltonDecomposableInto_of_zmod {A : Type*} [AddCommGroup A] [Finite A]
    [cyclic : IsAddCyclic A] (H : ∀ S : Finset (ZMod (Nat.card A)), S.card = 8 → 0 ∉ S →
      (∀ x ∈ S, -x ∈ S) → AddSubgroup.closure (S : Set (ZMod (Nat.card A))) = ⊤ →
      IsHamiltonDecomposableInto (circulantGraph (S : Set (ZMod (Nat.card A)))) 4)
    {S : Finset A} (eight : S.card = 8) (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  let e : A ≃+ ZMod (Nat.card A) := (zmodAddCyclicAddEquiv cyclic).symm
  have m : ∀ x, e x ∈ S.map e.toEquiv.toEmbedding ↔ x ∈ S := fun x =>
    Finset.mem_map' e.toEquiv.toEmbedding
  have := H (S.map e.toEquiv.toEmbedding)
    (by rw [Finset.card_map, eight]) (by rw [← map_zero e, m]; exact zero)
    (fun x hx => by
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [← map_neg, m]
      exact neg y ((m y).1 hx))
    (by
      rw [Finset.coe_map]
      change AddSubgroup.closure (e.toAddMonoidHom '' (S : Set A)) = ⊤
      rw [← AddMonoidHom.map_closure, gen]
      exact AddSubgroup.map_top_of_surjective _ e.surjective)
  let ψ : circulantGraph (S : Set A) ≃g
      circulantGraph (S.map e.toEquiv.toEmbedding : Set (ZMod (Nat.card A))) :=
    ⟨e.toEquiv, by
      intro x y
      change (circulantGraph _).Adj (e x) (e y) ↔ _
      simp only [circulantGraph, fromRel_adj, ← map_sub, Finset.mem_coe, m, ne_eq,
        e.injective.eq_iff]⟩
  exact (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).2 this

/-- **Eight neighbours in a cyclic group with at most 100 elements.** -/
theorem isHamiltonDecomposableInto_of_small_cyclic_group {A : Type*} [AddCommGroup A] [Finite A]
    [IsAddCyclic A] (big : Nat.card A ≤ 100) {S : Finset A} (eight : S.card = 8)
    (zero : 0 ∉ S) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 :=
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  isHamiltonDecomposableInto_of_zmod
    (fun _ h1 h2 h3 h4 => isHamiltonDecomposableInto_of_note_clock big h1 h2 h3 h4)
    eight zero neg gen

end EightSteps
