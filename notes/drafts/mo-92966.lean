import Mathlib

/-!
# Counting connected fundamental domains of actions on Cayley graphs (draft statement)

**Draft, built 2026-12-02** against the pinned formal-conjectures (Lean 4.33.1, its Mathlib):
`lake env lean notes/drafts/mo-92966.lean` reports one `sorry` (the body of `main`) and nothing
else. The definitions are repeated, with no `sorry`, in `MusicConjectures/FundamentalDomains.lean`
with small facts that test them; this file stays self-contained, as the site's format asks.

Source: https://mathoverflow.net/questions/92966 (D. Feldman, 2012; one answer, R. Bacher).

The source asks for a method ("how ought one efficiently count and/or enumerate, up to
translation, the connected fundamental domains"), not for a yes or no. Reading chosen here: the
method its one answer proposes works. The answer calls two connected fundamental domains adjacent
when, one of them translated, they share all their cells but one, and makes a finite graph of the
domains up to translation; a search of that graph from one domain lists them all exactly when the
graph is connected, which the answer does not claim. `main` states that it is.

Evidence (enumeration in Python, `scripts/domain_swaps.py`, not a proof): connected for every
subgroup of ℤ² of index at most 11 (also with the two diagonal neighbours of a hexagonal grid),
for the subgroups of ℤ³ with a cyclic quotient of order at most 7, and for the note grid of 12
notes with steps 4 and 3 (`scripts/tonnetz_regions.py --swaps`: 747 domains, one group).
Proved in this repository's library (not in this file): `main` for `n = 1`
(`MusicConjectures.main_one`) and for `n = 2` with the subgroup of the 7-note clock, cells
`(a, b)` with `2a + b ≡ 0 mod 7` (`MusicConjectures.SevenNotes.main_seven`).

**Proved in general, 2026-12-03** (in the library, not in this file, which keeps its `sorry` as
the site's format asks): `MusicConjectures.Periodic.mo92966_main`
(`MusicConjectures/GridSwaps.lean`), for every `n` and every subgroup of finite index, axioms
propext, Classical.choice, Quot.sound. `notes/drafts/mo-92966-check.lean` copies the definitions
and `main` of this file unchanged and closes `main` with it. The argument is in
`notes/problems/mo-92966.md` ("A proof by the folded graph and its trees").
-/

namespace OMA.S_mo_92966

/-- The Cayley graph of ℤⁿ for its standard free generators: two points are joined when they
differ by one step along one coordinate. -/
def grid (n : ℕ) : SimpleGraph (Fin n → ℤ) :=
  SimpleGraph.fromRel fun x y => ∃ i : Fin n, y = x + Pi.single i 1

/-- A fundamental domain for the translations by `L`: a finite set with exactly one point in
each class modulo `L`. -/
def IsFundamentalDomain {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (D : Finset (Fin n → ℤ)) : Prop :=
  ∀ x : Fin n → ℤ, ∃! d : Fin n → ℤ, d ∈ D ∧ x - d ∈ L

/-- A fundamental domain that is connected as a vertex-induced subgraph of the grid. -/
def IsConnectedDomain {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (D : Finset (Fin n → ℤ)) : Prop :=
  IsFundamentalDomain L D ∧ ((grid n).induce (D : Set (Fin n → ℤ))).Connected

/-- Bacher's adjacency, with translation: some translate of `E` shares with `D` all points but
at most one. Two translates of one domain are related (they share all points), so chains of
`Swap` are chains in the graph of domains up to translation. -/
def Swap {n : ℕ} (D E : Finset (Fin n → ℤ)) : Prop :=
  ∃ a : Fin n → ℤ, D.card ≤ (D ∩ E.image (· + a)).card + 1

/-- Any connected fundamental domain is reached from any other by swapping one point at a time,
through connected fundamental domains. -/
theorem main : ∀ (n : ℕ) (L : AddSubgroup (Fin n → ℤ)), L.FiniteIndex →
    ∀ D E : {D : Finset (Fin n → ℤ) // IsConnectedDomain L D},
      Relation.ReflTransGen (fun A B : {D : Finset (Fin n → ℤ) // IsConnectedDomain L D} =>
        Swap A.1 B.1) D E := by
  sorry

end OMA.S_mo_92966
