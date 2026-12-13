import Mathlib
import MusicConjectures

/-!
# The draft statement for MathOverflow 92966, closed by the library

The definitions and `main` below are copied unchanged from `notes/drafts/mo-92966.lean` (only
the docstrings of the file header are left out). `main` is proved by
`MusicConjectures.Periodic.mo92966_main` (`MusicConjectures/Regions/GridSwaps.lean`), whose statement
uses the library's copies of the same definitions (`MusicConjectures/Regions/FundamentalDomains.lean`):
the two agree by unfolding, so the term checks as it is.

Check: `lake env lean notes/drafts/mo-92966-check.lean` (after `lake build`) prints the axioms
of `main`: propext, Classical.choice, Quot.sound.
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
        Swap A.1 B.1) D E :=
  MusicConjectures.Periodic.mo92966_main

#print axioms main

end OMA.S_mo_92966
