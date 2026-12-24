module

public import KnownResults.Combinatorics.Graph.CyclicHaarAll
public import Mathlib.Algebra.Field.ZMod

/-!
# Bicirculants whose spokes connect everything are Hamiltonian

A **bicirculant** is a graph with a symmetry that has two orbits of the same size `n`. On two copies of
`ZMod n`, it is given by the steps `R` inside the first copy, `T` inside the second, and the steps `S` from the
first to the second (the *spokes*). Without `R` and `T` it is the cyclic Haar graph of `S`.

* `SimpleGraph.bicirculant`, `SimpleGraph.cyclicHaar_le_bicirculant`.
* **`SimpleGraph.isHamiltonian_bicirculant_of_connected`**: if the spokes alone connect the graph, it has a
  Hamilton cycle.
* **`SimpleGraph.isHamiltonian_bicirculant_of_prime`**: so for a prime `n` and at least two spokes at each vertex.

**Source.** The notation is that of S. Bonvicini, T. Pisanski and A. Žitnik, "On the hamiltonicity problem of
bicirculants: a reduction to cyclic Haar graphs", preprint, [arXiv:2604.21607](https://arxiv.org/abs/2604.21607)
(v1); the first theorem is the case `gcd(m, S) = 1` in their proof of Theorem 1.3, p. 21.
-/

@[expose] public section

namespace SimpleGraph

variable {n : ℕ}

/-- The bicirculant with steps `R` in the first copy of `ZMod n`, `T` in the second, and spokes `S`. The steps
are read in both directions, so `R` and `T` need not be symmetric. -/
def bicirculant (R S T : Set (ZMod n)) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj
    | .inl x, .inl y => x ≠ y ∧ (y - x ∈ R ∨ x - y ∈ R)
    | .inr x, .inr y => x ≠ y ∧ (y - x ∈ T ∨ x - y ∈ T)
    | .inl x, .inr y => y - x ∈ S
    | .inr y, .inl x => y - x ∈ S
  symm := ⟨by rintro (x | x) (y | y) h <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | x) h <;> exact h.1 rfl⟩

theorem cyclicHaar_le_bicirculant (R S T : Set (ZMod n)) : cyclicHaar S ≤ bicirculant R S T := by
  rintro (x | x) (y | y) h
  · exact h.elim
  · exact h
  · exact h
  · exact h.elim

/-- **A bicirculant whose spokes alone connect it is Hamiltonian.** -/
theorem isHamiltonian_bicirculant_of_connected [NeZero n] (hn : 2 ≤ n) (R T : Set (ZMod n))
    {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected) : (bicirculant R S T).IsHamiltonian :=
  (isHamiltonian_cyclicHaar_of_connected hn hconn).mono (cyclicHaar_le_bicirculant R S T)

/-- For a prime `n`, two spokes at each vertex connect the cyclic Haar graph. -/
theorem connected_cyclicHaar_of_prime [hp : Fact n.Prime] {S : Set (ZMod n)} (hS : S.Nontrivial) :
    (cyclicHaar S).Connected := by
  obtain ⟨a, ha, b, hb, hab⟩ := hS
  have spoke : ∀ x, (cyclicHaar S).Reachable (.inl x) (.inr (x + a)) := fun x =>
    Adj.reachable (show x + a - x ∈ S by simpa using ha)
  have step : ∀ x, (cyclicHaar S).Reachable (.inl x) (.inl (x + (a - b))) := fun x =>
    (spoke x).trans (Adj.reachable (show x + a - (x + (a - b)) ∈ S by
      rwa [show x + a - (x + (a - b)) = b by ring]))
  have mult : ∀ k : ℕ, (cyclicHaar S).Reachable (.inl 0) (.inl (k * (a - b))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih.trans (step _)
      rwa [show (k : ZMod n) * (a - b) + (a - b) = ((k + 1 : ℕ) : ZMod n) * (a - b) by
        push_cast; ring] at this
  have left : ∀ x, (cyclicHaar S).Reachable (.inl 0) (.inl x) := by
    intro x
    have := mult (x / (a - b)).val
    rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (sub_ne_zero.2 hab)] at this
  refine (connected_iff_exists_forall_reachable _).2 ⟨.inl 0, ?_⟩
  rintro (x | x)
  · exact left x
  · simpa using (left (x - a)).trans (spoke (x - a))

/-- **For a prime `n`, every bicirculant with at least two spokes at each vertex is Hamiltonian.** -/
theorem isHamiltonian_bicirculant_of_prime [hp : Fact n.Prime] (R T : Set (ZMod n)) {S : Set (ZMod n)}
    (hS : S.Nontrivial) : (bicirculant R S T).IsHamiltonian :=
  isHamiltonian_bicirculant_of_connected hp.out.two_le R T (connected_cyclicHaar_of_prime hS)

end SimpleGraph
