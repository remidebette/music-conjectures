module

public import CslibFrontier.Probability.MarkovChain.RandomWalk

/-!
# Mean return time of a doubly stochastic chain

A Markov chain on a finite set of `n` states is *doubly stochastic* when, besides the
probabilities out of each state, the probabilities into each state also sum to one:
`∑ x, P x y = 1` for every `y`. The uniform distribution is then stationary, so by Kac's formula
every state reached from every other one is visited again, on average, after `n` steps
(`returnTime_eq_card_of_sum_apply_eq_one`). The simple random walk on a connected regular graph is
the first example: from a state it moves to one of its `d` neighbours, each with probability
`1 / d`, and the mean return time to any vertex is the number of vertices
(`returnTime_randomWalk_of_isRegularOfDegree`).

Both rest on cslib-frontier's Kac's formula `Cslib.Probability.MarkovChain.mul_returnTime_eq`
and on its degree form for the random walk,
`Cslib.Probability.MarkovChain.degree_mul_returnTime_randomWalk`
(`CslibFrontier/Probability/MarkovChain/HittingTime.lean`, `RandomWalk.lean`).

## References

* D. A. Levin, Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS (2017),
  https://doi.org/10.1090/mbk/107: Proposition 1.19, p. 13, eq. (1.28) (the mean return time is
  `1 / π(x)`), and p. 10 (`π(y) = deg(y) / 2|E|` for the random walk on a graph).
-/

@[expose] public section

namespace Cslib.Probability.MarkovChain

open Finset
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Return time of a doubly stochastic chain.** If the probabilities into every state sum to
one and every state leads to every state by steps of positive probability, the mean return time to
any state is the number of states. -/
theorem returnTime_eq_card_of_sum_apply_eq_one (P : MarkovChain V)
    (hcol : ∀ y, ∑ x, P x y = 1)
    (hreach : ∀ x y, Relation.ReflTransGen (fun a b => P a b ≠ 0) x y) (v : V) :
    returnTime P v = Fintype.card V := by
  have hfin : ∑ x, (fun _ : V => (1 : ℝ≥0∞)) x * hittingTime P v x ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun x _ => by
      simpa [lt_top_iff_ne_top] using
        hittingTime_ne_top (S := Set.univ) (by simp) (fun y _ => hreach y v)
          (Set.mem_univ x)).ne
  have h := mul_returnTime_eq (π := fun _ => 1) (fun y => by simpa using hcol y) v hfin
  simpa using h

/-- **Return time on a regular graph.** On a connected graph in which every vertex has `d > 0`
neighbours, the simple random walk comes back to any vertex after as many steps, on average, as
there are vertices. -/
theorem returnTime_randomWalk_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) (hd0 : 0 < d) (v : V) :
    returnTime (randomWalk G) v = Fintype.card V := by
  have h := degree_mul_returnTime_randomWalk hG v
  have hsum : 2 * #G.edgeFinset = d * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hd.degree_eq, mul_comm]
  rw [hd.degree_eq, show (2 : ℝ≥0∞) * #G.edgeFinset = ((2 * #G.edgeFinset : ℕ) : ℝ≥0∞) by
    push_cast; rfl, hsum, Nat.cast_mul] at h
  exact (ENNReal.mul_right_inj (by exact_mod_cast hd0.ne') (ENNReal.natCast_ne_top d)).1 h

end Cslib.Probability.MarkovChain
