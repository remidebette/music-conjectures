module

public import KnownResultsCslib.Probability.ReturnTimeDoublyStochastic
public import MusicConjectures.Harmony.LoopCounts

/-!
# How long until the home chord comes back

Move from chord to chord at random, following a rule of allowed changes: from the current chord,
choose one of the allowed next chords. Start on a home chord. The *mean return time* is the
average number of changes before the home chord is heard again. By Kac's formula it is one over
the share of time the random progression spends on that chord in the long run.

When the rule is fair to every chord, in the sense that every chord is reached with total
probability one from the others (a *doubly stochastic* chain: probabilities into each chord, as
well as out of it, sum to one), the long-run share is the same for all chords, and the mean return
time is the number of chords (`Cslib.Probability.MarkovChain.returnTime_eq_card_of_sum_apply_eq_one`,
in `KnownResultsCslib`). Two families of examples:

* the triad graphs of a note clock (`FairClock.triad`): a major triad on root `r` is joined to the
  minor triads on `r + c 0`, `r + c 1`, `r + c 2`. With three different offsets every triad has
  three neighbours; when the graph is connected, the random walk (each neighbour with probability
  `1/3`) returns to its start after `2 n` changes on average, `n` the size of the note clock
  (`returnTime_triad`). For P, L and R on 12 notes this is `24` (`returnTime_plr`);
* a random walk on the roots of a note clock, where each change adds an interval drawn from a fixed
  law (`stepWalk`): its mean return time is the size of the note clock as soon as every root can
  be reached (`returnTime_stepWalk`). Choosing among the strong root moves of `ProgressionClock`
  (up or down one, two or five places of the chain of the generator `g`) uniformly
  (`strongWalk`) gives `n` when `g` is a unit (`returnTime_strong`), `12` for the fifth on 12 notes
  (`returnTime_strong_twelve`).

A rule that pulls towards home (with probability `q` go straight home, otherwise make a random
move) is computed in `scripts/return_times.py`, which also checks the values above by solving the
first-step equations in exact fractions.

**Sources.** D. A. Levin, Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS (2017),
https://doi.org/10.1090/mbk/107, Proposition 1.19, p. 13, eq. (1.28). The Lean rests on
cslib-frontier's Kac's formula and random walk on a graph
(`CslibFrontier/Probability/MarkovChain/HittingTime.lean`, `RandomWalk.lean`).
-/

@[expose] public section

namespace ReturnTimes

open Cslib.Probability Cslib.Probability.MarkovChain
open scoped ENNReal

/-! ### The triad graphs -/

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- With three different offsets the triad graph is regular of degree three. -/
theorem isRegularOfDegree_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    [Fintype (ZMod n)] [DecidableRel (FairClock.triad c).Adj] :
    (FairClock.triad c).IsRegularOfDegree 3 := fun x => by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact LoopCounts.card_triad_adj hc x

/-- On a connected triad graph with three different offsets, the random walk returns to any triad
after `2 n` changes on average. -/
theorem returnTime_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    (hG : (FairClock.triad c).Connected) [DecidableRel (FairClock.triad c).Adj]
    (x : ZMod n × Bool) : returnTime (randomWalk (FairClock.triad c)) x = 2 * n := by
  rw [returnTime_randomWalk_of_isRegularOfDegree hG (isRegularOfDegree_triad hc) three_pos]
  simp [ZMod.card, mul_comm]

/-- P, L and R on 12 notes (`BackbiteTriads.plr`, equal to this graph by
`TriadCycles.plr_eq_triad`): the random walk comes back to its first triad after 24 changes on
average. -/
theorem returnTime_plr [DecidableRel (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Adj]
    (x : ZMod 12 × Bool) :
    returnTime (randomWalk (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12))) x = 24 := by
  have hc : Function.Injective (![0, 4, 9] : Fin 3 → ZMod 12) := by decide
  have hG : (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Connected := by
    rw [TriadCycles.connected_triad_iff, TriadCycles.triadGens_plr]
    exact TriadCycles.closure_plr
  rw [returnTime_triad hc hG]
  norm_num

/-! ### Random intervals on a note clock -/

/-- The random walk on an additive group in which every step adds an element drawn from `μ`. -/
noncomputable def stepWalk {G : Type*} [AddGroup G] (μ : PMF G) : MarkovChain G :=
  ⟨fun a => μ.map (a + ·)⟩

theorem stepWalk_apply {G : Type*} [AddGroup G] (μ : PMF G) (a b : G) :
    stepWalk μ a b = μ (-a + b) := by
  change (μ.map (a + ·)) b = _
  rw [PMF.map_apply, tsum_eq_single (-a + b)]
  · simp
  · intro s hs
    simp only [ite_eq_right_iff]
    rintro rfl
    exact absurd (by simp) hs

/-- A random walk by steps of a fixed law on a finite group in which every element can be reached
comes back to its start after as many steps, on average, as the group has elements. -/
theorem returnTime_stepWalk {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (μ : PMF G)
    (hreach : ∀ x y, Relation.ReflTransGen (fun a b => μ (-a + b) ≠ 0) x y) (v : G) :
    returnTime (stepWalk μ) v = Fintype.card G := by
  refine returnTime_eq_card_of_sum_apply_eq_one _ (fun b => ?_)
    (fun x y => Relation.ReflTransGen.mono (fun a b h => by rwa [stepWalk_apply]) _ _
      (hreach x y)) v
  simp_rw [stepWalk_apply]
  rw [show ∑ x, μ (-x + b) = ∑ x, μ ((Equiv.neg G).trans (Equiv.addRight b) x) from rfl,
    Equiv.sum_comp, ← tsum_fintype (L := .unconditional G), μ.tsum_coe]

variable (g : ZMod n)

/-- Choose uniformly among the strong root moves of `ProgressionClock`. -/
noncomputable def strongWalk : MarkovChain (ZMod n) :=
  stepWalk (PMF.uniformOfFinset (LoopCounts.strongSteps g)
    ⟨ProgressionClock.iv g 1, by simp⟩)

/-- With a unit generator, uniform strong root moves come back to the starting root after `n`
changes on average. -/
theorem returnTime_strong (hg : IsUnit g) (a : ZMod n) : returnTime (strongWalk g) a = n := by
  rw [strongWalk, returnTime_stepWalk, ZMod.card]
  intro x y
  refine Relation.ReflTransGen.mono (fun a b h => ?_) _ _
    (((Dynamics.isIrreducible_markovAdjMatrix_iff _).1
      (LoopCounts.isIrreducible_strong g hg) x y).to_reflTransGen)
  have hmem : -a + b ∈ LoopCounts.strongSteps g := by
    rw [neg_add_eq_sub]
    exact List.mem_toFinset.2 (List.contains_iff_mem.1 h)
  exact (PMF.mem_support_iff _ _).1 ((PMF.mem_support_uniformOfFinset_iff _ _).2 hmem)

/-- Strong root moves on 12 notes with the fifth of 7: back to the starting root after 12
changes on average. -/
theorem returnTime_strong_twelve (a : ZMod 12) : returnTime (strongWalk (7 : ZMod 12)) a = 12 := by
  rw [returnTime_strong _ (IsUnit.of_mul_eq_one 7 (by decide))]
  norm_num

end ReturnTimes
