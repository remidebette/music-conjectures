module

public import MusicConjectures.Metre.FormReading
public import MusicConjectures.Paths.TriadCycles
public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic

/-!
# How many loops a set of chord-change rules allows, and how much freedom it leaves

Take a finite set of chords `A` and a rule `R` saying which chord may follow which (`R a b`: the
change `a → b` is allowed). A **loop** of length `p` is a progression of `p` chords, each followed
by the next and the last by the first, with a marked first chord: a map `w : Fin p → A` with
`R (w k) (w (k + 1))` for every `k`, indices taken round the cycle (`finRotate p`). The
**freedom** of the rules is the growth rate of the number of allowed progressions: the
topological entropy of the shift on the infinite progressions the rules allow (PaperLib's
`Dynamics.markovSubshift R`), in nats per chord. Write `M` for the `0`/`1` matrix of `R`
(PaperLib's `Dynamics.markovAdjMatrix R`, entries in `ℝ`).

* `Dynamics.card_loops_eq_trace`: for `p > 0` the loops of length `p` number `trace (M ^ p)`;
  `Dynamics.card_loops_from_eq`: the loops from one chord `a` back to `a` in `p` changes number
  `(M ^ p) a a`.
* `Dynamics.isIrreducible_markovAdjMatrix_iff`: `M` is irreducible exactly when every chord leads
  to every chord (itself included) by one change or more (`Relation.TransGen R`). Then the freedom
  is `log λ`, `λ` the Perron eigenvalue of `M` (PaperLib's
  `Dynamics.coverEntropy_oneSidedShift_markovSubshift`, used as it is).
* `Dynamics.ruelleEigenvalue_eq_of_mulVec`, `Dynamics.coverEntropy_markovSubshift_of_mulVec`:
  a nonnegative nonzero vector `v` with `M v = μ v` gives `λ = μ` and the freedom `log μ`
  (`SeventhChords` uses it with `μ = 3√2`);
* `Dynamics.ruelleEigenvalue_eq_of_regular`, `Dynamics.coverEntropy_markovSubshift_of_regular`:
  when every chord has exactly `d` allowed successors, `λ = d` and the freedom is `log d`.

On our objects:

* the triad graphs of `FairClock` (major triad on `r` to minor triad on `r + c i`, on any note
  clock `ZMod n`): with three different offsets each triad has three neighbours
  (`LoopCounts.card_triad_adj`), and when the graph is connected `M` is irreducible
  (`LoopCounts.isIrreducible_triad`), so `λ = 3` (`LoopCounts.ruelleEigenvalue_triad`): moving by
  three triad changes leaves a freedom of `log 3`, on every clock. P, L and R on 12 notes are the
  offsets `0, 4, 9` (`TriadCycles.plr_eq_triad`; `LoopCounts.ruelleEigenvalue_plr`).
* the strong root moves of the loop shapes (`ProgressionClock.strong`: up or down one, two or five
  places of the chain of the generator `g`): each root has as many strong successors as there are
  different intervals among `±g, ±2g, ±5g` (`LoopCounts.card_strong`), and when `g` is a unit of
  the clock `M` is irreducible (`LoopCounts.isIrreducible_strong`), so `λ` is that number
  (`LoopCounts.ruelleEigenvalue_strong`); on 12 notes with the fifth of 7 it is `6`
  (`LoopCounts.ruelleEigenvalue_strong_twelve`).

Computed (`scripts/loop_counts.py`, independent of the Lean): P, L, R on 12 notes give
`3, 15, 95, 697` loops from one triad for `p = 2, 4, 6, 8` (none of odd length: the graph is
bipartite), backtracking included, `24` times that in all; the eigenvalues of `M` are `±3`,
`±√5`, `±(1 + √3)/√2`, `±√3`, `±1`, `±(√3 - 1)/√2`. Strong root moves on 12 notes give
`6, 12, 126, 600, 4026, 22932, 141126` loops from one root for `p = 2, …, 8` (`12` times that in
all), eigenvalues `6, 1, -2, -3`.

**Sources.** B. H. Marcus, R. M. Roth and P. H. Siegel, *An Introduction to Coding for
Constrained Systems*, 5th ed. (2001),
https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/chapters1-9.pdf: p. 39
(the paths of length `l` from `u` to `v` number `(A^l) u v`, the cycles with a marked start
`trace (A^l)`), Theorem 3.3, p. 72 (Perron–Frobenius), Theorem 3.4, p. 72 (the capacity of an
irreducible constrained system is the log of the Perron eigenvalue). Their capacity takes the log
to base 2; the entropy here takes the natural log. In music, D. Wixey and R. Sturman, "A
graph-theoretic approach to efficient voice-leading", arXiv:1602.04137 (v1), p. 7, count the
progressions of length `k` between two triads by `(A^k) i j`.

The Lean rests on PaperLib (AI-written and agent-reviewed): the trace formula
`SymbolicDynamics.FullShift.natCard_closedWalks` and the word count
`SymbolicDynamics.FullShift.natCard_admissibleWordsBetween_pow`
(`PaperLib/Dynamics/SymbolicDynamics/MarkovTrace.lean`), the entropy of a Markov shift
`Dynamics.coverEntropy_oneSidedShift_markovSubshift`
(`PaperLib/Dynamics/TopologicalEntropy/Symbolic.lean`) and the uniqueness of the Perron
eigenvalue `Matrix.eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg`
(`PaperLib/Dynamics/ThermodynamicFormalism/TransferOperator.lean`).
-/

@[expose] public section

open Matrix SymbolicDynamics.FullShift

namespace Dynamics

variable {A : Type*} (R : A → A → Prop)

/-- The matrix of `R` with entries in `ℕ`. -/
private noncomputable def natAdj : Matrix A A ℕ :=
  Matrix.of fun i j ↦ @ite ℕ (R i j) (Classical.propDecidable _) 1 0

private theorem natAdj_eq_one_iff {i j : A} : natAdj R i j = 1 ↔ R i j := by
  unfold natAdj
  by_cases h : R i j <;> simp [h]

private theorem isZeroOne_natAdj : (natAdj R).IsZeroOne := fun i j ↦ by
  unfold natAdj
  by_cases h : R i j <;> simp [h]

private theorem map_natAdj : (natAdj R).map (Nat.cast : ℕ → ℝ) = markovAdjMatrix R := by
  ext i j
  by_cases h : R i j <;> simp [natAdj, h]

private theorem cast_natAdj_pow [Fintype A] [DecidableEq A] (p : ℕ) (i j : A) :
    (((natAdj R ^ p) i j : ℕ) : ℝ) = (markovAdjMatrix R ^ p) i j := by
  rw [← map_natAdj]
  change _ = ((natAdj R).map (Nat.castRingHom ℝ) ^ p) i j
  rw [← Matrix.map_pow]
  rfl

/-- **Loops are counted by the trace**: for `p > 0`, the loops of `p` allowed changes (cyclic
progressions with a marked first chord) number `trace (M ^ p)`. -/
theorem card_loops_eq_trace [Fintype A] [DecidableEq A] {p : ℕ} (hp : 0 < p) :
    (Nat.card {w : Fin p → A // ∀ k, R (w k) (w (finRotate p k))} : ℝ) =
      trace (markovAdjMatrix R ^ p) := by
  have hset : {w : Fin p → A | ∀ k, R (w k) (w (finRotate p k))} = closedWalks (natAdj R) hp := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_closedWalks_iff, natAdj_eq_one_iff]
    refine forall_congr' fun k ↦ ?_
    have : finRotate p k = ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩ := by
      have := NeZero.of_pos hp
      ext
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [this]
  have hcard : Nat.card {w : Fin p → A // ∀ k, R (w k) (w (finRotate p k))} =
      Nat.card (closedWalks (natAdj R) hp) := by
    rw [← hset]; rfl
  rw [hcard, natCard_closedWalks (isZeroOne_natAdj R) hp, natPow_eq_pow, trace, trace,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ cast_natAdj_pow R p i i

/-- **Loops from one chord**: the progressions of `p` allowed changes from `a` back to `a` (the
`p + 1` chords listed, `a` first and last) number `(M ^ p) a a`. -/
theorem card_loops_from_eq [Fintype A] [DecidableEq A] (a : A) (p : ℕ) :
    (Nat.card {w : Fin (p + 1) → A //
        (∀ k : Fin p, R (w k.castSucc) (w k.succ)) ∧ w 0 = a ∧ w (Fin.last p) = a} : ℝ) =
      (markovAdjMatrix R ^ p) a a := by
  have hset : {w : Fin (p + 1) → A |
      (∀ k : Fin p, R (w k.castSucc) (w k.succ)) ∧ w 0 = a ∧ w (Fin.last p) = a} =
      admissibleWordsBetween (natAdj R) p a a := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_admissibleWordsBetween_iff, mem_admissibleWords_iff,
      natAdj_eq_one_iff]
  have hcard : Nat.card {w : Fin (p + 1) → A //
      (∀ k : Fin p, R (w k.castSucc) (w k.succ)) ∧ w 0 = a ∧ w (Fin.last p) = a} =
      Nat.card (admissibleWordsBetween (natAdj R) p a a) := by
    rw [← hset]; rfl
  rw [hcard, natCard_admissibleWordsBetween_pow (isZeroOne_natAdj R), cast_natAdj_pow]

private theorem markovAdjMatrix_pos_iff {i j : A} : 0 < markovAdjMatrix R i j ↔ R i j := by
  by_cases h : R i j <;> simp [h]

private theorem markovAdjMatrix_nonneg (i j : A) : 0 ≤ markovAdjMatrix R i j := by
  by_cases h : R i j <;> simp [h]

/-- **Irreducible rules**: the matrix of `R` is irreducible exactly when every chord leads to every
chord, itself included, by one allowed change or more. -/
theorem isIrreducible_markovAdjMatrix_iff [Fintype A] :
    (markovAdjMatrix R).IsIrreducible ↔ ∀ a b, Relation.TransGen R a b := by
  let : Quiver A := (markovAdjMatrix R).toQuiver
  have path_of : ∀ {a b}, Relation.TransGen R a b → ∃ q : Quiver.Path a b, 0 < q.length := by
    intro a b h
    induction h with
    | single hab => exact ⟨Quiver.Path.nil.cons ⟨(markovAdjMatrix_pos_iff R).2 hab⟩, by simp⟩
    | tail _ hbc ih =>
      obtain ⟨q, _⟩ := ih
      exact ⟨q.cons ⟨(markovAdjMatrix_pos_iff R).2 hbc⟩, by simp⟩
  have of_path : ∀ {a b} (q : Quiver.Path a b), 0 < q.length → Relation.TransGen R a b := by
    intro a b q hq
    induction q with
    | nil => simp at hq
    | @cons c d q e ih =>
      have hcd : R c d := (markovAdjMatrix_pos_iff R).1 e.down
      rcases Nat.eq_zero_or_pos q.length with h0 | hpos
      · obtain rfl := Quiver.Path.eq_of_length_zero q h0
        exact .single hcd
      · exact .tail (ih hpos) hcd
  refine ⟨fun h a b ↦ ?_, fun h ↦ ⟨markovAdjMatrix_nonneg R, fun a b ↦ path_of (h a b)⟩⟩
  obtain ⟨q, hq⟩ := h.connected a b
  exact of_path q hq

/-- **A positive eigenvector gives the Perron eigenvalue**: if a nonnegative, nonzero vector `v`
satisfies `M v = μ v` for the irreducible matrix `M` of `R`, then `μ` is its Perron eigenvalue. -/
theorem ruelleEigenvalue_eq_of_mulVec [Fintype A] [Nonempty A]
    (hM : (markovAdjMatrix R).IsIrreducible)
    {v : A → ℝ} {μ : ℝ} (hv : 0 ≤ v) (hv0 : v ≠ 0) (h : markovAdjMatrix R *ᵥ v = μ • v) :
    ruelleEigenvalue hM 0 = μ :=
  (eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg hM 0 hv hv0
    (by rwa [ruelleMatrix_zero_potential])).symm

/-- **The freedom from a positive eigenvector**: under the hypotheses of
`ruelleEigenvalue_eq_of_mulVec`, the freedom of the rules is `log μ`. -/
theorem coverEntropy_markovSubshift_of_mulVec [Fintype A] [Nonempty A] [UniformSpace A]
    [DiscreteUniformity A] (hM : (markovAdjMatrix R).IsIrreducible) {v : A → ℝ} {μ : ℝ}
    (hv : 0 ≤ v) (hv0 : v ≠ 0) (h : markovAdjMatrix R *ᵥ v = μ • v) :
    coverEntropy oneSidedShift (markovSubshift R) = ENNReal.log (ENNReal.ofReal μ) := by
  rw [coverEntropy_oneSidedShift_markovSubshift hM, ruelleEigenvalue_eq_of_mulVec R hM hv hv0 h]

/-- **Regular rules have the Perron eigenvalue `d`**: if every chord has exactly `d` allowed
successors, the Perron eigenvalue of the irreducible matrix of `R` is `d` (the all-ones vector is a
positive eigenvector). -/
theorem ruelleEigenvalue_eq_of_regular [Fintype A] [Nonempty A] (hM : (markovAdjMatrix R).IsIrreducible) {d : ℕ}
    (hd : ∀ a, Nat.card {b // R a b} = d) : ruelleEigenvalue hM 0 = d := by
  classical
  refine ruelleEigenvalue_eq_of_mulVec R hM (v := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary A))) ?_
  ext a
  rw [mulVec, dotProduct]
  simp only [mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← hd a, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : R a b <;> simp [h]

/-- **The freedom of regular rules is `log d`**: if the rules are irreducible and every chord has
exactly `d` allowed successors, the topological entropy of the allowed infinite progressions is
`log d`. -/
theorem coverEntropy_markovSubshift_of_regular [Fintype A] [Nonempty A] [UniformSpace A]
    [DiscreteUniformity A] (hM : (markovAdjMatrix R).IsIrreducible) {d : ℕ}
    (hd : ∀ a, Nat.card {b // R a b} = d) :
    coverEntropy oneSidedShift (markovSubshift R) = ENNReal.log d := by
  rw [coverEntropy_oneSidedShift_markovSubshift hM, ruelleEigenvalue_eq_of_regular R hM hd,
    ENNReal.ofReal_natCast]

end Dynamics

namespace LoopCounts

open Dynamics

/-- A connected symmetric relation in which every element has a neighbour leads from every
element to every element by one step or more. -/
theorem transGen_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (h : ∀ a, ∃ b, G.Adj a b) (a b : V) : Relation.TransGen G.Adj a b := by
  rcases ((SimpleGraph.reachable_iff_reflTransGen a b).1 (hG a b)).cases_head with rfl | hab
  · obtain ⟨c, hc⟩ := h a
    exact .tail (.single hc) hc.symm
  · obtain ⟨c, hac, hcb⟩ := hab
    exact Relation.TransGen.head' hac hcb

/-! ### The triad graphs -/

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- With three different offsets, every triad has three neighbours in the triad graph. -/
theorem card_triad_adj {c : Fin 3 → ZMod n} (hc : Function.Injective c) (x : ZMod n × Bool) :
    Nat.card {y // (FairClock.triad c).Adj x y} = 3 := by
  obtain ⟨r, b⟩ := x
  let f : Fin 3 → {y // (FairClock.triad c).Adj (r, b) y} := fun i ↦
    if hb : b = false then
      ⟨(r + c i, true), by
        subst hb
        exact ⟨by simp, Or.inl ⟨rfl, rfl, i, rfl⟩⟩⟩
    else
      ⟨(r - c i, false), by
        have hb : b = true := by simpa using hb
        subst hb
        exact ⟨by simp, Or.inr ⟨rfl, rfl, i, by ring⟩⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij ↦ hc ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have := congrArg (fun z ↦ z.val.1) hij
      cases b <;> simpa [f] using this
    · obtain ⟨_, h | h⟩ := hy
      · obtain ⟨hb, hy2, i, hi⟩ := h
        simp only at hb
        subst hb
        refine ⟨i, Subtype.ext ?_⟩
        obtain ⟨y1, y2⟩ := y
        simp only at hy2 hi
        simp [f, hy2, hi]
      · obtain ⟨hy2, hb, i, hi⟩ := h
        simp only at hb
        subst hb
        refine ⟨i, Subtype.ext ?_⟩
        obtain ⟨y1, y2⟩ := y
        simp only at hy2 hi
        simp [f, hy2, hi]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

omit [NeZero n] in
/-- With three different offsets the triad graph is regular of degree three. -/
theorem isRegularOfDegree_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    [Fintype (ZMod n)] [DecidableRel (FairClock.triad c).Adj] :
    (FairClock.triad c).IsRegularOfDegree 3 := fun x => by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact card_triad_adj hc x

/-- A connected triad graph with three different offsets has an irreducible matrix. -/
theorem isIrreducible_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    (hG : (FairClock.triad c).Connected) :
    (markovAdjMatrix (FairClock.triad c).Adj).IsIrreducible := by
  refine (isIrreducible_markovAdjMatrix_iff _).2 (transGen_of_connected hG fun x ↦ ?_)
  have : 0 < Nat.card {y // (FairClock.triad c).Adj x y} := by rw [card_triad_adj hc x]; omega
  obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.1 this |>.1
  exact ⟨y, hy⟩

/-- **Three triad changes leave a freedom of `log 3`**: on any note clock, a connected triad graph
with three different offsets has Perron eigenvalue `3`. -/
theorem ruelleEigenvalue_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    (hM : (markovAdjMatrix (FairClock.triad c).Adj).IsIrreducible) : ruelleEigenvalue hM 0 = 3 :=
  ruelleEigenvalue_eq_of_regular _ hM (card_triad_adj hc)

/-- P, L and R on 12 notes: the matrix is irreducible and its Perron eigenvalue is `3`. -/
theorem ruelleEigenvalue_plr :
    ∃ hM : (markovAdjMatrix BackbiteTriads.plr.Adj).IsIrreducible, ruelleEigenvalue hM 0 = 3 := by
  have hc : Function.Injective (![0, 4, 9] : Fin 3 → ZMod 12) := by decide
  rw [TriadCycles.plr_eq_triad]
  have hG : (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Connected := by
    rw [TriadCycles.connected_triad_iff, TriadCycles.triadGens_plr]
    exact TriadCycles.closure_plr
  exact ⟨isIrreducible_triad hc hG, ruelleEigenvalue_triad hc _⟩

/-! ### The strong root moves -/

variable (g : ZMod n)

/-- The intervals of the strong root moves: up or down one, two or five places of the chain. -/
abbrev strongSteps : Finset (ZMod n) :=
  (([1, -1, 2, -2, 5, -5] : List ℤ).map (ProgressionClock.iv g)).toFinset

omit [NeZero n] in
/-- Every root has as many strong successors as there are different strong intervals. -/
theorem card_strong (a : ZMod n) :
    Nat.card {b // ProgressionClock.strong g a b = true} = (strongSteps g).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun b ↦ ⟨b.1 - a, ?_⟩
      invFun := fun s ↦ ⟨a + s.1, ?_⟩
      left_inv := fun b ↦ Subtype.ext (by simp)
      right_inv := fun s ↦ Subtype.ext (by simp) }
  · exact List.mem_toFinset.2 (List.contains_iff_mem.1 b.2)
  · show List.contains _ (a + s.1 - a) = true
    rw [add_sub_cancel_left]
    exact List.contains_iff_mem.2 (List.mem_toFinset.1 s.2)

/-- When the generator is a unit of the clock, the strong root moves lead from every root to every
root: the matrix is irreducible. -/
theorem isIrreducible_strong (hg : IsUnit g) :
    (markovAdjMatrix fun a b : ZMod n ↦ ProgressionClock.strong g a b = true).IsIrreducible := by
  refine (isIrreducible_markovAdjMatrix_iff _).2 fun a b ↦ ?_
  have step : ∀ x : ZMod n, ProgressionClock.strong g x (x + g) = true := fun x ↦ by
    simp [ProgressionClock.strong, ProgressionClock.iv]
  have reach : ∀ k : ℕ, Relation.TransGen (fun a b : ZMod n ↦ ProgressionClock.strong g a b = true)
      a (a + (k + 1 : ℕ) * g) := by
    intro k
    induction k with
    | zero =>
      convert Relation.TransGen.single
        (r := fun x y : ZMod n ↦ ProgressionClock.strong g x y = true) (step a) using 2
      simp
    | succ k ih =>
      refine ih.tail ?_
      have := step (a + ((k + 1 : ℕ) : ZMod n) * g)
      convert this using 2
      push_cast; ring
  obtain ⟨u, hu⟩ := hg
  have key := reach ((((b - a) * ↑u⁻¹ : ZMod n).val + n - 1))
  convert key using 1
  have : ((((b - a) * ↑u⁻¹ : ZMod n).val + n - 1 + 1 : ℕ) : ZMod n) = (b - a) * ↑u⁻¹ := by
    rw [Nat.sub_add_cancel (by have := NeZero.pos n; omega)]
    push_cast
    simp
  rw [this, ← hu, mul_assoc, Units.inv_mul, mul_one]
  ring

/-- **The freedom of strong root moves**: when the generator is a unit of the clock, the Perron
eigenvalue is the number of different strong intervals. -/
theorem ruelleEigenvalue_strong (hM : (markovAdjMatrix fun a b : ZMod n ↦
    ProgressionClock.strong g a b = true).IsIrreducible) :
    ruelleEigenvalue hM 0 = (strongSteps g).card :=
  ruelleEigenvalue_eq_of_regular _ hM (card_strong g)

/-- On 12 notes with the fifth of 7, every root has six strong successors and the Perron eigenvalue
is `6`. -/
theorem ruelleEigenvalue_strong_twelve :
    ∃ hM : (markovAdjMatrix fun a b : ZMod 12 ↦ ProgressionClock.strong 7 a b = true).IsIrreducible,
      ruelleEigenvalue hM 0 = 6 := by
  have hg : IsUnit (7 : ZMod 12) := IsUnit.of_mul_eq_one 7 (by decide)
  refine ⟨isIrreducible_strong 7 hg, ?_⟩
  rw [ruelleEigenvalue_strong]
  have : (strongSteps (7 : ZMod 12)).card = 6 := by decide
  rw [this]; norm_num

end LoopCounts
