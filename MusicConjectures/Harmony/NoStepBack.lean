module

public import MusicConjectures.Harmony.LoopCounts
public import TauCeti.Combinatorics.SimpleGraph.Hashimoto
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Irreducible

/-!
# Loops that never step straight back

A *change* is a directed edge of a chord graph (a dart: C to Am and Am to C are two changes). A
walk *steps straight back* when a change is followed by the same change played back, C to Am to
C by the same edge. The loops of `LoopCounts` allow it; here it is forbidden, across the closing
step of a loop too. Tau Ceti counts these closed walks (`SimpleGraph.closedNonBacktrackingCount`)
and proves that they are the traces of the powers of the Hashimoto matrix `B`, the `0`/`1` matrix
on the changes of "the second follows the first without stepping back"
(`SimpleGraph.trace_hashimotoMatrix_pow`).

## Main statements

For a graph where every chord has `q + 1` neighbours:

* `card_nonBacktrackingDartAdj`: each change can be followed in `q` ways;
  `sum_card_nonBacktrackingDartSeq`: from a change, `q ^ m` walks of `m` more changes never
  step back (`(q + 1) ^ m` with steps back allowed).
* `closedNonBacktrackingCount_le`: the closed walks of `m ≥ 1` changes that never step back are
  at most the number of changes times `q ^ m`.
* `card_loops_nonBacktracking`: the loops of `p` changes of `LoopCounts`, for the rule "never
  step straight back" on the changes, are those closed walks: the matrix of that rule is `B`
  (`markovAdjMatrix_nonBacktrackingDartAdj`).
* `coverEntropy_nonBacktracking`: when the graph is connected and `q ≥ 2`, the freedom (the
  topological entropy of the shift of the infinite walks that never step back, as in
  `LoopCounts`) is `log q`. Every change leads to every change (Tau Ceti's
  `isIrreducible_hashimotoMatrix`), and every row of `B` has `q` ones.

On the triad graphs of `FairClock` (every triad has three neighbours, `q = 2`):
`sum_card_nonBacktrackingDartSeq_triad` (`2 ^ m` walks from a change),
`closedNonBacktrackingCount_triad_le` (at most `6 n · 2 ^ m` closed walks on `n` notes),
`coverEntropy_nonBacktracking_triad` and, for P, L, R on twelve notes,
`coverEntropy_nonBacktracking_plr`: freedom `log 2`, against `log 3` with steps back allowed
(`LoopCounts.ruelleEigenvalue_plr`).

Computed (`scripts/no_step_back.py`, independent of the Lean): on P, L, R the closed walks that
never step back number `0` for odd `m` and below `6`, then `192, 624, 2400, 7104` for
`m = 6, 8, 10, 12`, against `2280, 16728, 134472, 1139112` with steps back allowed; over two steps
the ratio tends to `4 = 2 ^ 2`.

**Sources.** A. Terras, "Looking into a graph theory mirror of number theoretic zetas" (2009),
https://mathweb.ucsd.edu/~aterras/mywinpaper.pdf: Definition 2 and formula (5), p. 2 (closed
walks without backtracking and their counts), Definition 6, p. 4 (the edge matrix), p. 5 (its
powers count those walks). The irreducibility and trace formula used are Tau Ceti's
(`TauCeti/Combinatorics/SimpleGraph/Ihara/Irreducible.lean`,
`TauCeti/Combinatorics/SimpleGraph/Hashimoto.lean`), the entropy of a Markov shift PaperLib's
through `LoopCounts`.
-/

@[expose] public section

open Matrix Finset SymbolicDynamics.FullShift Dynamics

namespace NoStepBack

section Regular

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

/-- In a graph where every chord has `q + 1` neighbours, each change can be followed in `q` ways
without stepping straight back. -/
theorem card_nonBacktrackingDartAdj (hG : G.IsRegularOfDegree (q + 1)) (a : G.Dart) :
    Nat.card {b // G.NonBacktrackingDartAdj a b} = q := by
  have h := G.sum_row_hashimotoMatrix (R := ℕ) a
  rw [hG a.snd, Nat.add_sub_cancel] at h
  simp only [SimpleGraph.hashimotoMatrix_apply, Finset.sum_boole, Nat.cast_id] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa using h

theorem hashimotoMatrix_mulVec_one (hG : G.IsRegularOfDegree (q + 1)) :
    G.hashimotoMatrix ℕ *ᵥ 1 = q • 1 := by
  ext a
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  simpa [SimpleGraph.hashimotoMatrix_apply, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype] using card_nonBacktrackingDartAdj hG a

/-- From a change, `q ^ m` walks of `m` more changes never step straight back. -/
theorem hashimotoMatrix_pow_mulVec_one (hG : G.IsRegularOfDegree (q + 1)) (m : ℕ) :
    (G.hashimotoMatrix ℕ ^ m) *ᵥ 1 = q ^ m • 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mulVec_mulVec, hashimotoMatrix_mulVec_one hG, mulVec_smul, ih, smul_smul,
      ← pow_succ']

/-- **The walks that never step straight back grow like `q ^ m`**: from a change, the
sequences of `m` more changes, each starting where the last ended and never its reverse, number
`q ^ m` (against `(q + 1) ^ m` walks with steps back allowed). -/
theorem sum_card_nonBacktrackingDartSeq (hG : G.IsRegularOfDegree (q + 1)) (m : ℕ)
    (a : G.Dart) : ∑ b, Nat.card (G.NonBacktrackingDartSeq m a b) = q ^ m := by
  have h := congrFun (hashimotoMatrix_pow_mulVec_one hG m) a
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun b _ => by rw [SimpleGraph.hashimotoMatrix_pow_apply, Nat.cast_id]

/-- The closed walks of `m ≥ 1` changes that never step straight back (across the closing step
too), Tau Ceti's `closedNonBacktrackingCount`, are at most the number of changes times `q ^ m`. -/
theorem closedNonBacktrackingCount_le (hG : G.IsRegularOfDegree (q + 1)) {m : ℕ} (hm : m ≠ 0) :
    G.closedNonBacktrackingCount m ≤ Fintype.card G.Dart * q ^ m := by
  have ht := G.trace_hashimotoMatrix_pow (R := ℕ) hm
  rw [Nat.cast_id] at ht
  rw [← ht]
  simp only [Matrix.trace, Matrix.diag_apply]
  calc ∑ a, (G.hashimotoMatrix ℕ ^ m) a a
      ≤ ∑ a, ∑ b, (G.hashimotoMatrix ℕ ^ m) a b :=
        Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun b => (G.hashimotoMatrix ℕ ^ m) a b)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    _ = ∑ _a : G.Dart, q ^ m := Finset.sum_congr rfl fun a _ => by
        simpa [mulVec, dotProduct] using congrFun (hashimotoMatrix_pow_mulVec_one hG m) a
    _ = Fintype.card G.Dart * q ^ m := by simp

omit [Fintype V] [DecidableRel G.Adj] in
/-- The matrix of the rule "never step straight back" on the changes is the Hashimoto matrix. -/
theorem markovAdjMatrix_nonBacktrackingDartAdj :
    markovAdjMatrix G.NonBacktrackingDartAdj = G.hashimotoMatrix ℝ := by
  ext a b
  by_cases h : G.NonBacktrackingDartAdj a b
  · rw [markovAdjMatrix_apply_of_rel h, SimpleGraph.hashimotoMatrix_apply]; simp [h]
  · rw [markovAdjMatrix_apply_of_not_rel h, SimpleGraph.hashimotoMatrix_apply]; simp [h]

/-- **Loops that never step straight back are counted by the trace of the Hashimoto matrix**:
for `p > 0`, the cyclic sequences of `p` changes, each starting where the last ended and never
its reverse (across the closing step too), number `closedNonBacktrackingCount p`. -/
theorem card_loops_nonBacktracking {p : ℕ} (hp : 0 < p) :
    Nat.card {w : Fin p → G.Dart // ∀ k, G.NonBacktrackingDartAdj (w k) (w (finRotate p k))} =
      G.closedNonBacktrackingCount p := by
  have h := card_loops_eq_trace G.NonBacktrackingDartAdj hp
  rw [markovAdjMatrix_nonBacktrackingDartAdj, G.trace_hashimotoMatrix_pow (by omega)] at h
  exact_mod_cast h

/-- On a connected graph where every chord has at least two neighbours, with more edges than
chords, every change leads to every change without stepping straight back (Tau Ceti's
`isIrreducible_hashimotoMatrix`). -/
theorem isIrreducible_nonBacktracking (hc : G.Connected) (h2 : ∀ v, 2 ≤ G.degree v)
    (he : Fintype.card V < #G.edgeFinset) :
    (markovAdjMatrix G.NonBacktrackingDartAdj).IsIrreducible := by
  rw [markovAdjMatrix_nonBacktrackingDartAdj]
  exact SimpleGraph.isIrreducible_hashimotoMatrix hc.preconnected h2 he

/-- **The freedom of the walks that never step straight back is `log q`** on a connected graph
where every chord has `q + 1 ≥ 3` neighbours: the topological entropy of the shift of the
infinite sequences of changes that never step straight back. -/
theorem coverEntropy_nonBacktracking [UniformSpace G.Dart] [DiscreteUniformity G.Dart]
    (hG : G.IsRegularOfDegree (q + 1)) (hq : 2 ≤ q) (hc : G.Connected) :
    coverEntropy oneSidedShift (markovSubshift G.NonBacktrackingDartAdj) = ENNReal.log q := by
  obtain ⟨v⟩ := hc.nonempty
  have : Nonempty V := ⟨v⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hG _, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hV : 0 < Fintype.card V := Fintype.card_pos
  have he : Fintype.card V < #G.edgeFinset := by nlinarith
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (by rw [hG v]; omega)
  have : Nonempty G.Dart := ⟨⟨(v, w), hw⟩⟩
  exact coverEntropy_markovSubshift_of_regular _
    (isIrreducible_nonBacktracking hc (fun v => by rw [hG v]; omega) he)
    (card_nonBacktrackingDartAdj hG)

end Regular

section Triads

open LoopCounts

variable {n : ℕ} [NeZero n]

local instance (c : Fin 3 → ZMod n) : DecidableRel (FairClock.triad c).Adj := by
  unfold FairClock.triad FairClock.rel
  infer_instance

theorem isRegularOfDegree_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c) :
    (FairClock.triad c).IsRegularOfDegree 3 := fun x => by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact card_triad_adj hc x

/-- On a triad graph, from a change, `2 ^ m` walks of `m` more changes never step straight
back. -/
theorem sum_card_nonBacktrackingDartSeq_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    (m : ℕ) (a : (FairClock.triad c).Dart) :
    ∑ b, Nat.card ((FairClock.triad c).NonBacktrackingDartSeq m a b) = 2 ^ m :=
  sum_card_nonBacktrackingDartSeq (isRegularOfDegree_triad hc) m a

/-- On a triad graph of `n` notes, the closed walks of `m ≥ 1` changes that never step straight
back are at most `6 n · 2 ^ m`. -/
theorem closedNonBacktrackingCount_triad_le {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    {m : ℕ} (hm : m ≠ 0) :
    (FairClock.triad c).closedNonBacktrackingCount m ≤ 6 * n * 2 ^ m := by
  have h := closedNonBacktrackingCount_le (isRegularOfDegree_triad hc) hm
  have hsum := (FairClock.triad c).sum_degrees_eq_twice_card_edges
  simp only [isRegularOfDegree_triad hc _, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, Fintype.card_bool, smul_eq_mul] at hsum
  rw [(FairClock.triad c).dart_card_eq_twice_card_edges, ← hsum] at h
  linarith

/-- **On a connected triad graph the freedom of the walks that never step straight back is
`log 2`**, against `log 3` with steps back allowed (`LoopCounts.ruelleEigenvalue_triad`). -/
theorem coverEntropy_nonBacktracking_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    (hG : (FairClock.triad c).Connected) [UniformSpace (FairClock.triad c).Dart]
    [DiscreteUniformity (FairClock.triad c).Dart] :
    coverEntropy oneSidedShift (markovSubshift (FairClock.triad c).NonBacktrackingDartAdj) =
      ENNReal.log 2 := by
  exact_mod_cast coverEntropy_nonBacktracking (q := 2) (isRegularOfDegree_triad hc) le_rfl hG

/-- The changes of P, L and R as a discrete space, for the entropy. -/
local instance : UniformSpace (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Dart := ⊥

local instance : DiscreteUniformity (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Dart :=
  ⟨rfl⟩

/-- P, L and R on twelve notes: freedom `log 2` without stepping straight back. -/
theorem coverEntropy_nonBacktracking_plr :
    coverEntropy oneSidedShift
        (markovSubshift (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).NonBacktrackingDartAdj) =
      ENNReal.log 2 := by
  refine coverEntropy_nonBacktracking_triad (by decide) ?_
  rw [TriadCycles.connected_triad_iff, TriadCycles.triadGens_plr]
  exact TriadCycles.closure_plr

end Triads

end NoStepBack
