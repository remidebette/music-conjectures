module

public import MusicConjectures.Harmony.LoopCounts
public import TauCeti.Combinatorics.Network.Eulerian.Criterion
public import TauCeti.Combinatorics.Network.Eulerian.BEST
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Practice drills: every chord change once

A *rule* says which changes from one chord to another are allowed (P, L, R on the triads, the
strong root moves, every change between `k` chords). A change is directed: C to Am and Am to C
are two changes. A *drill* is a closed progression that plays every allowed change exactly once,
an Eulerian circuit of the directed changes (Tau Ceti's `ArrowWalk.IsEulerianCircuit`).

## Main statements

* `exists_drill`: a rule that is symmetric (the change back is allowed too) and connected has a
  drill, and every drill has as many changes as the rule allows (`length_drill`). This is
  Euler's criterion for directed graphs, Tau Ceti's `exists_isEulerianCircuit_iff`.
* `exists_drill_triad`, `exists_drill_plr`: the triad graphs of a note clock of `n` notes have
  drills of `6 n` changes; P, L, R on twelve notes, of 72.
* `not_isEulerian_triad`: undirected, the triad graphs have no Eulerian circuit: every triad has
  three neighbours, an odd number (Mathlib's `Walk.IsEulerian.card_odd_degree`).
* `card_drills_plr`: by the BEST theorem (Tau Ceti's `card_isEulerianCircuit_head_eq`), the
  P, L, R drills with a given first change number the spanning arborescences towards the first
  triad times `2 ^ 24`. The arborescences, 156 008 448, are counted by `scripts/change_drills.py`.
* `exists_drill_strong`, `exists_drill_strong_twelve`: the strong root moves (one, two or five
  places either way along the chain of fifths), with a fifth that is a unit of the note clock:
  drills of `n` times the number of strong intervals, 72 on twelve notes.
* `exists_drill_complete`, `card_drills_complete`: every change between `k ≥ 2` chords gives
  drills of `k (k - 1)` changes, and `k ^ (k - 2) · ((k - 2)!) ^ k` of them start with a given
  change: the reduced Laplacian is `k • 1` minus a matrix of ones (`det_reduced_complete`), with
  determinant `k ^ (k - 2)` (Cayley's count of trees). Three for 3 chords, 247 669 456 896 for 6.
* `IsReturnFreeDrill`: a drill that never steps straight back (a change is never followed by the
  same change played back), given by the permutation of the changes that sends each to the next
  one. At each chord the turns `next * turnRound G` permute the changes out of it, with no
  fixed point. `odd_card_edgeFinset`: when every chord has three neighbours, the turns are
  even, turning round has the sign of the number of edges and one cycle through all the
  changes is odd, so the number of edges is odd. Hence none for the triad graphs of an even
  number of notes (`not_isReturnFreeDrill_triad`), P, L, R among them
  (`not_isReturnFreeDrill_plr`), nor for every change between four chords
  (`not_isReturnFreeDrill_four`). With two neighbours everywhere there is none either
  (`not_isReturnFreeDrill_of_degree_two`; three chords, `not_isReturnFreeDrill_three`).
  For five and six chords there are some (`exists_isReturnFreeDrill_five`,
  `exists_isReturnFreeDrill_six`, checked by the kernel on tables found by the script). That
  every `k ≥ 5` has one is Thomassen's theorem, not proved here.

## References

* D. Grinberg, *An introduction to graph theory*, arXiv:2308.04512v3: Theorem 4.7.2(a), p. 131
  (Euler, directed); Theorem 5.9.1, p. 209 (BEST); Theorems 5.14.7, p. 231, and 5.14.8, p. 234
  (matrix-tree); Theorem 5.15.1, p. 252 (Cayley).
* R. P. Stanley, *Topics in Algebraic Combinatorics*, author version (2013): Theorem 10.1,
  p. 190; Theorem 10.2, p. 191; Corollary 10.5, p. 194.
* T. van Aardenne-Ehrenfest, N. G. de Bruijn, "Circuits and trees in oriented linear graphs",
  *Simon Stevin* 28 (1951) 203–217, formula (6.4), p. 214.
* C. Thomassen, *J. Combin. Theory Ser. B* 50 (1990) 198–207, Theorem 3.3 (when a graph has a
  drill that never steps straight back; it gives one for every change between `k ≥ 5`
  chords); also quoted in J. Rus, arXiv:1403.5806, Theorem 1.2, p. 3.
* J. Wixey, R. Sturman, arXiv:1602.04137, §3.2, pp. 9–10 (the sign argument).
-/

@[expose] public section

namespace ChangeDrills

open TauCeti

section General

variable {V : Type*} [Fintype V] (r : V → V → Prop) [DecidableRel r]

/-- The changes a rule allows: one arrow from `u` to `v` when the rule allows the change from
`u` to `v`. -/
abbrev Change (u v : V) : Type := {_x : Unit // r u v}

/-- The changes from a chord, read off the rule. -/
def outEquiv (v : V) : (Σ w, Change r v w) ≃ {w // r v w} where
  toFun a := ⟨a.1, a.2.2⟩
  invFun w := ⟨w.1, (), w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The changes into a chord. -/
def inEquiv (v : V) : (Σ w, Change r w v) ≃ {w // r w v} where
  toFun a := ⟨a.1, a.2.2⟩
  invFun w := ⟨w.1, (), w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem outDegree_change (v : V) : outDegree (Change r) v = Fintype.card {w // r v w} :=
  (outDegree_def _ v).trans (Fintype.card_congr (outEquiv r v))

theorem inDegree_change (v : V) : inDegree (Change r) v = Fintype.card {w // r w v} :=
  (inDegree_def _ v).trans (Fintype.card_congr (inEquiv r v))

/-- The number of changes a rule allows. -/
theorem card_changes : Fintype.card (Σ x y, Change r x y) = ∑ v, Fintype.card {w // r v w} := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun v _ => (outDegree_def _ v).symm.trans (outDegree_change r v)

variable {r}

theorem inDegree_eq_outDegree (hsymm : ∀ u v, r u v → r v u) (v : V) :
    inDegree (Change r) v = outDegree (Change r) v := by
  rw [inDegree_change, outDegree_change]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => ⟨hsymm w v, hsymm v w⟩)

/-- **A drill exists for every symmetric connected rule**: when each allowed change is allowed
both ways and the changes link all chords, some closed progression plays every allowed change
exactly once (an Eulerian circuit of the changes). -/
theorem exists_drill [Nonempty V] (hsymm : ∀ u v, r u v → r v u)
    (hconn : ∀ u v, Relation.ReflTransGen r u v) :
    ∃ (s : V) (c : ArrowWalk (Change r) s s), c.IsEulerianCircuit := by
  refine exists_isEulerianCircuit_iff.2 ⟨inDegree_eq_outDegree hsymm, fun x y _ _ => ?_⟩
  exact Relation.ReflTransGen.mono (fun u v h => Or.inl ⟨⟨(), h⟩⟩) x y (hconn x y)

/-- **The length of a drill** is the number of allowed changes. -/
theorem length_drill {s : V} {c : ArrowWalk (Change r) s s} (hc : c.IsEulerianCircuit) :
    c.length = ∑ v, Fintype.card {w // r v w} := by
  rw [hc.length_eq_card, card_changes]

end General

section Graph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **A connected chord graph has a drill**, of twice as many changes as the graph has edges. -/
theorem exists_drill_of_connected (hG : G.Connected) :
    ∃ (s : V) (c : ArrowWalk (Change G.Adj) s s), c.IsEulerianCircuit ∧
      c.length = 2 * G.edgeFinset.card := by
  have := hG.nonempty
  obtain ⟨s, c, hc⟩ := exists_drill (fun _ _ h => h.symm)
    fun u v => (SimpleGraph.reachable_iff_reflTransGen u v).1 (hG u v)
  refine ⟨s, c, hc, ?_⟩
  rw [length_drill hc, ← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  rfl

end Graph

section Triads

open LoopCounts

variable {n : ℕ} [NeZero n]

instance (c : Fin 3 → ZMod n) : DecidableRel (FairClock.triad c).Adj := by
  unfold FairClock.triad FairClock.rel
  infer_instance

theorem card_adj_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c) (x : ZMod n × Bool) :
    Fintype.card {y // (FairClock.triad c).Adj x y} = 3 := by
  rw [← Nat.card_eq_fintype_card]; exact card_triad_adj hc x

/-- **Drills on triad graphs**: with three different moves that link all triads of a note clock
of `n` notes, a drill plays `6n` changes. -/
theorem exists_drill_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c)
    (hG : (FairClock.triad c).Connected) :
    ∃ (s : ZMod n × Bool) (p : ArrowWalk (Change (FairClock.triad c).Adj) s s),
      p.IsEulerianCircuit ∧ p.length = 6 * n := by
  have := hG.nonempty
  obtain ⟨s, p, hp⟩ := exists_drill (fun _ _ h => h.symm)
    fun u v => (SimpleGraph.reachable_iff_reflTransGen u v).1 (hG u v)
  refine ⟨s, p, hp, ?_⟩
  rw [length_drill hp]
  simp only [card_adj_triad hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, Fintype.card_bool, smul_eq_mul]
  ring

theorem connected_plr : (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Connected := by
  rw [TriadCycles.connected_triad_iff, TriadCycles.triadGens_plr]
  exact TriadCycles.closure_plr

/-- **P, L, R on twelve notes**: a drill of 72 changes. -/
theorem exists_drill_plr :
    ∃ (s : ZMod 12 × Bool) (p : ArrowWalk (Change (FairClock.triad ![0, 4, 9]).Adj) s s),
      p.IsEulerianCircuit ∧ p.length = 72 :=
  exists_drill_triad (by decide) connected_plr

/-- **Each change once in one direction only: no drill.** Every triad has three neighbours, an
odd number, and a walk that uses every edge once has none or two chords of odd degree; there
are `2n` triads. -/
theorem not_isEulerian_triad {c : Fin 3 → ZMod n} (hc : Function.Injective c) (hn : 2 ≤ n)
    {u v : ZMod n × Bool} (p : (FairClock.triad c).Walk u v) : ¬ p.IsEulerian := by
  intro hp
  have hdeg : ∀ x, (FairClock.triad c).degree x = 3 := fun x => by
    rw [← SimpleGraph.card_neighborSet_eq_degree]; exact card_adj_triad hc x
  have hodd : Fintype.card {x | Odd ((FairClock.triad c).degree x)} = 2 * n := by
    simp only [hdeg, show Odd 3 by decide, Set.ofPred_true]
    simp [ZMod.card]
    ring
  have := hp.card_odd_degree
  omega


/-- **P, L, R drills with a given first change** (the BEST theorem): the number of spanning
arborescences towards the first triad, times `2` for each of the 24 triads (the ways to order
its two changes out other than the last). The arborescences are counted by
`scripts/change_drills.py`: 156 008 448. -/
theorem card_drills_plr {s t : ZMod 12 × Bool}
    (e : Change (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Adj s t) :
    Nat.card {p : ArrowWalk (Change (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Adj) s s //
      p.IsEulerianCircuit ∧ p.arrows.head? = some ⟨s, t, e⟩} =
        arborescenceSum (fun u v ↦ Fintype.card
          (Change (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Adj u v)) s * 2 ^ 24 := by
  have hc : Function.Injective (![0, 4, 9] : Fin 3 → ZMod 12) := by decide
  have hout :
      ∀ v, outDegree (Change (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Adj) v = 3 :=
    fun v => (outDegree_change _ v).trans (card_adj_triad hc v)
  rw [ArrowWalk.card_isEulerianCircuit_head_eq (inDegree_eq_outDegree fun _ _ h => h.symm)
    (fun v => by rw [hout]; omega) e]
  simp only [hout]
  simp

end Triads

section Strong

open LoopCounts

variable {n : ℕ} [NeZero n] (g : ZMod n)

/-- **Drills of strong root moves** (up or down one, two or five places of the chain of
fifths): when the generator is a unit of the note clock, a drill plays every strong move from
every root, `n` times the number of strong intervals. -/
theorem exists_drill_strong (hg : IsUnit g) :
    ∃ (s : ZMod n)
      (p : ArrowWalk (Change fun a b : ZMod n ↦ ProgressionClock.strong g a b = true) s s),
      p.IsEulerianCircuit ∧ p.length = n * (strongSteps g).card := by
  have hconn := (Dynamics.isIrreducible_markovAdjMatrix_iff _).1 (isIrreducible_strong g hg)
  obtain ⟨s, p, hp⟩ :=
    exists_drill (r := fun a b : ZMod n ↦ ProgressionClock.strong g a b = true)
    (fun a b h => by rwa [ProgressionClock.strong_comm]) fun a b => (hconn a b).to_reflTransGen
  refine ⟨s, p, hp, ?_⟩
  rw [length_drill hp]
  simp only [← Nat.card_eq_fintype_card, card_strong, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  rw [Nat.card_zmod]

/-- On twelve notes with the fifth of 7: a drill of 72 strong moves. -/
theorem exists_drill_strong_twelve :
    ∃ (s : ZMod 12)
      (p : ArrowWalk (Change fun a b : ZMod 12 ↦ ProgressionClock.strong 7 a b = true) s s),
      p.IsEulerianCircuit ∧ p.length = 72 := by
  obtain ⟨s, p, hp, hl⟩ :=
    exists_drill_strong (7 : ZMod 12) (IsUnit.of_mul_eq_one 7 (by decide))
  refine ⟨s, p, hp, ?_⟩
  rw [hl]
  have : (strongSteps (7 : ZMod 12)).card = 6 := by decide
  rw [this]

end Strong

section Complete

variable {k : ℕ}

/-- Every change between two different chords. -/
abbrev allChanges (u v : Fin k) : Prop := u ≠ v

theorem card_ne (v : Fin k) : Fintype.card {w // allChanges v w} = k - 1 := by
  simp [allChanges, Fintype.card_subtype_compl]

theorem card_change_ne (u v : Fin k) :
    Fintype.card (Change allChanges u v) = if u ≠ v then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · simp only [ne_eq, not_not] at h; subst h; simp

/-- **Every change between `k` chords** (`k ≥ 2`): a drill of `k (k - 1)` changes. -/
theorem exists_drill_complete (hk : 2 ≤ k) :
    ∃ (s : Fin k) (p : ArrowWalk (Change (allChanges (k := k))) s s),
      p.IsEulerianCircuit ∧ p.length = k * (k - 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨s, p, hp⟩ := exists_drill (r := allChanges (k := k)) (fun _ _ h => Ne.symm h)
    fun a b => by
      by_cases h : a = b
      · subst h; exact .refl
      · exact .single h
  refine ⟨s, p, hp, ?_⟩
  rw [length_drill hp]
  simp

/-- The reduced Laplacian of all changes between `k` chords has determinant `k ^ (k - 2)`: the
number of spanning arborescences towards a chord (Cayley's count of trees). -/
theorem det_reduced_complete (hk : 2 ≤ k) (s : Fin k) :
    ((outLaplacian (fun u v : Fin k ↦ (Fintype.card (Change allChanges u v) : ℤ))).submatrix
      ((↑) : {v // v ≠ s} → Fin k) (↑)).det = (k : ℤ) ^ (k - 2) := by
  have hcard : Fintype.card {v : Fin k // v ≠ s} = k - 1 := by
    simp [Fintype.card_subtype_compl]
  have hM :
      (outLaplacian (fun u v : Fin k ↦ (Fintype.card (Change allChanges u v) : ℤ))).submatrix
      ((↑) : {v // v ≠ s} → Fin k) (↑) =
        (k : ℤ) • (1 : Matrix {v // v ≠ s} {v // v ≠ s} ℤ) +
          Matrix.vecMulVec (fun _ ↦ -1) (fun _ ↦ 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, outLaplacian_apply, card_change_ne, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Subtype.ext_iff]
    by_cases h : (i : Fin k) = j
    · have hs :
          ∑ x : Fin k, ((if (i : Fin k) ≠ x then 1 else 0 : ℕ) : ℤ) = (k : ℤ) - 1 := by
        push_cast
        rw [Finset.sum_boole, Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
        simp
      simp only [h, ite_true, ne_eq, not_true_eq_false, ite_false] at hs ⊢
      rw [hs]
      simp
      omega
    · simp [h]
  rw [hM, Matrix.det_add_vecMulVec, Matrix.det_smul, Matrix.det_one, Matrix.adjugate_smul,
    Matrix.adjugate_one, hcard]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  simp only [dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul, smul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
  push_cast
  ring

/-- **Counting the drills through every change between `k` chords** (`k ≥ 2`): with a given
first change there are `k ^ (k - 2) · ((k - 2)!) ^ k` of them, by the BEST theorem and Cayley's
count of trees. -/
theorem card_drills_complete (hk : 2 ≤ k) {s t : Fin k} (e : Change allChanges s t) :
    Nat.card {p : ArrowWalk (Change (allChanges (k := k))) s s //
      p.IsEulerianCircuit ∧ p.arrows.head? = some ⟨s, t, e⟩} =
        k ^ (k - 2) * ((k - 2).factorial) ^ k := by
  have hout : ∀ v, outDegree (Change (allChanges (k := k))) v = k - 1 :=
    fun v => (outDegree_change _ v).trans (card_ne v)
  have h := ArrowWalk.card_isEulerianCircuit_head_eq_det_mul
    (inDegree_eq_outDegree fun _ _ h => Ne.symm h) (fun v => by rw [hout]; omega) e
  rw [det_reduced_complete hk s] at h
  simp only [hout, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show k - 1 - 1 = k - 2 by omega] at h
  exact_mod_cast h

/-- Three chords: three drills start with a given change. -/
example {s t : Fin 3} (e : Change allChanges s t) :
    Nat.card {p : ArrowWalk (Change (allChanges (k := 3))) s s //
      p.IsEulerianCircuit ∧ p.arrows.head? = some ⟨s, t, e⟩} = 3 := by
  rw [card_drills_complete (by norm_num) e]; rfl

/-- Six chords: 247 669 456 896 drills start with a given change. -/
example {s t : Fin 6} (e : Change allChanges s t) :
    Nat.card {p : ArrowWalk (Change (allChanges (k := 6))) s s //
      p.IsEulerianCircuit ∧ p.arrows.head? = some ⟨s, t, e⟩} = 247669456896 := by
  rw [card_drills_complete (by norm_num) e]; rfl

end Complete

section ReturnFree

open Equiv Finset

/-- A permutation that keeps each fibre of `p`, has no fixed point, and has fibres of three
points, turns each fibre round in three steps. -/
theorem _root_.Equiv.Perm.pow_three_apply_of_card_fiber_eq_three {α β : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] {p : α → β} {σ : Perm α} (hp : ∀ x, p (σ x) = p x)
    (hfix : ∀ x, σ x ≠ x)
    (hcard : ∀ x, #{y | p y = p x} = 3) (x : α) : (σ ^ 3) x = x := by
  set F : Finset α := {y | p y = p x} with hF
  have mem : ∀ y, y ∈ F ↔ p y = p x := fun y => by simp [hF]
  have h1 := mem (σ x) |>.2 (hp x)
  have h2 := mem (σ (σ x)) |>.2 ((hp _).trans (hp x))
  have h3 := mem (σ (σ (σ x))) |>.2 ((hp _).trans ((hp _).trans (hp x)))
  have h0 := mem x |>.2 rfl
  have hne2 : σ (σ x) ≠ x := by
    intro hxx
    have hsub : ({x, σ x} : Finset α) ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · have := hcard x
        rw [← hF, ← h, Finset.card_pair (hfix x).symm] at this
        omega
    obtain ⟨y, hyF, hy⟩ := Finset.exists_of_ssubset hsub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have hσy : σ y ∈ F := (mem _).2 ((hp y).trans ((mem y).1 hyF))
    have hne1 : σ y ≠ x := fun h => hy.2 (σ.injective (h.trans hxx.symm))
    have hne1' : σ y ≠ σ x := fun h => hy.1 (σ.injective h)
    have hle : #(F \ {x, σ x}) ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hsub.subset, hcard x, Finset.card_pair (hfix x).symm]
    exact hfix y (Finset.card_le_one.1 hle _ (by simp [hσy, hne1, hne1'])
      _ (by simp [hyF, hy.1, hy.2]))
  have hT : ({x, σ x, σ (σ x)} : Finset α) = F := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · rw [hcard x, Finset.card_eq_three.2 ⟨x, σ x, σ (σ x), (hfix x).symm, hne2.symm,
        (hfix (σ x)).symm, rfl⟩]
  rw [← hT] at h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  rw [pow_three, Perm.mul_apply, Perm.mul_apply]
  rcases h3 with h | h | h
  · exact h
  · exact absurd (σ.injective h) hne2
  · exact absurd h (hfix _)

/-- A permutation that keeps each fibre of `p`, has no fixed point, and has fibres of two
points, swaps each fibre. -/
theorem _root_.Equiv.Perm.apply_apply_of_card_fiber_eq_two {α β : Type*} [Fintype α]
    [DecidableEq α] [DecidableEq β] {p : α → β} {σ : Perm α} (hp : ∀ x, p (σ x) = p x)
    (hfix : ∀ x, σ x ≠ x)
    (hcard : ∀ x, #{y | p y = p x} = 2) (x : α) : σ (σ x) = x := by
  set F : Finset α := {y | p y = p x} with hF
  have mem : ∀ y, y ∈ F ↔ p y = p x := fun y => by simp [hF]
  have hT : ({x, σ x} : Finset α) = F := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (mem _).2 rfl
      · exact (mem _).2 (hp x)
    · rw [hcard x, Finset.card_pair (hfix x).symm]
  have h2 := (mem (σ (σ x))).2 ((hp _).trans (hp x))
  rw [← hT] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with h | h
  · exact h
  · exact absurd h (hfix _)

/-- A permutation whose cube is the identity is even. -/
theorem _root_.Equiv.Perm.sign_eq_one_of_pow_three {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α}
    (h : σ ^ 3 = 1) : Perm.sign σ = 1 := by
  have h' := congrArg Perm.sign h
  rw [map_pow, map_one] at h'
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1
  · exact h1
  · rw [h1] at h'; exact absurd h' (by decide)

/-- A cyclic order of all the points of a type of at least two points is odd or even with the
number of points: it is one cycle through all of them. -/
theorem _root_.Equiv.Perm.sign_of_isCycleOn_univ {α : Type*} [Fintype α] [DecidableEq α]
    {f : Perm α} (hf : f.IsCycleOn Set.univ) (h : 2 ≤ Fintype.card α) :
    Perm.sign f = -(-1) ^ Fintype.card α := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  have hnt : (Set.univ : Set α).Nontrivial := ⟨a, trivial, b, trivial, hab⟩
  have hne : ∀ x, f x ≠ x := fun x => hf.apply_ne hnt (Set.mem_univ x)
  have hc : f.IsCycle := ⟨a, hne a, fun y _ => hf.2 (Set.mem_univ a) (Set.mem_univ y)⟩
  rw [hc.sign]
  congr
  exact Finset.eq_univ_of_forall fun x => by simp [hne x]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Turning a change round: the same edge played the other way. -/
def turnRound : Perm G.Dart := SimpleGraph.Dart.symm_involutive.toPerm _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp]
theorem turnRound_apply (d : G.Dart) : turnRound G d = d.symm := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem turnRound_mul_self : turnRound G * turnRound G = 1 :=
  Perm.ext fun d => by simp [Perm.mul_apply]

/-- Turning changes round is odd or even with the number of edges: it swaps the two directions
of each edge. -/
theorem sign_turnRound : Perm.sign (turnRound G) = (-1) ^ #G.edgeFinset := by
  have hm : IsPerfectMatching (turnRound G) :=
    isPerfectMatching_iff.2 ⟨fun d => by simp, fun d => by simpa using d.symm_ne⟩
  have h2 := hm.two_mul_orbitCount
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges] at h2
  rw [Perm.sign_eq_neg_one_pow_card_sub_orbitCount, G.dart_card_eq_twice_card_edges]
  congr 1
  omega

/-- **A drill that never steps straight back**, given by its successor: the change played after
`d` starts where `d` ends, is never `d` played back, and following successors from any change
runs through all the changes (both directions of every edge) once before it comes back. -/
def IsReturnFreeDrill (next : Perm G.Dart) : Prop :=
  (∀ d, (next d).fst = d.snd) ∧ (∀ d, next d ≠ d.symm) ∧ next.IsCycleOn Set.univ

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The turn at each chord: from the change `d` out of a chord, turn `d` round and take its
successor. It keeps the chord and has no fixed point. -/
theorem turn_fst {next : Perm G.Dart} (h : IsReturnFreeDrill next) (d : G.Dart) :
    ((next * turnRound G) d).fst = d.fst := by
  simp [h.1]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem turn_ne {next : Perm G.Dart} (h : IsReturnFreeDrill next) (d : G.Dart) :
    (next * turnRound G) d ≠ d := by
  simpa using h.2.1 d.symm

theorem sign_next {next : Perm G.Dart} (hn : 2 ≤ #G.edgeFinset) (h : IsReturnFreeDrill next) :
    Perm.sign (next * turnRound G) * (-1) ^ #G.edgeFinset = -1 := by
  have hs := Perm.sign_of_isCycleOn_univ h.2.2 (by rw [G.dart_card_eq_twice_card_edges]; omega)
  rw [G.dart_card_eq_twice_card_edges, pow_mul] at hs
  rw [← sign_turnRound, ← map_mul, mul_assoc, turnRound_mul_self, mul_one, hs]
  simp

/-- **No drill that never steps straight back when every chord has three changes and the
number of edges is even** (Wixey and Sturman's sign argument): the turns are even (each is a
turn of three), turning round has the sign of the number of edges, and one cycle through
an even number of changes is odd. -/
theorem odd_card_edgeFinset {next : Perm G.Dart} (h3 : ∀ v, G.degree v = 3)
    (hn : 2 ≤ #G.edgeFinset) (h : IsReturnFreeDrill next) : Odd #G.edgeFinset := by
  have hcard : ∀ d : G.Dart, #{e : G.Dart | e.fst = d.fst} = 3 := fun d => by
    rw [G.dart_fst_fiber_card_eq_degree, h3]
  have hpow : (next * turnRound G) ^ 3 = 1 := Perm.ext fun d =>
    Perm.pow_three_apply_of_card_fiber_eq_three (turn_fst h) (turn_ne h) hcard d
  have hs := sign_next hn h
  rw [Perm.sign_eq_one_of_pow_three hpow, one_mul] at hs
  rcases Nat.even_or_odd #G.edgeFinset with he | ho
  · rw [he.neg_one_pow] at hs; exact absurd hs (by decide)
  · exact ho

/-- **No drill that never steps straight back when every chord has two changes**: the walk
around a cycle of chords goes on in one direction. -/
theorem not_isReturnFreeDrill_of_degree_two {next : Perm G.Dart} (h2 : ∀ v, G.degree v = 2)
    (hn : 2 ≤ #G.edgeFinset) : ¬ IsReturnFreeDrill next := by
  intro h
  have hcard : ∀ d : G.Dart, #{e : G.Dart | e.fst = d.fst} = 2 := fun d => by
    rw [G.dart_fst_fiber_card_eq_degree, h2]
  have hm : IsPerfectMatching (next * turnRound G) := isPerfectMatching_iff.2 ⟨fun d =>
    Perm.apply_apply_of_card_fiber_eq_two (turn_fst h) (turn_ne h) hcard d, turn_ne h⟩
  have ho := hm.two_mul_orbitCount
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges] at ho
  have hs := sign_next hn h
  rw [Perm.sign_eq_neg_one_pow_card_sub_orbitCount, G.dart_card_eq_twice_card_edges,
    show 2 * #G.edgeFinset - orbitCount (next * turnRound G) = #G.edgeFinset by omega,
    ← pow_add, ← two_mul, pow_mul] at hs
  simp at hs

end ReturnFree

section ReturnFreeExamples

open Equiv Finset

/-- Triad graphs with an even number of notes: no drill that never steps straight back (it
has `3 n` edges). P, L, R on twelve notes is one. -/
theorem not_isReturnFreeDrill_triad {n : ℕ} [NeZero n] {c : Fin 3 → ZMod n}
    (hc : Function.Injective c) (hn : Even n) (next : Perm (FairClock.triad c).Dart) :
    ¬ IsReturnFreeDrill next := by
  intro h
  have hdeg : ∀ x, (FairClock.triad c).degree x = 3 := fun x => by
    rw [← SimpleGraph.card_neighborSet_eq_degree]; exact card_adj_triad hc x
  have hsum := (FairClock.triad c).sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
    Fintype.card_bool, smul_eq_mul] at hsum
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hE : #(FairClock.triad c).edgeFinset = 3 * n := by omega
  have := odd_card_edgeFinset hdeg (by omega) h
  rw [hE] at this
  exact (Nat.not_even_iff_odd.2 this) (hn.mul_left 3)

/-- P, L, R: no drill that never steps straight back. -/
theorem not_isReturnFreeDrill_plr
    (next : Perm (FairClock.triad (![0, 4, 9] : Fin 3 → ZMod 12)).Dart) :
    ¬ IsReturnFreeDrill next :=
  not_isReturnFreeDrill_triad (by decide) (by decide) next

/-- Every change between four chords: no drill that never steps straight back (six edges). -/
theorem not_isReturnFreeDrill_four (next : Perm (⊤ : SimpleGraph (Fin 4)).Dart) :
    ¬ IsReturnFreeDrill next := fun h => by
  have := odd_card_edgeFinset (fun v => by simp [SimpleGraph.complete_graph_degree])
    (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide) h
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at this
  exact absurd this (by decide)

/-- Every change between three chords: no drill that never steps straight back. -/
theorem not_isReturnFreeDrill_three (next : Perm (⊤ : SimpleGraph (Fin 3)).Dart) :
    ¬ IsReturnFreeDrill next :=
  not_isReturnFreeDrill_of_degree_two (fun v => by simp [SimpleGraph.complete_graph_degree])
    (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide)

/-! ### Drills that never step straight back, from a table

For every change between `k` chords, a drill is given by a table `f`: after the change from
`u` to `v` comes the change from `v` to `f u v`; the table `g` goes back, the change before the
one from `u` to `v` is from `g u v` to `u`. -/

/-- The successor of a change, read in the table. -/
def tableStep {k : ℕ} (f : Fin k → Fin k → Fin k) (x : Fin k × Fin k) : Fin k × Fin k :=
  (x.2, f x.1 x.2)

/-- The drill of a table, as a permutation of the changes. -/
def tableDrill {k : ℕ} (f g : Fin k → Fin k → Fin k) (hf : ∀ u v, u ≠ v → v ≠ f u v)
    (hg : ∀ u v, u ≠ v → g u v ≠ u) (hgf : ∀ u v, u ≠ v → g v (f u v) = u)
    (hfg : ∀ u v, u ≠ v → f (g u v) u = v) : Perm (⊤ : SimpleGraph (Fin k)).Dart where
  toFun d := ⟨(d.snd, f d.fst d.snd), hf _ _ d.adj⟩
  invFun d := ⟨(g d.fst d.snd, d.fst), hg _ _ d.adj⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext (hgf _ _ d.adj) rfl)
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (hfg _ _ d.adj))

theorem isReturnFreeDrill_tableDrill {k : ℕ} (f g : Fin k → Fin k → Fin k) (hf hg hgf hfg)
    (hk : 2 ≤ k) (hback : ∀ u v, u ≠ v → f u v ≠ u)
    (hcyc : ∀ u v, u ≠ v → ∃ i < k * k,
      (tableStep f)^[i] (⟨0, by omega⟩, ⟨1, by omega⟩) = (u, v)) :
    IsReturnFreeDrill (tableDrill f g hf hg hgf hfg) := by
  refine ⟨fun _ => rfl, fun d h => hback _ _ d.adj
    (by simpa [tableDrill] using congrArg (fun x => x.toProd.2) h), ?_⟩
  have hiter : ∀ (i : ℕ) (d : (⊤ : SimpleGraph (Fin k)).Dart),
      ((tableDrill f g hf hg hgf hfg ^ i) d).toProd = (tableStep f)^[i] d.toProd := by
    intro i
    induction i with
    | zero => intro d; rfl
    | succ i ih =>
      intro d
      rw [pow_succ, Perm.mul_apply, ih, Function.iterate_succ_apply]
      rfl
  let d₀ : (⊤ : SimpleGraph (Fin k)).Dart :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  have hreach : ∀ d, (tableDrill f g hf hg hgf hfg).SameCycle d₀ d := fun d => by
    obtain ⟨i, -, hi⟩ := hcyc _ _ d.adj
    exact ⟨i, SimpleGraph.Dart.ext _ _ (by rw [zpow_natCast, hiter]; exact hi)⟩
  exact ⟨Set.bijOn_univ.2 (Equiv.bijective _), fun x _ y _ => (hreach x).symm.trans (hreach y)⟩

/-- **A drill through every change between five chords that never steps straight back**:
the chords `0 1 2 0 3 1 0 2 1 4 2 3 0 4 3 2 4 1 3 4`, then back to the start. -/
theorem exists_isReturnFreeDrill_five :
    ∃ next : Perm (⊤ : SimpleGraph (Fin 5)).Dart, IsReturnFreeDrill next :=
  ⟨_, isReturnFreeDrill_tableDrill
    ![![0, 2, 1, 1, 3], ![2, 0, 0, 4, 2], ![3, 4, 0, 0, 1], ![4, 0, 4, 0, 0], ![1, 3, 3, 2, 0]]
    ![![0, 4, 1, 2, 3], ![3, 0, 0, 4, 2], ![1, 0, 0, 4, 3], ![2, 0, 4, 0, 1], ![3, 2, 1, 0, 0]]
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide +kernel)⟩

/-- **A drill through every change between six chords that never steps straight back**:
the chords `0 1 2 0 3 1 0 2 1 3 0 4 1 5 2 3 4 0 5 1 4 3 5 4 2 5 3 2 4 5`, then back to the
start. -/
theorem exists_isReturnFreeDrill_six :
    ∃ next : Perm (⊤ : SimpleGraph (Fin 6)).Dart, IsReturnFreeDrill next :=
  ⟨_, isReturnFreeDrill_tableDrill
    ![![0, 2, 1, 1, 1, 1], ![2, 0, 0, 0, 3, 2], ![3, 3, 0, 4, 5, 3], ![4, 0, 4, 0, 0, 4],
      ![5, 5, 5, 5, 0, 0], ![1, 4, 3, 2, 2, 0]]
    ![![0, 5, 1, 2, 3, 4], ![3, 0, 0, 2, 5, 4], ![1, 0, 0, 5, 3, 4], ![1, 0, 5, 0, 2, 4],
      ![3, 0, 5, 1, 0, 2], ![4, 0, 1, 2, 3, 0]]
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide +kernel)⟩

end ReturnFreeExamples

end ChangeDrills
