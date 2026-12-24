module

public import KnownResults.Combinatorics.Graph.SpanningTreeDivisibility
public import MusicConjectures.Chords.SandpileGroupGraphs
public import MusicConjectures.Paths.TriadCycles
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree

/-!
# The number of triads divides the number of spanning trees of the triad graph

On a note clock of `n` notes with three move offsets `c`, the triad graph `FairClock.triad c` has
the `n` major and the `n` minor triads, a major triad on `a` being joined to the minor triads on
`a + c i` (P, L, R on 12 notes for the offsets `0, 4, 9`). Its symmetries carry any triad to any
other, so the divisibility of `KnownResults/Combinatorics/Graph/SpanningTreeDivisibility.lean`
applies to its `2 n` vertices, and `4 ∣ 2 n` exactly when `n` is even:

* `FairClock.card_dvd_numSpanningTrees_triad`: for every even `n`, the number `2 n` of triads
  divides the number of spanning trees; `FairClock.dvd_numSpanningTrees_plr`: 24 divides it for
  P, L, R on 12 notes.
* `FairClock.dvd_numSpanningTrees_triad`: for every `n`, the number `n` of notes divides it. For
  odd `n` one cannot say more: on 5 notes the offsets `0, 1, 3` give 1815 spanning trees, an odd
  number (computed, not proved here).

These hold for every choice of offsets; when the graph is not connected the count is zero.

**With the sandpile groups.** For three different offsets that reach every note, the count is the
order of the triads' sandpile group (`natCard_intCriticalGroup_lapTriad_eq_numSpanningTrees`,
Kirchhoff's theorem for `Sandpile.lapTriad`), which is three times the order of the notes'
(`Sandpile.threeTimes`). So for even `n`:

* `Sandpile.two_mul_dvd_natCard_lapTriad`: `2 n` divides the order of the triads' group.
* `Sandpile.two_mul_dvd_three_mul_natCard_lapNote`: `2 n` divides three times the order of the
  notes' group, and `Sandpile.two_mul_dvd_natCard_lapNote`: it divides that order itself when `n`
  is not a multiple of 3.

**Sources.** The divisibility: L. Gillibert's Tree Divisibility Conjecture, proved by yxchen-leo
(references in the `KnownResults` file). The order of the group as the number of spanning trees:
references in `Chords/Sandpile.lean`. The application to triads is ours.
-/

@[expose] public section

open SimpleGraph

namespace FairClock

variable {n : ℕ} [NeZero n] (c : Fin 3 → ZMod n)

omit [NeZero n] in
/-- The triad graph is vertex-transitive, in Tau Ceti's sense. -/
theorem isVertexTransitive_triad : (triad c).IsVertexTransitive :=
  isVertexTransitive_iff.2 (TriadCycles.vertexTransitive_triad c)

/-- There are `2 n` triads on a note clock of `n` notes. -/
theorem card_triads : Fintype.card (ZMod n × Bool) = 2 * n := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, mul_comm]

/-- **The number of triads divides the number of spanning trees of the triad graph**, on every
note clock with an even number of notes. -/
theorem card_dvd_numSpanningTrees_triad (hn : Even n) : 2 * n ∣ (triad c).numSpanningTrees := by
  rw [← card_triads (n := n)]
  refine (isVertexTransitive_triad c).card_dvd_numSpanningTrees ?_
  rw [card_triads]
  exact Nat.mul_dvd_mul_left 2 hn.two_dvd

/-- 24 divides the number of spanning trees of the graph of the 24 triads under P, L, R. -/
theorem dvd_numSpanningTrees_plr : 24 ∣ BackbiteTriads.plr.numSpanningTrees := by
  convert card_dvd_numSpanningTrees_triad (n := 12) ![0, 4, 9] (by decide)
  exact TriadCycles.plr_eq_triad

/-- On every note clock, the number of notes divides the number of spanning trees of the triad
graph. -/
theorem dvd_numSpanningTrees_triad : n ∣ (triad c).numSpanningTrees := by
  have h := (isVertexTransitive_triad c).card_dvd_two_mul_numSpanningTrees
  rw [card_triads] at h
  exact Nat.dvd_of_mul_dvd_mul_left two_pos h

end FairClock

namespace Sandpile

open Matrix FairClock

variable {n : ℕ} [NeZero n]

/-- Major triads on the left, minor triads on the right. -/
private def sideEquiv (n : ℕ) : ZMod n ⊕ ZMod n ≃ ZMod n × Bool where
  toFun := Sum.elim (·, false) (·, true)
  invFun x := if x.2 then .inr x.1 else .inl x.1
  left_inv x := by cases x <;> simp
  right_inv x := by rcases x with ⟨a, _ | _⟩ <;> simp

omit [NeZero n] in
private theorem biadj_apply (c : Fin 3 → ZMod n) (hc : Function.Injective c) (a b : ZMod n) :
    biadj c a b = if ∃ i, b = a + c i then 1 else 0 := by
  simp only [biadj, Matrix.sum_apply, shift_apply]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), ite_eq_left rfl]
    exact ite_eq_right fun h => hj (hc (add_left_cancel h)).symm
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => h ⟨i, hi⟩

omit [NeZero n] in
private theorem adj_major_minor (c : Fin 3 → ZMod n) (a b : ZMod n) :
    (triad c).Adj (a, false) (b, true) ↔ ∃ i, b = a + c i := by
  simp [triad, rel]

omit [NeZero n] in
private theorem not_adj_same (c : Fin 3 → ZMod n) (a b : ZMod n) (s : Bool) :
    ¬ (triad c).Adj (a, s) (b, s) := by
  cases s <;> simp [triad, rel]

private theorem degree_triad (c : Fin 3 → ZMod n) (hc : Function.Injective c)
    (x : ZMod n × Bool) : (triad c).degree x = 3 := by
  obtain ⟨a, _ | _⟩ := x
  · have h : (triad c).neighborFinset (a, false) = Finset.univ.image fun i => (a + c i, true) := by
      ext ⟨b, _ | _⟩
      · simp [not_adj_same]
      · simp [adj_major_minor, eq_comm]
    rw [← card_neighborFinset_eq_degree, h, Finset.card_image_of_injective _ fun i j hij =>
      hc (add_left_cancel (congrArg Prod.fst hij)), Finset.card_univ, Fintype.card_fin]
  · have h : (triad c).neighborFinset (a, true) = Finset.univ.image fun i => (a - c i, false) := by
      ext ⟨b, _ | _⟩
      · simp [(triad c).adj_comm (a, true), adj_major_minor, sub_eq_iff_eq_add]
      · simp [not_adj_same]
    rw [← card_neighborFinset_eq_degree, h, Finset.card_image_of_injective _ fun i j hij =>
      hc (sub_right_injective (congrArg Prod.fst hij)), Finset.card_univ, Fintype.card_fin]

/-- **The matrix `lapTriad` is the Laplacian of the triad graph** when the three offsets are
different (equal offsets give a double edge, which the simple graph `triad c` forgets). Rows and
columns are matched by `Sum.elim (·, false) (·, true)`: major triads left, minor triads right. -/
theorem lapMatrix_triad_apply (c : Fin 3 → ZMod n) (hc : Function.Injective c)
    (x y : ZMod n ⊕ ZMod n) :
    (triad c).lapMatrix ℤ (Sum.elim (·, false) (·, true) x) (Sum.elim (·, false) (·, true) y) =
      lapTriad (3 : ℤ) (biadj c) x y := by
  rcases x with a | a <;> rcases y with b | b <;>
    simp [lapMatrix, degMatrix, lapTriad, Matrix.diagonal_apply, Matrix.ofNat_apply,
      degree_triad c hc, not_adj_same, adj_major_minor, biadj_apply c hc,
      (triad c).adj_comm (a, true)]

/-- When the differences of the offsets reach every note, the triad graph is connected. -/
theorem connected_triad_of_closure (c : Fin 3 → ZMod n)
    (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) : (triad c).Connected := by
  refine (TriadCycles.connected_triad_iff c).2 (TriadCycles.closure_triadGens c ?_)
  obtain ⟨a, b, h⟩ := AddSubgroup.mem_closure_pair.1 (hconn ▸ AddSubgroup.mem_top (1 : ZMod n))
  exact ⟨a, b, by simpa [zsmul_eq_mul] using h⟩

/-- **The order of the triads' sandpile group is the number of spanning trees of the triad
graph**, for three different offsets that reach every note (Kirchhoff's matrix-tree theorem). -/
theorem natCard_intCriticalGroup_lapTriad_eq_numSpanningTrees (c : Fin 3 → ZMod n)
    (hc : Function.Injective c) (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c))) =
      (triad c).numSpanningTrees := by
  have hM : lapTriad (3 : ℤ) (biadj c) =
      ((triad c).lapMatrix ℤ).submatrix (sideEquiv n) (sideEquiv n) := by
    ext x y
    exact (lapMatrix_triad_apply c hc x y).symm
  let q : ZMod n ⊕ ZMod n := .inl 0
  have hdet : ((lapTriad (3 : ℤ) (biadj c)).submatrix
      (Subtype.val : {x // x ≠ q} → _) Subtype.val).det = (triad c).numSpanningTrees := by
    rw [← det_submatrix_lapMatrix_eq_numSpanningTrees _ ℤ (sideEquiv n q), hM,
      ← det_submatrix_equiv_self ((sideEquiv n).subtypeEquiv fun x =>
        ((sideEquiv n).injective.ne_iff (x := x) (y := q)).symm)]
    rfl
  have hne : ((lapTriad (3 : ℤ) (biadj c)).submatrix
      (Subtype.val : {x // x ≠ q} → _) Subtype.val).det ≠ 0 := by
    rw [hdet]
    exact_mod_cast (numSpanningTrees_pos_iff.2 (connected_triad_of_closure c hconn)).ne'
  have e := intCriticalGroupEquivIntCokernelSubmatrixNe (lapTriad_isSymm c)
    (lapTriad_mulVec_one c) (i := q) (by simp) hne
  rw [Nat.card_congr e.toEquiv, natCard_intCokernel_of_det_ne_zero hne, hdet, Int.natAbs_natCast]

/-- **`2 n` divides the order of the triads' sandpile group**, for an even number `n` of notes
and three different offsets that reach every note. -/
theorem two_mul_dvd_natCard_lapTriad (hn : Even n) (c : Fin 3 → ZMod n)
    (hc : Function.Injective c) (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    2 * n ∣ Nat.card (Matrix.intCriticalGroup (lapTriad (3 : ℤ) (biadj c))) :=
  natCard_intCriticalGroup_lapTriad_eq_numSpanningTrees c hc hconn ▸
    card_dvd_numSpanningTrees_triad c hn

/-- For even `n`, `2 n` divides three times the order of the notes' sandpile group. -/
theorem two_mul_dvd_three_mul_natCard_lapNote (hn : Even n) (c : Fin 3 → ZMod n)
    (hc : Function.Injective c) (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    2 * n ∣ 3 * Nat.card (Matrix.intCriticalGroup (lapNote c)) :=
  threeTimes n c hconn ▸ two_mul_dvd_natCard_lapTriad hn c hc hconn

/-- For even `n` not a multiple of 3, `2 n` divides the order of the notes' sandpile group. -/
theorem two_mul_dvd_natCard_lapNote (hn : Even n) (h3 : ¬ 3 ∣ n) (c : Fin 3 → ZMod n)
    (hc : Function.Injective c) (hconn : AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤) :
    2 * n ∣ Nat.card (Matrix.intCriticalGroup (lapNote c)) := by
  refine Nat.Coprime.dvd_of_dvd_mul_left ?_ (two_mul_dvd_three_mul_natCard_lapNote hn c hc hconn)
  exact Nat.Coprime.mul_left (by decide) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm

end Sandpile
