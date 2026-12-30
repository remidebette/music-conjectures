module

public import MusicConjectures.Paths.StackSquares
public import MusicConjectures.Paths.TwoHalves

/-!
# Many copies of a cycle joined by one other cycle

The places of a commutative group are `n + 1` parts. Each is a copy of a group with a step `v`, and
each is the one before moved by `s`. On the parts there are the same Hamilton cycles `C r`. One more
cycle `K` goes through all places. It joins the copies of each `C r` into one cycle: from each part
to the next, `K` gives two edges `s` and takes an edge `v` of each of the two copies. All these
exchanges are in different classes modulo `s`, where `K` runs along `s` from one end to the other,
so that `K` stays in one piece. `TwoHalves.lean` has two parts.

* `neighborSet_iSup`: exchanges in different classes do not meet.
* `connected_parts`: the copies become one cycle.
* `connected_runs`: `K` stays one cycle.
* **`isHamiltonDecomposableInto_of_parts`**: all of them are Hamilton cycles.
-/

@[expose] public section

namespace ManyParts
open SimpleGraph TwoHalves

/-- Graphs whose edges are in different classes: around a place there is one of them at most. -/
theorem neighborSet_iSup {V Q ι : Type*} {κ : V → Q} {q : ι → Q} (inj : Function.Injective q)
    {P : ι → SimpleGraph V} (hP : ∀ i x x', (P i).Adj x x' → κ x = q i) (x : V) :
    (∀ i, κ x = q i → (⨆ i, P i).neighborSet x = (P i).neighborSet x) ∧
      ((∀ i, κ x ≠ q i) → (⨆ i, P i).neighborSet x = ∅) := by
  constructor
  · intro i hi
    ext x'
    simp only [mem_neighborSet, iSup_adj]
    refine ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨i, h⟩⟩
    rwa [← inj ((hP j _ _ h).symm.trans hi)]
  · intro h
    ext x'
    simp only [mem_neighborSet, iSup_adj, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨j, h'⟩ => h j (hP j _ _ h')

variable {A : Type*} [AddCommGroup A] {s y : A} {B : Type*} [AddCommGroup B] {v : B} {n : ℕ}
  {φ : B × Fin (n + 1) ≃ A} {β : Fin n → B} {z : Fin n → A}

/-- **The copies of a cycle joined.** The edge from `β i` to `β i + v` is taken out in the parts `i`
and `i + 1`, and two edges of `s` join the ends. -/
theorem connected_parts (up : ∀ b (i : Fin n), φ (b, i.succ) = φ (b, i.castSucc) + s)
    (next : ∀ b i, φ (b + v, i) = φ (b, i) + y) {G C : SimpleGraph B}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C)
    (h : ∀ i, C.Adj (β i) (β i + v)) (hz : ∀ i, z i = φ (β i, i.castSucc)) (s0 : s ≠ 0)
    (y0 : y ≠ 0) :
    ((double φ C \ ⨆ i, pairs (z i) (z i + y) (z i + s) (z i + y + s)) ⊔
      ⨆ i, pairs (z i) (z i + s) (z i + y) (z i + y + s)).Connected := by
  set K := (double φ C \ ⨆ i, pairs (z i) (z i + y) (z i + s) (z i + y + s)) ⊔
    ⨆ i, pairs (z i) (z i + s) (z i + y) (z i + y + s)
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  have ne' : ∀ {x : A}, x + s ≠ x + y + s := fun {x} => by rw [add_right_comm]; exact ne y0
  have z1 : ∀ i, z i + s = φ (β i, i.succ) := fun i => by rw [up, hz]
  have z2 : ∀ i, z i + y = φ (β i + v, i.castSucc) := fun i => by rw [next, hz]
  have z3 : ∀ i, z i + y + s = φ (β i + v, i.succ) := fun i => by rw [up, z2]
  have r1 : ∀ i, K.Reachable (φ (β i, i.castSucc)) (φ (β i, i.succ)) := fun i => by
    rw [← hz, ← z1]
    exact Adj.reachable (Or.inr (iSup_adj.2 ⟨i, (pairs_adj (ne s0) (ne s0)).2
      (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩))
  have r2 : ∀ i, K.Reachable (φ (β i + v, i.castSucc)) (φ (β i + v, i.succ)) := fun i => by
    rw [← z2, ← z3]
    exact Adj.reachable (Or.inr (iSup_adj.2 ⟨i, (pairs_adj (ne s0) (ne s0)).2
      (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
  -- each cycle without the edge that goes to the part before
  have cut : ∀ i : Fin (n + 1), ∃ D ≤ C, D.Connected ∧ ∀ b b', D.Adj b b' → ∀ j : Fin n,
      j.succ = i → s(b, b') ≠ s(β j, β j + v) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨C, le_rfl, hC.connected, fun b b' _ j hj => absurd hj (Fin.succ_ne_zero j)⟩
    · refine ⟨_, deleteEdges_le _, Layers.connected_deleteEdge hC (h j), fun b b' hb j' hj => ?_⟩
      rw [Fin.succ_injective _ hj]
      rw [deleteEdges_adj] at hb
      exact hb.2
  have part : ∀ i : Fin (n + 1), ∀ b b', K.Reachable (φ (b, i)) (φ (b', i)) := by
    -- an edge that stays, or one that leads through the next part
    have step : ∀ i, (∀ j : Fin n, j.castSucc = i → ∀ b b', K.Reachable (φ (b, j.succ))
        (φ (b', j.succ))) → ∀ b b', K.Reachable (φ (b, i)) (φ (b', i)) := by
      intro i nxt b b'
      obtain ⟨D, le, conn, hD⟩ := cut i
      obtain ⟨p⟩ := conn.preconnected b b'
      induction p with
      | nil => exact .rfl
      | @cons b b₁ _ hb _ ih =>
        refine Reachable.trans ?_ ih
        by_cases k : ∃ j : Fin n, j.castSucc = i ∧ s(b, b₁) = s(β j, β j + v)
        · obtain ⟨j, rfl, k⟩ := k
          have := (r1 j).trans ((nxt j rfl _ _).trans (r2 j).symm)
          rcases Sym2.eq_iff.1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [this, this.symm]
        · push Not at k
          refine Adj.reachable (Or.inl ⟨double_adj.2 ⟨rfl, le hb⟩, fun h' => ?_⟩)
          obtain ⟨j, h'⟩ := iSup_adj.1 h'
          rw [pairs_adj (ne y0) ne', z3, z1, z2, hz] at h'
          simp only [φ.injective.eq_iff, Prod.mk.injEq] at h'
          have k1 := k j
          have k2 := hD _ _ hb j
          rw [ne_eq, Sym2.eq_iff] at k1 k2
          have e1 : i = j.castSucc ↔ j.castSucc = i := eq_comm
          have e2 : i = j.succ ↔ j.succ = i := eq_comm
          rw [e1, e2] at h'
          tauto
    intro i
    induction i using Fin.reverseInduction with
    | last => exact step _ fun j hj => absurd hj (Fin.castSucc_lt_last j).ne
    | cast i ih => exact step _ fun j hj => by rw [Fin.castSucc_injective _ hj]; exact ih
  have first : ∀ i : Fin (n + 1), ∀ b, K.Reachable (φ (b, i)) (φ (0, 0)) := by
    intro i
    induction i using Fin.induction with
    | zero => exact fun b => part 0 b 0
    | succ i ih => exact fun b => (part _ b (β i)).trans ((r1 i).symm.trans (ih _))
  refine (connected_iff _).2 ⟨fun x x' => ?_, ⟨0⟩⟩
  obtain ⟨⟨b, i⟩, rfl⟩ := φ.surjective x
  obtain ⟨⟨b', i'⟩, rfl⟩ := φ.surjective x'
  exact (first i b).trans (first i' b').symm

variable {ι : Type*} {ζ : ι → A}

/-- **Exchanges in runs.** The cycle `K` has the edges of `s` from `ζ i` on, `w + 1` of them. The
first and the last are taken out, and two edges `w • s` put in. -/
theorem connected_runs {K : SimpleGraph A} (cK : K.Connected) {w : ℕ} (hy : y = w • s)
    (w1 : 0 < w) (w2 : w + 1 < addOrderOf s)
    (far : ∀ i j, ∀ k l : ℕ, ζ i + k • s = ζ j + l • s → i = j)
    (run : ∀ i, ∀ k ≤ w, K.Adj (ζ i + k • s) (ζ i + k • s + s)) :
    ((K \ ⨆ i, pairs (ζ i) (ζ i + s) (ζ i + y) (ζ i + y + s)) ⊔
      ⨆ i, pairs (ζ i) (ζ i + y) (ζ i + s) (ζ i + y + s)).Connected := by
  set M := (K \ ⨆ i, pairs (ζ i) (ζ i + s) (ζ i + y) (ζ i + y + s)) ⊔
    ⨆ i, pairs (ζ i) (ζ i + y) (ζ i + s) (ζ i + y + s)
  have s0 : s ≠ 0 := by rintro rfl; simp at w2
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  have y0 : y ≠ 0 := fun h => by
    have := Nat.le_of_dvd w1 (addOrderOf_dvd_of_nsmul_eq_zero (hy ▸ h)); omega
  have ne' : ∀ {x : A}, x + s ≠ x + y + s := fun {x} => by rw [add_right_comm]; exact ne y0
  have e1 : ∀ x : A, x = x + 0 • s := fun x => by simp
  have e2 : ∀ x : A, x + s = x + 1 • s := fun x => by simp
  have e3 : ∀ x : A, x + y + s = x + (w + 1) • s := fun x => by
    rw [succ_nsmul, hy, add_assoc]
  have hinj : ∀ {x : A} {k l : ℕ}, k ≤ w + 1 → l ≤ w + 1 → x + k • s = x + l • s → k = l :=
    fun h1 h2 h => nsmul_injOn_Iio_addOrderOf (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega))
      (add_left_cancel h)
  have inner : ∀ i k, 1 ≤ k → k < w → M.Adj (ζ i + k • s) (ζ i + (k + 1) • s) := by
    intro i k h1 h2
    have r := run i k h2.le
    rw [add_assoc, ← succ_nsmul] at r
    refine Or.inl ⟨r, fun h => ?_⟩
    obtain ⟨j, h⟩ := iSup_adj.1 h
    rw [pairs_adj (ne s0) (ne s0), e3, hy, e2] at h
    have ij : i = j := by
      rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ | ⟨h, -⟩
      exacts [far i j k 0 (h.trans (e1 _)), far i j _ _ h, far i j _ _ h, far i j _ _ h]
    subst ij
    rcases h with (⟨h, -⟩ | ⟨h, h'⟩) | ⟨h, -⟩ | ⟨h, -⟩
    · have := hinj (by omega) (by omega) (h.trans (e1 _)); omega
    · have := hinj (by omega) (by omega) (h'.trans (e1 _)); omega
    · have := hinj (by omega) (by omega) h; omega
    · have := hinj (by omega) (by omega) h; omega
  have mid : ∀ i, M.Reachable (ζ i + s) (ζ i + y) := by
    intro i
    have : ∀ k, 1 ≤ k → k ≤ w → M.Reachable (ζ i + s) (ζ i + k • s) := by
      intro k h1
      induction k, h1 using Nat.le_induction with
      | base => intro _; rw [one_nsmul]
      | succ k h1 ih => exact fun h2 => (ih (by omega)).trans (inner i k h1 (by omega)).reachable
    rw [hy]; exact this w w1 le_rfl
  have g1 : ∀ i, M.Reachable (ζ i) (ζ i + y) := fun i => Adj.reachable (Or.inr (iSup_adj.2
    ⟨i, (pairs_adj (ne y0) ne').2 (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩))
  have g2 : ∀ i, M.Reachable (ζ i + s) (ζ i + y + s) := fun i => Adj.reachable (Or.inr (iSup_adj.2
    ⟨i, (pairs_adj (ne y0) ne').2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
  have edge : ∀ {x x'}, K.Adj x x' → M.Reachable x x' := by
    intro x x' h
    by_cases k : (⨆ i, pairs (ζ i) (ζ i + s) (ζ i + y) (ζ i + y + s)).Adj x x'
    · obtain ⟨i, k⟩ := iSup_adj.1 k
      rw [pairs_adj (ne s0) (ne s0)] at k
      have h1 := (g1 i).trans (mid i).symm
      have h2 := (mid i).symm.trans (g2 i)
      rcases k with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h1, h1.symm, h2, h2.symm]
    · exact Adj.reachable (Or.inl ⟨h, k⟩)
  refine (connected_iff _).2 ⟨fun x x' => ?_, cK.nonempty⟩
  obtain ⟨p⟩ := cK.preconnected x x'
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (edge h).trans ih

/-- **Many parts.** The Hamilton cycles `C r`, the same on each of the `n + 1` parts, and a cycle
`K` that runs along `s` in one class for each `r` and each part but the last. Together they split
into `k + 1` Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_parts [Finite A] {k : ℕ}
    (up : ∀ b (i : Fin n), φ (b, i.succ) = φ (b, i.castSucc) + s)
    (next : ∀ b i, φ (b + v, i) = φ (b, i) + y) {G : SimpleGraph B} {C : Fin k → SimpleGraph B}
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (dC : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) {K : SimpleGraph A}
    (hK : ∀ x, (K.neighborSet x).encard = 2) (cK : K.Connected)
    (dK : ∀ r, Disjoint (double φ (C r)) K) {β : Fin k → Fin n → B}
    (h : ∀ r i, (C r).Adj (β r i) (β r i + v)) {w : ℕ} (hy : y = w • s)
    (w1 : 2 ≤ w) (w2 : w + 1 < addOrderOf s)
    (far : ∀ r i r' i', ∀ k l : ℕ,
      φ (β r i, i.castSucc) + k • s = φ (β r' i', i'.castSucc) + l • s → r = r' ∧ i = i')
    (run : ∀ r i, ∀ k ≤ w, K.Adj (φ (β r i, i.castSucc) + k • s)
      (φ (β r i, i.castSucc) + k • s + s)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto ((⨆ r, double φ (C r)) ⊔ K) (k + 1) := by
  let z : Fin k → Fin n → A := fun r i => φ (β r i, i.castSucc)
  have s0 : s ≠ 0 := by rintro rfl; simp at w2
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  have y0 : y ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero (hy ▸ h)); omega
  have ne' : ∀ {x : A}, x + s ≠ x + y + s := fun {x} => by rw [add_right_comm]; exact ne y0
  have ys : y ≠ s := fun h => by
    have := nsmul_injOn_Iio_addOrderOf (x := s) (Set.mem_Iio.2 (show w < addOrderOf s by omega))
      (Set.mem_Iio.2 (show 1 < addOrderOf s by omega)) (by simp only [one_nsmul]; rw [← hy, h])
    omega
  have ysz : y + s ≠ 0 := fun h => by
    rw [hy, ← succ_nsmul] at h
    have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h); omega
  have z1 : ∀ r i, z r i + s = φ (β r i, i.succ) := fun r i => (up _ _).symm
  have z2 : ∀ r i, z r i + y = φ (β r i + v, i.castSucc) := fun r i => (next _ _).symm
  have z3 : ∀ r i, z r i + y + s = φ (β r i + v, i.succ) := fun r i => by rw [z2, up]
  -- the edges of an exchange are in one class
  have a1 : ∀ a : A, LiftedTours.cls s (a + s) = LiftedTours.cls s a := fun a =>
    LiftedTours.cls_add_self a
  have a2 : ∀ a : A, LiftedTours.cls s (a + y) = LiftedTours.cls s a := fun a => by
    rw [hy]; exact LiftedTours.cls_height a w
  have g1 : ∀ r i x x', (pairs (z r i) (z r i + y) (z r i + s) (z r i + y + s)).Adj x x' →
      LiftedTours.cls s x = LiftedTours.cls s (z r i) := by
    intro r i x x' h
    rw [pairs_adj (ne y0) ne'] at h
    rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [h, a1, a2]
  have c1 : ∀ r i x x', (pairs (z r i) (z r i + s) (z r i + y) (z r i + y + s)).Adj x x' →
      LiftedTours.cls s x = LiftedTours.cls s (z r i) := by
    intro r i x x' h
    rw [pairs_adj (ne s0) (ne s0)] at h
    rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ | ⟨h, -⟩ <;> simp only [h, a1, a2]
  -- different exchanges are in different classes
  have dif : ∀ {r i r' i'}, LiftedTours.cls s (z r i) = LiftedTours.cls s (z r' i') →
      r = r' ∧ i = i' := by
    intro r i r' i' h
    obtain ⟨l, hl⟩ := LiftedTours.cls_eq.1 h
    obtain ⟨n', hn'⟩ := mem_multiples_iff_mem_zmultiples.2 (AddSubgroup.zsmul_mem_zmultiples s l)
    exact far r i r' i' n' 0 (by rw [zero_smul, add_zero]; exact (hl.trans (by rw [← hn'])).symm)
  refine LayerStages.isHamiltonDecomposableInto_of_exchange (A := fun r => double φ (C r))
    (g := fun r => ⨆ i, pairs (z r i) (z r i + y) (z r i + s) (z r i + y + s))
    (t := fun r => ⨆ i, pairs (z r i) (z r i + s) (z r i + y) (z r i + y + s)) hK
    (fun r => encard_double fun b => ?_) (fun r r' h' => ?_) dK (fun r => iSup_le fun i => ?_)
    (fun r => iSup_le fun i => ?_) (fun r r' h' => ?_) (fun r x => ?_)
    (fun x x' => by rw [sup_adj, iSup_adj]) (fun r => connected_parts up next (hC r) (h r)
      (fun _ => rfl) s0 y0) ?_
  · exact (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2 b
  · rw [disjoint_left]
    exact fun x x' h1 h2 => disjoint_left.1 (dC r r' h') _ _ h1.2 h2.2
  · intro x x' h'
    rw [pairs_adj (ne y0) ne', z3, z1, z2] at h'
    have k := h r i
    rcases h' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [double_adj.2 ⟨rfl, k⟩, double_adj.2 ⟨rfl, k.symm⟩, double_adj.2 ⟨rfl, k⟩,
      double_adj.2 ⟨rfl, k.symm⟩]
  · intro x x' h'
    rw [pairs_adj (ne s0) (ne s0)] at h'
    have k1 := run r i 0 (by omega)
    have k2 := run r i w le_rfl
    rw [zero_smul, add_zero] at k1
    rw [← hy] at k2
    rcases h' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [k1, k1.symm, k2, k2.symm]
  · rw [disjoint_left]
    intro x x' h1 h2
    obtain ⟨i, h1⟩ := iSup_adj.1 h1
    obtain ⟨i', h2⟩ := iSup_adj.1 h2
    exact h' (dif ((c1 _ _ _ _ h1).symm.trans (c1 _ _ _ _ h2))).1
  · have inj : Function.Injective fun i => LiftedTours.cls s (z r i) := fun i i' h => (dif h).2
    obtain ⟨p1, p2⟩ := neighborSet_iSup inj (g1 r) x
    obtain ⟨p3, p4⟩ := neighborSet_iSup inj (c1 r) x
    by_cases hx : ∃ i, LiftedTours.cls s x = LiftedTours.cls s (z r i)
    · obtain ⟨i, hi⟩ := hx
      rw [p1 i hi, p3 i hi]
      refine encard_pairs (ne y0) ne' (ne s0) (ne s0) ?_ ?_ x
      · rw [add_assoc]; exact ne ysz
      · exact fun h => ys (add_left_cancel h)
    · push Not at hx
      rw [p2 hx, p4 hx]
  · have := connected_runs (ι := Fin k × Fin n) (ζ := fun q => z q.1 q.2) cK hy (by omega) w2
      (fun q q' a b h => Prod.ext (far _ _ _ _ a b h).1 (far _ _ _ _ a b h).2)
      (fun q => run q.1 q.2)
    simpa only [iSup_prod] using this

end ManyParts
