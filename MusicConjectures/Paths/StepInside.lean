module

public import MusicConjectures.Paths.ManyParts
public import MusicConjectures.Paths.ManyQuiet
public import MusicConjectures.Paths.HalfSteps

/-!
# Eight neighbours: a step that is a multiple of another

Four steps `s`, `y`, `r`, `t` of a finite commutative group, where `y` is a multiple of `s`. The
steps `r` and `t` make two Hamilton cycles of the classes modulo `s`, which lift to two bundles of
tours. The first bundle and `s` give a Hamilton cycle and a cycle `K` through all places, which runs
along `s` in many classes with one gap in each, at a place of our choice (`ManyQuiet.lean`). The
second bundle and `y` fall into several parts, copies of one group with two steps
(`Tour.exists_parts` in `HalfSteps.lean`), and so into two sets of copies of a Hamilton cycle. `K`
joins the copies (`ManyParts.lean`).

* **`EightSteps.isHamiltonDecomposableInto_of_multiple`**: four Hamilton cycles, when `y` has order
  3 or more and the multiples of `s` are `u` times as many as those of `y`, if the number of classes
  modulo `s` is at least the order of `s` plus `4 u - 2`. On 1200 notes, the steps 48, 240, 3 and 8
  are such a set, with 48 as `s` and 240 as `y`: 48 classes, an order of 25, and `u = 5`.

`TwinSteps.lean` has the case where the multiples of `y` are those of `s`, and the case where `u` is
a power of 2, under a condition on parity. `HalfSteps.lean` has the case `u = 2`. They need few
classes.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- **Two bundles, the step `s` and a multiple `w • s`**, where `2 ≤ w ≤ m - 3`, and the number of
classes is at least `m + 4 u - 2`, where `m` is the order of `s` and `u` its greatest common divisor
with `w`. -/
theorem isHamiltonDecomposableInto_of_multiple_tours [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) {w : ℕ}
    (w2 : 2 ≤ w) (wm : w + 3 ≤ m) (hd : 4 * w.gcd m + m ≤ d + 2) (y3 : 3 ≤ addOrderOf (w • s))
    (D : Disjoint (graph s p) (graph s q)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (graph s p ⊔ circulantGraph {s} ⊔ (graph s q ⊔ circulantGraph {w • s})) 4 := by
  classical
  have u0 : 0 < w.gcd m := Nat.gcd_pos_of_pos_left _ (by omega)
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  obtain ⟨ν, μ, L, hν, H, hμ, move, round, nz, order⟩ :=
    exists_ways (by omega) (by omega) fun _ : Fin 3 => T
  have : NeZero (Int.gcd c m) := nz 0
  have gm : Int.gcd c m ≤ m := Nat.le_of_dvd (by omega) (by
    exact_mod_cast Int.gcd_dvd_right c (m : ℤ))
  -- the parts of the second bundle
  obtain ⟨n, hn⟩ : ∃ n, Int.gcd (Int.gcd w m) c' = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => by
    have h' : Int.gcd (w : ℤ) m = 0 := Int.natCast_eq_zero.1 (Int.gcd_eq_zero_iff.1 h).1
    have := (Int.gcd_eq_zero_iff.1 h').2
    omega
  have d1 := Int.gcd_dvd_left (Int.gcd w m : ℤ) c'
  have d2 := Int.gcd_dvd_right (Int.gcd w m : ℤ) c'
  have b1 := Int.gcd_eq_gcd_ab (Int.gcd w m) c'
  rw [hn] at d1 d2 b1
  have b2 := Int.gcd_eq_gcd_ab w m
  set x := Int.gcdA (Int.gcd w m) c'
  have gw := d1.trans (Int.gcd_dvd_left (w : ℤ) m)
  have gM := d1.trans (Int.gcd_dvd_right (w : ℤ) m)
  obtain ⟨B, _, u, v, φ, st, gen, hu, up, next, hφ⟩ := T'.exists_parts (by omega) (w := w) gw gM d2
    (x := x * Int.gcdA w m) (z := x * Int.gcdB w m) (e := Int.gcdB (Int.gcd w m) c')
    (by linear_combination b1 + x * b2) (by rwa [natCast_zsmul])
  rw [natCast_zsmul] at next hφ
  have small : n + 1 ≤ w.gcd m := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
    (Nat.dvd_gcd (Int.natCast_dvd_natCast.1 gw) (Int.natCast_dvd_natCast.1 gM))
  obtain ⟨κ, inj, quiet⟩ := exists_many_quiet (H 0) (by omega) (hμ 0) (round 0) (move 0)
    (n := 2 * n) (by rw [← Nat.card_eq_fintype_card, hN]; omega)
  -- the two cycles of a part
  have : Finite B := Finite.of_injective (fun b => φ (b, 0)) fun b b' h => by simpa using h
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1
    (ColourSwitch.isHamiltonDecomposableInto_two st gen)
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have fac := fun i =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (h1 i)
  have two : ∀ i b, ((C i).neighborSet b).encard = 2 := fun i => (fac i).2.2.1.2
  have all : ∀ b b', (C 0).Adj b b' ∨ (C 1).Adj b b' ↔ (circulantGraph {u, v}).Adj b b' :=
    fun b b' => by rw [← h3]; simp [Fin.exists_fin_two]
  have vv : ∀ b, (circulantGraph {u, v}).Adj b (b + v) := fun b => by
    rw [circulantGraph_adj]
    exact ⟨fun h => st.symm.left_ne (left_eq_add.1 h), Or.inr (by simp)⟩
  have ex : ∀ r b, ∃ k : ℕ, (C r).Adj (b + k • v) (b + k • v + v) :=
    Fin.forall_fin_two.2 ⟨TwoHalves.exists_step st hu (two 1) (fac 1).2.2.2
      (fun x => (all _ _).2 (vv x)), TwoHalves.exists_step st hu (two 0) (fac 0).2.2.2
      fun x => ((all _ _).2 (vv x)).symm⟩
  have dC : ∀ r r', r ≠ r' → Disjoint (C r) (C r') := fun r r' h => h2 h
  -- the class of a place of a part
  have part : ∀ b i, cls s (φ (b, i)) = cls s (φ (b, 0)) := fun b i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [up, cls_add_self, ih]
  have col : ∀ b (k : ℕ) i, cls s (φ (b + k • v, i)) = cls s (φ (b, i)) := fun b k i => by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ← add_assoc, next, cls_height, ih]
  -- an edge of each cycle for each join, in its class
  have edge : ∀ (r : Fin 2) (i : Fin n), ∃ b, (C r).Adj b (b + v) ∧
      cls s (φ (b, i.castSucc)) = κ (finProdFinEquiv (r, i)) := by
    intro r i
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (κ (finProdFinEquiv (r, i)))
    obtain ⟨⟨b, j⟩, rfl⟩ := φ.surjective x
    obtain ⟨k, hk⟩ := ex r b
    exact ⟨_, hk, by rw [col, part, ← part b j]; exact hx⟩
  choose β hβ hκ using edge
  let ζ : Fin 2 × Fin n → A := fun k => φ (β k.1 k.2, k.2.castSucc)
  have hζ : ∀ k, cls s (ζ k) = κ (finProdFinEquiv k) := fun k => hκ k.1 k.2
  obtain ⟨B', free, one, ns, allB, near⟩ := quiet (fun j => ζ (finProdFinEquiv.symm j) - s)
    fun j => by rw [cls_sub_self, hζ, Equiv.apply_symm_apply]
  obtain ⟨Z, K, ZK, dZK, hZ, eK, cK, keep⟩ :=
    exists_cycles T (by omega) (by omega) (hν 0) free ns one allB
  -- `K` runs from the place `ζ k`
  have run : ∀ k, ∀ j ≤ w, K.Adj (ζ k + j • s) (ζ k + j • s + s) := by
    intro k j hj
    have no : ∀ i, 0 < i → i < m → i • s ≠ 0 := fun i h1 h2 h => by
      have := Nat.le_of_dvd h1 (addOrderOf_dvd_of_nsmul_eq_zero h); omega
    have := near (finProdFinEquiv k) (ζ k + j • s) (by rw [cls_height, hζ])
    rw [Equiv.symm_apply_apply] at this
    have := this (fun h => no (j + 1) (by omega) (by omega) (by
        rw [succ_nsmul]
        have := congrArg (· + s - ζ k) h
        simpa [add_assoc] using this))
      (fun h => no (j + 2) (by omega) (by omega) (by
        rw [add_smul, two_nsmul]
        have := congrArg (· + s - ζ k) h
        simpa [add_assoc] using this))
    exact keep _ this.1 this.2
  have far : ∀ k k', ∀ i j : ℕ, ζ k + i • s = ζ k' + j • s → k = k' := fun k k' i j h =>
    finProdFinEquiv.injective (inj (by rw [← hζ, ← hζ, ← cls_height (ζ k) i, h, cls_height]))
  -- the two pairs have no common edge
  have no : ∀ i, 0 < i → i < m → i • s ≠ 0 := fun i h1 h2 h => by
    have := Nat.le_of_dvd h1 (addOrderOf_dvd_of_nsmul_eq_zero h); omega
  have n1 : w • s ≠ s := fun h => no (w - 1) (by omega) (by omega) (by
    have : (w - 1 + 1) • s = s := by rw [show w - 1 + 1 = w by omega, h]
    rwa [succ_nsmul, add_eq_right] at this)
  have n2 : w • s ≠ -s := fun h => no (w + 1) (by omega) (by omega) (by
    rw [succ_nsmul, h, neg_add_cancel])
  have step1 := disjoint_zsmul_step T' (by omega) 1
  rw [one_smul] at step1
  have step2 := disjoint_zsmul_step T (by omega) w
  rw [natCast_zsmul] at step2
  have dis : Disjoint (graph s p ⊔ circulantGraph {s}) (graph s q ⊔ circulantGraph {w • s}) := by
    refine disjoint_sup_left.2 ⟨disjoint_sup_right.2 ⟨D, step2⟩,
      disjoint_sup_right.2 ⟨step1.symm, ?_⟩⟩
    rw [disjoint_left]
    intro x x' h' h
    rw [step_adj (no w (by omega) (by omega))] at h
    rw [step_adj (T.step_ne (by omega))] at h'
    rcases h with rfl | rfl <;> rcases h' with h' | h'
    · exact n1 (add_left_cancel h')
    · rw [sub_eq_add_neg] at h'; exact n2 (add_left_cancel h')
    · rw [sub_eq_add_neg] at h'; exact n2 (neg_eq_iff_eq_neg.1 (add_left_cancel h'))
    · exact n1 (sub_right_injective h')
  have eq : (⨆ r, TwoHalves.double φ (C r)) = TwoHalves.double φ (circulantGraph {u, v}) := by
    ext x x'
    rw [iSup_adj, Fin.exists_fin_two]
    simp only [TwoHalves.double, ← all]
    tauto
  rw [← ZK, ← hφ, ← eq] at dis ⊢
  have dK := (disjoint_sup_left.1 dis).2
  have dZ := (disjoint_sup_left.1 dis).1
  have three := ManyParts.isHamiltonDecomposableInto_of_parts up next h1 dC eK cK
    (fun r => (dK.mono_right (le_iSup (fun r => TwoHalves.double φ (C r)) r)).symm) hβ rfl w2
    (by omega) (fun r i r' i' k l h => Prod.ext_iff.1 (far (r, i) (r', i') k l h))
    fun r i => run (r, i)
  have := (PaperLib.SimpleGraph.IsHamiltonDecomposableInto.one hZ).sup three
    (disjoint_sup_right.2 ⟨dZ, dZK⟩)
  rw [sup_assoc, sup_comm K]
  exact this

/-- **A step that is a multiple of another.** Four steps `s`, `y`, `r`, `t` that generate the group:
`y` is a multiple of `s`, of order 3 or more, neither `s` nor `-s`, and neither `2 r` nor `2 t` is
one. The order of `s` is `u` times that of `y`, and at least `4 u - 2` less than the index of the
multiples of `s`. -/
theorem isHamiltonDecomposableInto_of_multiple [Finite A] {r t y : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    {u : ℕ} (hu : addOrderOf s = u * addOrderOf y)
    (large : 4 * u + addOrderOf s ≤ (AddSubgroup.zmultiples s).index + 2)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) (hy : y ∈ AddSubgroup.zmultiples s) (y3 : 3 ≤ addOrderOf y) (n1 : y ≠ s)
    (n2 : y ≠ -s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, y, r, t}) 4 := by
  have m0 := addOrderOf_pos s
  have u0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have m3 := y3.trans (Nat.le_mul_of_pos_left _ u0)
  rw [← hu] at m3
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega) hr ht h1 h2
  obtain ⟨k, hk⟩ := mem_multiples_iff_mem_zmultiples.2 hy
  obtain ⟨w, wm, rfl⟩ : ∃ w < addOrderOf s, y = w • s :=
    ⟨k % addOrderOf s, Nat.mod_lt _ m0, by rw [mod_addOrderOf_nsmul]; exact hk.symm⟩
  have w0 : w ≠ 0 := by rintro rfl; simp at y3
  have gu : (addOrderOf s).gcd w = u := by
    rw [addOrderOf_nsmul] at hu y3
    refine Nat.eq_of_mul_eq_mul_right (show 0 < addOrderOf s / (addOrderOf s).gcd w by omega) ?_
    rw [← hu, mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have gu' : (addOrderOf s - w).gcd (addOrderOf s) = u := by
    rw [Nat.gcd_comm, Nat.gcd_self_sub_right wm.le, gu]
  have w1 : w ≠ 1 := by rintro rfl; simp at n1
  have back : (addOrderOf s - w) • s = -(w • s) := by
    rw [eq_neg_iff_add_eq_zero, ← add_smul, Nat.sub_add_cancel wm.le, addOrderOf_nsmul_eq_zero]
  have w2 : w ≠ addOrderOf s - 1 := by
    intro h
    refine n2 (neg_inj.1 ?_)
    rw [← back, neg_neg, show addOrderOf s - w = 1 by omega, one_nsmul]
  have half : 2 * w ≠ addOrderOf s := fun h => by
    have := Nat.le_of_dvd two_pos (addOrderOf_dvd_of_nsmul_eq_zero (x := w • s) (n := 2) (by
      rw [smul_smul, h, addOrderOf_nsmul_eq_zero]))
    omega
  have flip : circulantGraph {-(w • s)} = circulantGraph {w • s} := by
    ext x x'
    simp only [circulantGraph_adj, Set.mem_singleton_iff]
    rw [show x - x' = -(w • s) ↔ x' - x = w • s by rw [← neg_sub x' x, neg_inj],
      show x' - x = -(w • s) ↔ x - x' = w • s by rw [← neg_sub x x', neg_inj]]
    tauto
  rw [← circulantGraph_twins (by rw [sup_comm, hG]), sup_comm]
  rcases Nat.lt_or_ge (w + 2) (addOrderOf s) with h | h
  · exact isHamiltonDecomposableInto_of_multiple_tours T T' rfl (by omega) (by omega)
      (by rwa [Nat.gcd_comm, gu]) y3 D
  · rw [← flip, ← back]
    exact isHamiltonDecomposableInto_of_multiple_tours T T' rfl (by omega) (by omega)
      (by rwa [gu']) (by rwa [back, addOrderOf_neg]) D

end LiftedTours

namespace EightSteps
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s y r t : A}

/-- **Eight neighbours, a step that is a multiple of another.** `y` is a multiple of `s`, of order 3
or more, neither `s` nor `-s`; `2 r` and `2 t` are no multiples of `s`; the order of `s` is
`u` times that of `y`, and at least `4 u - 2` less than the index of the multiples of `s`. The graph
splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_multiple [Finite A] [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤)
    (hs : s ∈ S) (hy : y ∈ S) (hr : r ∈ S) (ht : t ∈ S) (hy' : y ∈ AddSubgroup.zmultiples s)
    (y3 : 3 ≤ addOrderOf y) {u : ℕ} (hu : addOrderOf s = u * addOrderOf y)
    (large : 4 * u + addOrderOf s ≤ (AddSubgroup.zmultiples s).index + 2)
    (n1 : y ≠ s) (n2 : y ≠ -s) (r2 : r + r ∉ AddSubgroup.zmultiples s)
    (t2 : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t) (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have le : addOrderOf y ≤ addOrderOf s := by
    obtain ⟨k, rfl⟩ := mem_multiples_iff_mem_zmultiples.2 hy'
    exact Nat.le_of_dvd (addOrderOf_pos s) (addOrderOf_dvd_of_nsmul_eq_zero (by
      rw [nsmul_left_comm, addOrderOf_nsmul_eq_zero, smul_zero]))
  obtain ⟨g, h⟩ := four_steps eight neg gen hs hy hr ht hy' y3 le n1 n2 r2 t2 h1 h2
  rw [h]
  exact LiftedTours.isHamiltonDecomposableInto_of_multiple g hu large r2 t2 h1 h2 hy' y3 n1 n2

end EightSteps
