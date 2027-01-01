module

public import MusicConjectures.Paths.ThreeGaps

/-!
# One layer in one piece, the other one in two halves

`s` and `c` are two steps of a finite commutative group and `K` the subgroup they generate; the
multiples of `s` are one half of `K`, and those of `c` too. A closed walk modulo `K` makes one layer
with the step `s`, a bundle of tours. Another one makes a layer with the step `c`, which falls into
two halves with two Hamilton cycles each.

* **`ClassWalks.isHamiltonDecomposableInto_of_mixed`**: four Hamilton cycles. Squares with three
  gaps (`ThreeGaps.lean`) make one Hamilton cycle of the bundle; what is left of the step `s` is
  three pieces, and two squares of `s` and `c` join these pieces and the halves of the other layer.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

/-- What two squares across avoid. -/
theorem NoShared.across {A : Type*} [AddCommGroup A] [DecidableEq A] {ν : Equiv.Perm A} {c : A}
    {B : Finset A} {v : Fin 2 → A}
    (ns : NoShared ![ν, Equiv.addRight c, Equiv.addRight c] ![B, {v 0}, {v 1}]) :
    (∀ b ∈ B, ν b ∉ B) ∧ (∀ r, (v r ∉ B ∧ ν.symm (v r) ∉ B) ∧
      v r + c ∉ B ∧ ν.symm (v r + c) ∉ B) ∧
      v 0 ≠ v 1 ∧ v 0 ≠ v 1 + c ∧ v 1 ≠ v 0 + c := by
  have n1 := ns 0 0
  have n2 := ns 0 1
  have n3 := ns 1 0
  have n4 := ns 0 2
  have n5 := ns 2 0
  have n6 := ns 1 2
  have n7 := ns 2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.mem_singleton,
    forall_eq, Equiv.coe_addRight] at n1 n2 n3 n4 n5 n6 n7
  refine ⟨fun b hb hb' => (n1 _ hb' _ hb).2.1 rfl, Fin.forall_fin_two.2 ⟨⟨⟨fun h => ?_,
    fun h => ?_⟩, fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩,
    fun h => ?_, n6.2.1, n7.2.1⟩
  · exact absurd ((n2 _ h).1 rfl) (by decide)
  · exact (n3 _ h).2.1 (by simp)
  · exact (n2 _ h).2.1 rfl
  · exact absurd ((n2 _ h).2.2 (by simp)) (by decide)
  · exact absurd ((n4 _ h).1 rfl) (by decide)
  · exact (n5 _ h).2.1 (by simp)
  · exact (n4 _ h).2.1 rfl
  · exact absurd ((n4 _ h).2.2 (by simp)) (by decide)
  · exact absurd (n6.1 h) (by decide)

end LiftedTours

namespace ClassWalks

open SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {s c t t' : A} {d : ℕ} {q q' : ℤ → A}

/-- **One layer in one piece, the other one in two halves.** Two walks modulo `K` through 5 classes
or more. The one that takes the step `s` does not end in a multiple of `s`, and the one that takes
`c` ends in a multiple of `c`. There are four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_mixed [Finite A] (W : Walk K d q t) (W' : Walk K d q' t')
    (hd : 5 ≤ d) (H : Halves K s c) (H' : Halves K c s) (m3 : 3 ≤ addOrderOf s)
    (m3' : 3 ≤ addOrderOf c) (ht : t ∉ AddSubgroup.zmultiples s)
    (ht' : t' ∈ AddSubgroup.zmultiples c)
    (dis : Disjoint (lift K q ⊔ circulantGraph {s}) (lift K q' ⊔ circulantGraph {c})) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (lift K q ⊔ circulantGraph {s} ⊔ (lift K q' ⊔ circulantGraph {c})) 4 := by
  classical
  have s0 : s ≠ 0 := fun h => by rw [h] at m3; simp at m3
  have c0 : c ≠ 0 := fun h => by rw [h] at m3'; simp at m3'
  have sc : s ≠ c := fun h => H.out (h ▸ AddSubgroup.mem_zmultiples s)
  have sc' : s + c ≠ 0 := fun h => H.out (by
    rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem (AddSubgroup.mem_zmultiples s))
  have twice : ∀ x : A, x + s + s ≠ x := fun x h => by
    have := addOrderOf_dvd_of_nsmul_eq_zero (x := s) (n := 2)
      (by rw [two_nsmul]; rwa [add_assoc, add_eq_left] at h)
    have := Nat.le_of_dvd (by omega) this
    omega
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  -- the first layer
  have tc : t - c ∈ AddSubgroup.zmultiples s := (H.cover t W.mem).resolve_left ht
  obtain ⟨γ, T, hG⟩ := W.exists_tour (s := s) (m := addOrderOf s)
    (fun k hk => (H.cover k hk).imp_right fun h => by
      have := AddSubgroup.sub_mem _ h tc
      rwa [sub_sub_sub_cancel_right] at this) H.left ht
    (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) (by omega)
  rw [mul_two] at T
  have m2 : 2 ∣ addOrderOf s := by
    have := even_of_zsmul_mem H'.two H'.out (n := addOrderOf s)
      (by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]; exact zero_mem _)
    omega
  have even : γ % 2 = 0 := by
    refine even_of_zsmul_mem H'.two H'.out ?_
    have h1 := T.shift 0
    have h2 := W.shift_mul 2 0
    rw [show (0 : ℤ) + ((d + d : ℕ) : ℤ) = 0 + 2 * d by push_cast; ring, h2, add_right_inj,
      two_smul] at h1
    rw [← h1]
    rcases H'.cover t W.mem with h | h
    · exact add_mem h h
    · have := add_mem (add_mem h h) H'.two
      rwa [show t - s + (t - s) + (s + s) = t + t by abel] at this
  have across : ∀ i, cls s (q i + c) = cls s (q (i + d)) := fun i => by
    obtain ⟨z, hz⟩ := tc
    simp only at hz
    exact cls_eq.2 ⟨z, by rw [W.shift, hz]; abel⟩
  obtain ⟨ν, X, hν, gaps⟩ := exists_gaps T hd m3 m2 even c0 across
  -- the second layer
  obtain ⟨γ', hγ'⟩ := ht'
  obtain ⟨B', _, u, v, φ, st, gen, hu, -, up, next, hφ⟩ := W'.exists_halves (by omega) H'.left
    H'.right H'.cover H'.out hγ'.symm (by omega)
  have : Finite B' := Finite.of_injective (fun b => φ (b, false)) fun b b' h => by simpa using h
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
  -- an edge of `c` of each cycle in its two classes
  have col : ∀ x : A, ∃ b, φ (b, false) - x ∈ K := by
    intro x
    obtain ⟨⟨b, i⟩, rfl⟩ := φ.surjective x
    cases i
    · exact ⟨b, by rw [sub_self]; exact K.zero_mem⟩
    · exact ⟨b, by rw [up, sub_add_cancel_left]; exact K.neg_mem H.left⟩
  let y : Fin 2 → A := ![q 0, q (d - 1 : ℕ)]
  choose b hb using fun r => col (y r)
  have ex : ∀ r, ∃ k : ℕ, (C r).Adj (b r + k • v) (b r + k • v + v) :=
    Fin.forall_fin_two.2 ⟨TwoHalves.exists_step st hu (two 1) (fac 1).2.2.2
      (fun x => (all _ _).2 (vv x)) _, TwoHalves.exists_step st hu (two 0) (fac 0).2.2.2
        (fun x => ((all _ _).2 (vv x)).symm) _⟩
  choose k hk using ex
  let w : Fin 2 → A := fun r => φ (b r + k r • v, false)
  have wK : ∀ r, w r - y r ∈ K := fun r => by
    have := TwoHalves.next_zsmul next (k r : ℤ) (b r) false
    simp only [natCast_zsmul] at this
    simp only [w]
    rw [this, add_sub_right_comm]
    exact K.add_mem (hb r) (K.nsmul_mem H.right _)
  -- the second layer is moved by an element of `K`; six are not allowed
  have cardK : 6 < Nat.card K := by
    have h4 : AddSubgroup.zmultiples c ≤ K := by rw [AddSubgroup.zmultiples_le]; exact H.right
    obtain ⟨l, hl⟩ := AddSubgroup.card_dvd_of_le h4
    rw [Nat.card_zmultiples] at hl
    have h5 : l ≠ 1 := by
      rintro rfl
      have := AddSubgroup.eq_of_le_of_card_ge h4 (by rw [hl, Nat.card_zmultiples, mul_one])
      exact H'.out (this ▸ H.left)
    have h6 : 0 < Nat.card K := Nat.card_pos
    have h7 : 2 ∣ addOrderOf c := by
      have := even_of_zsmul_mem H.two H.out (n := addOrderOf c)
        (by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]; exact zero_mem _)
      omega
    have h8 : l ≠ 0 := by rintro rfl; omega
    have : addOrderOf c * 2 ≤ addOrderOf c * l := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨κ, κK, hκ⟩ : ∃ κ ∈ K, κ ∉ ({X 0 - w 0, X 0 - c - w 0, X 1 - w 1, X 1 - c - w 1,
      X 2 - w 1, X 2 - c - w 1} : Finset A) := by
    have := Set.exists_mem_notMem_of_ncard_lt_ncard (s := (({X 0 - w 0, X 0 - c - w 0, X 1 - w 1,
      X 1 - c - w 1, X 2 - w 1, X 2 - c - w 1} : Finset A) : Set A)) (t := (K : Set A))
      (by rw [Set.ncard_coe_finset]; exact Finset.card_le_six.trans_lt cardK)
    simpa using this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hκ
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hκ
  have o1 : ∀ {r x}, κ ≠ x - w r → w r + κ ≠ x := fun h h' => h (by rw [← h']; abel)
  have o2 : ∀ {r x}, κ ≠ x - c - w r → w r + κ + c ≠ x := fun h h' => h (by rw [← h']; abel)
  let ψ : B' × Bool ≃ A := φ.trans (Equiv.addRight κ)
  have hψ : ∀ c i, ψ (c, i) = φ (c, i) + κ := fun _ _ => rfl
  have up' : ∀ b, ψ (b, true) = ψ (b, false) + s := fun b => by
    rw [hψ, hψ, up, add_right_comm]
  have next' : ∀ b, ψ (b + v, false) = ψ (b, false) + c := fun b => by
    rw [hψ, hψ, next, add_right_comm]
  let z : Fin 2 → A := fun r => ψ (b r + k r • v, false)
  have hz : ∀ r, z r = w r + κ := fun r => rfl
  have pick : ∀ r (i : ℤ), y r = q i →
      cls s (z r) = cls s (q i) ∨ cls s (z r) = cls s (q (i + d)) := by
    intro r i hi
    have h4 := K.add_mem (wK r) κK
    rw [← add_sub_right_comm, ← hz, hi] at h4
    rcases H.cover _ h4 with ⟨l, hl⟩ | ⟨l, hl⟩ <;> simp only at hl
    · exact Or.inl (cls_eq.2 ⟨l, by rw [hl]; abel⟩).symm
    · refine Or.inr ?_
      rw [← across]
      exact (cls_eq.2 ⟨l, by rw [hl]; abel⟩).symm
  obtain ⟨B, free, one, ns, step⟩ := gaps (z 0) (z 1)
    (by simpa using pick 0 0 rfl)
    (by
      have := pick 1 (d - 1 : ℕ) rfl
      rwa [show ((d - 1 : ℕ) : ℤ) + d = (d + d - 1 : ℕ) by omega] at this)
    (o1 n1) (o2 n2) (o1 n3) (o2 n4) (o1 n5) (o2 n6)
  obtain ⟨touch, far, a1, a2, a3⟩ := ns.across
  obtain ⟨Z, S, ZS, dZS, hZ, eS, rung, keep⟩ :=
    exists_exchange T (by omega) m3 hν free touch one
  rw [hG] at ZS
  -- the graphs
  have hD : TwoHalves.double ψ (circulantGraph {u, v}) = lift K q' ⊔ circulantGraph {c} := by
    ext x x'
    have h4 : (TwoHalves.double ψ (circulantGraph {u, v})).Adj x x' ↔
        (TwoHalves.double φ (circulantGraph {u, v})).Adj (x + -κ) (x' + -κ) := Iff.rfl
    rw [h4, hφ, sup_adj, sup_adj, W'.lift_adj_add (by omega) (K.neg_mem κK),
      circulantGraph_adj_translate]
  rw [← ZS, ← hD] at dis ⊢
  obtain ⟨dZ, dS⟩ := disjoint_sup_left.1 dis
  have le : ∀ r, C r ≤ circulantGraph {u, v} := fun r => (fac r).2.2.1.1
  -- the edges that the halves take
  have post : ∀ {r x x'}, (TwoHalves.pairs (z r) (z r + s) (z r + c) (z r + c + s)).Adj x x' →
      ∃ w, (w = z r ∨ w = z r + c) ∧ (x = w ∧ x' = w + s ∨ x' = w ∧ x = w + s) := by
    intro r x x' h
    rw [TwoHalves.pairs_adj (ne s0) (ne s0)] at h
    rcases h with (⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [⟨_, Or.inl rfl, Or.inl ⟨h, h'⟩⟩, ⟨_, Or.inl rfl, Or.inr ⟨h', h⟩⟩,
      ⟨_, Or.inr rfl, Or.inl ⟨h, h'⟩⟩, ⟨_, Or.inr rfl, Or.inr ⟨h', h⟩⟩]
  have keep' : ∀ {r w}, (w = z r ∨ w = z r + c) → S.Adj w (w + s) := by
    rintro r w (rfl | rfl)
    exacts [keep _ (far r).1.1 (far r).1.2, keep _ (far r).2.1 (far r).2.2]
  have sep : ∀ {w w'}, (w = z 0 ∨ w = z 0 + c) → (w' = z 1 ∨ w' = z 1 + c) → w ≠ w' := by
    rintro w w' (rfl | rfl) (rfl | rfl)
    exacts [a1, a2, a3.symm, fun h => a1 (add_right_cancel h)]
  have dt : Disjoint (TwoHalves.pairs (z 0) (z 0 + s) (z 0 + c) (z 0 + c + s))
      (TwoHalves.pairs (z 1) (z 1 + s) (z 1 + c) (z 1 + c + s)) := by
    rw [disjoint_left]
    intro x x' h h'
    obtain ⟨w, hw, h4⟩ := post h
    obtain ⟨w', hw', h5⟩ := post h'
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact sep hw hw' h5
    · exact twice w' (by rw [← h6, h5])
    · exact twice w' (by rw [← h6, h5])
    · exact sep hw hw' h5
  have three : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (S ⊔ TwoHalves.double ψ (circulantGraph {u, v})) 3 := by
    refine LayerStages.isHamiltonDecomposableInto_of_exchange (k := 2) (S := S)
      (A := fun r => TwoHalves.double ψ (C r))
      (g := fun r => TwoHalves.pairs (z r) (z r + c) (z r + s) (z r + c + s))
      (t := fun r => TwoHalves.pairs (z r) (z r + s) (z r + c) (z r + c + s)) eS
      (fun r => TwoHalves.encard_double (two r))
      (fun i j ij => TwoHalves.double_disjoint (h2 ij))
      (fun r => (dS.mono_right fun x x' h => ⟨h.1, le r h.2⟩).symm)
      (fun r => TwoHalves.pairs_le_double up' next' (hk r) c0 rfl)
      (fun r x x' h => ?_) (fun i j ij => ?_)
      (fun r => TwoHalves.encard_pairs (ne c0) (by rw [add_right_comm]; exact ne c0) (ne s0) (ne s0)
        (by rw [add_assoc, add_comm c]; exact ne sc') (fun h => sc (add_left_cancel h).symm))
      (fun x x' => ?_)
      (fun r => TwoHalves.connected_double up' next' (h1 r) (hk r) rfl s0 c0) ?_
    · obtain ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := post h
      exacts [keep' hw, (keep' hw).symm]
    · rcases (by omega : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [dt, dt.symm]
    · rw [sup_adj, or_comm]
      refine or_congr_left ?_
      change _ ∧ _ ↔ ∃ r, _ ∧ _
      rw [exists_and_left, ← all]
      simp [Fin.exists_fin_two]
    · refine (connected_iff _).2 ⟨fun x₀ x₁ => ?_, ⟨0⟩⟩
      set S' := (S \ ⨆ r, TwoHalves.pairs (z r) (z r + s) (z r + c) (z r + c + s)) ⊔
        ⨆ r, TwoHalves.pairs (z r) (z r + c) (z r + s) (z r + c + s) with hS'
      have eq : ∀ {a b : A}, S'.Adj a b → decide (S'.Reachable x₀ a) = decide (S'.Reachable x₀ b) :=
        fun h => decide_eq_decide.2 ⟨fun h' => h'.trans h.reachable,
          fun h' => h'.trans h.symm.reachable⟩
      have off : ∀ {a b : A}, b ≠ a + s → a ≠ b + s → S.Adj a b → S'.Adj a b := by
        intro a b h4 h5 h
        refine Or.inl ⟨h, fun h' => ?_⟩
        obtain ⟨r, h'⟩ := iSup_adj.1 h'
        obtain ⟨w, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := post h'
        exacts [h4 rfl, h5 rfl]
      have away : ∀ (a : A) (e : ℤ), ν a ≠ a + e • s := fun a e h => by
        obtain ⟨i, l, rfl⟩ := T.surj a
        rw [hν] at h
        refine T.pt_ne (by omega) i l (l + e) one_ne_zero (by omega) (by omega) (h.trans ?_)
        simp only [pt]; module
      have rung' : ∀ a ∈ B, S'.Adj a (ν a) ∧ S'.Adj (a + s) (ν a + s) := fun a ha => by
        have h4 : ν a ≠ a + s := by simpa using away a 1
        have h5 : a ≠ ν a + s := fun h => away a (-1) (by
          rw [neg_smul, one_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← h])
        exact ⟨off h4 h5 (rung a ha).1, off (fun h => h4 (add_right_cancel h))
          (fun h => h5 (add_right_cancel h)) (rung a ha).2⟩
      have new : ∀ r, S'.Adj (z r) (z r + c) ∧ S'.Adj (z r + s) (z r + c + s) := fun r => by
        have := fun x x' => TwoHalves.pairs_adj (x := x) (x' := x') (a := z r) (b := z r + c)
          (c := z r + s) (d := z r + c + s) (ne c0) (by rw [add_right_comm]; exact ne c0)
        exact ⟨Or.inr (iSup_adj.2 ⟨r, (this _ _).2 (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩),
          Or.inr (iSup_adj.2 ⟨r, (this _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)⟩
      have := step (fun a => decide (S'.Reachable x₀ a)) (forall_fin_three.2
        ⟨fun a ha => ⟨eq (rung' a ha).1, eq (rung' a ha).2⟩,
          fun a ha => by
            obtain rfl : a = z 0 := by simpa using ha
            exact ⟨eq (new 0).1, eq (new 0).2⟩,
          fun a ha => by
            obtain rfl : a = z 1 := by simpa using ha
            exact ⟨eq (new 1).1, eq (new 1).2⟩⟩)
        (fun a ha => (eq (Or.inl ⟨keep a (ha 0).1 (ha 0).2, fun h' => ?_⟩)).symm) x₀ x₁
      · exact (decide_eq_decide.1 this).1 (Reachable.refl _)
      · have h4 := ha 1
        have h5 := ha 2
        obtain ⟨r, h'⟩ := iSup_adj.1 h'
        obtain ⟨w, hw, ⟨rfl, -⟩ | ⟨h6, h7⟩⟩ := post h'
        · revert hw
          simp only [Matrix.cons_val_one, Matrix.cons_val, Finset.mem_singleton,
            Equiv.symm_apply_eq, Equiv.coe_addRight] at h4 h5
          revert r
          exact Fin.forall_fin_two.2 ⟨fun _ h => h.elim h4.1 h4.2, fun _ h => h.elim h5.1 h5.2⟩
        · exact twice w (by rw [← h7, h6])
  have := (PaperLib.SimpleGraph.IsHamiltonDecomposableInto.one hZ).sup three
    (disjoint_sup_right.2 ⟨dZS, dZ⟩)
  rwa [← sup_assoc] at this

end ClassWalks
