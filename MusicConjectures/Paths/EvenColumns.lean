module

public import MusicConjectures.Paths.WrapLayers

/-!
# Six neighbours, one exchange more, with steps of even index in the layer

`WrapLayers.lean` needs an edge of the first tour of a layer that the move `s` takes to an edge
passed the same way round. `ColumnTours.exists_hasPair` finds one if the multiples of both steps
`a` and `b` have an odd number of classes. Here both numbers are even, and `s` is an even multiple
of `a` plus an even multiple of `b`. In the columns of the multiples of `a`, one switched square
in each gap makes one tour, that passes the columns upwards and downwards in turn. The move `s`
goes an even number of columns to the right, so it leads to a column passed the same way round.

* `ColumnTours.exists_hasPair_even`: the pair of edges.
* **`LayerStages.isHamiltonDecomposableInto_of_layers_wrap_even`**: the theorem in any finite
  commutative group.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these
cases.
-/

@[expose] public section

namespace ColumnTours

open SimpleGraph SwitchedTorus ColourSwitch TourDirection

universe u

variable {A : Type u} [AddCommGroup A] {a b : A} {L c : ℤ} {H : ℕ}

/-- The multiples of `b` that are multiples of `a`. -/
theorem dvd_of_mem (G : Grid a b L H c) {n : ℤ} (h : n • b ∈ AddSubgroup.zmultiples a) :
    ((H + 1 : ℕ) : ℤ) ∣ n := by
  obtain ⟨k, hk⟩ := h
  have hk : k • a = n • b := hk
  have h0 := Int.emod_nonneg n (show ((H + 1 : ℕ) : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < ((H + 1 : ℕ) : ℤ) by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = n % ((H + 1 : ℕ) : ℤ) := ⟨_, Int.toNat_of_nonneg h0⟩
  have e : place a b r (n / ((H + 1 : ℕ) : ℤ) * c) = place a b 0 k := by
    have e1 : n • b = (n % ((H + 1 : ℕ) : ℤ)) • b + (n / ((H + 1 : ℕ) : ℤ)) • ((H + 1) • b) := by
      rw [← natCast_zsmul, smul_smul, ← add_smul, mul_comm, Int.emod_add_mul_ediv]
    simp only [place]
    rw [hk, zero_smul, zero_add, e1, G.wrap, smul_smul, ← hr, natCast_zsmul]
  have := (G.inj r (by omega) 0 (Nat.zero_le _) _ _ e).1
  exact Int.dvd_of_emod_eq_zero (by omega)

/-- A move by an even number of columns takes some edge of the column tour to one that is passed the
same way round. -/
theorem exists_dir_even [Finite A] (G : Grid a b L H c) (st : Steps a b) {w : ℕ → ℤ} {f : ℕ → A}
    {N : ℕ} (R : IsRun (switched a b (Grid.corners a b H w)) f N) (hL : 4 ≤ L) {j : ℕ} (hj : j ≤ H)
    (h : j % 2 = 0) (k : ℤ) :
    ∃ u v, Dir f N u v ∧ Dir f N (u + place a b j k) (v + place a b j k) := by
  have add : ∀ y, place a b 0 y + place a b j k = place a b j (y + k) := fun y => by
    simp only [place, add_smul, zero_smul, zero_add]; abel
  obtain ⟨y, h1, h2, h3⟩ := exists_free hL (w 0) (w j - k) (w (j - 1) - k)
  by_cases h0 : j = 0 ∧ L ∣ k
  · obtain ⟨rfl, q, rfl⟩ := h0
    have e : ∀ x : A, x + place a b 0 (L * q) = x := fun x => by
      simp [place, mul_comm L, mul_smul, G.period]
    simp only [e]
    rcases R.dir_or (adj_column G st (i := 0) (j := y) (w := w) (by omega) (fun _ => h1)
      (by omega)) with h | h
    exacts [⟨_, _, h, h⟩, ⟨_, _, h, h⟩]
  rcases dir_columns G st R (i₀ := j) (y := y) (y' := y + k) hj h (fun _ => h1)
    (fun _ h' => h2 (by convert h' using 1; ring)) (fun _ h' => h3 (by convert h' using 1; ring))
    (fun h1 h' => h0 ⟨h1, by rw [← Int.dvd_neg]; convert h' using 1; ring⟩) with
    ⟨d1, d2⟩ | ⟨d1, d2⟩
  · exact ⟨_, _, d1, by rwa [add, add, add_right_comm]⟩
  · exact ⟨_, _, d1, by rwa [add, add, add_right_comm]⟩

/-- **The pair of edges, even case.** `a` and `b` generate a finite commutative group, the multiples
of each have an even number of classes, and `s` is an even multiple of `a` plus an even multiple of
`b`. Then there are two Hamilton cycles that share out the edges of the four neighbours, and in the
first an edge that `s` moves to one passed the same way round. -/
theorem exists_hasPair_even [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤)
    (oa : Even (AddSubgroup.zmultiples a).index) (ob : Even (AddSubgroup.zmultiples b).index)
    {s : A} (hs : ∃ m n : ℤ, s = (2 * m) • a + (2 * n) • b) : HasPair a b s := by
  -- the grid of the columns of `a`, when there are enough of them
  have main : ∀ {a b : A}, Steps a b → (∃ m n : ℤ, s = (2 * m) • a + (2 * n) • b) →
      ∀ {L H c L' H' c'}, Grid a b L H c → Grid b a L' H' c' → (H + 1) % 2 = 0 →
        (H' + 1) % 2 = 0 → H' ≤ H → HasPair a b s := by
    intro a b st hs L H c L' H' c' G G' e e' hle
    have hL := G.three_le
    have d1 : ((H' + 1 : ℕ) : ℤ) ∣ L := dvd_of_mem G' (by rw [G.period]; exact zero_mem _)
    have d2 : ((H' + 1 : ℕ) : ℤ) ∣ c := dvd_of_mem G' (by
      rw [← G.wrap]; exact AddSubgroup.nsmul_mem_zmultiples b _)
    have g : Int.gcd c L = H' + 1 :=
      Nat.dvd_antisymm (G.gcd_dvd G') (Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd d2 d1))
    have two : (2 : ℤ) ∣ ((H' + 1 : ℕ) : ℤ) := by omega
    have hL2 := two.trans d1
    have go : ∀ {b₁ : A} {c₁ : ℤ}, Grid a b₁ L H c₁ → Steps a b₁ →
        (∃ m n : ℤ, s = (2 * m) • a + (2 * n) • b₁) → ∀ {w}, Grid.GoodAt a b₁ H w →
        HasPair a b₁ s := by
      intro b₁ c₁ G st hs w hS
      have e₁ := sup_switched (S := Grid.corners a b₁ H w) st
      have key : ∀ {K}, K ≤ circulantGraph {a, b₁} → (∀ x, (K.neighborSet x).encard = 2) →
          K.Connected →
            PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b₁}) K :=
        fun h1 h2 h3 =>
          PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
          ⟨‹_›, inferInstance, ⟨h1, h2⟩, h3⟩
      have k1 := key (e₁ ▸ le_sup_left) (encard_neighborSet st hS.1) hS.2.1
      have k2 := key (e₁ ▸ le_sup_right) (encard_neighborSet st.symm hS.1.symm) hS.2.2
      obtain ⟨f, N, R⟩ := exists_isRun k1
      obtain ⟨m, n, hs⟩ := hs
      obtain ⟨j, hj, k, hk⟩ := G.surj s
      -- `s` leads an even number of columns to the right
      have h3 : ((H + 1 : ℕ) : ℤ) ∣ (j : ℤ) - 2 * n := dvd_of_mem G ⟨2 * m - k, by
        have h4 : j • b₁ + k • a = (2 * m) • a + (2 * n) • b₁ := hk.symm.trans hs
        change (2 * m - k) • a = _
        rw [sub_smul, sub_smul, natCast_zsmul, sub_eq_sub_iff_add_eq_add, ← h4]⟩
      have h4 : (2 : ℤ) ∣ (j : ℤ) - 2 * n :=
        (show (2 : ℤ) ∣ ((H + 1 : ℕ) : ℤ) by omega).trans h3
      obtain ⟨u, v, h1, h2⟩ := exists_dir_even G st R (by omega) hj (by omega) k
      rw [← hk] at h2
      refine ⟨fun r => bif r then switched b₁ a (Grid.corners a b₁ H w) else
        switched a b₁ (Grid.corners a b₁ H w), ?_, disjoint_switched st, e₁, f, N, u, v, R, h1, h2⟩
      rintro (_ | _)
      exacts [k1, k2]
    rcases G.openShape st (by omega) (by omega) with ⟨w, -, h⟩ | ⟨w, -, h⟩
    · exact go G st hs h
    · refine (go G.neg st.neg ?_ h).of_eq (circulantGraph_neg _ _)
      obtain ⟨m, n, hs⟩ := hs
      exact ⟨m, -n, by rw [hs, mul_neg, neg_smul_neg]⟩
  obtain ⟨L, H, c, G, i1⟩ := exists_grid_index st hab
  obtain ⟨L', H', c', G', i2⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  rw [i1, Nat.even_iff] at oa
  rw [i2, Nat.even_iff] at ob
  rcases Nat.le_total H' H with h | h
  · exact main st hs G G' oa ob h
  · obtain ⟨m, n, hs⟩ := hs
    exact (main st.symm ⟨n, m, by rw [hs, add_comm]⟩ G' G ob oa h).of_eq (by rw [Set.pair_comm])

end ColumnTours

namespace LayerStages

open SimpleGraph Layers ColourSwitch

universe u

/-- **Six neighbours, one exchange more, even case.** `a`, `b`, `c` generate a finite commutative
group; `b` and `c` reach a subgroup `H` of 17 elements or more, with an odd number `x ≥ 3` of
classes. In `H`, the multiples of `b` and those of `c` have an even number of classes, a
homomorphism to `ZMod 2` sends `b` and `c` to 1, and `x a` is an even multiple of `b` plus an even
multiple of `c`. If `a` alone makes an even number of tours, `x + 1` at most, the graph splits
into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_layers_wrap_even {A : Type u} [AddCommGroup A] [Finite A]
    {a b c : A} {H : AddSubgroup A} (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : 3 ≤ H.index) (hx2 : Odd H.index)
    (hN : 17 ≤ Nat.card H) (ob : Even ((AddSubgroup.zmultiples b).relIndex H))
    (oc : Even ((AddSubgroup.zmultiples c).relIndex H))
    (hφ : ∃ φ : H →+ ZMod 2, ∀ t : H, (t : A) = b ∨ (t : A) = c → φ t = 1)
    (hs : ∃ m n : ℤ, H.index • a = (2 * m) • b + (2 * n) • c)
    (hn : Even ((AddSubgroup.zmultiples (H.index • a)).relIndex H))
    (hnx : (AddSubgroup.zmultiples (H.index • a)).relIndex H ≤ H.index + 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨φ, f1⟩ := hφ
  obtain ⟨m, n, hs⟩ := hs
  obtain ⟨b', c', s, eb, ec, es, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  rw [← es, hidx] at hn hnx
  rw [← eb, hidx] at ob
  rw [← ec, hidx] at oc
  have e : s = (2 * m) • b' + (2 * n) • c' := Subtype.ext (by simp [es, eb, ec, hs])
  refine layered_wrap_of_pair (ColumnTours.exists_hasPair_even st' cl ob oc ⟨m, n, e⟩) hx hx2 hN
    (f1 _ (Or.inl eb)) (f1 _ (Or.inr ec)) ?_ hn hnx
  have z : ∀ k : ℤ, ((2 * k : ℤ) : ZMod 2) = 0 := fun k => by
    rw [Int.cast_mul]; exact mul_eq_zero_of_left (by decide) _
  rw [e, map_add, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod 2),
    ← Int.cast_smul_eq_zsmul (ZMod 2), z, z, zero_smul, zero_smul, add_zero]

end LayerStages
