module

public import MusicConjectures.Paths.IndexTwoEven
public import MusicConjectures.Paths.WrapDouble

/-!
# Pairs of edges on switched squares, two steps of different even index

Two steps `a` and `b` generate a finite commutative group, and the multiples of each have an even
number of classes, not the same number. Then switched squares can be chosen that leave each colour
in one tour, two of them at a given difference `d` (`IndexTwo.exists_good_pair`). The tour that
follows `b` crosses a square twice, along its two sides `a`, in opposite ways. So a move `s = d + b`
or `s = d - b` takes a side of one square to a side of the other:

* to one passed in the opposite way, if `s` is an even multiple of `a` plus an even multiple of `b`
  (`hasOpposite_of_index_ne`);
* to one passed the same way, if `s` is an odd multiple of each instead (`hasPair_of_index_ne`).

These are the pairs that `WrapDouble.lean` needs, for an even and for an odd number of layers:
`LayerStages.isHamiltonDecomposableInto_of_layers_index_ne`.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), unconfirmed, claims these
cases.
-/

@[expose] public section

namespace ColumnTours

open SimpleGraph SwitchedTorus ColourSwitch TourDirection IndexTwo

universe u

variable {A : Type u} [AddCommGroup A] {a b s : A} {S : Set A} {θ κ : A →+ ZMod 2}

/-- The two sides `a` of a switched square, as the tour that follows `b` passes them. -/
theorem next_square (ta : θ a = 1) (tb : θ b = 0) {x : A} (hx : x ∈ S) :
    (θ x = 0 → Next θ a b S x (x + a) ∧ Next θ a b S (x + b + a) (x + b)) ∧
      (θ x = 1 → Next θ a b S (x + a) x ∧ Next θ a b S (x + b) (x + b + a)) := by
  have o1 : (0 : ZMod 2) + 1 = 1 := by decide
  have o2 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨fun h => ⟨Or.inl ⟨h, Or.inr (Or.inl ⟨rfl, hx⟩)⟩, Or.inr ⟨?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩⟩,
    fun h => ⟨Or.inl ⟨?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩, Or.inr ⟨?_, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩⟩⟩
  · rw [map_add, map_add, h, ta, tb, add_zero, o1]
  · abel
  · rwa [show x + b + a - b - a = x by abel]
  · rw [map_add, h, ta, o2]
  · abel
  · rwa [add_sub_cancel_right]
  · rw [map_add, h, tb, add_zero]
  · rwa [add_sub_cancel_right]

/-- Two switched squares at the difference `s - b` or `s + b`, where `θ` is 0 on the difference. -/
theorem pair_of_squares [Finite A] (st : Steps a b) (hS : Valid a b S)
    (h1 : (switched a b S).Connected) (h2 : (switched b a S).Connected) (ta : θ a = 1)
    (tb : θ b = 0) {x : A} (hx : x ∈ S) (hx' : x + (s - b) ∈ S ∨ x + (s + b) ∈ S) :
    (θ s = 0 → HasOpposite b a s) ∧ (θ s = 1 → HasPair b a s) := by
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have o1 : (0 : ZMod 2) + 1 = 1 := by decide
  have o2 : (1 : ZMod 2) + 1 = 0 := by decide
  have e := sup_switched (S := S) st.symm
  have key : ∀ {K}, K ≤ circulantGraph {b, a} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected → PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {b, a}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨‹_›, inferInstance, ⟨h1, h2⟩, h3⟩
  have k1 := key (e ▸ le_sup_left) (encard_neighborSet st.symm hS.symm) h2
  have k2 := key (e ▸ le_sup_right) (encard_neighborSet st hS) h1
  obtain ⟨f, N, R⟩ := exists_isRun k1
  have hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {b, a})
      (bif r then switched a b S else switched b a S) := by
    rintro (_ | _)
    exacts [k1, k2]
  have run := dir_of_next st hS ta tb R
  -- the sides that `s` takes to one another
  have q := next_square ta tb hx
  have g : ∀ y : A, y + a + s = y + s + a := fun y => by abel
  constructor
  · intro hs
    refine ⟨fun r => bif r then switched a b S else switched b a S, hC, disjoint_switched st.symm,
      e, f, N, ?_⟩
    have fin : ∀ y, (Next θ a b S y (y + a) ∧ Next θ a b S (y + s + a) (y + s)) ∨
        (Next θ a b S (y + a) y ∧ Next θ a b S (y + s) (y + s + a)) →
        ∃ u v, IsRun (switched b a S) f N ∧ Dir f N u v ∧ Dir f N (v + s) (u + s) := by
      intro y h
      rcases run with run | run <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨_, _, R, run _ _ h, by rw [g]; exact run _ _ h'⟩
      · exact ⟨_, _, R, run _ _ h, by rw [g]; exact run _ _ h'⟩
      · exact ⟨_, _, R, run _ _ h, by rw [g]; exact run _ _ h'⟩
      · exact ⟨_, _, R, run _ _ h, by rw [g]; exact run _ _ h'⟩
    rcases hx' with hx' | hx'
    · have q' := next_square ta tb hx'
      rw [map_add, map_sub, hs, tb, sub_zero, add_zero, show x + (s - b) + b = x + s by abel] at q'
      refine fin x ?_
      rcases two (θ x) with h | h
      · exact Or.inl ⟨(q.1 h).1, (q'.1 h).2⟩
      · exact Or.inr ⟨(q.2 h).1, (q'.2 h).2⟩
    · have q' := next_square ta tb hx'
      rw [map_add, map_add, hs, tb, add_zero, add_zero, show x + (s + b) = x + b + s by abel] at q'
      refine fin (x + b) ?_
      rcases two (θ x) with h | h
      · exact Or.inr ⟨(q.1 h).2, (q'.1 h).1⟩
      · exact Or.inl ⟨(q.2 h).2, (q'.2 h).1⟩
  · intro hs
    refine ⟨fun r => bif r then switched a b S else switched b a S, hC, disjoint_switched st.symm,
      e, f, N, ?_⟩
    have fin : ∀ y, (Next θ a b S y (y + a) ∧ Next θ a b S (y + s) (y + s + a)) ∨
        (Next θ a b S (y + a) y ∧ Next θ a b S (y + s + a) (y + s)) →
        ∃ u v, IsRun (switched b a S) f N ∧ Dir f N u v ∧ Dir f N (u + s) (v + s) := by
      intro y h
      rcases run with run | run <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨_, _, R, run _ _ h, by rw [g]; exact run _ _ h'⟩
      · exact ⟨_, _, R, run _ _ h, by rw [g]; exact run _ _ h'⟩
      · exact ⟨_, _, R, run _ _ h, by rw [g]; exact run _ _ h'⟩
      · exact ⟨_, _, R, run _ _ h, by rw [g]; exact run _ _ h'⟩
    rcases hx' with hx' | hx'
    · have q' := next_square ta tb hx'
      rw [map_add, map_sub, hs, tb, sub_zero, show x + (s - b) + b = x + s by abel] at q'
      refine fin x ?_
      rcases two (θ x) with h | h
      · exact Or.inl ⟨(q.1 h).1, (q'.2 (by rw [h, o1])).2⟩
      · exact Or.inr ⟨(q.2 h).1, (q'.1 (by rw [h, o2])).2⟩
    · have q' := next_square ta tb hx'
      rw [map_add, map_add, hs, tb, add_zero, show x + (s + b) = x + b + s by abel] at q'
      refine fin (x + b) ?_
      rcases two (θ x) with h | h
      · exact Or.inr ⟨(q.1 h).2, (q'.2 (by rw [h, o1])).1⟩
      · exact Or.inl ⟨(q.2 h).2, (q'.1 (by rw [h, o2])).1⟩

/-- Two steps of even index: the parities of the columns, and squares at a given difference when
`a` has more classes than `b`. -/
theorem exists_parities [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤)
    (oa : Even (AddSubgroup.zmultiples a).index) (ob : Even (AddSubgroup.zmultiples b).index) :
    ∃ θ κ : A →+ ZMod 2, θ a = 1 ∧ θ b = 0 ∧ κ a = 0 ∧ κ b = 1 ∧
      ((AddSubgroup.zmultiples b).index < (AddSubgroup.zmultiples a).index → ∀ d, d ≠ b →
        d + b ≠ 0 → θ d = 0 → κ d = 1 →
        ∃ S : Set A, Valid a b S ∧ (switched a b S).Connected ∧ (switched b a S).Connected ∧
          ∃ x ∈ S, x + d ∈ S) := by
  obtain ⟨L, H, c, G, i1⟩ := exists_grid_index st hab
  obtain ⟨L', H', c', G', i2⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  rw [i1] at oa
  rw [i2] at ob
  obtain ⟨κ, ka, kb⟩ := exists_parity G (Nat.even_iff.1 oa)
  obtain ⟨θ, tb, ta⟩ := exists_parity G' (Nat.even_iff.1 ob)
  refine ⟨θ, κ, ta, tb, ka, kb, fun h d d1 d2 t k => ?_⟩
  have g := Nat.le_of_dvd (by omega) (G.gcd_dvd G')
  have n01 : (0 : ZMod 2) ≠ 1 := by decide
  refine exists_good_pair ta tb ka kb G st (by omega) (fun hd => ?_) d1 d2 (by rw [t, k]; exact n01)
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hd
  rw [map_zsmul, ka, smul_zero] at k
  exact n01 k

/-- `s` of order 3 or more is not its own opposite. -/
theorem add_self_ne (hs : 3 ≤ addOrderOf s) : s + s ≠ 0 := fun h => by
  have := Nat.le_of_dvd two_pos (addOrderOf_dvd_of_nsmul_eq_zero (x := s) (n := 2) (by
    rwa [two_nsmul]))
  omega

/-- The value of a homomorphism to `ZMod 2` at an even multiple. -/
theorem map_two_mul (φ : A →+ ZMod 2) (m : ℤ) (x : A) : φ ((2 * m) • x) = 0 := by
  rw [mul_smul, map_zsmul, two_smul]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

/-- **A pair of edges passed in opposite ways**, for two steps of different even index. -/
theorem hasOpposite_of_index_ne [Finite A] (st : Steps a b)
    (hab : AddSubgroup.closure {a, b} = ⊤) (oa : Even (AddSubgroup.zmultiples a).index)
    (ob : Even (AddSubgroup.zmultiples b).index)
    (ne : (AddSubgroup.zmultiples a).index ≠ (AddSubgroup.zmultiples b).index)
    (hs : ∃ m n : ℤ, s = (2 * m) • a + (2 * n) • b) (h3 : 3 ≤ addOrderOf s) :
    HasOpposite a b s := by
  have ss := add_self_ne h3
  have s0 : s ≠ 0 := by rintro rfl; exact ss (add_zero 0)
  have main : ∀ {a b : A}, Steps a b → AddSubgroup.closure {a, b} = ⊤ →
      Even (AddSubgroup.zmultiples a).index → Even (AddSubgroup.zmultiples b).index →
      (AddSubgroup.zmultiples b).index < (AddSubgroup.zmultiples a).index →
      (∃ m n : ℤ, s = (2 * m) • a + (2 * n) • b) → HasOpposite b a s := by
    intro a b st hab oa ob lt ⟨m, n, hs⟩
    obtain ⟨θ, κ, ta, tb, ka, kb, sq⟩ := exists_parities st hab oa ob
    have ts : θ s = 0 := by rw [hs, map_add, map_two_mul, map_two_mul, add_zero]
    have ks : κ s = 0 := by rw [hs, map_add, map_two_mul, map_two_mul, add_zero]
    by_cases h : s - b = b
    · obtain ⟨S, hS, h1, h2, x, hx, hx'⟩ := sq lt (s + b) (by simpa using s0) (fun h' => ss (by
        rw [sub_eq_iff_eq_add] at h
        rw [add_assoc, ← h] at h'; exact h')) (by rw [map_add, ts, tb, add_zero])
        (by rw [map_add, ks, kb, zero_add])
      exact (pair_of_squares st hS h1 h2 ta tb hx (Or.inr hx')).1 ts
    · obtain ⟨S, hS, h1, h2, x, hx, hx'⟩ := sq lt (s - b) h (by simpa using s0)
        (by rw [map_sub, ts, tb, sub_zero]) (by rw [map_sub, ks, kb]; decide)
      exact (pair_of_squares st hS h1 h2 ta tb hx (Or.inl hx')).1 ts
  rcases lt_or_gt_of_ne ne with h | h
  · obtain ⟨m, n, e⟩ := hs
    exact main st.symm (by rwa [Set.pair_comm]) ob oa h ⟨n, m, by rw [e, add_comm]⟩
  · exact (main st hab oa ob h hs).of_eq (by rw [Set.pair_comm])

/-- **A pair of edges passed the same way**, for two steps of different even index, when `s` is an
odd multiple of one plus an odd multiple of the other. -/
theorem hasPair_of_index_ne [Finite A] (st : Steps a b)
    (hab : AddSubgroup.closure {a, b} = ⊤) (oa : Even (AddSubgroup.zmultiples a).index)
    (ob : Even (AddSubgroup.zmultiples b).index)
    (ne : (AddSubgroup.zmultiples a).index ≠ (AddSubgroup.zmultiples b).index)
    (hs : ∃ m n : ℤ, s = (2 * m + 1) • a + (2 * n + 1) • b) (h3 : 3 ≤ addOrderOf s) :
    HasPair a b s := by
  have ss := add_self_ne h3
  have main : ∀ {a b : A}, Steps a b → AddSubgroup.closure {a, b} = ⊤ →
      Even (AddSubgroup.zmultiples a).index → Even (AddSubgroup.zmultiples b).index →
      (AddSubgroup.zmultiples b).index < (AddSubgroup.zmultiples a).index →
      (∃ m n : ℤ, s = (2 * m + 1) • a + (2 * n + 1) • b) → HasPair a b s := by
    intro a b st hab oa ob lt ⟨m, n, hs⟩
    obtain ⟨θ, κ, ta, tb, ka, kb, sq⟩ := exists_parities st hab oa ob
    have ts : θ s = 1 := by
      rw [hs, add_smul, add_smul, map_add, map_add, map_add, map_two_mul, map_two_mul, one_smul,
        one_smul, ta, tb]; decide
    have ks : κ s = 1 := by
      rw [hs, add_smul, add_smul, map_add, map_add, map_add, map_two_mul, map_two_mul, one_smul,
        one_smul, ka, kb]; decide
    have a2 := st.left
    by_cases h : s - a = b ∨ s - a + b = 0
    · have d1 : s + a ≠ b := fun h' => by
        rcases h with h | h
        · rw [← h, sub_eq_add_neg, add_right_inj] at h'
          exact a2 (by nth_rw 2 [h']; exact add_neg_cancel a)
        · exact ss (by
            have : s + a - b + (s - a + b) = 0 := by rw [h, h', sub_self, add_zero]
            rw [← this]; abel)
      have d2 : s + a + b ≠ 0 := fun h' => by
        rcases h with h | h
        · exact ss (by rw [← h', ← h]; abel)
        · exact a2 (by
            have : s + a + b - (s - a + b) = 0 := by rw [h, h', sub_zero]
            rw [← this]; abel)
      obtain ⟨S, hS, h1, h2, x, hx, hx'⟩ := sq lt (s + a) d1 d2
        (by rw [map_add, ts, ta]; decide) (by rw [map_add, ks, ka, add_zero])
      exact (pair_of_squares st.symm hS.symm h2 h1 kb ka hx (Or.inr hx')).2 ks
    · push Not at h
      obtain ⟨S, hS, h1, h2, x, hx, hx'⟩ := sq lt (s - a) h.1 h.2
        (by rw [map_sub, ts, ta, sub_self]) (by rw [map_sub, ks, ka, sub_zero])
      exact (pair_of_squares st.symm hS.symm h2 h1 kb ka hx (Or.inl hx')).2 ks
  rcases lt_or_gt_of_ne ne with h | h
  · obtain ⟨m, n, e⟩ := hs
    exact (main st.symm (by rwa [Set.pair_comm]) ob oa h ⟨n, m, by rw [e, add_comm]⟩).of_eq
      (by rw [Set.pair_comm])
  · exact main st hab oa ob h hs

/-- A number of classes that is even, or a multiple of 4. -/
theorem index_of_parities [Finite A] {θ κ : A →+ ZMod 2} (ta : θ a = 1) (tb : θ b = 0)
    (ka : κ a = 0) (kb : κ b = 1) :
    ((θ + κ) s = 0 → 2 ∣ (AddSubgroup.zmultiples s).index) ∧
      (θ s = 0 → κ s = 0 → 4 ∣ (AddSubgroup.zmultiples s).index) := by
  constructor
  · intro h
    have top : (θ + κ).range = ⊤ := by
      refine top_le_iff.1 fun z _ => ?_
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl
      exacts [zero_mem _, ⟨a, by rw [AddMonoidHom.add_apply, ta, ka, add_zero]⟩]
    have e : (θ + κ).ker.index = 2 := by
      rw [AddSubgroup.index_ker, top]; simp
    rw [← e]
    exact AddSubgroup.index_dvd_of_le (AddSubgroup.zmultiples_le.2 h)
  · intro h h'
    have top : (θ.prod κ).range = ⊤ := by
      refine top_le_iff.1 fun z _ => ?_
      obtain ⟨u, v⟩ := z
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) u with rfl | rfl <;>
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) v with rfl | rfl
      · exact zero_mem _
      · exact ⟨b, by simp [tb, kb]⟩
      · exact ⟨a, by simp [ta, ka]⟩
      · exact ⟨a + b, by simp [ta, tb, ka, kb]⟩
    have e : (θ.prod κ).ker.index = 4 := by
      rw [AddSubgroup.index_ker, top]; simp
    rw [← e]
    exact AddSubgroup.index_dvd_of_le (AddSubgroup.zmultiples_le.2 (by simp [h, h']))

end ColumnTours

namespace LayerStages

open SimpleGraph Layers ColourSwitch ColumnTours

universe u

/-- **Six neighbours, layers with two steps of different even index.** `a`, `b`, `c` generate a
finite commutative group; `b` and `c` reach a subgroup `H` with `x ≥ 2` classes. In `H`, the
multiples of `b` and those of `c` have an even number of classes, not the same number. If `x` is
even, `x a` is an even multiple of `b` plus an even multiple of `c`; if `x` is odd, an odd multiple
of `b` plus an odd multiple of `c`. The multiples of `x a` have at most `2 x` classes in `H`, and
are three or more. `H` has 17 elements or more, unless there are `2 x` classes. Then the graph
splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_layers_index_ne {A : Type u} [AddCommGroup A] [Finite A]
    {a b c : A} {H : AddSubgroup A} (st : Steps b c) (hH : AddSubgroup.closure {b, c} = H)
    (hg : AddSubgroup.closure {a, b, c} = ⊤) (hx : 2 ≤ H.index)
    (hN : 17 ≤ Nat.card H ∨ (AddSubgroup.zmultiples (H.index • a)).relIndex H = 2 * H.index)
    (ob : Even ((AddSubgroup.zmultiples b).relIndex H))
    (oc : Even ((AddSubgroup.zmultiples c).relIndex H))
    (ne : (AddSubgroup.zmultiples b).relIndex H ≠ (AddSubgroup.zmultiples c).relIndex H)
    (h : Even H.index ∧ (∃ m n : ℤ, H.index • a = (2 * m) • b + (2 * n) • c) ∨
      Odd H.index ∧ ∃ m n : ℤ, H.index • a = (2 * m + 1) • b + (2 * n + 1) • c)
    (hs : 3 ≤ addOrderOf (H.index • a))
    (hnx : (AddSubgroup.zmultiples (H.index • a)).relIndex H ≤ 2 * H.index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨b', c', s, eb, ec, es, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH hg (by omega)
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  rw [← es, hidx] at hnx hN
  rw [← eb, ← ec, hidx, hidx] at ne
  rw [← eb, hidx] at ob
  rw [← ec, hidx] at oc
  have hs' : 3 ≤ addOrderOf s := by rwa [← AddSubgroup.addOrderOf_coe, es]
  obtain ⟨θ, κ, tb, tc, kb, kc, -⟩ := exists_parities st' cl ob oc
  have n0 := AddSubgroup.index_ne_zero_of_finite (H := AddSubgroup.zmultiples s)
  have φb : (θ + κ) b' = 1 := by rw [AddMonoidHom.add_apply, tb, kb, add_zero]
  have φc : (θ + κ) c' = 1 := by rw [AddMonoidHom.add_apply, tc, kc, zero_add]
  obtain ⟨i2, i4⟩ := index_of_parities (s := s) tb tc kb kc
  rcases h with ⟨hx2, m, n, e⟩ | ⟨hx2, m, n, e⟩
  · have e' : s = (2 * m) • b' + (2 * n) • c' := Subtype.ext (by simp [es, eb, ec, e])
    have ts : θ s = 0 := by rw [e', map_add, map_two_mul, map_two_mul, add_zero]
    have ks : κ s = 0 := by rw [e', map_add, map_two_mul, map_two_mul, add_zero]
    have i4 := i4 ts ks
    have φs : (θ + κ) s = 0 := by rw [AddMonoidHom.add_apply, ts, ks, add_zero]
    exact layered_wrap_double hx (Or.inr ⟨hx2, hasOpposite_of_index_ne st' cl ob oc ne
      ⟨m, n, e'⟩ hs'⟩) hN φb φc φs hs' (Nat.even_iff.2 (by omega)) (by omega) hnx
  · have e' : s = (2 * m + 1) • b' + (2 * n + 1) • c' :=
      Subtype.ext (by simp [es, eb, ec, e])
    have φs : (θ + κ) s = 0 := by
      rw [e', add_smul, add_smul, map_add, map_add, map_add, map_two_mul, map_two_mul, one_smul,
        one_smul, φb, φc]; decide
    have i2 := i2 φs
    have pair := hasPair_of_index_ne st' cl ob oc ne ⟨m, n, e'⟩ hs'
    have hx3 : 3 ≤ H.index := by rw [Nat.odd_iff] at hx2; omega
    by_cases h4 : 4 ≤ (AddSubgroup.zmultiples s).index
    · exact layered_wrap_double hx (Or.inl ⟨hx2, pair⟩) hN φb φc φs hs' (Nat.even_iff.2 (by omega))
        h4 hnx
    · exact layered_wrap_of_pair pair hx3 hx2 (hN.resolve_right (by omega)) φb φc φs
        (Nat.even_iff.2 (by omega)) (by omega)

end LayerStages
