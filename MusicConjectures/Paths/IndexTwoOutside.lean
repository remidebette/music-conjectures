module

public import MusicConjectures.Paths.EvenLayers
public import MusicConjectures.Paths.IndexThree
public import MusicConjectures.Paths.IndexTwoAll
public import MusicConjectures.Paths.SquarePairs
public import MusicConjectures.Paths.ThreeSquares

/-!
# A step of index 2, whatever the two others

`±a`, `±b`, `±c` are six different elements that generate a finite commutative group, and the
multiples of `a` are half of it.

* **`IndexTwo.isHamiltonDecomposableInto_of_outside`**: neither `b` nor `c` is a multiple of `a`.
  The graph splits into three Hamilton cycles, with no other condition.
* **`IndexTwo.isHamiltonDecomposableInto_of_half`**: the same for any `b` and `c`, with
  `IndexTwoBeside.lean` when one of them is a multiple of `a`.

Let `H` be the subgroup of `b` and `c`, and `x` its index. If the multiples of `b`, or those of
`c`, have three classes or more in `H`, that step has index 6 or more and `LiftedIndexFive.lean`
applies. If not, `b` and `c` both generate `H`, or each generates a half of it, for in a cyclic
group there is one half only (`false_of_generator`). In `H` the multiples of `x a` are a half that
holds neither.

* `x = 1`: `IndexTwoGroups.lean` and `IndexTwoAll.lean`.
* `x` even: `EvenLayers.lean`.
* `x` odd: one exchange more is needed, on a pair of edges that `x a` takes to one another
  (`WrapLayers.lean`). When `b` and `c` generate halves, `x a - b` and `x a + b` are odd multiples
  of `c`, and one of them is not `c` or `-c`. The three switched squares of `ThreeSquares.lean`, two
  of them at this difference, then give the pair (`ColumnTours.hasPair_of_third_half`).
* Layers of 16 places or fewer: the certificates of `SmallLayersGroup.lean`.

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), not refereed and of which we
know no confirmation, claims this case in its Theorem 18, pp. 17-22, by another choice of exchanges.
The proof here is ours.
-/

@[expose] public section

universe v

namespace ColumnTours

open SimpleGraph ColourSwitch TourDirection

variable {A : Type v} [AddCommGroup A] [Finite A] {a b s : A}

/-- **A pair of edges for a move in neither half.** The multiples of `a` and those of `b` are two
different halves of the group, and `s`, of order 3 or more, is in neither. -/
theorem hasPair_of_third_half (st : Steps a b)
    (ha : (AddSubgroup.zmultiples a).index = 2) (hb : (AddSubgroup.zmultiples b).index = 2)
    (na : a ∉ AddSubgroup.zmultiples b) (nb : b ∉ AddSubgroup.zmultiples a)
    (sa : s ∉ AddSubgroup.zmultiples a) (sb : s ∉ AddSubgroup.zmultiples b)
    (hs : 3 ≤ addOrderOf s) : HasPair b a s := by
  obtain ⟨M, hM⟩ := exists_order hb na
  obtain ⟨θ, hθ⟩ := IndexTwo.exists_hom_of_index_two hb
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have ta : θ a = 1 := (two _).resolve_left fun h => na ((hθ a).1 h)
  have tb : θ b = 0 := (hθ b).2 (AddSubgroup.mem_zmultiples b)
  have ts : θ s = 1 := (two _).resolve_left fun h => sb ((hθ s).1 h)
  -- an odd multiple of `a`, other than `a` and `-a`, gives the squares
  have go : ∀ y, y ∈ AddSubgroup.zmultiples a → y ∉ AddSubgroup.zmultiples b → y ≠ a → y ≠ -a →
      y = s - b ∨ y = s + b → HasPair b a s := by
    classical
    intro y hy nyb y1 y2 hsy
    obtain ⟨j, hj, rfl⟩ : ∃ j < addOrderOf a, j • a = y := by
      simpa using mem_zmultiples_iff_mem_range_addOrderOf.1 hy
    obtain ⟨e, rfl⟩ : ∃ e, j = 2 * e + 1 := by
      rcases Nat.even_or_odd' j with ⟨e, h | h⟩
      · refine absurd ?_ nyb
        rw [h, mul_comm, mul_smul]
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.two_smul_mem_of_index_two hb a) _
      · exact ⟨e, h⟩
    have e0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with rfl | h
      exacts [absurd (by simp) y1, h]
    have e1 : e + 1 < M := by
      by_contra h
      refine y2 (eq_neg_of_add_eq_zero_left ?_)
      rw [← succ_nsmul, show 2 * e + 1 + 1 = addOrderOf a by omega, addOrderOf_nsmul_eq_zero]
    obtain ⟨k, k', -, valid, k1, k2⟩ := exists_three st ha hb na nb hM e0 e1
    refine (pair_of_squares st valid k1 k2 ta tb (x := 0) (by simp [three]) ?_).2 ts
    rcases hsy with h | h
    · exact Or.inl (by rw [zero_add, ← h]; simp [three])
    · exact Or.inr (by rw [zero_add, ← h]; simp [three])
  have m1 : s - b ∈ AddSubgroup.zmultiples a := by
    rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two ha, neg_mem_iff]
    exact iff_of_false sa nb
  have m2 : s + b ∈ AddSubgroup.zmultiples a := by
    rw [AddSubgroup.add_mem_iff_of_index_two ha]
    exact iff_of_false sa nb
  have hbb := AddSubgroup.mem_zmultiples b
  have n1 : s - b ∉ AddSubgroup.zmultiples b := fun h => sb (by simpa using add_mem h hbb)
  have n2 : s + b ∉ AddSubgroup.zmultiples b := fun h => sb (by simpa using sub_mem h hbb)
  have s2 : s + s ≠ 0 := add_self_ne hs
  have b2 : b + b ≠ 0 := st.right
  by_cases h1 : s - b = a
  · refine go _ m2 n2 (fun h => b2 ?_) (fun h => s2 ?_) (Or.inr rfl)
    · rw [show b + b = (s + b) - (s - b) by abel, h, h1, sub_self]
    · rw [show s + s = (s + b) + (s - b) by abel, h, h1, neg_add_cancel]
  by_cases h2 : s - b = -a
  · refine go _ m2 n2 (fun h => s2 ?_) (fun h => b2 ?_) (Or.inr rfl)
    · rw [show s + s = (s + b) + (s - b) by abel, h, h2, add_neg_cancel]
    · rw [show b + b = (s + b) - (s - b) by abel, h, h2, sub_self]
  exact go _ m1 n1 h1 h2 (Or.inl rfl)

end ColumnTours

namespace IndexTwo

open SimpleGraph ColourSwitch WindowTours LayerStages LiftedTours

variable {A : Type v} [AddCommGroup A] [Finite A] {a b c : A}

/-- A cyclic group has one half only: `b` generates, the multiples of `c` and of `s` are halves, and
`c` is a multiple of `s`. -/
theorem false_of_generator {G : Type*} [AddCommGroup G] {b c s : G}
    (hb : AddSubgroup.zmultiples b = ⊤) (hs : (AddSubgroup.zmultiples s).index = 2)
    (hc : (AddSubgroup.zmultiples c).index = 2) (nc : c ∉ AddSubgroup.zmultiples s) : False := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hb.symm ▸ AddSubgroup.mem_top c :
    c ∈ AddSubgroup.zmultiples b)
  have s2 := AddSubgroup.two_smul_mem_of_index_two hs b
  have c2 := AddSubgroup.two_smul_mem_of_index_two hc b
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine nc ?_
    rw [← hn, show (2 * k) • b = k • 2 • b by module]
    exact AddSubgroup.zsmul_mem _ s2 _
  · have : b ∈ AddSubgroup.zmultiples c := by
      rw [show b = c - k • 2 • b by rw [← hn]; module]
      exact sub_mem (AddSubgroup.mem_zmultiples c) (AddSubgroup.zsmul_mem _ c2 _)
    have top := AddSubgroup.zmultiples_le.2 this
    rw [hb, top_le_iff] at top
    rw [top, AddSubgroup.index_top] at hc
    omega

/-- When `p` and `q` generate, the multiples of `q` are half of the group only without `p`. -/
theorem not_mem_of_half {G : Type*} [AddCommGroup G] {p q : G}
    (cl : AddSubgroup.closure {p, q} = ⊤) (hq : (AddSubgroup.zmultiples q).index = 2) :
    p ∉ AddSubgroup.zmultiples q := fun h => by
  have : AddSubgroup.closure {p, q} ≤ AddSubgroup.zmultiples q := by
    rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    exacts [h, AddSubgroup.mem_zmultiples _]
  rw [cl, top_le_iff] at this
  rw [this, AddSubgroup.index_top] at hq
  omega

/-- A group of two steps, each generating a half of it, is a product with `ZMod 2`. -/
theorem exists_equiv_of_halves {G : Type*} [AddCommGroup G] [Finite G] {p q : G}
    (cl : AddSubgroup.closure {p, q} = ⊤) (hp : (AddSubgroup.zmultiples p).index = 2)
    (hq : (AddSubgroup.zmultiples q).index = 2) :
    Nonempty (G ≃+ ZMod 2 × ZMod (addOrderOf p)) := by
  have npq := not_mem_of_half cl hq
  have nqp := not_mem_of_half (by rwa [Set.pair_comm]) hp
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (2 * l) • p = q + q := by
    obtain ⟨n, hn⟩ := AddSubgroup.two_smul_mem_of_index_two hp q
    have hn : n • p = 2 • q := hn
    rcases Int.even_or_odd' n with ⟨l, rfl | rfl⟩
    · exact ⟨l, by rw [hn, two_nsmul]⟩
    · refine absurd ?_ npq
      rw [show p = (2 * l + 1) • p - l • 2 • p by module, hn]
      exact sub_mem (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
        (AddSubgroup.zsmul_mem _ (AddSubgroup.two_smul_mem_of_index_two hq p) _)
  obtain ⟨φ, -, -⟩ := exists_equiv_two (u := p) (v := q - l • p) (n := addOrderOf p)
    (addOrderOf_pos p).ne' rfl (by
      rw [show q - l • p + (q - l • p) = (q + q) - (2 * l) • p by module, hl, sub_self])
    (fun hv => nqp (by
      simpa using add_mem hv (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples p) l))) (by
      rw [← hp, ← Nat.card_zmultiples, AddSubgroup.index_mul_card])
  exact ⟨φ⟩

/-- One of the steps has three classes or more in the layer: its index is 6 or more. -/
theorem isHamiltonDecomposableInto_of_three_le (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (ha : (AddSubgroup.zmultiples a).index = 2)
    {H : AddSubgroup A} (hH : AddSubgroup.closure {b, c} = H) (hx : 2 ≤ H.index)
    (h3 : 3 ≤ (AddSubgroup.zmultiples b).relIndex H) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  have st : Steps b c := ⟨six.b2, six.c2, six.bc, six.bc'⟩
  obtain ⟨b', c', s, eb, ec, -, -, cl, hidx, -⟩ := exists_layers st hH gen hx
  have hbH : AddSubgroup.zmultiples b ≤ H :=
    AddSubgroup.zmultiples_le.2 (hH ▸ AddSubgroup.subset_closure (by simp))
  have b6 : 6 ≤ (AddSubgroup.zmultiples b).index := by
    rw [← AddSubgroup.relIndex_mul_index hbH]
    exact Nat.mul_le_mul h3 hx
  have hc : c + c ∉ AddSubgroup.zmultiples b := by
    rintro ⟨k, hk⟩
    have := IndexThree.index_le_two cl
      ⟨k, Subtype.ext (by simpa [eb, ec] using hk)⟩
    rw [← eb, hidx] at h3
    omega
  have haa : a + a ∉ AddSubgroup.zmultiples b := fun h => by
    have h1 := Nat.le_of_dvd Nat.card_pos
      (AddSubgroup.card_dvd_of_le (AddSubgroup.zmultiples_le.2 h))
    rw [Nat.card_zmultiples, Nat.card_zmultiples, ← two_nsmul, addOrderOf_nsmul] at h1
    have h2 := (AddSubgroup.zmultiples a).index_mul_card
    have h4 := (AddSubgroup.zmultiples b).index_mul_card
    rw [Nat.card_zmultiples] at h2 h4
    have h5 : Nat.gcd (addOrderOf a) 2 ≤ 2 := Nat.gcd_le_right _ two_pos
    have h6 : addOrderOf a / 2 ≤ addOrderOf a / Nat.gcd (addOrderOf a) 2 :=
      Nat.div_le_div_left h5 (Nat.gcd_pos_of_pos_right _ two_pos)
    have h7 : 3 ≤ addOrderOf b := three_le_addOrderOf six.b2
    have h8 := Nat.mul_le_mul_right (addOrderOf b) b6
    rw [ha] at h2
    omega
  rw [IndexThree.insert_turn a b c] at gen ⊢
  exact isHamiltonDecomposableInto_of_index_four_le gen (by omega) six.b2 hc haa six.ac.symm
    (by rw [add_comm]; exact six.ac')

/-- A multiple of `b` outside a subgroup that holds `2 b` is an odd multiple `q b`, or its opposite
is, with `2 q` at most the order of `b`. -/
theorem exists_odd {S : AddSubgroup A} (st : Steps b c)
    (hc : c ∈ AddSubgroup.zmultiples b) (hS : 2 • b ∈ S) (nc : c ∉ S) :
    ∃ q, 1 < q ∧ 2 * q < addOrderOf b ∧ Odd q ∧ (c = q • b ∨ -c = q • b) := by
  have main : ∀ {c : A} {q : ℕ}, 2 * q ≤ addOrderOf b → c = q • b → c + c ≠ 0 → b ≠ c → c ∉ S →
      1 < q ∧ 2 * q < addOrderOf b ∧ Odd q := by
    rintro c q hq rfl h2 h1 nq
    have oq : Odd q := by
      rcases Nat.even_or_odd q with ⟨j, rfl⟩ | h
      · refine absurd ?_ nq
        rw [show (j + j) • b = j • 2 • b by module]
        exact AddSubgroup.nsmul_mem _ hS _
      · exact h
    have q1 : q ≠ 1 := by rintro rfl; exact h1 (one_nsmul b).symm
    have qN : 2 * q ≠ addOrderOf b := fun h => h2 (by
      rw [← add_smul, ← two_mul, h, addOrderOf_nsmul_eq_zero])
    have := oq.pos
    exact ⟨by omega, by omega, oq⟩
  obtain ⟨q, hq, h | h⟩ := exists_half hc
  · obtain ⟨h1, h2, h3⟩ := main hq h st.right st.ne nc
    exact ⟨q, h1, h2, h3, Or.inl h⟩
  · obtain ⟨h1, h2, h3⟩ := main hq h (fun h => st.right (by rwa [← neg_add, neg_eq_zero] at h))
      (fun h => st.ne_neg (by rw [h, neg_add_cancel])) (by rwa [neg_mem_iff])
    exact ⟨q, h1, h2, h3, Or.inr h⟩

/-- **Cyclic layers of 16 places or fewer**: `b` generates the layer. -/
theorem isHamiltonDecomposableInto_of_small_cyclic (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) {H : AddSubgroup A}
    (hb : AddSubgroup.zmultiples b = H) (hc : c ∈ H) (hx : 3 ≤ H.index)
    (rel : (AddSubgroup.zmultiples (H.index • a)).relIndex H = 2)
    (nc : c ∉ AddSubgroup.zmultiples (H.index • a)) (small : Nat.card H < 17) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨r, hr, gcd⟩ := IndexThree.exists_shift (s := a) hb
  rw [rel] at gcd
  set N := addOrderOf b with hN
  have cardH : Nat.card H = N := by rw [← hb]; exact Nat.card_zmultiples b
  have hrN : 2 ∣ r ∧ 2 ∣ N := Nat.dvd_gcd_iff.1 (by rw [gcd])
  have gen' : AddSubgroup.closure {a, b} = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    have mb : H ≤ AddSubgroup.closure {a, b} :=
      hb ▸ AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp))
    rintro y (rfl | rfl | rfl)
    exacts [AddSubgroup.subset_closure (by simp), AddSubgroup.subset_closure (by simp), mb hc]
  have cardA : Nat.card A = H.index * N := by rw [← cardH, H.index_mul_card]
  have bb : 2 • b ∈ AddSubgroup.zmultiples (H.index • a) :=
    AddSubgroup.mem_addSubgroupOf.1 (AddSubgroup.two_smul_mem_of_index_two
      (H := (AddSubgroup.zmultiples (H.index • a)).addSubgroupOf H) rel
      ⟨b, hb ▸ AddSubgroup.mem_zmultiples b⟩)
  obtain ⟨q, q1, q2, oq, h⟩ := exists_odd ⟨six.b2, six.c2, six.bc, six.bc'⟩ (hb.symm ▸ hc) bb nc
  have main : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {a, b, q • b}) 3 := by
    rcases Nat.even_or_odd H.index with ex | ox
    · have := isHamiltonDecomposableInto_of_small_layers_even (a := a) (e := b) (N := N) (p := 1)
        (q := q) (x := H.index) (r := r) rfl cardA gen' hr.symm hx (by omega) one_pos q1 (by omega)
        (by simp) (by omega) (even_iff_two_dvd.2 hrN.2) ex odd_one oq (even_iff_two_dvd.2 hrN.1)
        fun h => by rw [Nat.gcd_eq_right h] at gcd; omega
      rwa [one_nsmul] at this
    · have := isHamiltonDecomposableInto_of_small_layers (a := a) (e := b) (N := N) (p := 1)
        (q := q) (x := H.index) (r := r) rfl cardA gen' hr.symm hx (by omega) one_pos q1 (by omega)
        (by simp) (by omega) (by omega) fun h => Nat.not_even_iff_odd.2 ox h.2.2.2.2
      rwa [one_nsmul] at this
  rcases h with h | h
  · rwa [← h] at main
  · rwa [← h, ← circulantGraph_neg_right] at main

/-- **A step of index 2 with neither of the others among its multiples**: `±a`, `±b`, `±c` are six
different elements that generate a finite commutative group, the multiples of `a` have index 2, and
`b` and `c` are not among them. The graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_outside (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (ha : (AddSubgroup.zmultiples a).index = 2)
    (nb : b ∉ AddSubgroup.zmultiples a) (nc : c ∉ AddSubgroup.zmultiples a) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨H, hH⟩ : ∃ H, AddSubgroup.closure {b, c} = H := ⟨_, rfl⟩
  have st : Steps b c := ⟨six.b2, six.c2, six.bc, six.bc'⟩
  have x0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  -- one layer
  rcases Nat.lt_or_ge H.index 2 with x1 | x2
  · have top : AddSubgroup.closure {b, c} = ⊤ := by
      rw [hH]; exact AddSubgroup.index_eq_one.1 (by omega)
    by_cases h : (AddSubgroup.zmultiples b).index = 2 ∧ (AddSubgroup.zmultiples c).index = 2
    · refine isHamiltonDecomposableInto_of_three st ha h.1 h.2 (fun hc => ?_) six.a2 six.ab six.ac
        six.ab' six.ac'
      have : AddSubgroup.closure {b, c} ≤ AddSubgroup.zmultiples b := by
        rw [AddSubgroup.closure_le]
        rintro y (rfl | rfl)
        exacts [AddSubgroup.mem_zmultiples _, hc]
      rw [top, top_le_iff] at this
      have h1 := h.1
      rw [this, AddSubgroup.index_top] at h1
      omega
    · exact isHamiltonDecomposableInto_of_index_two six top ha h
  -- three classes or more in a layer
  have hH' : AddSubgroup.closure {c, b} = H := by rw [Set.pair_comm]; exact hH
  have gen' : AddSubgroup.closure {a, c, b} = ⊤ := by rw [Set.pair_comm c b]; exact gen
  rcases Nat.lt_or_ge ((AddSubgroup.zmultiples b).relIndex H) 3 with b3 | b3
  swap
  · exact isHamiltonDecomposableInto_of_three_le six gen ha hH x2 b3
  rcases Nat.lt_or_ge ((AddSubgroup.zmultiples c).relIndex H) 3 with c3 | c3
  swap
  · rw [Set.pair_comm]
    exact isHamiltonDecomposableInto_of_three_le six.swap gen' ha hH' x2 c3
  have rel := rel_two gen hH ha nb
  have le : AddSubgroup.zmultiples (H.index • a) ≤ AddSubgroup.zmultiples a :=
    AddSubgroup.zmultiples_le.2 (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _)
  have nb' := fun h => nb (le h)
  have nc' := fun h => nc (le h)
  have hbH : b ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  have hcH : c ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  obtain ⟨b', c', s, eb, ec, es, st', cl, hidx, ⟨ψ⟩⟩ := exists_layers st hH gen x2
  have mem : ∀ {t y : H}, (y : A) ∈ AddSubgroup.zmultiples (t : A) ↔
      y ∈ AddSubgroup.zmultiples t := by
    intro t y
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, Subtype.ext (by simpa using hk)⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have s2 : (AddSubgroup.zmultiples s).index = 2 := by rw [← hidx, es]; exact rel
  have nb1 : b' ∉ AddSubgroup.zmultiples s := by rw [← mem, eb, es]; exact nb'
  have nc1 : c' ∉ AddSubgroup.zmultiples s := by rw [← mem, ec, es]; exact nc'
  have b0 : (AddSubgroup.zmultiples b').index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have c0 : (AddSubgroup.zmultiples c').index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have rb := hidx b'
  have rc := hidx c'
  rw [eb] at rb
  rw [ec] at rc
  have both : (AddSubgroup.zmultiples b).relIndex H = 1 ∧
      (AddSubgroup.zmultiples c).relIndex H = 1 ∨
      (AddSubgroup.zmultiples b).relIndex H = 2 ∧ (AddSubgroup.zmultiples c).relIndex H = 2 := by
    by_contra h
    rcases (show (AddSubgroup.zmultiples b).relIndex H = 1 ∧
        (AddSubgroup.zmultiples c).relIndex H = 2 ∨ (AddSubgroup.zmultiples b).relIndex H = 2 ∧
          (AddSubgroup.zmultiples c).relIndex H = 1 by omega) with h | h
    · exact false_of_generator (AddSubgroup.index_eq_one.1 (rb ▸ h.1)) s2 (rc ▸ h.2) nc1
    · exact false_of_generator (AddSubgroup.index_eq_one.1 (rc ▸ h.2)) s2 (rb ▸ h.1) nb1
  have cards : Nat.card H = 2 * addOrderOf s := by
    rw [← s2, ← Nat.card_zmultiples, AddSubgroup.index_mul_card]
  have ob := three_le_addOrderOf st'.left
  -- large layers
  have big : 17 ≤ Nat.card H ∨ H.index = 2 ∧ 8 ≤ Nat.card H →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
    intro large
    rcases Nat.even_or_odd H.index with ex | ox
    · refine isHamiltonDecomposableInto_of_layers_even st hH gen ex ?_ both rel nb' nc'
      rcases Nat.lt_or_ge H.index 3 with h | h
      · exact Or.inr ⟨by omega, by omega⟩
      · obtain ⟨j, hj⟩ := ex
        exact Or.inl ⟨by omega, by omega⟩
    · have large : 17 ≤ Nat.card H := by
        obtain ⟨j, hj⟩ := ox
        omega
      have x3 : 3 ≤ H.index := by obtain ⟨j, hj⟩ := ox; omega
      obtain ⟨φ, hφ⟩ := exists_hom_of_index_two s2
      have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have φb : φ b' = 1 := (two _).resolve_left fun h => nb1 ((hφ _).1 h)
      have φc : φ c' = 1 := (two _).resolve_left fun h => nc1 ((hφ _).1 h)
      have φs : φ s = 0 := (hφ s).2 (AddSubgroup.mem_zmultiples s)
      refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
      have even : Even (AddSubgroup.zmultiples s).index := by rw [s2]; exact even_two
      have few : (AddSubgroup.zmultiples s).index ≤ H.index + 1 := by omega
      rcases both with h | h <;> rw [rb, rc] at h
      · exact layered_wrap st' cl x3 ox large (h.1 ▸ odd_one) (h.2 ▸ odd_one) φb φc φs even few
      · -- neither half is the other
        have cl' : AddSubgroup.closure {c', b'} = ⊤ := by rw [Set.pair_comm]; exact cl
        have out : ∀ {y : H}, (AddSubgroup.zmultiples y).index = 2 → y ∉ AddSubgroup.zmultiples s →
            s ∉ AddSubgroup.zmultiples y := fun {y} hy hn hs => by
          have h1 := AddSubgroup.relIndex_mul_index (AddSubgroup.zmultiples_le.2 hs)
          rw [hy, s2] at h1
          exact hn (AddSubgroup.relIndex_eq_one.1 (by omega) (AddSubgroup.mem_zmultiples y))
        exact layered_wrap_of_pair (ColumnTours.hasPair_of_third_half st'.symm h.2 h.1
          (not_mem_of_half cl' h.1) (not_mem_of_half cl h.2) (out h.2 nc1) (out h.1 nb1)
          (by omega)) x3 ox large φb φc φs
          even few
  rcases Nat.lt_or_ge (Nat.card H) 17 with small | large
  swap
  · exact big (Or.inl large)
  rcases both with h | h
  · -- cyclic layers
    have hb : AddSubgroup.zmultiples b = H :=
      le_antisymm (AddSubgroup.zmultiples_le.2 hbH) (AddSubgroup.relIndex_eq_one.1 h.1)
    rcases Nat.lt_or_ge H.index 3 with x3 | x3
    · refine big (Or.inr ⟨by omega, ?_⟩)
      have hb1 : AddSubgroup.zmultiples b' = ⊤ := AddSubgroup.index_eq_one.1 (rb ▸ h.1)
      obtain ⟨q, q1, q2, ⟨j, rfl⟩, -⟩ := exists_odd st' (hb1.symm ▸ AddSubgroup.mem_top c')
        (AddSubgroup.two_smul_mem_of_index_two s2 b') nc1
      rw [← Nat.card_zmultiples, hb1, AddSubgroup.card_top] at q2
      omega
    · exact isHamiltonDecomposableInto_of_small_cyclic six gen hb hcH x3 rel nc' small
  · -- each step has half of the layer
    rw [rb, rc] at h
    obtain ⟨M, hM⟩ := ColumnTours.exists_order h.2 (not_mem_of_half cl h.2)
    have cardb : Nat.card H = 2 * addOrderOf b' := by
      rw [← h.1, ← Nat.card_zmultiples, AddSubgroup.index_mul_card]
    rcases Nat.lt_or_ge H.index 3 with x3 | x3
    · exact big (Or.inr ⟨by omega, by omega⟩)
    obtain ⟨φ⟩ := exists_equiv_of_halves cl h.1 h.2
    refine isHamiltonDecomposableInto_of_pair_layers st hH gen x3 (k := 2) (M := addOrderOf b') ?_ φ
      fun hs => ?_
    · have : addOrderOf b' = 4 ∨ addOrderOf b' = 6 ∨ addOrderOf b' = 8 := by omega
      rcases this with h | h | h <;> simp [h]
    · refine ColumnTours.add_self_ne (s := s) (by omega) (Subtype.ext ?_)
      simpa [es] using hs

/-- **A step of index 2**: `±a`, `±b`, `±c` are six different elements that generate a finite
commutative group, and the multiples of `a` have index 2. The graph splits into three Hamilton
cycles, with no other condition. -/
theorem isHamiltonDecomposableInto_of_half (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (ha : (AddSubgroup.zmultiples a).index = 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  by_cases hc : c ∈ AddSubgroup.zmultiples a
  · exact isHamiltonDecomposableInto_of_mem six gen ha hc
  by_cases hb : b ∈ AddSubgroup.zmultiples a
  · rw [Set.pair_comm] at gen ⊢
    exact isHamiltonDecomposableInto_of_mem six.swap gen ha hb
  · exact isHamiltonDecomposableInto_of_outside six gen ha hb hc

end IndexTwo
