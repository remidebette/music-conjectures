module

public import MusicConjectures.Paths.PairedSteps

/-!
# Two steps that generate the group, two tours each, and two steps with two classes

`a`, `b`, `c`, `d` are four steps of a finite commutative group. The steps `a` and `b` generate the
group, and each makes two tours by itself. The steps `c` and `d` generate a subgroup `L` with two
classes, which holds neither `a` nor `b`.

At the start, one colour has all the edges of step `a`, and another all those of step `b`: two tours
each. The steps `c` and `d` give two cycles in each class of `L` (four neighbours). One trade
between the first colour and one of these cycles joins the two tours of both. One trade between the
second colour and the other cycle does the same (`exists_one_of_squares`).

The smallest example that the theorems named in `EightNeighbours.lean` leave has 12 elements: pairs
`(i, j)` with `i` modulo 6 and `j` modulo 2, and the steps (1, 0), (1, 1) for one pair, (2, 0),
(2, 1) for the other. On a note clock there is only one subgroup with two classes, so there are no
such steps.

* `upto_zmultiples`: the edges of one step, as a colour.
* **`isHamiltonDecomposableInto_of_tours`**: the graph of the four steps splits into four Hamilton
  cycles. Nothing is asked of the size of the group.

These theorems are parts of the case of eight neighbours of a question of B. Alspach (Research
problem 59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4).
-/

@[expose] public section

namespace PairedSteps

open SimpleGraph EdgeColours ColourSwitch

variable {A : Type*} [AddCommGroup A] {a b c d x y : A}

/-- All the edges of step `a`: one tour in each class of the multiples of `a`. -/
theorem upto_zmultiples {ι : Type*} {G : SimpleGraph A} {κ : Sym2 A → ι} {i : ι} (st : Steps a b)
    (h2 : (AddSubgroup.zmultiples a).index = 2) (e : part G κ i = switched a b ∅) :
    Upto G κ i (side (AddSubgroup.zmultiples a)) 0 := by
  have ma := AddSubgroup.mem_zmultiples a
  constructor
  · intro v u h
    rw [e, switched_adj st] at h
    simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true, or_false, and_false,
      false_or] at h
    refine Or.inl (side_eq.2 ?_)
    rcases h with rfl | rfl
    · exact (add_mem_cancel_right ma).symm
    · rw [sub_eq_add_neg]; exact (add_mem_cancel_right (neg_mem ma)).symm
  · intro β hβ v u h
    rw [e] at hβ
    have step : ∀ x, β x = β (x + a) := fun x => hβ _ _ (adj_left st (by simp) (by simp))
    have h' : v ∈ AddSubgroup.zmultiples a ↔ u ∈ AddSubgroup.zmultiples a :=
      side_eq.1 (by omega)
    have h3 : -v + u ∈ AddSubgroup.zmultiples a := by
      rw [AddSubgroup.add_mem_iff_of_index_two h2, neg_mem_iff]; exact h'
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h3
    have key : ∀ n : ℤ, β v = β (v + n • a) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [ih, step, add_assoc, ← add_one_zsmul]
      | pred n ih =>
        rw [ih, step (v + (-(n : ℤ) - 1) • a), add_assoc, ← add_one_zsmul, sub_add_cancel]
    rw [key n, hn, add_neg_cancel_left]

/-- Three subgroups with two classes: `J` holds `a` and not `b`, `K` holds `b` and not `a`, and `L`
holds neither. The points of `L` are those in both `J` and `K` or in neither. -/
theorem mem_iff_of_three {J K L : AddSubgroup A} (gen : AddSubgroup.closure {a, b} = ⊤)
    (hJ : J.index = 2) (hK : K.index = 2) (hL : L.index = 2) (h1 : a ∈ J ∧ b ∉ J)
    (h2 : a ∉ K ∧ b ∈ K) (h3 : a ∉ L ∧ b ∉ L) (x : A) : x ∈ L ↔ (x ∈ J ↔ x ∈ K) := by
  have hx : x ∈ AddSubgroup.closure {a, b} := gen ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> simp [h1, h2, h3]
  | zero => simp [zero_mem]
  | add x y _ _ ih ih' =>
    simp only [AddSubgroup.add_mem_iff_of_index_two hJ, AddSubgroup.add_mem_iff_of_index_two hK,
      AddSubgroup.add_mem_iff_of_index_two hL, ih, ih']
    by_cases x ∈ J <;> by_cases x ∈ K <;> by_cases y ∈ J <;> by_cases y ∈ K <;> simp [*]
  | neg x _ ih => simpa only [neg_mem_iff] using ih

/-- **Two steps that generate, two tours each.** The steps `a` and `b` generate the group, and the
multiples of each have two classes. The steps `c` and `d` generate a subgroup with two classes, and
`a` and `b` are not in it. -/
theorem isHamiltonDecomposableInto_of_tours [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (gen : AddSubgroup.closure {a, b} = ⊤) (h1 : (AddSubgroup.zmultiples a).index = 2)
    (h2 : (AddSubgroup.zmultiples b).index = 2) (h3 : (AddSubgroup.closure {c, d}).index = 2)
    (ha : a ∉ AddSubgroup.closure {c, d}) (hb : b ∉ AddSubgroup.closure {c, d}) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  set L := AddSubgroup.closure {c, d} with hL
  have cL : c ∈ L := AddSubgroup.subset_closure (by simp)
  have dL : d ∈ L := AddSubgroup.subset_closure (by simp)
  have aa := AddSubgroup.mem_zmultiples a
  have bb := AddSubgroup.mem_zmultiples b
  have big : ∀ K : AddSubgroup A, K.index = 2 → a ∈ K → b ∉ K := fun K hK k1 k2 => by
    have : AddSubgroup.closure {a, b} ≤ K := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [k1, k2]
    rw [gen, top_le_iff] at this
    rw [this, AddSubgroup.index_top] at hK
    omega
  have ba := big _ h1 aa
  have ab' : a ∉ AddSubgroup.zmultiples b := fun h => big _ h2 h bb
  have twoL : ∀ {x y}, x + y ∈ L ↔ (x ∈ L ↔ y ∈ L) := AddSubgroup.add_mem_iff_of_index_two h3
  -- the three subgroups
  have three := mem_iff_of_three gen h1 h2 h3 ⟨aa, ba⟩ ⟨ab', bb⟩ ⟨ha, hb⟩
  have ma : ∀ {t}, t ∈ L → t ∉ AddSubgroup.zmultiples a → t ∉ AddSubgroup.zmultiples b :=
    fun h h' h'' => h' (((three _).1 h).2 h'')
  have e1 : b - a ∈ L := by rw [sub_eq_add_neg]; exact twoL.2 (by simp [ha, hb])
  have e2 : -b - a ∈ L := by rw [sub_eq_add_neg]; exact twoL.2 (by simp [ha, hb])
  have e3 : b - a ∉ AddSubgroup.zmultiples a := by
    rw [sub_eq_add_neg, add_mem_cancel_right (neg_mem aa)]; exact ba
  obtain ⟨T, vT, t1, t2⟩ := (cd.restrict cL dL).good (closure_pair_eq_top c d)
  -- the colours at the start
  have v0 : Valid a b (∅ : Set A) := fun x hx => absurd hx (by simp)
  obtain ⟨κ, k0, k1, k2, k3⟩ := exists_colour_of_pairs ac ad bc bd (disjoint_switched ab (S := ∅))
    (sup_switched ab) (disjoint_doubled h3 ha (disjoint_switched (cd.restrict cL dL) (S := T)))
    (sup_doubled h3 ha cL dL (sup_switched (cd.restrict cL dL)))
  have fair : Fair (circulantGraph {a, b, c, d}) κ := by
    intro i
    fin_cases i
    · exact k0 ▸ encard_neighborSet ab v0
    · exact k1 ▸ encard_neighborSet ab.symm v0.symm
    · exact k2 ▸ encard_doubled h3 ha (encard_neighborSet (cd.restrict cL dL) vT)
    · exact k3 ▸ encard_doubled h3 ha (encard_neighborSet (cd.restrict cL dL).symm vT.symm)
  have a0 : ∀ z, (part (circulantGraph {a, b, c, d}) κ 0).Adj z (z + a) := fun z => by
    rw [k0]; exact adj_left ab (by simp) (by simp)
  have b0 : ∀ {b'}, (b' = b ∨ b' = -b) → ∀ z,
      (part (circulantGraph {a, b, c, d}) κ 1).Adj z (z + b') := fun h z => by
    have k : ∀ z, (switched b a ∅).Adj z (z + b) := fun z => adj_left ab.symm (by simp) (by simp)
    rw [k1]
    rcases h with rfl | rfl
    · exact k z
    · have := (k (z + -b)).symm
      rwa [neg_add_cancel_right] at this
  -- a square with two edges `s` of a long colour and two edges `t` of a colour of `L`
  have square : ∀ {K : AddSubgroup A} {E : SimpleGraph L} {p q : Fin 4} {s t z y : A},
      K.index = 2 → (∀ z, (part (circulantGraph {a, b, c, d}) κ p).Adj z (z + s)) →
      part (circulantGraph {a, b, c, d}) κ q = doubled E a → s ∉ L → t ∈ L → t ∉ K →
      Has E t z → Has E t y → z + s = y + a →
      ∃ x y z w, Square (circulantGraph {a, b, c, d}) κ p q x y z w ∧ side K x ≠ side K z ∧
        side L x ≠ side L y := by
    intro K E p q s t z y hK hs e s1 t1 t2 l1 l2 h
    refine ⟨z, z + s, z + t, z + t + s, ⟨hs z, hs _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [e]; exact l1.adj
    · rw [e, add_right_comm]; exact l2.adj_add h
    · intro h
      rw [add_assoc, left_eq_add] at h
      exact s1 (by rw [eq_neg_of_add_eq_zero_right h]; exact L.neg_mem t1)
    · intro h
      exact s1 (add_left_cancel h ▸ t1)
    · rw [Ne, side_eq, AddSubgroup.add_mem_iff_of_index_two hK]
      tauto
    · obtain ⟨u, -, -, hu, -⟩ := l1
      rw [Ne, side_eq, hu, L.add_mem_cancel_left u.2]
      simp [s1]
  -- one trade for each long colour
  have sq0 : ∀ {E : SimpleGraph L} {q : Fin 4} {t z : A},
      part (circulantGraph {a, b, c, d}) κ q = doubled E a →
      t ∈ L ∧ t ∉ AddSubgroup.zmultiples a → Has E t z →
      ∃ x y z w, Square (circulantGraph {a, b, c, d}) κ 0 q x y z w ∧
        side (AddSubgroup.zmultiples a) x ≠ side (AddSubgroup.zmultiples a) z ∧
        side L x ≠ side L y := fun e ht h => square h1 a0 e ha ht.1 ht.2 h h rfl
  have sq1 : ∀ {E : SimpleGraph L} {q : Fin 4} {t z b' : A}, (b' = b ∨ b' = -b) →
      part (circulantGraph {a, b, c, d}) κ q = doubled E a →
      t ∈ L ∧ t ∉ AddSubgroup.zmultiples a → Has E t z → Has E t (z + (b' - a)) →
      ∃ x y z w, Square (circulantGraph {a, b, c, d}) κ 1 q x y z w ∧
        side (AddSubgroup.zmultiples b) x ≠ side (AddSubgroup.zmultiples b) z ∧
        side L x ≠ side L y := fun hb' e ht h h' => by
    refine square h2 (b0 hb') e ?_ ht.1 (ma ht.1 ht.2) h h' (by abel)
    rcases hb' with rfl | rfl
    exacts [hb, by simpa using hb]
  have done : ∀ {q q' : Fin 4}, (q = 2 ∧ q' = 3) ∨ (q = 3 ∧ q' = 2) →
      (∃ x y z w, Square (circulantGraph {a, b, c, d}) κ 0 q x y z w ∧
        side (AddSubgroup.zmultiples a) x ≠ side (AddSubgroup.zmultiples a) z ∧
        side L x ≠ side L y) →
      (∃ x y z w, Square (circulantGraph {a, b, c, d}) κ 1 q' x y z w ∧
        side (AddSubgroup.zmultiples b) x ≠ side (AddSubgroup.zmultiples b) z ∧
        side L x ≠ side L y) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
    intro q q' h s s'
    have u2 := upto_doubled h3 ha t1 k2
    have u3 := upto_doubled h3 ha t2 k3
    have u0 := upto_zmultiples ab h1 k0
    have u1 := upto_zmultiples ab.symm h2 k1
    have le := fun v => And.intro (And.intro (side_le (AddSubgroup.zmultiples a) v)
      (side_le (AddSubgroup.zmultiples b) v)) (And.intro (side_le L v) (side_le L v))
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨κ', f, o⟩ := exists_one_of_squares fair (by decide) u0 u1 u2 u3 le s s'
      refine isHamiltonDecomposableInto f fun i => ?_
      fin_cases i
      exacts [o.1, o.2.1, o.2.2.1, o.2.2.2]
    · obtain ⟨κ', f, o⟩ := exists_one_of_squares fair (by decide) u0 u1 u3 u2 le s s'
      refine isHamiltonDecomposableInto f fun i => ?_
      fin_cases i
      exacts [o.1, o.2.1, o.2.2.2, o.2.2.1]
  rcases mixed_or_plain (cd.restrict cL dL) (closure_pair_eq_top c d) vT t1 t2
      (index_addSubgroupOf h1 ⟨e1, e3⟩) with h | h
  · obtain ⟨t, ht, ⟨x, hx, hP⟩, ⟨y, hy, hQ⟩, all⟩ := of_mixed h
    have even : y - x ∈ AddSubgroup.closure {a + a, b + b} := by
      have hz := (L ⊓ AddSubgroup.zmultiples a).sub_mem hy hx
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hz.2
      have a2 : a + a ∈ L := twoL.2 Iff.rfl
      rw [← hn]
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
      · rw [mul_comm, mul_smul, two_zsmul]
        exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) m
      · refine absurd ?_ ha
        have h := hz.1
        rw [← hn, add_smul, one_smul, mul_comm, mul_smul, two_zsmul] at h
        exact (L.add_mem_cancel_left (L.zsmul_mem a2 m)).1 h
    obtain ⟨b', hb', z, -, h | h⟩ := exists_pair all hx.1 hP hQ e1 e2 even
    · exact done (Or.inr ⟨rfl, rfl⟩) (sq0 k3 ht hQ) (sq1 hb' k2 ht h.1 h.2)
    · exact done (Or.inl ⟨rfl, rfl⟩) (sq0 k2 ht hP) (sq1 hb' k3 ht h.1 h.2)
  · obtain ⟨s, t, hs, ht, l1, l2, -⟩ := of_plain h
    exact done (Or.inl ⟨rfl, rfl⟩) (sq0 k2 hs (l1 0 (zero_mem _)))
      (sq1 (Or.inl rfl) k3 ht (l2 0 (zero_mem _)) (l2 _ (by rwa [zero_add])))

end PairedSteps

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, two generating steps with two tours each**, and two steps that generate a
subgroup with two classes, which holds neither of the first two. -/
theorem isHamiltonDecomposableInto_of_tours [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d) (bc : Steps b c)
    (bd : Steps b d) (gen : AddSubgroup.closure {a, b} = ⊤)
    (h1 : (AddSubgroup.zmultiples a).index = 2) (h2 : (AddSubgroup.zmultiples b).index = 2)
    (h3 : (AddSubgroup.closure {c, d}).index = 2) (oa : a ∉ AddSubgroup.closure {c, d})
    (ob : b ∉ AddSubgroup.closure {c, d}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  exact PairedSteps.isHamiltonDecomposableInto_of_tours ab cd ac ad bc bd gen h1 h2 h3 oa ob

end EightSteps
