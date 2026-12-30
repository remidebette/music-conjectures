module

public import MusicConjectures.Paths.EqualTours
public import MusicConjectures.Paths.SameWay

/-!
# Two steps that generate the group, with even numbers of tours

`a`, `b`, `c`, `d` are four steps of a finite commutative group. The steps `a` and `b` generate the
group, and each makes an even number of tours by itself; the two numbers may differ. The steps `c`
and `d` generate a subgroup `L` with two classes, which holds neither `a` nor `b`.

The steps `a` and `b` alone give two Hamilton cycles (`FourNeighbours.lean`), so two of the four
colours can start as one tour each. The steps `c` and `d` give two cycles in each class of `L`. Two
trades are left to do: one joins the two classes for the first cycle of `L`, and the other for the
second. Each of them takes two edges from a long colour, which has to stay whole. It does when its
tour runs along both edges in the same way (`SameWay.lean`).

The numbers of tours are even, so there is a subgroup `K` with two classes that holds `a` and not
`b`, and one that holds `b` and not `a`. The tour of the first colour goes along the step `a`
forward in `K` and backward in the other class. So the two edges are along the same way as soon as
they differ by an element of `K`. This is asked of the step `c`, for both subgroups:
`c` is made of `a + a` and `b + b`.

* `exists_open`: the pattern of the two long cycles, with a class of the multiples of `a`, or of
  `b`, that no switch touches.
* `exists_edges`: the places of the two trades. One edge is in that class or next to it, and the
  other somewhere else.
* **`isHamiltonDecomposableInto_of_open`**: the two trades. The two classes of `L` are split
  separately, so that the edges asked for are in the right cycles (`TwoEdges.lean`).
* **`EightSteps.isHamiltonDecomposableInto_of_even_tours`**: the graph of the four steps splits into
  four Hamilton cycles. Nothing is asked of the size of the group.

The smallest example that the theorems named in `EightNeighbours.lean` leave has 24 elements: pairs
`(i, j)` with `i` modulo 12 and `j` modulo 2, and the steps (1, 0), (2, 1) for `a` and `b`, with two
tours and four, and (4, 0), (1, 1) for `c` and `d`. On a note clock, two steps that generate it
cannot both make an even number of tours, so there are no such steps.

These theorems are parts of the case of eight neighbours of a question of B. Alspach (Research
problem 59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4).
-/

@[expose] public section

namespace EvenTours

open SimpleGraph EdgeColours ColourSwitch PairedSteps

variable {A : Type*} [AddCommGroup A] {a b c d e x y z s : A} {S : Set A}

/-- Of four points in a row along `a`, one is away from the switches in three ways. -/
theorem exists_away (inj : ∀ s ∈ S, ∀ s' ∈ S, s - s' ∈ AddSubgroup.zmultiples a → s = s')
    (h1 : a ≠ 0) (h2 : a + a ≠ 0) (h3 : a + a + a ≠ 0) (r : A) (s : Fin 3 → A) :
    ∃ z, z - r ∈ AddSubgroup.zmultiples a ∧ ∀ k, z + s k ∉ S := by
  have mem := AddSubgroup.mem_zmultiples a
  let p : Fin 4 → A := ![0, a, a + a, a + a + a]
  have hp : ∀ i, p i ∈ AddSubgroup.zmultiples a := fun i => by
    fin_cases i
    exacts [zero_mem _, mem, add_mem mem mem, add_mem (add_mem mem mem) mem]
  have pi : p.Injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p, add_assoc, eq_comm]
  by_contra! no
  choose f hf using fun i => no (r + p i) (by simpa using hp i)
  have : f.Injective := fun i j h => pi (by
    have k := inj _ (hf i) _ (h ▸ hf j) (by
      rw [show r + p i + s (f i) - (r + p j + s (f i)) = p i - p j by abel]
      exact sub_mem (hp i) (hp j))
    simpa using k)
  have := Fintype.card_le_of_injective f this
  simp at this

/-- **The places of the two trades**: two edges of step `a` of one long cycle, and two edges of
step `b` of the other, at a distance `c`, that do not touch each other. -/
theorem exists_edges (h : Open a b S e) (h2 : a + a ≠ 0) (h3 : a + a + a ≠ 0)
    (hc : c - b ∉ AddSubgroup.zmultiples a) :
    ∃ x y, (¬ Cut b S x ∧ ¬ Cut b S (x + c)) ∧ (¬ Cut a S y ∧ ¬ Cut a S (y + c)) ∧
      (y ≠ x ∧ y ≠ x + a) ∧ y + b ≠ x ∧ y + b ≠ x + a := by
  have h1 : a ≠ 0 := fun h => h2 (by simp [h])
  have mem := AddSubgroup.mem_zmultiples a
  have free : ∀ z, z - e ∈ AddSubgroup.zmultiples a → z ∉ S ∧ z - a ∉ S := fun z hz =>
    ⟨fun h' => h.none _ h' hz, fun h' => h.none _ h' (by
      rw [sub_right_comm]; exact sub_mem hz mem)⟩
  obtain ⟨x, xe, hx⟩ := exists_away h.inj h1 h2 h3 e ![-b, c, c - b]
  have x1 : x - b ∉ S := by simpa [sub_eq_add_neg] using hx 0
  have x2 : x + c ∉ S := by simpa using hx 1
  have x3 : x + c - b ∉ S := by simpa [add_sub_assoc] using hx 2
  have hx' : ¬ Cut b S x ∧ ¬ Cut b S (x + c) := by
    simp only [Cut, not_or]
    exact ⟨⟨(free x xe).1, x1⟩, x2, x3⟩
  by_cases cZ : c ∈ AddSubgroup.zmultiples a
  · have ye : x + a + a - e ∈ AddSubgroup.zmultiples a := by
      have := add_mem (add_mem xe mem) mem
      rwa [show x - e + a + a = x + a + a - e by abel] at this
    have ye' : x + a + a + c - e ∈ AddSubgroup.zmultiples a := by
      have := add_mem ye cZ
      rwa [sub_add_eq_add_sub] at this
    refine ⟨x, x + a + a, hx', ⟨not_or.2 (free _ ye), not_or.2 (free _ ye')⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [add_assoc]; simpa using h2
    · simpa using h1
    · intro h'
      refine h.out ?_
      have : b = -(a + a) := by
        have : a + a + b = 0 := by simpa [add_assoc] using h'
        exact eq_neg_of_add_eq_zero_right this
      rw [this]; exact neg_mem (add_mem mem mem)
    · intro h'
      refine h.out ?_
      have : a + b = 0 := by
        rw [show x + a + a + b = x + a + (a + b) by abel] at h'
        simpa using h'
      rw [eq_neg_of_add_eq_zero_right this]; exact neg_mem mem
  · obtain ⟨y, ye, hy⟩ := exists_away h.inj h1 h2 h3 (e - c) ![0, -a, -a]
    have y1 : y ∉ S := by simpa using hy 0
    have y2 : y - a ∉ S := by simpa [sub_eq_add_neg] using hy 1
    have ye' : y + c - e ∈ AddSubgroup.zmultiples a := by
      rwa [show y - (e - c) = y + c - e by abel] at ye
    -- the class of `y` is that of `e - c`
    have far : ∀ {t g}, t - x ∈ AddSubgroup.zmultiples a → t = y + g →
        c - g ∈ AddSubgroup.zmultiples a := by
      rintro _ g h1 rfl
      have := sub_mem ye' (add_mem h1 xe)
      rwa [show y + c - e - (y + g - x + (x - e)) = c - g by abel] at this
    refine ⟨x, y, hx', ⟨not_or.2 ⟨y1, y2⟩, not_or.2 (free _ ye')⟩, ⟨fun h' => ?_, fun h' => ?_⟩,
      fun h' => ?_, fun h' => ?_⟩
    · exact cZ (by simpa using far (t := x) (g := 0) (by simp) (by simp [h']))
    · exact cZ (by simpa using far (t := x + a) (g := 0) (by simp) (by simp [h']))
    · exact hc (far (t := x) (by simp) h'.symm)
    · exact hc (far (t := x + a) (by simp) h'.symm)

/-- The two ends of an edge of step `s`, one in each class of `L`. -/
theorem exists_ends {L : AddSubgroup A} (hL : L.index = 2) (ha : a ∉ L) (hs : s ∉ L) (z : A) :
    ∃ u v : L, (z = u ∧ z + s = v + a) ∨ (z = v + a ∧ z + s = u) := by
  have two : ∀ {x y}, x + y ∈ L ↔ (x ∈ L ↔ y ∈ L) := AddSubgroup.add_mem_iff_of_index_two hL
  have sub : ∀ {x}, x ∉ L → x - a ∈ L := fun h => by
    rw [sub_eq_add_neg, two]; simp [h, ha]
  by_cases hz : z ∈ L
  · exact ⟨⟨z, hz⟩, ⟨z + s - a, sub (by rw [two]; simp [hz, hs])⟩, Or.inl ⟨rfl, by simp⟩⟩
  · exact ⟨⟨z + s, two.2 (by simp [hz, hs])⟩, ⟨z - a, sub hz⟩, Or.inr ⟨by simp, rfl⟩⟩

/-- An edge of step `c` in each class of `L`, at the two ends of an edge of step `s`. -/
theorem adj_ends {L : AddSubgroup A} {C C' : SimpleGraph L} {u v c' : L}
    (h : (z = u ∧ z + s = v + a) ∨ (z = v + a ∧ z + s = u)) (h1 : C.Adj u (u + c'))
    (h2 : C'.Adj v (v + c')) :
    (layers C C' a).Adj z (z + c') ∧ (layers C C' a).Adj (z + s) (z + s + c') := by
  have e1 : (layers C C' a).Adj u (u + c') := adj_of_adj h1
  have e2 : (layers C C' a).Adj (v + a) (v + a + c') := by
    have := adj_of_adj_add (C := C) (ρ := a) h2
    rwa [L.coe_add, add_right_comm] at this
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h', h]
  exacts [⟨e1, e2⟩, ⟨e2, e1⟩]

/-- **The two trades**, when the switches of the two long cycles leave one class of the multiples
of `a` alone. The subgroup `K` holds `a` and not `b`, the subgroup `K'` holds `b` and not `a`, and
both hold `c`. -/
theorem isHamiltonDecomposableInto_of_open [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d) (h : Open a b S e)
    (hL : (AddSubgroup.closure {c, d}).index = 2) (ha : a ∉ AddSubgroup.closure {c, d})
    (hb : b ∉ AddSubgroup.closure {c, d}) {K K' : AddSubgroup A} (hK : K.index = 2)
    (hK' : K'.index = 2) (k1 : a ∈ K ∧ b ∉ K) (k2 : b ∈ K' ∧ a ∉ K') (kc : c ∈ K ∧ c ∈ K') :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  classical
  set L := AddSubgroup.closure {c, d} with hL'
  have cL : c ∈ L := AddSubgroup.subset_closure (by simp)
  have dL : d ∈ L := AddSubgroup.subset_closure (by simp)
  have two : ∀ {x y}, x + y ∈ L ↔ (x ∈ L ↔ y ∈ L) := AddSubgroup.add_mem_iff_of_index_two hL
  have ZK : AddSubgroup.zmultiples a ≤ K := by simpa using k1.1
  -- the places
  obtain ⟨x, y, hx, hy, ⟨n1, n2⟩, n3, n4⟩ := exists_edges (c := c) h ab.left
    (fun h' => ha (by rw [← L.neg_mem_iff, ← eq_neg_of_add_eq_zero_left h']; exact two.2 Iff.rfl))
    fun h' => k1.2 (by have := K.sub_mem kc.1 (ZK h'); rwa [sub_sub_cancel] at this)
  obtain ⟨u, v, uv⟩ := exists_ends hL ha ha x
  obtain ⟨u', v', uv'⟩ := exists_ends hL ha hb y
  have nu : u ≠ u' := by
    rintro rfl
    rcases uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases uv' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [n1 (h3.trans h1.symm), n3 (h4.trans h1.symm), n2 (h3.trans h2.symm),
      n4 (h4.trans h2.symm)]
  have nv : v ≠ v' := by
    rintro rfl
    rcases uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases uv' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [n4 (h4.trans h2.symm), n2 (h3.trans h2.symm), n3 (h4.trans h1.symm),
      n1 (h3.trans h1.symm)]
  -- the cycles of `L`, for each class
  have cdL := cd.restrict cL dL
  have split := (splits_of_not_plain cdL (closure_pair_eq_top c d) fun np => by
    have : (⟨a + b, two.2 (by simp [ha, hb])⟩ : L) ∈ AddSubgroup.zmultiples (⟨c, cL⟩ : L) :=
      np.1 ▸ AddSubgroup.mem_top _
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    have hn : n • c = a + b := congrArg Subtype.val hn
    exact k1.2 ((K.add_mem_cancel_left k1.1).1 (hn ▸ K.zsmul_mem kc.1 n))).2.1
  obtain ⟨C, D, ⟨disj, sup⟩, ⟨C2, D2⟩, ⟨C1, D1⟩, eC, eD⟩ := split u u' nu
  obtain ⟨C', D', ⟨disj', sup'⟩, ⟨C2', D2'⟩, ⟨C1', D1'⟩, eC', eD'⟩ := split v v' nv
  -- the colours at the start
  obtain ⟨vS, conn, conn'⟩ := h.good
  obtain ⟨κ, k0, k1', k2', k3⟩ := exists_colour_of_pairs ac ad bc bd
    (disjoint_switched ab (S := S)) (sup_switched ab) (disjoint_layers hL ha disj disj')
    (sup_layers hL ha cL dL sup sup')
  have fair : Fair (circulantGraph {a, b, c, d}) κ := by
    intro i
    fin_cases i
    · exact k0 ▸ encard_neighborSet ab vS
    · exact k1' ▸ encard_neighborSet ab.symm vS.symm
    · exact k2' ▸ encard_layers hL ha C2 C2'
    · exact k3 ▸ encard_layers hL ha D2 D2'
  -- the two squares
  have square : ∀ {κ : Sym2 A → Fin 4} {P Q : Fin 4} {s t z : A} {T : Set A}, Steps s t →
      Steps s c → ¬ Cut t T z ∧ ¬ Cut t T (z + c) →
      part (circulantGraph {a, b, c, d}) κ P = switched s t T →
      (part (circulantGraph {a, b, c, d}) κ Q).Adj z (z + c) ∧
        (part (circulantGraph {a, b, c, d}) κ Q).Adj (z + s) (z + s + c) →
      Square (circulantGraph {a, b, c, d}) κ P Q z (z + s) (z + c) (z + c + s) := by
    intro κ P Q s t z T st sc h1 e1 h2
    refine ⟨by rw [e1]; exact adj_of_not_cut st h1.1, by rw [e1]; exact adj_of_not_cut st h1.2,
      h2.1, by rw [add_right_comm]; exact h2.2, ?_, ?_⟩
    · intro h'
      rw [add_assoc, left_eq_add, add_comm] at h'
      exact sc.ne_neg h'
    · exact fun h' => sc.ne (add_left_cancel h')
  have T := square ab ac hx k0 (by rw [k2']; exact adj_ends uv eC eC')
  have f := fair.trade T (by decide)
  have o0 := keep_switched (by decide) fair ab vS conn k0 hK k1.1 k1.2 kc.1 (not_or.1 hx.1)
    (not_or.1 hx.2) T
  have le := side_le L
  have ne : ∀ {z s}, s ∉ L → side L z ≠ side L (z + s) := fun hs => by
    rw [Ne, side_eq, two]; tauto
  have o2 := (upto_layers hL ha C1 C1' k2').one_trade fair (by decide) T.symm le (ne ha)
  rw [← T.trade_symm] at o2
  have p1 := part_trade_other (i := 1) (by decide) (by decide) T
  have p3 := part_trade_other (i := 3) (by decide) (by decide) T
  have T' := square ab.symm bc hy (p1.trans k1')
    (by rw [p3, k3]; exact adj_ends uv' eD eD')
  have o1 := keep_switched (by decide) f ab.symm vS.symm conn' (p1.trans k1') hK' k2.1 k2.2 kc.2
    (not_or.1 hy.1) (not_or.1 hy.2) T'
  have o3 := (upto_layers hL ha D1 D1' (p3.trans k3)).one_trade f (by decide) T'.symm le (ne hb)
  rw [← T'.trade_symm] at o3
  refine isHamiltonDecomposableInto (f.trade T' (by decide)) fun i => ?_
  fin_cases i
  · unfold EdgeColours.One; rw [part_trade_other (by decide) (by decide) T']; exact o0
  · exact o1
  · unfold EdgeColours.One; rw [part_trade_other (by decide) (by decide) T']; exact o2
  · exact o3

/-- An even number of tours: a subgroup with two classes that holds `a` and not `b`. -/
theorem exists_subgroup [Finite A] (gen : AddSubgroup.closure {a, b} = ⊤)
    (h : 2 ∣ (AddSubgroup.zmultiples a).index) :
    ∃ K : AddSubgroup A, K.index = 2 ∧ a ∈ K ∧ b ∉ K := by
  obtain ⟨q, qa, qb, -⟩ := EqualTours.exists_number gen rfl
  let r : A →+ ZMod 2 := (ZMod.castHom h (ZMod 2)).toAddMonoidHom.comp q
  have ra : r a = 0 := by simp [r, qa]
  have rb : r b = 1 := by
    change ZMod.castHom h (ZMod 2) (q b) = 1
    rw [qb, map_one]
  have all : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  refine ⟨r.ker, AddSubgroup.index_eq_two_iff.2 ⟨b, fun x => ?_⟩, ra, ?_⟩
  · simp only [AddMonoidHom.mem_ker, map_add, rb]
    rcases all (r x) with h | h <;> rw [h] <;> decide
  · rw [AddMonoidHom.mem_ker, rb]; decide

/-- **The two long cycles** have a pattern that leaves one class alone, up to the order of the two
steps and the sign of one. -/
theorem exists_open [Finite A] (st : Steps a b) (gen : AddSubgroup.closure {a, b} = ⊤)
    {K K' : AddSubgroup A} (hK : K.index = 2) (hK' : K'.index = 2) (k1 : a ∈ K ∧ b ∉ K)
    (k2 : b ∈ K' ∧ a ∉ K') : (∃ S e, Open a b S e) ∨ (∃ S e, Open a (-b) S e) ∨
      (∃ S e, Open b a S e) ∨ ∃ S e, Open b (-a) S e := by
  have key : ∀ {a b : A}, Steps a b → ∀ {K K' : AddSubgroup A}, K.index = 2 → K'.index = 2 →
      a ∈ K ∧ b ∉ K → b ∈ K' ∧ a ∉ K' → ∀ {l c' : ℤ} {H : ℕ}, Grid a b l H c' →
      Int.gcd c' l ≤ H + 1 → (∃ S e, Open a b S e) ∨ ∃ S e, Open a (-b) S e := by
    intro a b st K K' hK hK' k1 k2 l c' H G hg
    -- a multiple of the step that `K` does not hold is in `K` when it is even
    have even : ∀ {K : AddSubgroup A} {t : A}, K.index = 2 → t ∉ K → ∀ n : ℤ, n • t ∈ K →
        (2 : ℤ) ∣ n := by
      intro K t hK ht n hn
      have t2 : t + t ∈ K := (AddSubgroup.add_mem_iff_of_index_two hK).2 Iff.rfl
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
      · exact ⟨m, rfl⟩
      · refine absurd ?_ ht
        rw [add_smul, one_smul, mul_comm, mul_smul, two_zsmul] at hn
        exact (K.add_mem_cancel_left (K.zsmul_mem t2 m)).1 hn
    have hl := even hK' k2.2 l (by rw [G.period]; exact zero_mem _)
    have hc := even hK' k2.2 c' (by rw [← G.wrap]; exact K'.nsmul_mem k2.1 _)
    have hH := even hK k1.2 ((H + 1 : ℕ) : ℤ) (by
      rw [natCast_zsmul, G.wrap]; exact K.zsmul_mem k1.1 _)
    have hg2 : (2 : ℤ) ∣ (Int.gcd c' l : ℤ) := Int.dvd_coe_gcd hc hl
    exact (G.openShape st hg (by omega)).imp
      (fun ⟨w, _, h⟩ => ⟨_, _, G.isOpen (by omega) h⟩)
      fun ⟨w, _, h⟩ => ⟨_, _, G.neg.isOpen (by omega) h⟩
  have gen' : AddSubgroup.closure {b, a} = ⊤ := by rw [Set.pair_comm]; exact gen
  obtain ⟨l, H, c', G, -⟩ := exists_grid_index st gen
  obtain ⟨l', H', c'', G', -⟩ := exists_grid_index st.symm gen'
  have d1 := Nat.le_of_dvd (by omega) (G.gcd_dvd G')
  have d2 := Nat.le_of_dvd (by omega) (G'.gcd_dvd G)
  rcases Nat.lt_or_ge (H + 1) (Int.gcd c' l) with h | h
  · exact Or.inr (Or.inr (key st.symm hK' hK k2 k1 G' (by omega)))
  · rcases key st hK hK' k1 k2 G h with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]

end EvenTours

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch EvenTours

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, two generating steps with even numbers of tours**, and two steps that
generate a subgroup with two classes, which holds neither of the first two. One of these two steps
is made of the doubles of the first two. -/
theorem isHamiltonDecomposableInto_of_even_tours [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d) (bc : Steps b c)
    (bd : Steps b d) (gen : AddSubgroup.closure {a, b} = ⊤)
    (h1 : 2 ∣ (AddSubgroup.zmultiples a).index) (h2 : 2 ∣ (AddSubgroup.zmultiples b).index)
    (h3 : (AddSubgroup.closure {c, d}).index = 2) (oa : a ∉ AddSubgroup.closure {c, d})
    (ob : b ∉ AddSubgroup.closure {c, d}) (hc' : c ∈ AddSubgroup.closure {a + a, b + b}) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  obtain ⟨K, hK, k1⟩ := exists_subgroup gen h1
  obtain ⟨K', hK', k2⟩ := exists_subgroup (by rwa [Set.pair_comm] at gen) h2
  have kc : ∀ K : AddSubgroup A, K.index = 2 → c ∈ K := fun K hK => by
    have two : ∀ x, x + x ∈ K := fun x => (AddSubgroup.add_mem_iff_of_index_two hK).2 Iff.rfl
    refine (AddSubgroup.closure_le K).2 ?_ hc'
    rintro x (rfl | rfl)
    exacts [two a, two b]
  have neg' : ∀ {K : AddSubgroup A} {x}, x ∉ K → -x ∉ K := fun h => by simpa using h
  rcases exists_open ab gen hK hK' k1 k2 with ⟨T, e, h⟩ | ⟨T, e, h⟩ | ⟨T, e, h⟩ | ⟨T, e, h⟩
  · rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
    exact isHamiltonDecomposableInto_of_open ab cd ac ad bc bd h h3 oa ob hK hK' k1 k2
      ⟨kc K hK, kc K' hK'⟩
  · have bc' := bc.symm.neg.symm
    have bd' := bd.symm.neg.symm
    rw [EdgeColours.circulantGraph_eq eight neg ha (neg b hb) hc hd ab.neg cd ac ad bc' bd']
    exact isHamiltonDecomposableInto_of_open ab.neg cd ac ad bc' bd' h h3 oa (neg' ob) hK hK'
      ⟨k1.1, neg' k1.2⟩ ⟨K'.neg_mem k2.1, k2.2⟩ ⟨kc K hK, kc K' hK'⟩
  · rw [EdgeColours.circulantGraph_eq eight neg hb ha hc hd ab.symm cd bc bd ac ad]
    exact isHamiltonDecomposableInto_of_open ab.symm cd bc bd ac ad h h3 ob oa hK' hK k2 k1
      ⟨kc K' hK', kc K hK⟩
  · have ac' := ac.symm.neg.symm
    have ad' := ad.symm.neg.symm
    rw [EdgeColours.circulantGraph_eq eight neg hb (neg a ha) hc hd ab.symm.neg cd bc bd ac' ad']
    exact isHamiltonDecomposableInto_of_open ab.symm.neg cd bc bd ac' ad' h h3 ob (neg' oa) hK' hK
      ⟨k2.1, neg' k2.2⟩ ⟨K.neg_mem k1.1, k1.2⟩ ⟨kc K' hK', kc K hK⟩

end EightSteps
