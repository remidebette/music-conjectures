module

public import MusicConjectures.Paths.BesideNoteClock
public import MusicConjectures.Paths.IndexTwoOutside
public import MusicConjectures.Paths.LiftedPattern

/-!
# A step of index 4, with the double of another among its multiples

`±a`, `±b`, `±c` are six different elements that generate a finite commutative group, and the
multiples of `a` have index 4, with `2 c` among them. Modulo `a`, either `2 b = 0` or `2 b = c`.

* `isHamiltonDecomposableInto_of_free`: a step `s` with neither `2 r` nor `2 t` among its multiples
  serves, whatever its index (`IndexThree.lean`, `LiftedIndexFive.lean`). So here `2 a` or `2 c` may
  be taken as a multiple of `b`, and `2 a` or `2 b` as one of `c`, and no index is 1 or 2.
* **`IndexFour.isHamiltonDecomposableInto_of_klein`**: `2 b` is a multiple of `a`. Then `2 b` is one
  of `c` and `2 c` one of `b`, so in the layers that `b` and `c` reach each generates a half. The
  shift `x a` of the layers is in both halves: `ThreeSquares.lean` for an even number of layers,
  `WrapDouble.lean` for an odd number. Layers of 12 or 16 places have their certificates; layers
  of 8 places are settled by `BesideNoteClock.lean` and by a pattern on 8 classes
  (`LiftedPattern.lean`).
* **`IndexFour.isHamiltonDecomposableInto_of_cyclic`**: `2 b - c` is a multiple of `a`. Then `c` is
  a multiple of `b`, the layers are cyclic, and `a` makes four tours; `c` is an even multiple of `b`,
  so parity does not stand in the way (`AnyLayers.lean`, `DoubleLayers.lean`).

The preprint of Q. Peng and P. Wu (December 2026, zenodo.25071137), not refereed and of which we
know no confirmation, claims these cases in its Theorem 18, pp. 17-22. The proof here is ours.
-/

@[expose] public section

namespace IndexFour

open SimpleGraph ColourSwitch WindowTours LayerStages LiftedTours IndexTwo

universe v

variable {A : Type v} [AddCommGroup A] {a b c : A}

/-- When `c` has order 2 modulo a subgroup, only its even multiples are in it. -/
theorem even_of_mem {K : AddSubgroup A} (hc : c + c ∈ K) (nc : c ∉ K) {k : ℤ} (h : k • c ∈ K) :
    ∃ l, k = 2 * l := by
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · exact ⟨l, rfl⟩
  · refine absurd ?_ nc
    rw [show c = (2 * l + 1) • c - l • (c + c) by module]
    exact sub_mem h (AddSubgroup.zsmul_mem _ hc _)

variable [Finite A]

/-- **A step with the double of neither of the others among its multiples**, whatever its index. -/
theorem isHamiltonDecomposableInto_of_free (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (hb : b + b ∉ AddSubgroup.zmultiples a)
    (hc : c + c ∉ AddSubgroup.zmultiples a) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  have h0 : (AddSubgroup.zmultiples a).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have h1 : (AddSubgroup.zmultiples a).index ≠ 1 := fun h => hb (by
    rw [AddSubgroup.index_eq_one.1 h]; exact AddSubgroup.mem_top _)
  have h2 : (AddSubgroup.zmultiples a).index ≠ 2 := fun h => hb (by
    rw [← two_nsmul]; exact AddSubgroup.two_smul_mem_of_index_two h b)
  by_cases h3 : (AddSubgroup.zmultiples a).index = 3
  · exact IndexThree.isHamiltonDecomposableInto_of_index_three six gen h3
      (fun h => hb (add_mem h h)) (fun h => hc (add_mem h h))
  · exact isHamiltonDecomposableInto_of_index_four_le gen (by omega) six.a2 hb hc six.bc six.bc'

/-- What is left when no theorem on one step applies: `a` has index 3 or more, and the double of `b`
or of `c` among its multiples. -/
theorem of_not (six : SixSteps a b c) (gen : AddSubgroup.closure {a, b, c} = ⊤)
    (no : ¬ PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3) :
    3 ≤ (AddSubgroup.zmultiples a).index ∧
      (b + b ∈ AddSubgroup.zmultiples a ∨ c + c ∈ AddSubgroup.zmultiples a) := by
  constructor
  · have h0 : (AddSubgroup.zmultiples a).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    have h1 : (AddSubgroup.zmultiples a).index ≠ 1 := fun h => no (by
      have : IsAddCyclic A := ⟨a, fun x => by
        change x ∈ AddSubgroup.zmultiples a
        rw [AddSubgroup.index_eq_one.1 h]; exact AddSubgroup.mem_top x⟩
      exact isHamiltonDecomposableInto_of_isAddCyclic six gen)
    have h2 : (AddSubgroup.zmultiples a).index ≠ 2 := fun h =>
      no (isHamiltonDecomposableInto_of_half six gen h)
    omega
  · by_contra! h
    exact no (isHamiltonDecomposableInto_of_free six gen h.1 h.2)

omit [Finite A] in
/-- The multiples of `x a` have as many classes in the layer as those of `a` in the group. -/
theorem rel_eq (gen : AddSubgroup.closure {a, b, c} = ⊤) {H : AddSubgroup A}
    (hH : AddSubgroup.closure {b, c} = H) :
    (AddSubgroup.zmultiples (H.index • a)).relIndex H = (AddSubgroup.zmultiples a).index := by
  have sup : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    rintro y (rfl | rfl | rfl)
    exacts [AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples y),
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure (by simp)),
      AddSubgroup.mem_sup_right (hH ▸ AddSubgroup.subset_closure (by simp))]
  rw [← inf_eq gen hH, AddSubgroup.inf_relIndex_right, ← AddSubgroup.relIndex_sup_right, sup_comm,
    sup, AddSubgroup.relIndex_top_right]

/-! ### Modulo `a`, two elements of order 2 -/

/-- If `2 a` is a multiple of `b`, then `2 a` and `2 b` have the same multiples. -/
theorem double_mem (ha : (AddSubgroup.zmultiples a).index = 4) (nb : b ∉ AddSubgroup.zmultiples a)
    (b3 : 3 ≤ (AddSubgroup.zmultiples b).index) (h : a + a ∈ AddSubgroup.zmultiples b) :
    AddSubgroup.zmultiples (b + b) = AddSubgroup.zmultiples (a + a) := by
  have h1 := (AddSubgroup.zmultiples a).index_mul_card
  have h2 := (AddSubgroup.zmultiples b).index_mul_card
  rw [Nat.card_zmultiples] at h1 h2
  rw [ha] at h1
  have le : AddSubgroup.zmultiples (a + a) ≤ AddSubgroup.zmultiples b :=
    AddSubgroup.zmultiples_le.2 h
  have h3 := AddSubgroup.relIndex_mul_card (AddSubgroup.zmultiples (a + a))
    (AddSubgroup.zmultiples b)
  rw [inf_eq_left.2 le, Nat.card_zmultiples, Nat.card_zmultiples] at h3
  set k := (AddSubgroup.zmultiples (a + a)).relIndex (AddSubgroup.zmultiples b) with hk
  have k1 : k ≠ 1 := fun h => nb (AddSubgroup.zmultiples_le.2
    (add_mem (AddSubgroup.mem_zmultiples a) (AddSubgroup.mem_zmultiples a))
      (AddSubgroup.relIndex_eq_one.1 h (AddSubgroup.mem_zmultiples b)))
  have oa : addOrderOf (a + a) * Nat.gcd (addOrderOf a) 2 = addOrderOf a := by
    rw [← two_nsmul, addOrderOf_nsmul]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ob : addOrderOf (b + b) * Nat.gcd (addOrderOf b) 2 = addOrderOf b := by
    rw [← two_nsmul, addOrderOf_nsmul]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have g1 := (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_right (addOrderOf a) 2)
  have g2 := (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_right (addOrderOf b) 2)
  have o0 := addOrderOf_pos (a + a)
  set d := (AddSubgroup.zmultiples b).index
  have key : d * k = 4 * Nat.gcd (addOrderOf a) 2 := by
    refine Nat.eq_of_mul_eq_mul_right o0 ?_
    rw [mul_assoc, h3, h2, ← h1, mul_assoc, mul_comm (Nat.gcd _ _), oa]
  have k0 : k ≠ 0 := fun h => by rw [h] at key; rcases g1 with g | g <;> rw [g] at key <;> omega
  have k2 : k = 2 := by
    have hk3 : k < 3 := by
      by_contra hk
      have := Nat.mul_le_mul b3 (show 3 ≤ k by omega)
      rcases g1 with g | g <;> rw [g] at key <;> omega
    omega
  rw [k2] at h3
  have b2 : b + b ∈ AddSubgroup.zmultiples (a + a) := by
    have := AddSubgroup.two_smul_mem_of_index_two
      (H := (AddSubgroup.zmultiples (a + a)).addSubgroupOf (AddSubgroup.zmultiples b)) (hk.symm.trans k2) ⟨b, AddSubgroup.mem_zmultiples b⟩
    rw [AddSubgroup.mem_addSubgroupOf] at this
    simpa [two_nsmul] using this
  refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.2 b2) ?_
  rw [Nat.card_zmultiples, Nat.card_zmultiples]
  rcases g2 with g | g <;> rw [g] at ob <;> omega

/-- Layers of 8 places, an odd number `x` of them: a pattern on 8 classes. `2 b = 2 c = x a`. -/
theorem isHamiltonDecomposableInto_of_eight (six : SixSteps a b c) {H : AddSubgroup A}
    (hbH : b ∈ H) (hcH : c ∈ H) (card : Nat.card H = 8) (odd : Odd H.index)
    (ha : (AddSubgroup.zmultiples a).index = 4) (ob : addOrderOf b = 4)
    (hb : b + b = H.index • a) (hc : c + c = H.index • a) (nc : c - b ∉ AddSubgroup.zmultiples b) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  set x := H.index
  have b4 : 4 • b = 0 := by rw [← ob, addOrderOf_nsmul_eq_zero]
  let b' : H := ⟨b, hbH⟩
  let c' : H := ⟨c, hcH⟩
  obtain ⟨ψ, f1, f2⟩ := exists_equiv_two (u := b') (v := c' - b') (n := 4) (by omega)
    (by rw [← AddSubgroup.addOrderOf_coe]; exact ob)
    (Subtype.ext (by
      change c - b + (c - b) = 0
      rw [show c - b + (c - b) = (c + c) - (b + b) by abel, hb, hc, sub_self]))
    (by
      rintro ⟨n, hn⟩
      exact nc ⟨n, congrArg Subtype.val hn⟩) card
  -- `x ^ 2` times an element is in `H`, and keeps those of `H`
  let π : A →+ H := AddMonoidHom.mk' (fun y => ⟨x • x • y, H.nsmul_mem (H.nsmul_index_mem y) _⟩)
    fun y z => Subtype.ext (by simp only [smul_add, AddMemClass.mk_add_mk])
  obtain ⟨j, hj⟩ := odd
  have keep : ∀ y : H, 4 • y = 0 → π y = y := fun y hy => Subtype.ext (by
    have hy : 4 • (y : A) = 0 := by simpa using congrArg Subtype.val hy
    change x • x • (y : A) = y
    rw [smul_smul, hj, show (2 * j + 1) * (2 * j + 1) = (j * j + j) * 4 + 1 by ring, add_smul,
      mul_smul, hy, smul_zero, zero_add, one_smul])
  have h4b : 4 • b' = 0 := Subtype.ext (by simpa [b'] using b4)
  have h4c : 4 • c' = 0 := Subtype.ext (by
    change 4 • c = 0
    rw [show 4 • c = 2 • (c + c) by module, hc, ← hb, ← b4]; module)
  have πb : π b = b' := keep b' h4b
  have πc : π c = c' := keep c' h4c
  have πa : π a = b' + b' := Subtype.ext (by
    change x • x • a = b + b
    rw [← hb, hj, show (2 * j + 1) • (b + b) = j • 4 • b + (b + b) by module, b4, smul_zero,
      zero_add])
  let φ : A →+ ZMod 2 × ZMod 4 := ψ.toAddMonoidHom.comp π
  have φb : φ b = (0, 1) := by change ψ (π b) = _; rw [πb, f1]
  have φa : φ a = (0, 2) := by change ψ (π a) = _; rw [πa, map_add, f1]; rfl
  have φc : φ c = (1, 1) := by
    change ψ (π c) = _
    rw [πc, ← sub_add_cancel c' b', map_add, f1, f2]; rfl
  have range : φ.range = ⊤ := by
    have all : ∀ p : ZMod 2 × ZMod 4, ∃ u < 4, ∃ v < 2,
        p = u • ((0, 1) : ZMod 2 × ZMod 4) + v • (1, 1) := by decide
    rw [eq_top_iff]
    rintro p -
    obtain ⟨u, -, v, -, rfl⟩ := all p
    exact ⟨u • b + v • c, by rw [map_add, map_nsmul, map_nsmul, φb, φc]⟩
  have cardA : Nat.card A = x * 8 := by rw [← card, H.index_mul_card]
  have ker : AddSubgroup.zmultiples (a + a) = φ.ker := by
    refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.2 ?_) ?_
    · rw [AddMonoidHom.mem_ker, map_add, φa]; rfl
    · have h1 := φ.ker.index_mul_card
      rw [AddSubgroup.index_ker, range, AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod,
        Nat.card_zmod, cardA] at h1
      have h2 := (AddSubgroup.zmultiples a).index_mul_card
      rw [Nat.card_zmultiples, ha, cardA] at h2
      rw [Nat.card_zmultiples, ← two_nsmul, addOrderOf_nsmul,
        Nat.gcd_eq_right (show 2 ∣ addOrderOf a by omega)]
      omega
  have mem := AddSubgroup.mem_zmultiples (a + a)
  have := Pattern.isHamiltonDecomposableInto_two (g := a + a) φ
    (fun y => by rw [ker, AddMonoidHom.mem_ker]) φb φa φc six.b2 six.a2 six.c2 six.ab.symm six.bc
    six.ac (by rw [add_comm]; exact six.ab') six.bc' six.ac'
    (by
      have : (4 : ℤ) • b = 0 := by exact_mod_cast b4
      rwa [this, zero_add, two_zsmul])
    (by rwa [two_zsmul])
  rwa [Set.insert_comm] at this

/-- `2 b` and `2 c` are multiples of `a`, `2 c` is one of `b` and `2 b` one of `c`, and there are
two layers or more. -/
theorem isHamiltonDecomposableInto_of_halves (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (ha : (AddSubgroup.zmultiples a).index = 4)
    (hb : b + b ∈ AddSubgroup.zmultiples a) (hc : c + c ∈ AddSubgroup.zmultiples a)
    (cb : c + c ∈ AddSubgroup.zmultiples b) (bc : b + b ∈ AddSubgroup.zmultiples c)
    {H : AddSubgroup A} (hH : AddSubgroup.closure {b, c} = H) (hx : 2 ≤ H.index) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  have st : Steps b c := ⟨six.b2, six.c2, six.bc, six.bc'⟩
  have rel := rel_eq gen hH
  rw [ha] at rel
  have inf := inf_eq gen hH
  have hbH : b ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  have hcH : c ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  obtain ⟨b', c', s, eb, ec, es, st', cl, hidx, -⟩ := exists_layers st hH gen hx
  have cl' : AddSubgroup.closure {c', b'} = ⊤ := by rw [Set.pair_comm]; exact cl
  have mem : ∀ {t y : H}, (y : A) ∈ AddSubgroup.zmultiples (t : A) ↔
      y ∈ AddSubgroup.zmultiples t := by
    intro t y
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, Subtype.ext (by simpa using hk)⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have s4 : (AddSubgroup.zmultiples s).index = 4 := by rw [← hidx, es]; exact rel
  have bs : b' + b' ∈ AddSubgroup.zmultiples s := by
    rw [← mem, es, ← inf]; exact ⟨by simpa [eb] using hb, (b' + b').2⟩
  have cs : c' + c' ∈ AddSubgroup.zmultiples s := by
    rw [← mem, es, ← inf]; exact ⟨by simpa [ec] using hc, (c' + c').2⟩
  have cb' : c' + c' ∈ AddSubgroup.zmultiples b' := by rw [← mem]; simpa [eb, ec] using cb
  have bc' : b' + b' ∈ AddSubgroup.zmultiples c' := by rw [← mem]; simpa [eb, ec] using bc
  -- `s` and one of the steps do not generate the layer
  have few : ∀ {p : H}, p + p ∈ AddSubgroup.zmultiples s → AddSubgroup.closure {s, p} ≠ ⊤ :=
    fun h1 h2 => by
      have := IndexThree.index_le_two h2 h1
      omega
  have two : ∀ {p q : H}, AddSubgroup.closure {p, q} = ⊤ → p + p ∈ AddSubgroup.zmultiples s →
      q + q ∈ AddSubgroup.zmultiples p → (AddSubgroup.zmultiples p).index = 2 := by
    intro p q h1 h2 h3
    have i2 := IndexThree.index_le_two h1 h3
    have i0 : (AddSubgroup.zmultiples p).index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    have i1 : (AddSubgroup.zmultiples p).index ≠ 1 := fun h => few h2 (by
      rw [eq_top_iff, ← AddSubgroup.index_eq_one.1 h]
      exact AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp)))
    omega
  have b2 := two cl bs cb'
  have c2 := two cl' cs bc'
  -- the shift is an even multiple of each step
  obtain ⟨m, n, hs⟩ : ∃ m n : ℤ, s = (2 * m) • b' + (2 * n) • c' := by
    obtain ⟨u, v, huv⟩ := AddSubgroup.mem_closure_pair.1 (cl ▸ AddSubgroup.mem_top s :
      s ∈ AddSubgroup.closure {b', c'})
    have odd : ∀ {p q : H} {u v : ℤ}, AddSubgroup.closure {p, q} = ⊤ →
        p + p ∈ AddSubgroup.zmultiples s → q + q ∈ AddSubgroup.zmultiples s →
        u • p + v • q = s → ∃ m, u = 2 * m := by
      intro p q u v h1 h2 h3 h4
      rcases Int.even_or_odd' u with ⟨m, h | h⟩
      · exact ⟨m, h⟩
      · refine absurd ?_ (few h3)
        have ms : s ∈ AddSubgroup.closure {s, q} := AddSubgroup.subset_closure (by simp)
        have mq : q ∈ AddSubgroup.closure {s, q} := AddSubgroup.subset_closure (by simp)
        rw [eq_top_iff, ← h1, AddSubgroup.closure_le]
        rintro y (rfl | rfl)
        · rw [h] at h4
          have : y = s - v • q - m • (y + y) := by rw [← h4]; module
          rw [this]
          exact sub_mem (sub_mem ms (AddSubgroup.zsmul_mem _ mq _))
            (AddSubgroup.zsmul_mem _ (AddSubgroup.zmultiples_le.2 ms h2) _)
        · exact mq
    obtain ⟨m, rfl⟩ := odd cl bs cs huv
    obtain ⟨n, rfl⟩ := odd cl' cs bs (by rw [add_comm]; exact huv)
    exact ⟨m, n, huv.symm⟩
  have sb : s ∈ AddSubgroup.zmultiples b' := by
    rw [hs, show (2 * n) • c' = n • (c' + c') by module]
    exact add_mem (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples b') _)
      (AddSubgroup.zsmul_mem _ cb' _)
  have sc : s ∈ AddSubgroup.zmultiples c' := by
    rw [hs, show (2 * m) • b' = m • (b' + b') by module]
    exact add_mem (AddSubgroup.zsmul_mem _ bc' _)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples c') _)
  have nbc := not_mem_of_half cl c2
  have ncb := not_mem_of_half cl' b2
  -- the sides
  obtain ⟨φ, φb, φc, φs⟩ : ∃ φ : H →+ ZMod 2, φ b' = 1 ∧ φ c' = 1 ∧ φ s = 0 := by
    have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    obtain ⟨θ, hθ⟩ := exists_hom_of_index_two b2
    obtain ⟨κ, hκ⟩ := exists_hom_of_index_two c2
    refine ⟨θ + κ, ?_, ?_, ?_⟩ <;> rw [AddMonoidHom.add_apply]
    · rw [(hθ _).2 (AddSubgroup.mem_zmultiples b'),
        (two _).resolve_left fun h => nbc ((hκ _).1 h), zero_add]
    · rw [(hκ _).2 (AddSubgroup.mem_zmultiples c'),
        (two _).resolve_left fun h => ncb ((hθ _).1 h), add_zero]
    · rw [(hθ _).2 sb, (hκ _).2 sc, add_zero]
  have cards : Nat.card H = 4 * addOrderOf s := by
    rw [← s4, ← Nat.card_zmultiples, AddSubgroup.index_mul_card]
  have cardb : Nat.card H = 2 * addOrderOf b' := by
    rw [← b2, ← Nat.card_zmultiples, AddSubgroup.index_mul_card]
  have ob := three_le_addOrderOf st'.left
  have os : addOrderOf (H.index • a) = addOrderOf s := by rw [← es, AddSubgroup.addOrderOf_coe]
  have rb : (AddSubgroup.zmultiples b).relIndex H = 2 := by rw [← eb, hidx]; exact b2
  have rc : (AddSubgroup.zmultiples c).relIndex H = 2 := by rw [← ec, hidx]; exact c2
  have side : ∀ t : H, (t : A) = b ∨ (t : A) = c → φ t = 1 := by
    rintro t (h | h)
    · rw [show t = b' from Subtype.ext (h.trans eb.symm), φb]
    · rw [show t = c' from Subtype.ext (h.trans ec.symm), φc]
  have side' : ∀ t : H, (t : A) = H.index • a → φ t = 0 := fun t h => by
    rw [show t = s from Subtype.ext (h.trans es.symm), φs]
  rcases Nat.lt_or_ge (Nat.card H) 9 with eight | big
  · -- layers of 8 places
    have o2 : addOrderOf s = 2 := by omega
    have s2 : s + s = 0 := by rw [← two_nsmul, ← o2, addOrderOf_nsmul_eq_zero]
    have dbl : ∀ {p : H}, p + p ≠ 0 → p + p ∈ AddSubgroup.zmultiples s → p + p = s := by
      rintro p h ⟨k, hk⟩
      have hk : k • s = p + p := hk
      rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
      · refine absurd ?_ h
        rw [← hk, show (2 * l) • s = l • (s + s) by module, s2, smul_zero]
      · rw [← hk, show (2 * l + 1) • s = l • (s + s) + s by module, s2, smul_zero, zero_add]
    have eb2 : b + b = H.index • a := by
      rw [← es, ← eb]; exact congrArg Subtype.val (dbl st'.left bs)
    have ec2 : c + c = H.index • a := by
      rw [← es, ← ec]; exact congrArg Subtype.val (dbl st'.right cs)
    have ob4 : addOrderOf b = 4 := by rw [← eb, AddSubgroup.addOrderOf_coe]; omega
    rcases Nat.even_or_odd H.index with ex | ox
    · have s2' : H.index • a + H.index • a = 0 := by
        rw [← es]; exact congrArg Subtype.val s2
      have := StepBlocks.isHamiltonDecomposableInto_through_eight (s := b) (r := a) (t := c) hx ex
        (by rw [← ob4, addOrderOf_nsmul_eq_zero]) (by rw [two_nsmul, two_nsmul, eb2, ec2, s2'])
        (by rw [two_nsmul, eb2]) (by rw [← H.index_mul_card, mul_comm]; congr 1; omega)
        (by rw [Set.insert_comm]; exact gen) six.b2 six.a2 six.c2 six.ab.symm six.bc six.ac
        (by rw [add_comm]; exact six.ab') six.bc' six.ac'
      rwa [Set.insert_comm] at this
    · refine isHamiltonDecomposableInto_of_eight six hbH hcH (by omega) ox ha ob4 eb2 ec2
        fun h => ncb ?_
      rw [← mem, eb, ec]
      simpa using add_mem h (AddSubgroup.mem_zmultiples b)
  · have o3 : 3 ≤ addOrderOf (H.index • a) := by omega
    have large : 17 ≤ Nat.card H ∨ (AddSubgroup.zmultiples (H.index • a)).relIndex H =
        2 * H.index → PaperLib.SimpleGraph.IsHamiltonDecomposableInto
          (circulantGraph {a, b, c}) 3 := by
      intro hN
      rcases Nat.even_or_odd H.index with ex | ox
      · exact isHamiltonDecomposableInto_of_layers_double_even st hH gen ex hN rb rc ⟨φ, side⟩
          (by rw [← es, ← eb, mem]; exact sb) (by rw [← es, ← ec, mem]; exact sc) o3
          (by rw [rel]; omega)
      · have x3 : 3 ≤ H.index := by obtain ⟨j, hj⟩ := ox; omega
        refine isHamiltonDecomposableInto_of_layers_wrap_double st hH gen x3 ox hN
          (Or.inr ⟨by rw [rb]; exact even_two, by rw [rc]; exact even_two, m, n, ?_⟩)
          ⟨φ, side, side'⟩ o3 (by rw [rel]; decide) (by rw [rel]) (by rw [rel]; omega)
        rw [← es, hs, ← eb, ← ec]
        simp
    rcases Nat.lt_or_ge H.index 3 with x2 | x3
    · exact large (Or.inr (by rw [rel]; omega))
    rcases Nat.lt_or_ge (Nat.card H) 17 with small | h
    · obtain ⟨ψ⟩ := exists_equiv_of_halves cl b2 c2
      refine isHamiltonDecomposableInto_of_pair_layers st hH gen x3 (k := 2) (M := addOrderOf b') ?_
        ψ (ColumnTours.add_self_ne o3)
      have : addOrderOf b' = 6 ∨ addOrderOf b' = 8 := by omega
      rcases this with h | h <;> simp [h]
    · exact large (Or.inl h)

/-- **A step of index 4 with the doubles of both others among its multiples.** -/
theorem isHamiltonDecomposableInto_of_klein (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (ha : (AddSubgroup.zmultiples a).index = 4)
    (hb : b + b ∈ AddSubgroup.zmultiples a) (hc : c + c ∈ AddSubgroup.zmultiples a) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  by_contra no
  have gen' : AddSubgroup.closure {a, c, b} = ⊤ := by rw [Set.pair_comm c b]; exact gen
  -- neither of the others is a multiple of `a`
  have out : ∀ {p q : A}, AddSubgroup.closure {a, p, q} = ⊤ → q + q ∈ AddSubgroup.zmultiples a →
      p ∉ AddSubgroup.zmultiples a := by
    intro p q h1 h2 h3
    have : AddSubgroup.closure {a, q} = ⊤ := by
      rw [eq_top_iff, ← h1, AddSubgroup.closure_le]
      rintro y (rfl | rfl | rfl)
      · exact AddSubgroup.subset_closure (by simp)
      · exact AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp)) h3
      · exact AddSubgroup.subset_closure (by simp)
    have := IndexThree.index_le_two this h2
    omega
  have nb := out gen hc
  have nc := out gen' hb
  obtain ⟨b3, hb'⟩ := of_not six.turn (by rw [← IndexThree.insert_turn a b c]; exact gen)
    (by rwa [← IndexThree.insert_turn a b c])
  obtain ⟨c3, hc'⟩ := of_not six.turn.turn (by rw [IndexThree.insert_turn c a b]; exact gen)
    (by rwa [IndexThree.insert_turn c a b])
  have eqb := double_mem ha nb b3
  have eqc := double_mem ha nc c3
  have dbl : ∀ y : A, y + y ∈ AddSubgroup.zmultiples (y + y) := fun y =>
    AddSubgroup.mem_zmultiples _
  have le : ∀ y : A, AddSubgroup.zmultiples (y + y) ≤ AddSubgroup.zmultiples y := fun y =>
    AddSubgroup.zmultiples_le.2
      (add_mem (AddSubgroup.mem_zmultiples y) (AddSubgroup.mem_zmultiples y))
  have good : c + c ∈ AddSubgroup.zmultiples b ∧ b + b ∈ AddSubgroup.zmultiples c := by
    have both : a + a ∈ AddSubgroup.zmultiples b → a + a ∈ AddSubgroup.zmultiples c →
        c + c ∈ AddSubgroup.zmultiples b ∧ b + b ∈ AddSubgroup.zmultiples c := fun h1 h2 => by
      have e := (eqb h1).trans (eqc h2).symm
      exact ⟨le b (e ▸ dbl c), le c (e ▸ dbl b)⟩
    rcases hb' with h1 | h1 <;> rcases hc' with h2 | h2
    · exact both (AddSubgroup.zmultiples_le.2 h1 ((eqc h2).symm ▸ dbl a)) h2
    · exact ⟨h1, h2⟩
    · exact both h1 h2
    · exact both h1 (AddSubgroup.zmultiples_le.2 h2 ((eqb h1).symm ▸ dbl a))
  obtain ⟨H, hH⟩ : ∃ H, AddSubgroup.closure {b, c} = H := ⟨_, rfl⟩
  have h0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  refine no (isHamiltonDecomposableInto_of_halves six gen ha hb hc good.1 good.2 hH ?_)
  by_contra h
  have := IndexThree.index_le_two (hH.trans (AddSubgroup.index_eq_one.1 (by omega))) good.1
  omega

/-! ### Modulo `a`, an element of order 4 -/

/-- When `c` and `2 b` are the same element of order 2 modulo a subgroup, only the multiples of
`4 b` among those of `b` are in it. -/
theorem four_dvd_of_mem {A : Type*} [AddCommGroup A] {b c : A} {K : AddSubgroup A} (hc : c + c ∈ K)
    (nc : c ∉ K) (hb : b + b - c ∈ K) {k : ℤ} (h : k • b ∈ K) : 4 ∣ k := by
  have h2 : b + b + (b + b) ∈ K := by
    rw [show b + b + (b + b) = (b + b - c) + (b + b - c) + (c + c) by abel]
    exact add_mem (add_mem hb hb) hc
  have n2 : b + b ∉ K := fun h => nc (by
    rw [show c = b + b - (b + b - c) by abel]; exact sub_mem h hb)
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ := even_of_mem h2 n2 (k := l) (by
      rwa [show l • (b + b) = (2 * l) • b by module])
    exact ⟨m, by ring⟩
  · obtain ⟨m, hm⟩ := even_of_mem h2 n2 (k := 2 * l + 1) (by rw [smul_add]; exact add_mem h h)
    omega

/-- **A step of index 4 whose classes are those of another**: `2 c` and `2 b - c` are multiples of
`a`. -/
theorem isHamiltonDecomposableInto_of_cyclic (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (ha : (AddSubgroup.zmultiples a).index = 4)
    (hc : c + c ∈ AddSubgroup.zmultiples a) (hb : b + b - c ∈ AddSubgroup.zmultiples a) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  by_contra no
  obtain ⟨b3, hb'⟩ := of_not six.turn (by rw [← IndexThree.insert_turn a b c]; exact gen)
    (by rwa [← IndexThree.insert_turn a b c])
  obtain ⟨c3, hc'⟩ := of_not six.turn.turn (by rw [IndexThree.insert_turn c a b]; exact gen)
    (by rwa [IndexThree.insert_turn c a b])
  have nc : c ∉ AddSubgroup.zmultiples a := fun h => by
    have cl : AddSubgroup.closure {a, b} = ⊤ := by
      rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
      rintro y (rfl | rfl | rfl)
      · exact AddSubgroup.subset_closure (by simp)
      · exact AddSubgroup.subset_closure (by simp)
      · exact AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp)) h
    have := IndexThree.index_le_two cl (by simpa using add_mem hb h)
    omega
  have four : ∀ {k : ℤ}, k • b ∈ AddSubgroup.zmultiples a → 4 ∣ k := four_dvd_of_mem hc nc hb
  have ob4 : 4 ∣ addOrderOf b := by
    have := four (k := addOrderOf b) (by
      rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]; exact zero_mem _)
    omega
  -- `2 a` is not a multiple of `b`
  have nab : a + a ∉ AddSubgroup.zmultiples b := by
    rintro ⟨k, hk⟩
    have hk : k • b = a + a := hk
    obtain ⟨l, rfl⟩ := four (k := k) (by
      rw [hk]; exact add_mem (AddSubgroup.mem_zmultiples a) (AddSubgroup.mem_zmultiples a))
    have h1 : addOrderOf (a + a) ≤ addOrderOf (4 • b) := by
      rw [← Nat.card_zmultiples, ← Nat.card_zmultiples]
      refine AddSubgroup.card_le_of_le (AddSubgroup.zmultiples_le.2 ⟨l, ?_⟩)
      change l • 4 • b = a + a
      rw [← hk]; module
    rw [addOrderOf_nsmul, Nat.gcd_eq_right ob4, ← two_nsmul, addOrderOf_nsmul] at h1
    have h2 := (AddSubgroup.zmultiples a).index_mul_card
    rw [← (AddSubgroup.zmultiples b).index_mul_card, Nat.card_zmultiples, Nat.card_zmultiples,
      ha] at h2
    have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_left (addOrderOf a) 2)
    have h4 := addOrderOf_pos b
    have h5 := Nat.mul_le_mul_right (addOrderOf b) b3
    rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.gcd_dvd_right (addOrderOf a) 2) with g | g <;>
      rw [g] at h1 h3 <;> omega
  have c2 := hb'.resolve_right nab
  -- `c` is a multiple of `b`
  have cb : c ∈ AddSubgroup.zmultiples b := by
    rcases hc' with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk : k • c = a + a := hk
      obtain ⟨l, rfl⟩ := even_of_mem hc nc (k := k) (by
        rw [hk]; exact add_mem (AddSubgroup.mem_zmultiples a) (AddSubgroup.mem_zmultiples a))
      refine absurd ?_ nab
      rw [← hk, show (2 * l) • c = l • (c + c) by module]
      exact AddSubgroup.zsmul_mem _ c2 _
    · have hk : k • c = b + b := hk
      rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
      · have : (4 : ℤ) ∣ 2 := four (by
          rw [two_zsmul, ← hk, show (2 * l) • c = l • (c + c) by module]
          exact AddSubgroup.zsmul_mem _ hc _)
        omega
      · rw [show c = (2 * l + 1) • c - l • (c + c) by module, hk]
        exact sub_mem (add_mem (AddSubgroup.mem_zmultiples b) (AddSubgroup.mem_zmultiples b))
          (AddSubgroup.zsmul_mem _ c2 _)
  obtain ⟨H, hbH⟩ : ∃ H, AddSubgroup.zmultiples b = H := ⟨_, rfl⟩
  have hH : AddSubgroup.closure {b, c} = H := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_)
      (hbH ▸ AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp)))
    rintro y (rfl | rfl)
    exacts [hbH ▸ AddSubgroup.mem_zmultiples y, hbH ▸ cb]
  have st : Steps b c := ⟨six.b2, six.c2, six.bc, six.bc'⟩
  have x3 : 3 ≤ H.index := hbH ▸ b3
  have rel := rel_eq gen hH
  rw [ha] at rel
  have cardH : Nat.card H = addOrderOf b := by rw [← hbH]; exact Nat.card_zmultiples b
  rcases Nat.lt_or_ge (Nat.card H) 17 with small | large
  · obtain ⟨r, hr, gcd⟩ := IndexThree.exists_shift (s := a) hbH
    rw [rel] at gcd
    have gen' : AddSubgroup.closure {a, b} = ⊤ := by
      rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
      rintro y (rfl | rfl | rfl)
      exacts [AddSubgroup.subset_closure (by simp), AddSubgroup.subset_closure (by simp),
        AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp)) cb]
    have cardA : Nat.card A = H.index * addOrderOf b := by rw [← cardH, H.index_mul_card]
    have main : ∀ {q : ℕ}, 2 * q ≤ addOrderOf b → q • b + q • b ∈ AddSubgroup.zmultiples a →
        q • b + q • b ≠ 0 → PaperLib.SimpleGraph.IsHamiltonDecomposableInto
          (circulantGraph {a, b, q • b}) 3 := by
      intro q hq h1 h2
      have q4 := four (k := 2 * q) (by
        rwa [show (2 * (q : ℤ)) • b = q • b + q • b by module])
      have q0 : q ≠ 0 := by rintro rfl; exact h2 (by simp)
      have qN : 2 * q ≠ addOrderOf b := fun h => h2 (by
        rw [← add_smul, ← two_mul, h, addOrderOf_nsmul_eq_zero])
      have := isHamiltonDecomposableInto_of_small_layers (a := a) (e := b) (N := addOrderOf b)
        (p := 1) (q := q) (x := H.index) (r := r) rfl cardA gen' hr.symm x3 (by omega) one_pos
        (by omega) (by omega) (by simp) (by omega) (by omega) fun h => by
          obtain ⟨j, hj⟩ := h.2.2.1
          omega
      rwa [one_nsmul] at this
    obtain ⟨q, hq, h | h⟩ := exists_half cb
    · refine no ?_
      rw [h]
      exact main hq (h ▸ hc) (h ▸ six.c2)
    · have e : -c + -c = -(c + c) := by abel
      refine no ?_
      rw [circulantGraph_neg_right, h]
      exact main hq (h ▸ e ▸ neg_mem hc) (h ▸ e ▸ neg_ne_zero.2 six.c2)
  · have side : ¬ ∃ φ : H →+ ZMod 2, (∀ t : H, (t : A) = b ∨ (t : A) = c → φ t = 1) ∧
        ∀ t : H, (t : A) = H.index • a → φ t = 0 := by
      rintro ⟨φ, h, -⟩
      obtain ⟨m, hm⟩ := cb
      have hm : m • b = c := hm
      obtain ⟨j, hj⟩ := four (k := 2 * m) (by
        rwa [show (2 * m) • b = m • b + m • b by module, hm])
      obtain rfl : m = 2 * j := by omega
      let b' : H := ⟨b, hbH ▸ AddSubgroup.mem_zmultiples b⟩
      have h1 := h ((2 * j) • b') (Or.inr hm)
      rw [mul_comm, mul_smul, two_zsmul, map_zsmul, map_add, h b' (Or.inl rfl),
        show (1 : ZMod 2) + 1 = 0 from rfl, smul_zero] at h1
      exact absurd h1 (by decide)
    have o5 : 5 ≤ addOrderOf (H.index • a) := by
      have := AddSubgroup.relIndex_mul_card (AddSubgroup.zmultiples (H.index • a)) H
      rw [inf_eq_left.2 (AddSubgroup.zmultiples_le.2 (H.nsmul_index_mem a)), Nat.card_zmultiples,
        rel] at this
      omega
    rcases Nat.lt_or_ge 4 H.index with x5 | x4
    · exact no (isHamiltonDecomposableInto_of_layers st hH gen x3 large
        (Or.inr ⟨by rwa [rel], side⟩))
    · exact no (isHamiltonDecomposableInto_of_layers_double st hH gen x3 (Or.inl large)
        (by rwa [rel]) (Or.inr ⟨by rw [rel]; decide, by rw [rel]; omega, o5, side⟩))

end IndexFour
