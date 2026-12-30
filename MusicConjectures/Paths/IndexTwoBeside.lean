module

public import MusicConjectures.Paths.IndexTwoAll
public import MusicConjectures.Paths.IndexTwoGroups
public import MusicConjectures.Paths.SmallLayersGroup
public import MusicConjectures.Paths.TwoLayerSheets
public import MusicConjectures.Paths.TwoLayers

/-!
# A step of index two, with another step among its multiples

**`IndexTwo.isHamiltonDecomposableInto_of_mem`**: `±a`, `±b`, `±c` are six different elements that
generate a finite commutative group, the multiples of `a` have index 2 and `c` is one of them. Then
the graph of the three steps splits into three Hamilton cycles. Nothing else is asked.

The classes of the subgroup `H` of `b` and `c` are `x` layers, and `a` leads from each to the next.
The multiples of `a` in `H` are those of `u = x a`, and they are half of `H` (`rel_two`). So the
steps `a` alone make two tours, and as `c` is among them, no parity stands in the way.

* `x = 1`: `IndexTwoGroups.lean`, and `IndexTwoAll.lean` when all three steps have index 2.
* `x ≥ 3`: `AnyLayers.lean` for 17 places or more in a layer. Below that `H` is cyclic, or the
  product of `ZMod 2` and the multiples of `u`: the certificates of `SmallLayersGroup.lean`.
* `x = 2`: `TwoLayers.lean` for 19 places or more in a layer. Below that the group is
  `ZMod 2 × ZMod (2 r)`, `r` from 3 to 9: the 46 sheets of `TwoLayerSheets.lean`.

In a group of odd order there is no step of index 2. The preprint of Q. Peng and P. Wu (December
2026, zenodo.25071137), not refereed and of which we know no confirmation, claims this case in the
proof of its Theorem 18, pp. 17-22, by another choice of exchanges. The proof here is ours.
-/

@[expose] public section

namespace IndexTwo

open SimpleGraph ColourSwitch WindowTours LayerStages LiftedTours

universe v

/-- **A commutative group with a cyclic half and an element of order 2 outside it.** -/
theorem exists_equiv_two {G : Type*} [AddCommGroup G] {u v : G} {n : ℕ} (n0 : n ≠ 0)
    (hu : addOrderOf u = n) (v2 : v + v = 0) (nv : v ∉ AddSubgroup.zmultiples u)
    (card : Nat.card G = 2 * n) :
    ∃ φ : G ≃+ ZMod 2 × ZMod n, φ u = (0, 1) ∧ φ v = (1, 0) := by
  have : NeZero n := ⟨n0⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hv : (zmultiplesHom G v) ((2 : ℕ) : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, two_nsmul, v2]
  have hu' : (zmultiplesHom G u) (n : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← hu, addOrderOf_nsmul_eq_zero]
  let f : ZMod 2 →+ G := ZMod.lift 2 ⟨zmultiplesHom G v, hv⟩
  let g : ZMod n →+ G := ZMod.lift n ⟨zmultiplesHom G u, hu'⟩
  have f1 : f 1 = v := by simpa using ZMod.lift_coe 2 ⟨zmultiplesHom G v, hv⟩ 1
  have gy : ∀ y : ZMod n, g y = y.val • u := fun y => by
    have := ZMod.lift_coe n ⟨zmultiplesHom G u, hu'⟩ (y.val : ℤ)
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val, zmultiplesHom_apply, natCast_zsmul] at this
  let ψ : ZMod 2 × ZMod n →+ G := f.coprod g
  have inj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 ?_
    rintro ⟨x, y⟩ h
    have h : f x + y.val • u = 0 := by rw [← gy]; simpa [ψ] using h
    have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases two x with rfl | rfl
    · rw [map_zero, zero_add] at h
      have h1 := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [hu] at h1
      have h2 := Nat.eq_zero_of_dvd_of_lt h1 y.val_lt
      rw [Prod.mk_eq_zero]
      exact ⟨rfl, (ZMod.val_eq_zero y).1 h2⟩
    · rw [f1] at h
      refine absurd ?_ nv
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples u) _)
  have bij : Function.Bijective ψ := (Nat.bijective_iff_injective_and_card ψ).2
    ⟨inj, by rw [card]; simp⟩
  let e := AddEquiv.ofBijective ψ bij
  refine ⟨e.symm, e.symm_apply_eq.2 ?_, e.symm_apply_eq.2 ?_⟩
  · change u = ψ (0, 1)
    have : g 1 = u := by simpa using ZMod.lift_coe n ⟨zmultiplesHom G u, hu'⟩ 1
    simp [ψ, this]
  · change v = ψ (1, 0)
    simp [ψ, f1]

variable {A : Type v} [AddCommGroup A] [Finite A] {a b c : A}

/-- A sheet of `TwoLayerSheets.lean` on the group itself. -/
theorem isHamiltonDecomposableInto_of_sheet {T : Sheet} {r l k : ℕ} (hT : T.Good)
    (h : T.Has r l k) (r0 : 0 < r) (φ : A ≃+ ZMod 2 × ZMod (2 * r)) (ha : φ a = (0, 1))
    (hb : φ b = (1, (l : ZMod (2 * r)))) (hc : φ c = (0, ((2 * k : ℕ) : ZMod (2 * r))))
    (six : SixSteps a b c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  obtain ⟨tk, tm, tn, te, tv, tx, tp⟩ := T
  obtain ⟨rfl, rfl, h3, rfl⟩ := h
  have e : 2 * r = tn + 1 := by simp only at h3; omega
  clear h3
  generalize 2 * r = N at φ ha hb hc e
  subst e
  let χ : A →+ ZMod (0 + 1) × ZMod (1 + 1) × ZMod (tn + 1) :=
    (0 : A →+ ZMod (0 + 1)).prod φ.toAddMonoidHom
  have eχ : ∀ x, χ x = (0, φ x) := fun x => rfl
  refine hT.isHamiltonDecomposableInto (g := 0) χ (fun x => ?_) ?_ ?_ ?_ six.a2 six.b2 six.c2
    six.ab six.ac six.bc six.ab' six.ac' six.bc' (zero_mem _)
  · rw [eχ]
    simp
  · rw [eχ, ha]
    simp [Sheet.step]
  · rw [eχ, hb]
    simp [Sheet.step]
  · rw [eχ, hc]
    simp [Sheet.step]

omit [Finite A] in
/-- The multiples of `a` in the layer of `b` and `c` are those of `x a`. -/
theorem inf_eq (gen : AddSubgroup.closure {a, b, c} = ⊤) {H : AddSubgroup A}
    (hH : AddSubgroup.closure {b, c} = H) :
    AddSubgroup.zmultiples a ⊓ H = AddSubgroup.zmultiples (H.index • a) := by
  have hb : b ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  have hc : c ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  have top : AddSubgroup.zmultiples (QuotientAddGroup.mk' H a) = ⊤ := by
    rw [← AddMonoidHom.map_zmultiples, eq_top_iff,
      ← AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective H), ← gen,
      AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl | rfl | rfl, rfl⟩
    · exact ⟨x, AddSubgroup.mem_zmultiples x, rfl⟩
    · rw [show QuotientAddGroup.mk' H x = 0 from (QuotientAddGroup.eq_zero_iff x).2 hb]
      exact zero_mem _
    · rw [show QuotientAddGroup.mk' H x = 0 from (QuotientAddGroup.eq_zero_iff x).2 hc]
      exact zero_mem _
  have ord : addOrderOf (QuotientAddGroup.mk' H a) = H.index := by
    rw [← Nat.card_zmultiples, top, AddSubgroup.card_top]; rfl
  refine le_antisymm ?_ (AddSubgroup.zmultiples_le.2
    ⟨AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _, H.nsmul_index_mem a⟩)
  rintro x ⟨⟨n, rfl⟩, h⟩
  have h0 : n • QuotientAddGroup.mk' H a = 0 := by
    rw [← map_zsmul]; exact (QuotientAddGroup.eq_zero_iff _).2 h
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, ord] at h0
  obtain ⟨j, rfl⟩ := h0
  exact ⟨j, by simp only [mul_comm (H.index : ℤ) j, mul_zsmul, natCast_zsmul]⟩

omit [Finite A] in
/-- They are half of the layer. -/
theorem rel_two (gen : AddSubgroup.closure {a, b, c} = ⊤) {H : AddSubgroup A}
    (hH : AddSubgroup.closure {b, c} = H) (ha : (AddSubgroup.zmultiples a).index = 2)
    (nb : b ∉ AddSubgroup.zmultiples a) :
    (AddSubgroup.zmultiples (H.index • a)).relIndex H = 2 := by
  rw [← inf_eq gen hH, AddSubgroup.inf_relIndex_right]
  have h1 := AddSubgroup.relIndex_dvd_index_of_normal (AddSubgroup.zmultiples a) H
  rw [ha] at h1
  refine ((Nat.dvd_prime Nat.prime_two).1 h1).resolve_left fun h => nb ?_
  exact AddSubgroup.relIndex_eq_one.1 h (hH ▸ AddSubgroup.subset_closure (by simp))

/-- **A cyclic layer.** `u = x a` has order `r`, `c = k u` and `2 b = l u` with `l` odd: the layer
is that of an element `e` with `2 e = u`. -/
theorem isHamiltonDecomposableInto_of_odd (gen : AddSubgroup.closure {a, b, c} = ⊤)
    {H : AddSubgroup A} (hH : AddSubgroup.closure {b, c} = H) (nb : b ∉ AddSubgroup.zmultiples a)
    (hx : 3 ≤ H.index) {r k l : ℕ} (hr : addOrderOf (H.index • a) = r)
    (card : Nat.card H = 2 * r) (r8 : r ≤ 8) (hk : c = k • H.index • a)
    (hl : b + b = l • H.index • a) (k1 : 1 ≤ k) (k2 : 2 * k < r) (odd : l % 2 = 1) (lr : l < r)
    (cop : Nat.gcd (Nat.gcd k l) r = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  set x := H.index
  set u := x • a with hu
  obtain ⟨m, rfl⟩ : ∃ m, l = 2 * m + 1 := ⟨l / 2, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, e = b - m • u := ⟨_, rfl⟩
  have ee : 2 • e = u := by
    rw [he, two_nsmul]
    have : b - m • u + (b - m • u) = (b + b) - (2 * m) • u := by module
    rw [this, hl]; module
  have eb : b = (2 * m + 1) • e := by
    rw [add_smul, one_smul, mul_comm, mul_smul, ee, he]; abel
  have ec : c = (2 * k) • e := by rw [mul_comm, mul_smul, ee, hk]
  have ne : e ∉ AddSubgroup.zmultiples u := fun h => nb (by
    have hua : AddSubgroup.zmultiples u ≤ AddSubgroup.zmultiples a :=
      AddSubgroup.zmultiples_le.2 (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _)
    rw [eb]; exact AddSubgroup.nsmul_mem _ (hua h) _)
  have oe : addOrderOf e = 2 * r := by
    have h0 := addOrderOf_nsmul (n := 2) (x := e)
    rw [ee, hr] at h0
    rcases Nat.even_or_odd (addOrderOf e) with h | h
    · rw [Nat.gcd_eq_right h.two_dvd] at h0
      have := h.two_dvd
      omega
    · refine absurd ?_ ne
      obtain ⟨j, hj⟩ := h
      refine ⟨(j + 1 : ℕ), ?_⟩
      have h1 := addOrderOf_nsmul_eq_zero e
      simp only [natCast_zsmul]
      rw [← ee, ← mul_smul, show (j + 1) * 2 = addOrderOf e + 1 by omega, add_smul, h1, one_smul,
        zero_add]
  have cardA : Nat.card A = x * (2 * r) := by rw [← card, H.index_mul_card]
  have gen' : AddSubgroup.closure {a, e} = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    have me : e ∈ AddSubgroup.closure {a, e} := AddSubgroup.subset_closure (by simp)
    rintro y (rfl | rfl | rfl)
    · exact AddSubgroup.subset_closure (by simp)
    · rw [eb]; exact AddSubgroup.nsmul_mem _ me _
    · rw [ec]; exact AddSubgroup.nsmul_mem _ me _
  have g2 : Nat.gcd 2 (2 * r) = 2 := Nat.gcd_eq_left (by omega)
  have cop' : Nat.gcd (Nat.gcd (2 * k) (2 * m + 1)) (2 * r) = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    set g := Nat.gcd (Nat.gcd (2 * k) (2 * m + 1)) (2 * r)
    have g1 : g ∣ 2 * k := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have g3 : g ∣ 2 * m + 1 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have g4 : g ∣ 2 * r := Nat.gcd_dvd_right _ _
    have go : Nat.Coprime g 2 := (Nat.coprime_two_right.2 ⟨m, rfl⟩).coprime_dvd_left g3
    rw [← cop]
    exact Nat.dvd_gcd (Nat.dvd_gcd (go.dvd_of_dvd_mul_left g1) g3) (go.dvd_of_dvd_mul_left g4)
  rw [ec, eb]
  rcases Nat.lt_or_gt_of_ne (show 2 * k ≠ 2 * m + 1 by omega) with h | h
  · rw [Set.pair_comm]
    exact isHamiltonDecomposableInto_of_small_layers (r := 2) oe cardA gen' (by rw [ee]) hx
      (by omega) (by omega) h (by omega) cop' (by rw [g2]) (by rw [g2]; omega)
      fun h => Nat.not_odd_iff_even.2 (even_two_mul k) h.2.1
  · exact isHamiltonDecomposableInto_of_small_layers (r := 2) oe cardA gen' (by rw [ee]) hx
      (by omega) (by omega) h (by omega) (by rwa [Nat.gcd_comm (2 * m + 1)]) (by rw [g2])
      (by rw [g2]; omega) fun h => Nat.not_odd_iff_even.2 (even_two_mul k) h.2.2.1

/-- With the signs of `b` and `c` chosen: `c = k u` and `2 b = l u`, where `u = x a` has order `r`,
`2 k < r` and `2 l ≤ r`. -/
theorem isHamiltonDecomposableInto_of_signs (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (ha : (AddSubgroup.zmultiples a).index = 2)
    (nb : b ∉ AddSubgroup.zmultiples a) {H : AddSubgroup A}
    (hH : AddSubgroup.closure {b, c} = H) (hx : 2 ≤ H.index) {r k l : ℕ}
    (hr : addOrderOf (H.index • a) = r) (hk : c = k • H.index • a)
    (hl : b + b = l • H.index • a) (k1 : 1 ≤ k) (k2 : 2 * k < r) (l1 : 1 ≤ l) (l2 : 2 * l ≤ r) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  have rel := rel_two gen hH ha nb
  have inf := inf_eq gen hH
  have hbH : b ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
  have huH : H.index • a ∈ H := H.nsmul_index_mem a
  have card : Nat.card H = 2 * r := by
    have := AddSubgroup.relIndex_mul_card (AddSubgroup.zmultiples (H.index • a)) H
    rw [rel, inf_eq_left.2 (AddSubgroup.zmultiples_le.2 huH), Nat.card_zmultiples, hr] at this
    exact this.symm
  have st : Steps b c := ⟨six.b2, six.c2, six.bc, six.bc'⟩
  have cu : c ∈ AddSubgroup.zmultiples (H.index • a) := by
    rw [hk]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
  have cop : Nat.gcd (Nat.gcd k l) r = 1 := by
    have hu : H.index • a ∈ AddSubgroup.closure {b, c} := hH ▸ huH
    obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 hu
    have ia : i • b ∈ AddSubgroup.zmultiples a := by
      rw [eq_sub_of_add_eq hij]
      exact sub_mem (inf ▸ AddSubgroup.mem_zmultiples (H.index • a) :
        H.index • a ∈ AddSubgroup.zmultiples a ⊓ H).1 (AddSubgroup.zsmul_mem _ (inf ▸ cu :
          c ∈ AddSubgroup.zmultiples a ⊓ H).1 _)
    obtain ⟨i', rfl⟩ : ∃ i', i = 2 * i' := by
      rcases Int.even_or_odd' i with ⟨i', h | h⟩
      · exact ⟨i', h⟩
      · refine absurd ?_ nb
        have b2 : b + b ∈ AddSubgroup.zmultiples a := by
          rw [hl]
          exact AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _) _
        have : b = i • b - i' • (b + b) := by rw [h]; module
        rw [this]
        exact sub_mem ia (AddSubgroup.zsmul_mem _ b2 _)
    have h0 : (i' * l + j * k - 1) • H.index • a = 0 := by
      have : (2 * i') • b = i' • (b + b) := by module
      rw [this, hl, hk] at hij
      rw [← sub_eq_zero] at hij
      rw [← hij]; module
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hr] at h0
    set g := Nat.gcd (Nat.gcd k l) r
    have g1 : (g : ℤ) ∣ k := by
      exact_mod_cast (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have g2 : (g : ℤ) ∣ l := by
      exact_mod_cast (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have g3 : (g : ℤ) ∣ i' * l + j * k - 1 :=
      (by exact_mod_cast Nat.gcd_dvd_right _ _ : (g : ℤ) ∣ r).trans h0
    have g4 : (g : ℤ) ∣ 1 := by
      have := dvd_sub (dvd_add (g2.mul_left i') (g1.mul_left j)) g3
      rwa [sub_sub_cancel] at this
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast g4)
  rcases Nat.eq_or_lt_of_le hx with x2 | x3
  · -- two layers
    rcases Nat.lt_or_ge (Nat.card H) 19 with small | large
    · obtain ⟨T, hT, h⟩ := Sheet.exists_pair r (by omega) l (by omega) k (by omega)
        ⟨by omega, l1, l2, k1, k2, cop⟩
      rw [← x2] at hk hl
      have oa : addOrderOf a = 2 * r := by
        have h1 := (AddSubgroup.zmultiples a).index_mul_card
        have h2 := H.index_mul_card
        rw [Nat.card_zmultiples, ha] at h1
        rw [card, ← x2] at h2
        omega
      have cardA : Nat.card A = 2 * (2 * r) := by rw [← card, x2, H.index_mul_card]
      obtain ⟨φ, f1, f2⟩ := exists_equiv_two (u := a) (v := b - l • a) (n := 2 * r) (by omega) oa
        (by
          have : b - l • a + (b - l • a) = (b + b) - l • 2 • a := by module
          rw [this, hl, sub_self])
        (fun h => nb (by
          have := add_mem h (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) l)
          rwa [sub_add_cancel] at this)) cardA
      refine isHamiltonDecomposableInto_of_sheet (Sheet.pairs_good T hT) h (by omega) φ f1 ?_ ?_ six
      · rw [map_sub, map_nsmul, f1, sub_eq_iff_eq_add] at f2
        rw [f2]; simp
      · rw [hk, map_nsmul, map_nsmul, f1, ← mul_smul]
        simp [mul_comm]
    · exact isHamiltonDecomposableInto_of_two_layers st hH gen x2.symm large
        (by rw [← x2] at rel; exact rel) (Or.inr (by rw [← x2] at cu; exact cu))
  · rcases Nat.lt_or_ge (Nat.card H) 17 with small | large
    · -- small layers
      rcases Nat.mod_two_eq_zero_or_one l with hl2 | hl2
      · rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2
        · obtain ⟨m, rfl⟩ : ∃ m, l = 2 * m := ⟨l / 2, by omega⟩
          obtain ⟨φ, -, -⟩ := exists_equiv_two (G := H) (u := ⟨_, huH⟩)
            (v := ⟨b - m • H.index • a, sub_mem hbH (AddSubgroup.nsmul_mem _ huH _)⟩) (n := r)
            (by omega) (by rw [← hr, ← AddSubgroup.addOrderOf_coe]) (Subtype.ext (by
              have : b - m • H.index • a + (b - m • H.index • a) =
                (b + b) - (2 * m) • H.index • a := by module
              simp only [AddMemClass.mk_add_mk, ZeroMemClass.coe_zero]
              rw [this, hl, sub_self]))
            (by
              rintro ⟨n, hn⟩
              have hn : n • H.index • a = b - m • H.index • a := congrArg Subtype.val hn
              have mu : H.index • a ∈ AddSubgroup.zmultiples a :=
                AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _
              refine nb ?_
              rw [← sub_add_cancel b (m • H.index • a), ← hn]
              exact add_mem (AddSubgroup.zsmul_mem _ mu _) (AddSubgroup.nsmul_mem _ mu _)) card
          refine isHamiltonDecomposableInto_of_pair_layers st hH gen x3 (k := 2) (M := r) ?_ φ
            fun h => ?_
          · have : r = 4 ∨ r = 6 ∨ r = 8 := by omega
            rcases this with rfl | rfl | rfl <;> simp
          · rw [← two_nsmul] at h
            have := Nat.le_of_dvd two_pos (hr ▸ addOrderOf_dvd_of_nsmul_eq_zero h)
            omega
        · -- an odd order: the other sign of `b`
          have e3 : circulantGraph {a, b, c} = circulantGraph {a, -b, c} := by
            rw [Set.pair_comm b c, circulantGraph_neg_right, Set.pair_comm c (-b)]
          have hH' : AddSubgroup.closure {-b, c} = H := by
            rw [← hH]
            refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_)
            · rintro y (rfl | rfl)
              exacts [neg_mem (AddSubgroup.subset_closure (by simp)),
                AddSubgroup.subset_closure (by simp)]
            · rintro y (rfl | rfl)
              exacts [neg_mem_iff.1 (AddSubgroup.subset_closure (by simp)),
                AddSubgroup.subset_closure (by simp)]
          have gen' : AddSubgroup.closure {a, -b, c} = ⊤ := by
            rw [Set.pair_comm, closure_neg_right, Set.pair_comm, gen]
          rw [e3]
          refine isHamiltonDecomposableInto_of_odd gen' hH' (fun h => nb (neg_mem_iff.1 h)) x3 hr
            card (by omega) hk (l := r - l) ?_ k1 k2 (by omega) (by omega) ?_
          · rw [← neg_add, hl, neg_eq_iff_add_eq_zero, ← add_smul,
              Nat.add_sub_cancel' (by omega : l ≤ r), ← hr, addOrderOf_nsmul_eq_zero]
          · refine Nat.eq_one_of_dvd_one ?_
            rw [← cop]
            set g := Nat.gcd (Nat.gcd k (r - l)) r
            have g1 : g ∣ k := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
            have g2 : g ∣ r - l := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
            have g3 : g ∣ r := Nat.gcd_dvd_right _ _
            exact Nat.dvd_gcd (Nat.dvd_gcd g1
              ((Nat.dvd_sub_iff_right (by omega : l ≤ r) g3).1 g2)) g3
      · exact isHamiltonDecomposableInto_of_odd gen hH nb x3 hr card (by omega) hk hl k1 k2 hl2
          (by omega) cop
    · -- layers of 17 places or more
      refine isHamiltonDecomposableInto_of_layers st hH gen x3 large (Or.inr ⟨by omega, ?_⟩)
      rintro ⟨φ, f1, f2⟩
      have h1 := f1 ⟨c, hH ▸ AddSubgroup.subset_closure (by simp)⟩ (Or.inr rfl)
      have h2 := f2 ⟨H.index • a, huH⟩ rfl
      have : (⟨c, hH ▸ AddSubgroup.subset_closure (by simp)⟩ : H) = k • ⟨H.index • a, huH⟩ :=
        Subtype.ext (by simpa using hk)
      rw [this, map_nsmul, h2, smul_zero] at h1
      exact absurd h1 (by decide)

/-- An element among the multiples of `u`, or its opposite, is `k u` with `2 k` at most the order
of `u`. -/
theorem exists_half {u y : A} (hy : y ∈ AddSubgroup.zmultiples u) :
    ∃ k : ℕ, 2 * k ≤ addOrderOf u ∧ (y = k • u ∨ -y = k • u) := by
  classical
  obtain ⟨n, hn, rfl⟩ : ∃ n < addOrderOf u, n • u = y := by
    simpa using mem_zmultiples_iff_mem_range_addOrderOf.1 hy
  rcases Nat.lt_or_ge (addOrderOf u) (2 * n) with h | h
  · refine ⟨addOrderOf u - n, by omega, Or.inr ?_⟩
    rw [neg_eq_iff_add_eq_zero, ← add_smul, Nat.add_sub_cancel' hn.le, addOrderOf_nsmul_eq_zero]
  · exact ⟨n, h, Or.inl rfl⟩

/-- **A step of index 2 with another step among its multiples**: `±a`, `±b`, `±c` are six different
elements that generate a finite commutative group, the multiples of `a` have index 2 and `c` is one
of them. The graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_mem (six : SixSteps a b c)
    (gen : AddSubgroup.closure {a, b, c} = ⊤) (ha : (AddSubgroup.zmultiples a).index = 2)
    (hc : c ∈ AddSubgroup.zmultiples a) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  have nb : b ∉ AddSubgroup.zmultiples a := fun h => by
    have : AddSubgroup.zmultiples a = ⊤ := by
      rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
      rintro y (rfl | rfl | rfl)
      exacts [AddSubgroup.mem_zmultiples y, h, hc]
    rw [this, AddSubgroup.index_top] at ha
    omega
  obtain ⟨H, hH⟩ : ∃ H, AddSubgroup.closure {b, c} = H := ⟨_, rfl⟩
  by_cases top : H = ⊤
  · by_cases h22 : (AddSubgroup.zmultiples b).index = 2 ∧ (AddSubgroup.zmultiples c).index = 2
    · have e : ({a, b, c} : Set A) = {c, a, b} := by
        ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [e]
      exact isHamiltonDecomposableInto_of_three ⟨six.a2, six.b2, six.ab, six.ab'⟩ h22.2 ha h22.1 nb
        six.c2 six.ac.symm six.bc.symm (by rw [add_comm]; exact six.ac')
        (by rw [add_comm]; exact six.bc')
    · exact isHamiltonDecomposableInto_of_index_two six (hH.trans top) ha h22
  have hx : 2 ≤ H.index := by
    have h0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    have h1 : H.index ≠ 1 := fun h => top (AddSubgroup.index_eq_one.1 h)
    omega
  have inf := inf_eq gen hH
  have cu : c ∈ AddSubgroup.zmultiples (H.index • a) :=
    inf ▸ ⟨hc, hH ▸ AddSubgroup.subset_closure (by simp)⟩
  have bu : b + b ∈ AddSubgroup.zmultiples (H.index • a) := by
    have hb : b ∈ H := hH ▸ AddSubgroup.subset_closure (by simp)
    exact inf ▸ ⟨AddSubgroup.add_self_mem_of_index_two ha b, add_mem hb hb⟩
  obtain ⟨k, k2, hk⟩ := exists_half cu
  obtain ⟨l, l2, hl⟩ := exists_half bu
  have k1 : ∀ {y : A}, y + y ≠ 0 → y = k • H.index • a →
      1 ≤ k ∧ 2 * k < addOrderOf (H.index • a) := by
    rintro y hy rfl
    refine ⟨Nat.pos_of_ne_zero fun h => hy (by simp [h]), lt_of_le_of_ne k2 fun h => hy ?_⟩
    rw [← add_smul, ← two_mul, h, addOrderOf_nsmul_eq_zero]
  have l1 : ∀ {y : A}, y ≠ 0 → y = l • H.index • a → 1 ≤ l := by
    rintro y hy rfl
    exact Nat.pos_of_ne_zero fun h => hy (by simp [h])
  have neg2 : ∀ {y : A}, y + y ≠ 0 → -y + -y ≠ 0 := fun h h' => h (by
    rwa [← neg_add, neg_eq_zero] at h')
  -- the signs of `c`, then of `b`
  have signC : ∀ {b : A}, SixSteps a b c → AddSubgroup.closure {a, b, c} = ⊤ →
      b ∉ AddSubgroup.zmultiples a → AddSubgroup.closure {b, c} = H → b + b = l • H.index • a →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
    intro b six gen nb hH hl
    rcases hk with hk | hk
    · obtain ⟨h1, h2⟩ := k1 six.c2 hk
      exact isHamiltonDecomposableInto_of_signs six gen ha nb hH hx rfl hk hl h1 h2
        (l1 six.b2 hl) l2
    · obtain ⟨h1, h2⟩ := k1 (neg2 six.c2) hk
      rw [circulantGraph_neg_right]
      have six' : SixSteps a b (-c) := ⟨six.a2, six.b2, neg2 six.c2, six.ab,
        fun h => six.ac' (by rw [h, neg_add_cancel]), fun h => six.bc' (by rw [h, neg_add_cancel]),
        six.ab', fun h => six.ac (by rwa [← sub_eq_add_neg, sub_eq_zero] at h),
        fun h => six.bc (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)⟩
      refine isHamiltonDecomposableInto_of_signs six' ((closure_neg_right a b c).trans gen) ha nb
        ?_ hx rfl hk hl h1 h2 (l1 six.b2 hl) l2
      rw [← hH]
      refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_)
      · rintro y (rfl | rfl)
        exacts [AddSubgroup.subset_closure (by simp),
          neg_mem (AddSubgroup.subset_closure (by simp))]
      · rintro y (rfl | rfl)
        exacts [AddSubgroup.subset_closure (by simp),
          neg_mem_iff.1 (AddSubgroup.subset_closure (by simp))]
  rcases hl with hl | hl
  · exact signC six gen nb hH hl
  · have e3 : circulantGraph {a, b, c} = circulantGraph {a, -b, c} := by
      rw [Set.pair_comm b c, circulantGraph_neg_right, Set.pair_comm c (-b)]
    rw [e3]
    refine signC ⟨six.a2, neg2 six.b2, six.c2, fun h => six.ab' (by rw [h, neg_add_cancel]), six.ac,
      fun h => six.bc' (by rw [← h, add_neg_cancel]),
      fun h => six.ab (by rwa [← sub_eq_add_neg, sub_eq_zero] at h), six.ac',
      fun h => six.bc (by rwa [neg_add_eq_zero] at h)⟩ ?_ (fun h => nb (neg_mem_iff.1 h)) ?_
      (by rw [← neg_add]; exact hl)
    · rw [Set.pair_comm, closure_neg_right, Set.pair_comm, gen]
    · rw [← hH]
      refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_)
      · rintro y (rfl | rfl)
        exacts [neg_mem (AddSubgroup.subset_closure (by simp)),
          AddSubgroup.subset_closure (by simp)]
      · rintro y (rfl | rfl)
        exacts [neg_mem_iff.1 (AddSubgroup.subset_closure (by simp)),
          AddSubgroup.subset_closure (by simp)]

end IndexTwo
