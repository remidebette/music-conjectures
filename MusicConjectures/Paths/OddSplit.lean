module

public import MusicConjectures.Paths.ShiftParity

/-!
# Two bundles with an odd number of tours, by choice

On a note clock whose number of notes is even, let `s` be even and `r`, `t` odd. The two shifts have
the same parity (`ShiftParity.lean`), but it can be even. **`exists_odd_tours`** chooses the split
of the classes modulo `s` into two Hamilton cycles, that of `FourNeighbours.lean` (known results),
so that both shifts are odd.

The classes are laid out in an odd number of columns, the cosets of the multiples of `r`, with one
colour switch in each gap between two columns (`Grid.openShape`).
If the shift of the colour of `r` were even, a labelling modulo 2 that goes up with `s` would be
constant on it (`exists_const_label`). Its change round a column is odd, and comes from the one or
two edges cut there; so the changes at the switches are `1, 0, 1, …`, the last is 1, and the number
of columns is even (`Grid.no_label`).
-/

@[expose] public section

namespace ColourSwitch.Grid

universe u

variable {Q : Type u} [AddCommGroup Q] {a b : Q} {L c : ℤ} {H : ℕ}

theorem sum_single {L : ℤ} (hL : 0 < L) (u : ℤ) (x : ZMod 2) :
    ∑ j ∈ Finset.range L.toNat, (if L ∣ (j : ℤ) - u then x else 0) = x := by
  have h1 := Int.emod_nonneg u hL.ne'
  have h2 := Int.emod_lt_of_pos u hL
  have h3 : L ∣ u - u % L := Int.dvd_self_sub_emod
  rw [Finset.sum_eq_single (u % L).toNat]
  · rw [ite_eq_left]
    rw [Int.toNat_of_nonneg h1, ← Int.dvd_neg, neg_sub]; exact h3
  · intro j hj hne
    rw [Finset.mem_range] at hj
    refine ite_eq_right fun h => hne ?_
    have h4 : L ∣ j - u % L := by have := Int.dvd_add h h3; convert this using 1; ring
    have := Int.eq_zero_of_abs_lt_dvd h4 (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · intro h
    rw [Finset.mem_range] at h
    omega

/-- With an odd number of columns and one switch in each gap, no function changes only at the
switches, by the same amount on both sides of each, and by 1 in all round every column. -/
theorem no_label (G : Grid a b L H c) (hH : H % 2 = 0) {w : ℕ → ℤ}
    (hV : Valid a b (corners a b H w)) (F : Q → ZMod 2)
    (h0 : ∀ x, x ∉ corners a b H w → x - b ∉ corners a b H w → F x = 0)
    (h1 : ∀ x ∈ corners a b H w, F (x + b) = F x)
    (h2 : ∀ x, ∑ j ∈ Finset.range L.toNat, F (x + (j : ℤ) • a) = 1) : False := by
  have hL : 0 < L := by have := G.three_le; omega
  have hN : H ≤ H + 1 := by omega
  let δ : ℕ → ZMod 2 := fun i => F (place a b i (w i))
  have mem : ∀ i < H, place a b i (w i) ∈ corners a b H w := fun i hi => ⟨i, hi, rfl⟩
  have right : ∀ i < H, F (place a b (i + 1) (w i)) = δ i := fun i hi => by
    rw [← place_add_right, h1 _ (mem i hi)]
  have same : ∀ {i : ℕ} {j j' : ℤ}, L ∣ j - j' → place a b i j = place a b i j' := fun {i _ _} h =>
    SwitchedTorus.periodic_of_dvd (G.place_period i) h
  have col : ∀ i ≤ H, (if i < H then δ i else 0) + (if 1 ≤ i then δ (i - 1) else 0) = 1 := by
    intro i hi
    rw [← h2 (place a b i 0), ← sum_single hL (w i) (if i < H then δ i else 0),
      ← sum_single hL (w (i - 1)) (if 1 ≤ i then δ (i - 1) else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : place a b i 0 + (j : ℤ) • a = place a b i j := by simp [place]
    rw [e]
    have left : ∀ {i' : ℕ}, i = i' + 1 → (place a b i j - b ∈ corners a b H w ↔ L ∣ j - w i') := by
      rintro i' rfl
      rw [place_sub_right, G.mem_corners hN (by omega)]
      exact and_iff_right (by omega)
    by_cases c1 : i < H ∧ L ∣ (j : ℤ) - w i
    · have m1 : place a b i j ∈ corners a b H w := (G.mem_corners hN hi).2 c1
      rw [same c1.2, ite_eq_left c1.2, ite_eq_left c1.1]
      have : (if L ∣ (j : ℤ) - w (i - 1) then if 1 ≤ i then δ (i - 1) else 0 else 0) = 0 := by
        by_cases c2 : 1 ≤ i
        · refine ite_eq_right fun h => ?_
          have := (hV _ ((left (i' := i - 1) (by omega)).2 h)).2
          exact this (by rwa [sub_add_cancel])
        · rw [ite_eq_right c2, ite_self]
      rw [this, add_zero]
    have e1 : (if L ∣ (j : ℤ) - w i then if i < H then δ i else 0 else 0) = 0 := by
      by_cases c2 : i < H
      · exact ite_eq_right fun h => c1 ⟨c2, h⟩
      · rw [ite_eq_right c2, ite_self]
    have m1 : place a b i j ∉ corners a b H w := fun h => c1 ((G.mem_corners hN hi).1 h)
    rw [e1, zero_add]
    by_cases c2 : 1 ≤ i
    · rw [ite_eq_left c2]
      by_cases c3 : L ∣ (j : ℤ) - w (i - 1)
      · rw [ite_eq_left c3, same c3, ← right (i - 1) (by omega)]
        congr 2; omega
      · rw [ite_eq_right c3, h0 _ m1 fun h => c3 ((left (i' := i - 1) (by omega)).1 h)]
    · rw [ite_eq_right c2, ite_self, h0 _ m1]
      obtain rfl : i = 0 := by omega
      rw [G.place_zero_sub, G.mem_corners hN le_rfl]
      omega
  have two : ∀ x y : ZMod 2, x + y = 1 → y = 1 - x := by decide
  have alt : ∀ i < H, δ i = if i % 2 = 0 then 1 else 0 := by
    intro i
    induction i with
    | zero => intro h; have := col 0 (by omega); simpa [h] using this
    | succ i ih =>
      intro h
      have := col (i + 1) (by omega)
      rw [ite_eq_left h, ite_eq_left (by omega), Nat.add_sub_cancel, ih (by omega),
        add_comm] at this
      rw [two _ _ this]
      split_ifs <;> first | omega | decide
  have last := col H le_rfl
  rw [ite_eq_right (lt_irrefl H), zero_add] at last
  by_cases h : 1 ≤ H
  · rw [ite_eq_left h, alt _ (by omega), ite_eq_right (by omega)] at last
    exact absurd last (by decide)
  · rw [ite_eq_right h] at last
    exact absurd last (by decide)

end ColourSwitch.Grid

namespace LiftedTours

open SimpleGraph ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c c' : ℤ} {p q : ℤ → A}

/-- With an even shift, a labelling that goes up by one with `s` can be constant on a bundle. -/
theorem exists_const_label (T : Tour s m d p c) (hd : 3 ≤ d) (hm : m % 2 = 0) (hc : c % 2 = 0) :
    ∃ f : A → ZMod 2, (∀ x, f (x + s) = f x + 1) ∧ ∀ x y, (graph s p).Adj x y → f y = f x := by
  choose i y h using T.surj
  let f : A → ZMod 2 := fun x => ((y x : ℤ) : ZMod 2)
  have fv : ∀ i' y' : ℤ, f (pt s p i' y') = (y' : ZMod 2) := by
    intro i' y'
    have h1 := h (pt s p i' y')
    obtain ⟨n, hn⟩ := T.inj h1
    have h2 : pt s p i' y' = pt s p (i (pt s p i' y')) (y' + n * c) := by
      rw [← T.pt_shift]; congr 1; linarith
    have h3 := T.pt_eq.1 (h2.symm.trans h1)
    have h4 := (show (2 : ℤ) ∣ m by exact_mod_cast Nat.dvd_of_mod_eq_zero hm).trans h3
    have h5 : (n * c) % 2 = 0 := by rw [Int.mul_emod, hc]; simp
    exact (ZMod.intCast_eq_intCast_iff' _ _ 2).2 (by push_cast; omega)
  refine ⟨f, fun x => ?_, fun x y' h1 => ?_⟩
  · obtain ⟨i', y', rfl⟩ := T.surj x
    rw [pt_add, fv, fv]; push_cast; ring
  · obtain ⟨i', z, rfl⟩ := T.surj x
    rcases (graph_adj T hd).1 h1 with h1 | h1 <;> rw [h1, fv, fv]

/-- For an odd multiple `r` of `e`: the multiples of `r` have an odd number of cosets on the
classes, and going round one of them makes an odd number of steps `s`. -/
theorem column_odd [Finite A] {r : A} (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d)
    (hd : 0 < d) (hm : m % 2 = 0) {e : A} {c₀ : ℤ} (E : Tour s m d (fun i => i • e) c₀)
    (hc₀ : c₀ % 2 = 1) {a : ℕ} (ha : r = a • e) (oa : a % 2 = 1) :
    (AddSubgroup.zmultiples (cls s r)).index % 2 = 1 ∧
      ∃ z : ℤ, (addOrderOf (cls s r) : ℤ) • r = z • s ∧ z % 2 = 1 := by
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = addOrderOf (cls s r) := ⟨_, rfl⟩
  have dL : L * (AddSubgroup.zmultiples (cls s r)).index = d := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (cls s r))
    rw [Nat.card_zmultiples, hN] at this
    rw [hL, ← this]; push_cast; ring
  have L0 : L ≠ 0 := by rintro rfl; rw [zero_mul] at dL; omega
  generalize (AddSubgroup.zmultiples (cls s r)).index = H at dL ⊢
  obtain ⟨z, hz⟩ : ∃ z : ℤ, L • r = z • s := by
    have h1 : L • cls s r = 0 := by rw [hL]; simp [addOrderOf_nsmul_eq_zero]
    rw [← QuotientAddGroup.mk_zsmul] at h1
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 h1
    exact ⟨z, hz.symm⟩
  rw [← hL]
  have hLa : L • r = (L * a) • e := by rw [ha, mul_smul, natCast_zsmul]
  obtain ⟨n, hn⟩ : (d : ℤ) ∣ L * a := by
    have h1 := E.inj (i := L * a) (y := 0) (i' := 0) (y' := z) (by
      simp only [pt]; rw [← hLa, hz]; simp)
    rwa [sub_zero] at h1
  have an : (a : ℤ) = H * n := by
    rw [← dL, mul_assoc] at hn
    exact mul_left_cancel₀ L0 hn
  have on : n % 2 = 1 ∧ H % 2 = 1 := by
    have h1 : ((H : ℤ) * n) % 2 = 1 := by rw [← an]; omega
    rw [Int.mul_emod] at h1
    rcases Int.emod_two_eq_zero_or_one n with h2 | h2 <;>
      rcases Int.emod_two_eq_zero_or_one (H : ℤ) with h3 | h3 <;> rw [h2, h3] at h1 <;> omega
  refine ⟨on.2, z, hz, ?_⟩
  have h1 := E.shift_int n 0
  simp only [zero_add, zero_smul] at h1
  rw [mul_comm n, ← hn, ← hLa, hz] at h1
  have h2 := (E.order (z - n * c₀)).1 (by rw [sub_smul, h1, sub_self])
  have h3 := (show (2 : ℤ) ∣ m by exact_mod_cast Nat.dvd_of_mod_eq_zero hm).trans h2
  have h4 : (n * c₀) % 2 = 1 := by rw [Int.mul_emod, on.1, hc₀]; rfl
  omega

/-- The colour of `r` has an odd shift. -/
theorem exists_tours_of_open [Finite A] {r t : A}
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (st : Steps (cls s r) (cls s t))
    (hm : m % 2 = 0) {e : A} {c₀ : ℤ} (E : Tour s m d (fun i => i • e) c₀) (hc₀ : c₀ % 2 = 1)
    {a : ℕ} (ha : r = a • e) (oa : a % 2 = 1) {L cg : ℤ} {H : ℕ} {w : ℕ → ℤ}
    (G : Grid (cls s r) (cls s t) L H cg)
    (hH : (AddSubgroup.zmultiples (cls s r)).index = H + 1)
    (good : Grid.GoodAt (cls s r) (cls s t) H w) :
    ∃ p c q c', Tour s m d p c ∧ Tour s m d q c' ∧ Disjoint (graph s p) (graph s q) ∧
      graph s p ⊔ graph s q = circulantGraph {r, t} ∧ c % 2 = 1 := by
  obtain ⟨V, C₁, C₂⟩ := good
  set S := Grid.corners (cls s r) (cls s t) H w
  have e' := sup_switched (S := S) st
  have key : ∀ {K}, K ≤ circulantGraph {cls s r, cls s t} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected →
        PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {cls s r, cls s t}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨h1, h2⟩, h3⟩
  obtain ⟨p, c, q, c', T, T', G₁, -, D, hG⟩ := exists_tours_of_cycles order hd hN st
    (key (e' ▸ le_sup_left) (encard_neighborSet st V) C₁)
    (key (e' ▸ le_sup_right) (encard_neighborSet st.symm V.symm) C₂) (disjoint_switched st) e'
  refine ⟨p, c, q, c', T, T', D, hG, ?_⟩
  by_contra hc
  obtain ⟨f, hf, hp⟩ := exists_const_label T hd hm (by omega)
  -- the number of steps `s` in a column
  have hL : 0 < L := by have := G.three_le; omega
  have ordL : (addOrderOf (cls s r) : ℤ) = L := by
    have h1 : ∀ j : ℤ, j • cls s r = 0 → L ∣ j := fun j h => by
      have := (G.inj 0 (by omega) 0 (by omega) j 0 (by simp [place, h])).2
      rwa [sub_zero] at this
    exact Int.dvd_antisymm (by omega) hL.le (addOrderOf_dvd_iff_zsmul_eq_zero.2 G.period)
      (h1 _ (by simp [addOrderOf_nsmul_eq_zero]))
  obtain ⟨oH, z, hz, oz⟩ := column_odd hN (by omega) hm E hc₀ ha oa
  rw [ordL] at hz
  rw [hH] at oH
  -- the change of the label along `r`, on the classes
  let F : A ⧸ AddSubgroup.zmultiples s → ZMod 2 := fun x => f (x.out + r) - f x.out
  have Fv : ∀ x, F (cls s x) = f (x + r) - f x := by
    intro x
    obtain ⟨z, hz⟩ := cls_eq.1 (show cls s x = cls s (cls s x).out from
      (QuotientAddGroup.out_eq' _).symm)
    simp only [F]
    rw [hz, add_right_comm, label_zsmul hf, label_zsmul hf, add_sub_add_right_eq_sub]
  have r0 : r ≠ 0 := fun h => st.left_ne (by rw [h]; rfl)
  have t0 : t ≠ 0 := fun h => st.symm.left_ne (by rw [h]; rfl)
  have along : ∀ x, (switched (cls s r) (cls s t) S).Adj (cls s x) (cls s x + cls s r) →
      f (x + r) = f x := fun x h => hp _ _ ((G₁ _ _).2 ⟨by simp [circulantGraph_adj, r0], h⟩)
  have across : ∀ x, (switched (cls s r) (cls s t) S).Adj (cls s x) (cls s x + cls s t) →
      f (x + t) = f x := fun x h => hp _ _ ((G₁ _ _).2 ⟨by simp [circulantGraph_adj, t0], h⟩)
  refine G.no_label (by omega) V F (fun x h1 h2 => ?_) (fun x h1 => ?_) fun x => ?_
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [Fv, along x (adj_left st h1 h2), sub_self]
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    change F (cls s (x + t)) = F (cls s x)
    rw [Fv, Fv, across x (adj_right st (Or.inl h1)), add_right_comm, across (x + r)]
    exact adj_right st (Or.inr (by
      change cls s x + cls s r - cls s r ∈ S; rwa [add_sub_cancel_right]))
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    have tele : ∀ k : ℕ, ∑ j ∈ Finset.range k, F (cls s x + (j : ℤ) • cls s r) =
        f (x + (k : ℤ) • r) - f x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change _ + F (cls s (x + (k : ℤ) • r)) = _
        rw [Fv, add_assoc, ← add_one_zsmul]; push_cast; ring
    refine (tele _).trans ?_
    rw [Int.toNat_of_nonneg hL.le, hz, label_zsmul hf, add_sub_cancel_left, ← Int.cast_one,
      ZMod.intCast_eq_intCast_iff']
    exact oz

/-- A step may be replaced by its opposite. -/
theorem circulantGraph_neg {x y : A} :
    circulantGraph {x, -y} = circulantGraph ({x, y} : Set A) := by
  ext u v
  simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : u - v = -y ↔ v - u = y := by rw [← neg_sub v u, neg_inj]
  have h2 : v - u = -y ↔ u - v = y := by rw [← neg_sub u v, neg_inj]
  rw [h1, h2]
  tauto

/-- **Two tours of odd shift.** -/
theorem exists_odd_tours [Finite A] {r t : A} (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hd : 3 ≤ d)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (st : Steps (cls s r) (cls s t))
    (hm : m % 2 = 0) {e : A} {c₀ : ℤ} (E : Tour s m d (fun i => i • e) c₀) (hc₀ : c₀ % 2 = 1)
    {a b : ℕ} (ha : r = a • e) (hb : t = b • e) (oa : a % 2 = 1) (ob : b % 2 = 1) :
    ∃ p c q c', Tour s m d p c ∧ Tour s m d q c' ∧ Disjoint (graph s p) (graph s q) ∧
      graph s p ⊔ graph s q = circulantGraph {r, t} ∧ c % 2 = 1 ∧ c' % 2 = 1 := by
  have gen' : AddSubgroup.closure {cls s r, cls s t} = ⊤ := by
    have h3 := congrArg (AddSubgroup.map (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))) gen
    rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _
      (QuotientAddGroup.mk'_surjective _), Set.image_insert_eq, Set.image_pair] at h3
    have h4 : (QuotientAddGroup.mk' (AddSubgroup.zmultiples s)) s = 0 :=
      (QuotientAddGroup.eq_zero_iff s).2 (AddSubgroup.mem_zmultiples s)
    rw [h4, AddSubgroup.closure_insert_zero] at h3
    exact h3
  have odd_index : ∀ {x : A} {a : ℕ}, x = a • e → a % 2 = 1 → ∀ {H : ℕ},
      (AddSubgroup.zmultiples (cls s x)).index = H + 1 → (H + 1) % 2 = 1 := by
    intro x a hx hx' H hH
    rw [← hH]; exact (column_odd hN (by omega) hm E hc₀ hx hx').1
  -- one of the two colours has an odd shift, and so has the other
  have finish : ∀ {x y : A} {a b : ℕ}, x = a • e → y = b • e → a % 2 = 1 → b % 2 = 1 →
      Steps (cls s x) (cls s y) → ∀ {L cg : ℤ} {H : ℕ}, Grid (cls s x) (cls s y) L H cg →
      (AddSubgroup.zmultiples (cls s x)).index = H + 1 → Int.gcd cg L ≤ H + 1 →
      Int.gcd cg L % 2 = 1 →
      ∃ p c q c', Tour s m d p c ∧ Tour s m d q c' ∧ Disjoint (graph s p) (graph s q) ∧
        graph s p ⊔ graph s q = circulantGraph {x, y} ∧ c % 2 = 1 ∧ c' % 2 = 1 := by
    intro x y a b ha hb oa ob st L cg H G hH h1 h2
    have h3 := odd_index ha oa hH
    obtain ⟨p, c, q, c', T, T', D, hG, hc⟩ : ∃ p c q c', Tour s m d p c ∧ Tour s m d q c' ∧
        Disjoint (graph s p) (graph s q) ∧ graph s p ⊔ graph s q = circulantGraph {x, y} ∧
          c % 2 = 1 := by
      rcases G.openShape st h1 (by omega) with ⟨w, -, h⟩ | ⟨w, -, h⟩
      · exact exists_tours_of_open order hd hN st hm E hc₀ ha oa G hH h
      · rw [← circulantGraph_neg (y := y)]
        exact exists_tours_of_open (t := -y) order hd hN st.neg hm E hc₀ ha oa G.neg hH h
    have h4 := shift_add_eq T T' hd hm E hc₀ ha hb (fun h => st.left (congrArg (cls s) h))
      (fun h => st.right (congrArg (cls s) h)) (fun h => st.ne (congrArg (cls s) h))
      (fun h => st.ne_neg (congrArg (cls s) h)) D hG
    exact ⟨p, c, q, c', T, T', D, hG, hc, by omega⟩
  obtain ⟨L, H, cg, G, hH⟩ := exists_grid_index st gen'
  obtain ⟨L', H', cg', G', hH'⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  have d1 := G.gcd_dvd G'
  have d2 := G'.gcd_dvd G
  have o1 := (Nat.odd_iff.2 (odd_index hb ob hH')).of_dvd_nat d1
  have o2 := (Nat.odd_iff.2 (odd_index ha oa hH)).of_dvd_nat d2
  by_cases h : Int.gcd cg L ≤ H + 1
  · exact finish ha hb oa ob st G hH h (Nat.odd_iff.1 o1)
  · have h1 := Nat.le_of_dvd (by omega) d1
    have h2 := Nat.le_of_dvd (by omega) d2
    obtain ⟨p, c, q, c', T, T', D, hG, hc, hc'⟩ := finish hb ha ob oa st.symm G' hH' (by omega)
      (Nat.odd_iff.1 o2)
    exact ⟨p, c, q, c', T, T', D, by rw [hG, Set.pair_comm], hc, hc'⟩

end LiftedTours
