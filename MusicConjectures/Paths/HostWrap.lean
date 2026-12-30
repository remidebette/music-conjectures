module

public import MusicConjectures.Paths.HostTurn

/-!
# A long cycle that joins the layers: the gap that goes round

`HostLayers.lean` closes the gaps between the layers two by two. When the number `m` of layers is
even, one gap is left for each of the two colours. `HostTurn.lean` closes the first gap for both,
and asks that `m a` is not the difference of two steps of the layers. This file asks nothing of
`m a`. The layers `1, …, m - 1` are joined first: they are an odd number. Then two trades in a row
join the layer 0 to them: one colour from the layer `m - 1`, below, and the other from the layer 1,
above.

* `Core.wrap`: the two trades in a row, for two colours.
* `exists_free_wrap`: a place for them. The steps of the layers must have the same colours at the
  two ends of `m a`, for one step of each colour.
* **`Core.line_wrap`**: a line of an even number of layers.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A ι : Type*} [AddCommGroup A] [DecidableEq A] {G : SimpleGraph A} {κ₀ κ : Sym2 A → ι}
  {p q r : ι} {Q : Set ι} {a x : A} {m : ℕ} {ℓ : A → ℕ} {U : Finset A}
  {σ : A × Bool → A × Bool} {F W V : Finset A} {n : ι → ℕ} {X : ι → SimpleGraph A}

/-- The two trades of a gap that goes round, one for the colour `s` and one for the colour `t`. -/
theorem Core.wrap_of [Finite A] [DecidableEq ι] (hqr : q ≠ r) (B : Setting G κ₀ p {q, r} a m ℓ U)
    (C : Core G κ₀ X p {q, r} a ℓ κ σ F W n) {k : ℕ} (hq : n q = k) (hr : n r = k)
    (l0 : ℓ x ≤ k) (l1 : ℓ (x + a) = k + 1) (l2 : ℓ (x + a + a) ≤ k) (z : x ∉ W ∧ x + a ∉ W)
    (hF : x ∉ F ∧ x + a ∉ F ∧ x + a + a ∉ F) {s t : ι}
    (hst : (s = q ∧ t = r) ∨ (s = r ∧ t = q)) {f h : A} (hf : f ∈ U) (hh : h ∈ U)
    (e1 : ∀ y ∈ ({x, x + a, x + a + a} : Finset A), (part G κ₀ s).Adj y (y + f))
    (e2 : ∀ y ∈ ({x, x + a, x + a + a} : Finset A), (part G κ₀ t).Adj y (y + h))
    (z1 : x + f ∉ W) (z2 : x + h + a ∉ W) :
    ∃ κ' n', Core G κ₀ X p {q, r} a ℓ κ' (exch (exch σ (x + f) x) (x + a) (x + h + a))
      (F ∪ touched x f h a) (W ∪ moved x f h a) n' ∧ n' q = k + 1 ∧ n' r = k + 1 := by
  have wh : ∀ {v}, v ∉ W → Whole σ v := fun hv => C.wh _ hv
  have hs : s ∈ ({q, r} : Set ι) := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have ht : t ∈ ({q, r} : Set ι) := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have st : s ≠ t := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hqr, hqr.symm]
  have ns : n s = k := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have nt : n t = k := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have up : Function.update (Function.update n s (n s + 1)) t (k + 1) q = k + 1 ∧
      Function.update (Function.update n s (n s + 1)) t (k + 1) r = k + 1 := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Function.update_of_ne, st, ns]
  have move : ∀ {v w}, v ∉ F → ∀ {i}, (part G κ₀ i).Adj v w → (part G κ i).Adj v w :=
    fun hv _ h => ⟨h.1, (C.free _ hv _).trans h.2⟩
  have c : ∀ u : A, x + a + u = x + u + a := fun u => by abel
  have g0 := move hF.1 (e1 x (by simp))
  have g1 := move hF.2.1 (e1 (x + a) (by simp))
  have g2 := move hF.2.1 (e2 (x + a) (by simp))
  have g3 := move hF.2.2 (e2 (x + a + a) (by simp))
  rw [c] at g1
  have lf := B.flat f hf x
  have lh := B.flat h hh x
  have lha : ℓ (x + h + a) = k + 1 := by rw [← c, B.flat h hh, l1]
  have wx := wh z.1
  have wf := wh z1
  have C1 := C.trade_of B hs (Or.inl ⟨by omega, by rw [ns, l1]⟩) hf wx wf g0 g1
  have hps : t ≠ p := fun h' => B.out (h' ▸ ht)
  have hsp : p ≠ s := fun h' => B.out (h' ▸ hs)
  have S : Square G κ p s x (x + a) (x + f) (x + f + a) := by
    have p1 : (part G κ p).Adj x (x + a) := by simpa [pt, wx false] using C.link (x, false)
    have p2 : (part G κ p).Adj (x + f) (x + f + a) := by
      simpa [pt, wf false] using C.link (x + f, false)
    obtain ⟨u0, u1, u2⟩ := B.far f hf
    exact ⟨p1, p2, g0, g1, fun h => u2 (by rw [add_assoc] at h; simpa using h.symm),
      fun h => u1 (by simpa using h.symm)⟩
  have same := part_trade_other hps st.symm S
  have ne : ∀ {v w}, ℓ v ≠ ℓ w → v ≠ w := fun h h' => h (congrArg ℓ h')
  have n1 : x + a ≠ x := ne (by omega)
  have n2 : x + a ≠ x + f := ne (by omega)
  have n3 : x + h + a ≠ x := ne (by omega)
  have n4 : x + h + a ≠ x + f := ne (by omega)
  have w1 := (wh z.2).exch n1 n2
  have w2 := (wh z2).exch n3 n4
  rw [← c] at w2
  rw [← same] at g2 g3
  rw [add_right_comm (x + a) a h] at g3
  have hn : (ℓ (x + a) ≤ Function.update n s (n s + 1) t ∧
      ℓ (x + a + a) = Function.update n s (n s + 1) t + 1) ∨
      (ℓ (x + a) = Function.update n s (n s + 1) t + 1 ∧
        ℓ (x + a + a) ≤ Function.update n s (n s + 1) t) := by
    rw [Function.update_of_ne st.symm, nt]
    exact Or.inr ⟨l1, l2⟩
  have C2 := C1.trade_of B ht hn hh w1 w2 g2 g3
  rw [c h, Function.update_of_ne st.symm, nt] at C2
  have hxf : x + f ≠ x := fun h' => (B.far f hf).1 (by simpa using h')
  rw [exch_comm hxf]
  rw [touched_eq, Finset.union_assoc W] at C2
  exact ⟨_, _, C2, up⟩

/-- **Two gaps in a row for two colours**: both have joined the layers up to `k`. The step `a`
goes from one of them to the layer `k + 1` and back to one of them. -/
theorem Core.wrap [Finite A] [DecidableEq ι] (hqr : q ≠ r) (B : Setting G κ₀ p {q, r} a m ℓ U)
    (C : Core G κ₀ X p {q, r} a ℓ κ σ F W n) (one : Strands.One (Equiv.addRight a) σ) {k : ℕ}
    (hq : n q = k) (hr : n r = k) (l0 : ℓ x ≤ k) (l1 : ℓ (x + a) = k + 1) (l2 : ℓ (x + a + a) ≤ k)
    {f h : A} (hf : f ∈ U) (hh : h ∈ U) (hfh : f ≠ h)
    (z : x ∉ W ∧ x + a ∉ W) (z1 : x + f ∉ W ∧ x + f + a ∉ W) (z2 : x + h ∉ W ∧ x + h + a ∉ W)
    (hF : x ∉ F ∧ x + a ∉ F ∧ x + a + a ∉ F)
    (e1 : ∀ y ∈ ({x, x + a, x + a + a} : Finset A), (part G κ₀ q).Adj y (y + f))
    (e2 : ∀ y ∈ ({x, x + a, x + a + a} : Finset A), (part G κ₀ r).Adj y (y + h)) :
    ∃ f ∈ U, ∃ h ∈ U, ∃ κ' σ' n', Core G κ₀ X p {q, r} a ℓ κ' σ' (F ∪ touched x f h a)
      (W ∪ moved x f h a) n' ∧ Strands.One (Equiv.addRight a) σ' ∧ n' q = k + 1 ∧
        n' r = k + 1 := by
  have wh : ∀ {v}, v ∉ W → Whole σ v := fun hv => C.wh _ hv
  have lf := B.flat f hf x
  have lh := B.flat h hh x
  have lfa : ℓ (x + f + a) = k + 1 := by rw [add_right_comm, B.flat f hf, l1]
  have lha : ℓ (x + h + a) = k + 1 := by rw [add_right_comm, B.flat h hh, l1]
  have := one_or_one C.join one (a := x + f) (b := x) (c := x + h)
    (fun h' => (B.far f hf).1 (by simpa using h')) (fun h' => hfh (add_left_cancel h'))
    (fun h' => (B.far h hh).1 (by simpa using h'.symm))
    ⟨wh z1.1, wh z1.2⟩ ⟨wh z.1, wh z.2⟩ ⟨wh z2.1, wh z2.2⟩ (by
      intro v hv w hw g
      have g := congrArg ℓ g
      simp only [List.mem_cons, List.not_mem_nil, or_false, Equiv.coe_addRight] at hv hw g
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> omega)
  rcases this with o | o
  · obtain ⟨κ', n', C', h1, h2⟩ := C.wrap_of hqr B hq hr l0 l1 l2 z hF (Or.inl ⟨rfl, rfl⟩) hf hh
      e1 e2 z1.1 z2.2
    exact ⟨f, hf, h, hh, κ', _, n', C', o, h1, h2⟩
  · obtain ⟨κ', n', C', h1, h2⟩ := C.wrap_of hqr B hq hr l0 l1 l2 z hF (Or.inr ⟨rfl, rfl⟩) hh hf
      e2 e1 z2.1 z1.2
    exact ⟨h, hh, f, hf, κ', _, n', C', o, h1, h2⟩

/-- If the step `c` has the colour `q` at `y` and at `z`, then some step has the colour `r` at
both. -/
theorem exists_common (B : Setting G κ₀ p {q, r} a m ℓ U) (hqr : q ≠ r) (hU : U.card ≤ 4) {c : A}
    (hc : c ∈ U) {y z : A} (h1 : (part G κ₀ q).Adj y (y + c)) (h2 : (part G κ₀ q).Adj z (z + c)) :
    ∃ h ∈ U, c ≠ h ∧ (part G κ₀ r).Adj y (y + h) ∧ (part G κ₀ r).Adj z (z + h) := by
  obtain ⟨f, hf, h, hh, n1, e1, e2⟩ := B.two r (by simp) y
  obtain ⟨f', hf', h', hh', n2, e1', e2'⟩ := B.two r (by simp) z
  have no : ∀ {y u v}, (part G κ₀ q).Adj y (y + u) → (part G κ₀ r).Adj y (y + v) → u ≠ v := by
    rintro y u v h1 h2 rfl
    exact hqr (h1.2.symm.trans h2.2)
  by_contra hcon
  push Not at hcon
  have k1 := hcon f hf (no h1 e1) e1
  have k2 := hcon h hh (no h1 e2) e2
  have a1 : f ≠ f' := fun e => k1 (e ▸ e1')
  have a2 : f ≠ h' := fun e => k1 (e ▸ e2')
  have a3 : h ≠ f' := fun e => k2 (e ▸ e1')
  have a4 : h ≠ h' := fun e => k2 (e ▸ e2')
  have five : ({c, f, h, f', h'} : Finset A).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using n2
    · simp [a3, a4]
    · simp [n1, a1, a2]
    · simp [no h1 e1, no h1 e2, no h2 e1', no h2 e2']
  have sub : ({c, f, h, f', h'} : Finset A) ⊆ U := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card sub
  omega

omit [DecidableEq A] in
/-- Going up from the layer 0. -/
theorem Setting.level (B : Setting G κ₀ p Q a m ℓ U) {y : A} (hy : ℓ y = 0) :
    ∀ j < m, ℓ (y + j • a) = j
  | 0, _ => by rw [zero_smul, add_zero, hy]
  | j + 1, hj => by
    have h := B.level hy j (by omega)
    rw [add_smul, one_smul, ← add_assoc, B.up _ (by rw [h]; exact hj), h]

omit [DecidableEq A] in
/-- An edge of the layer 0 is repeated in each layer. -/
theorem Setting.lifted (B : Setting G κ₀ p Q a m ℓ U) {y u : A} (hy : ℓ y = 0) (hu : u ∈ U)
    (hq : q ∈ Q) (e : (part G κ₀ q).Adj y (y + u)) :
    ∀ j < m, (part G κ₀ q).Adj (y + j • a) (y + j • a + u)
  | 0, _ => by rwa [zero_smul, add_zero]
  | j + 1, hj => by
    have h := B.lift q hq u hu _ (by rw [B.level hy j (by omega)]; exact hj)
      (B.lifted hy hu hq e j (by omega))
    rwa [add_smul, one_smul, ← add_assoc]

/-- **Room for the gap that goes round.** Away from `V`, the step `c` has the colour `q`. A strand
that is not whole spoils four places, and an element of `V` two. -/
theorem exists_free_wrap [Fintype A] (hqr : q ≠ r) (B : Setting G κ₀ p {q, r} a m ℓ U)
    (hU : U.card ≤ 4) (F W : Finset A) (hm : 2 ≤ m) (round : ∀ x, ℓ x = 0 → ℓ (x + m • a) = 0)
    {c : A} (hc : c ∈ U) (hV : ∀ v ∉ V, (part G κ₀ q).Adj v (v + c))
    (room : 4 * (count ℓ W (m - 1) + count ℓ W 0) +
      (count ℓ F (m - 1) + count ℓ F 0 + count ℓ F 1) + 2 * count ℓ V 0 <
        count ℓ Finset.univ 0) :
    ∃ x, ∃ h ∈ U, c ≠ h ∧ ℓ x = m - 1 ∧ ℓ (x + a) = 0 ∧ ℓ (x + a + a) = 1 ∧
      (x ∉ W ∧ x + a ∉ W) ∧ (x + c ∉ W ∧ x + c + a ∉ W) ∧ (x + h ∉ W ∧ x + h + a ∉ W) ∧
      (x ∉ F ∧ x + a ∉ F ∧ x + a + a ∉ F) ∧
      (∀ y ∈ ({x, x + a, x + a + a} : Finset A), (part G κ₀ q).Adj y (y + c)) ∧
      ∀ y ∈ ({x, x + a, x + a + a} : Finset A), (part G κ₀ r).Adj y (y + h) := by
  classical
  let near : A → Finset A := fun v => {v, v - c} ∪ ((part G κ₀ r).neighborSet v).toFinset
  have hnear : ∀ v, (near v).card ≤ 4 := fun v => by
    refine (Finset.card_union_le _ _).trans ?_
    have h := B.fair r v
    rw [Set.encard_eq_coe_toFinset_card] at h
    have h : ((part G κ₀ r).neighborSet v).toFinset.card = 2 := by exact_mod_cast h
    have := Finset.card_le_two (a := v) (b := v - c)
    omega
  let L : Finset A → ℕ → Finset A := fun T i => T.filter fun v => ℓ v = i
  let Y : Finset A := (L W (m - 1)).image (· - (m - 1) • a) ∪ (L W 0).image (· - m • a)
  let T : Finset A := (L F (m - 1)).image (· - (m - 1) • a) ∪ (L F 0).image (· - m • a) ∪
    (L F 1).image (· - (m + 1) • a)
  let Z : Finset A := L V 0 ∪ (L V 0).image (· - m • a)
  have hY : Y.card ≤ count ℓ W (m - 1) + count ℓ W 0 :=
    (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  have hT : T.card ≤ count ℓ F (m - 1) + count ℓ F 0 + count ℓ F 1 :=
    (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)) Finset.card_image_le)
  have hZ : Z.card ≤ count ℓ V 0 + count ℓ V 0 :=
    (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
  have small : (Y.biUnion near ∪ T ∪ Z).card < count ℓ Finset.univ 0 := by
    have h0 := Finset.card_union_le (Y.biUnion near ∪ T) Z
    have h1 := Finset.card_union_le (Y.biUnion near) T
    have h2 := Finset.card_biUnion_le_card_mul Y near 4 fun v _ => hnear v
    omega
  obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have hy : ℓ y = 0 := by simpa using hy
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hy'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hy'
  have zy := round y hy
  -- the two colours at `y` and at `y + m a`
  have c1 := hV y fun h => h3 (by simp [Z, L, h, hy])
  have c2 := hV (y + m • a) fun h => h3 (by
    simp only [Z, L, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    exact Or.inr ⟨_, ⟨h, zy⟩, add_sub_cancel_right _ _⟩)
  obtain ⟨h, hh, hch, d1, d2⟩ := exists_common B hqr hU hc c1 c2
  have step : y + (m - 1) • a + a = y + m • a := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_smul, one_smul, add_assoc]
  have lx := B.level hy (m - 1) (by omega)
  have lz : ℓ (y + m • a + a) = 1 := by rw [B.up _ (by omega), zy]
  -- the strands that are met are whole
  have wh : ∀ u, ℓ (y + u + (m - 1) • a) = m - 1 → ℓ (y + u + m • a) = 0 → y ∈ near (y + u) →
      y + (m - 1) • a + u ∉ W ∧ y + (m - 1) • a + u + a ∉ W := fun u g1 g2 hn => by
    rw [add_right_comm y _ u]
    constructor
    · refine fun h => h1 (y + u) ?_ hn
      simp only [Y, L, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inl ⟨_, ⟨h, g1⟩, add_sub_cancel_right _ _⟩
    · rw [← add_right_comm y _ u, add_right_comm _ u a, step, add_right_comm y _ u]
      refine fun h => h1 (y + u) ?_ hn
      simp only [Y, L, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨_, ⟨h, g2⟩, add_sub_cancel_right _ _⟩
  have whU : ∀ u ∈ U, y ∈ near (y + u) →
      y + (m - 1) • a + u ∉ W ∧ y + (m - 1) • a + u + a ∉ W := fun u hu hn => by
    have g := B.flat u hu y
    exact wh u (B.level (g.trans hy) _ (by omega)) (round _ (g.trans hy)) hn
  have w0 := wh 0 (by rw [add_zero]; exact lx) (by rw [add_zero]; exact zy) (by simp [near])
  rw [add_zero] at w0
  have three : ∀ {i u}, i ∈ ({q, r} : Set ι) → u ∈ U → (part G κ₀ i).Adj y (y + u) →
      (part G κ₀ i).Adj (y + m • a) (y + m • a + u) →
      ∀ v ∈ ({y + (m - 1) • a, y + (m - 1) • a + a, y + (m - 1) • a + a + a} : Finset A),
        (part G κ₀ i).Adj v (v + u) := by
    intro i u hi hu g1 g2 v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, step] at hv
    rcases hv with rfl | rfl | rfl
    · exact B.lifted hy hu hi g1 _ (by omega)
    · exact g2
    · exact B.lift i hi u hu _ (by omega) g2
  refine ⟨y + (m - 1) • a, h, hh, hch, lx, by rw [step, zy], by rw [step, lz], w0,
    whU c hc (by simp [near]), whU h hh (by simp [near, d1.symm]), ⟨fun h' => h2 ?_,
      fun h' => h2 ?_, fun h' => h2 ?_⟩, three (by simp) hc c1 c2, three (by simp) hh d1 d2⟩ <;>
    simp only [T, L, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  · exact Or.inl (Or.inl ⟨_, ⟨h', lx⟩, add_sub_cancel_right _ _⟩)
  · rw [step] at h'
    exact Or.inl (Or.inr ⟨_, ⟨h', zy⟩, add_sub_cancel_right _ _⟩)
  · rw [step] at h'
    exact Or.inr ⟨_, ⟨h', lz⟩, by rw [add_smul, one_smul]; abel⟩

/-! ### The whole line -/

/-- The layers `1, …, m - 1` get the numbers `0, …, m - 2`, and the layer 0 gets `m - 1`. -/
def shift (m : ℕ) (ℓ : A → ℕ) (x : A) : ℕ :=
  if ℓ x = 0 then m - 1 else if ℓ x < m then ℓ x - 1 else ℓ x

omit [AddCommGroup A] [DecidableEq A] in
theorem shift_eq (hm : 2 ≤ m) (x y : A) : shift m ℓ x = shift m ℓ y ↔ ℓ x = ℓ y := by
  unfold shift
  split_ifs <;> omega

omit [AddCommGroup A] [DecidableEq A] in
theorem count_shift (hm : 2 ≤ m) (T : Finset A) (i : ℕ) :
    count ℓ T i = if i = 0 then count (shift m ℓ) T (m - 1) else
      if i < m then count (shift m ℓ) T (i - 1) else count (shift m ℓ) T i := by
  have key : ∀ j, (∀ x, ℓ x = i ↔ shift m ℓ x = j) → count ℓ T i = count (shift m ℓ) T j :=
    fun j h => by simp only [count, h]
  split_ifs with h1 h2 <;> refine key _ fun x => ?_ <;> unfold shift <;> split_ifs <;> omega

omit [DecidableEq A] in
/-- The layers `1, …, m - 1` as a line. -/
theorem Setting.shift (B : Setting G κ₀ p Q a m ℓ U) (hm : 2 ≤ m) :
    Setting G κ₀ p Q a (m - 1) (shift m ℓ) U := by
  have low : ∀ x, HostLayers.shift m ℓ x + 1 < m - 1 → ℓ x + 1 < m ∧ ℓ x ≠ 0 := fun x hx => by
    unfold HostLayers.shift at hx
    split_ifs at hx <;> omega
  refine ⟨B.out, B.step, B.far, B.fair, fun x hx => ?_, fun u hu x => ?_, B.two,
    fun q hq u hu x hx => B.lift q hq u hu x (low x hx).1⟩
  · obtain ⟨h1, h2⟩ := low x hx
    have h3 := B.up x h1
    have h4 : HostLayers.shift m ℓ (x + a) = ℓ x := by
      unfold HostLayers.shift; split_ifs <;> omega
    have h5 : HostLayers.shift m ℓ x = ℓ x - 1 := by
      unfold HostLayers.shift; split_ifs <;> omega
    omega
  · rw [shift_eq hm, B.flat u hu]

/-- Room in the layers `0, …, m - 1` for a line of an even number of layers, each with at least `N`
points. Away from `V`, some step has the same colour everywhere. -/
def Wrap (a : A) (m : ℕ) (ℓ : A → ℕ) (F W V : Finset A) (N : ℕ) : Prop :=
  (∀ g, g + 2 < m → 3 * (count ℓ W g + count ℓ W (g + 1)) +
      (count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2)) + 28 < N) ∧
    m % 2 = 0 ∧ 0 < m ∧ (∀ x, ℓ x = 0 → ℓ (x + m • a) = 0) ∧
    4 * (count ℓ W (m - 1) + count ℓ W 0) +
      (count ℓ F (m - 1) + count ℓ F 0 + count ℓ F 1) + 2 * count ℓ V 0 + 8 < N

/-- **A line of an even number of layers**: the two colours join the layers `0, …, m - 1`, and the
host stays in one piece. The colours change at no more than 8 points in each of these layers, and
nothing changes elsewhere. -/
theorem Core.line_wrap [Fintype A] [DecidableEq ι] (hqr : q ≠ r)
    (B : Setting G κ₀ p {q, r} a m ℓ U) (C : Core G κ₀ X p {q, r} a ℓ κ σ F W fun _ => 0)
    (one : Strands.One (Equiv.addRight a) σ) (hU : U.card ≤ 4) {N : ℕ}
    (hN : ∀ g < m, N ≤ count ℓ Finset.univ g) {c : A} (hc : c ∈ U)
    (hV : ∀ v ∉ V, (part G κ₀ q).Adj v (v + c)) (h : Wrap a m ℓ F W V N) :
    ∃ κ' σ' T T' n', Core G κ₀ X p {q, r} a ℓ κ' σ' (F ∪ T) (W ∪ T') n' ∧
      Strands.One (Equiv.addRight a) σ' ∧ n' q + 1 = m ∧ n' r + 1 = m ∧
      (∀ i, count ℓ T i ≤ if i < m then 8 else 0) ∧
      ∀ i, count ℓ T' i ≤ if i < m then 8 else 0 := by
  obtain ⟨h1, even, m0, round, h2⟩ := h
  have hm : 2 ≤ m := by omega
  have up : ∀ (T : Finset A) (g : ℕ), g + 1 < m → count (shift m ℓ) T g = count ℓ T (g + 1) :=
    fun T g hg => by rw [count_shift hm T (g + 1)]; simp [hg]
  have B' := B.shift hm
  have C' : Core G κ₀ X p {q, r} a (shift m ℓ) κ σ F W fun _ => 0 :=
    C.relabel fun _ _ x y => by rw [shift_eq hm]; omega
  obtain ⟨κ₁, σ₁, T₁, S₁, n₁, C₁, one₁, e1, e2, c₁, d₁⟩ := C'.line hqr B' one hU (N := N)
    (fun g hg => by rw [up _ g (by omega)]; exact hN _ (by omega))
    ⟨fun g hg => by
      rw [up _ g (by omega), up _ g (by omega), up _ (g + 1) (by omega), up _ (g + 1) (by omega),
        up _ (g + 2) (by omega)]
      exact h1 (g + 1) (by omega), Or.inl (by omega)⟩
  -- a place for the last two trades
  have cT : ∀ i, count ℓ T₁ i ≤ (if 0 < i ∧ i < m then 4 else 0) +
      if 1 < i ∧ i + 1 < m then 4 else 0 := fun i => by
    rw [count_shift hm]
    split_ifs with h3 h4 h5 h6 h7 <;> refine (c₁ _).trans ?_ <;> split_ifs <;> omega
  have cS : ∀ i, count ℓ S₁ i ≤ if 0 < i ∧ i + 1 < m then 4 else 0 := fun i => by
    rw [count_shift hm]
    split_ifs with h3 h4 h5 <;> refine (d₁ _).trans ?_ <;> split_ifs <;> omega
  obtain ⟨x, k, hk, hck, l0, l1, l2, z, z1, z2, hF, g1, g2⟩ := exists_free_wrap hqr B hU (F ∪ T₁)
    (W ∪ S₁) hm round hc hV (lt_of_lt_of_le (by
      have k0 := count_union F T₁ (m - 1) (ℓ := ℓ)
      have k1 := count_union F T₁ 0 (ℓ := ℓ)
      have k2 := count_union F T₁ 1 (ℓ := ℓ)
      have k3 := count_union W S₁ (m - 1) (ℓ := ℓ)
      have k4 := count_union W S₁ 0 (ℓ := ℓ)
      have j0 : count ℓ T₁ (m - 1) ≤ 4 := (cT _).trans (by split_ifs <;> omega)
      have j1 : count ℓ T₁ 0 ≤ 0 := (cT _).trans (by simp)
      have j2 : count ℓ T₁ 1 ≤ 4 := (cT _).trans (by split_ifs <;> omega)
      have j3 : count ℓ S₁ (m - 1) ≤ 0 := (cS _).trans (by split_ifs <;> omega)
      have j4 : count ℓ S₁ 0 ≤ 0 := (cS _).trans (by simp)
      omega) (hN 0 (by omega)))
  have s0 : shift m ℓ x = m - 2 := by unfold shift; split_ifs <;> omega
  have s1 : shift m ℓ (x + a) = m - 2 + 1 := by unfold shift; split_ifs; omega
  have s2 : shift m ℓ (x + a + a) ≤ m - 2 := by unfold shift; split_ifs <;> omega
  obtain ⟨f, hf, f', hf', κ₂, σ₂, n₂, C₂, one₂, e3, e4⟩ := C₁.wrap hqr B' one₁ (k := m - 2)
    (by omega) (by omega) s0.le s1 s2 hc hk hck z z1 z2 hF g1 g2
  rw [Finset.union_assoc, Finset.union_assoc] at C₂
  -- the points of these two trades
  have lf := B.flat f hf x
  have lf' := B.flat f' hf' x
  have lfa : ℓ (x + f + a) = 0 := by rw [add_right_comm, B.flat f hf, l1]
  have lfa' : ℓ (x + f' + a) = 0 := by rw [add_right_comm, B.flat f' hf', l1]
  have lfa2 : ℓ (x + f' + a + a) = 1 := by
    rw [add_right_comm x f' a, add_right_comm, B.flat f' hf', l2]
  have t : ∀ i, count ℓ (touched x f f' a) i ≤ (if i = m - 1 then 2 else 0) +
      (if i = 0 then 3 else 0) + if i = 1 then 2 else 0 := fun i =>
    (count_union _ _ i).trans (add_le_add ((count_union _ _ i).trans (add_le_add
      (count_layer Finset.card_le_two (by simp [l0, lf]) i)
      (count_layer Finset.card_le_three (by simp [l1, lfa, lfa']) i)))
      (count_layer Finset.card_le_two (by simp [l2, lfa2]) i))
  have t' : ∀ i, count ℓ (moved x f f' a) i ≤ (if i = m - 1 then 2 else 0) +
      if i = 0 then 2 else 0 := fun i =>
    (count_union _ _ i).trans (add_le_add (count_layer Finset.card_le_two (by simp [l0, lf]) i)
      (count_layer Finset.card_le_two (by simp [l1, lfa']) i))
  refine ⟨κ₂, σ₂, _, _, fun _ => m - 1, ⟨C₂.fair, C₂.join, C₂.link, C₂.shape, C₂.free, C₂.wh,
    fun i hi x y g => ?_, fun i hi β hβ x y g => C₂.glue i hi β hβ x y ?_, C₂.rest⟩, one₂,
    Nat.sub_add_cancel m0, Nat.sub_add_cancel m0, fun i => ?_, fun i => ?_⟩
  · have g := C₂.across i hi x y g
    have hn : n₂ i = m - 1 := by rcases hi with rfl | rfl <;> omega
    rw [shift_eq hm, hn] at g
    refine g.imp id fun g => ?_
    unfold shift at g
    split_ifs at g <;> omega
  · have hn : n₂ i = m - 1 := by rcases hi with rfl | rfl <;> omega
    rw [shift_eq hm, hn]
    refine g.imp id fun g => ?_
    unfold shift
    split_ifs <;> omega
  · have k0 := count_union T₁ (touched x f f' a) i (ℓ := ℓ)
    have k1 := cT i
    have k2 := t i
    clear * - k0 k1 k2 hm
    split_ifs at k1 k2 ⊢ <;> omega
  · have k0 := count_union S₁ (moved x f f' a) i (ℓ := ℓ)
    have k1 := cS i
    have k2 := t' i
    clear * - k0 k1 k2 hm
    split_ifs at k1 k2 ⊢ <;> omega

/-- **A line of any number of layers**, with one of the two ways for an even number. -/
theorem Core.line_or [Fintype A] [DecidableEq ι] (hqr : q ≠ r)
    (B : Setting G κ₀ p {q, r} a m ℓ U) (C : Core G κ₀ X p {q, r} a ℓ κ σ F W fun _ => 0)
    (one : Strands.One (Equiv.addRight a) σ) (hU : U.card ≤ 4) {N : ℕ}
    (hN : ∀ g < m, N ≤ count ℓ Finset.univ g) {c : A} (hc : c ∈ U)
    (hV : ∀ v ∉ V, (part G κ₀ q).Adj v (v + c)) (h : Line a m ℓ U F W N ∨ Wrap a m ℓ F W V N) :
    ∃ κ' σ' T T' n', Core G κ₀ X p {q, r} a ℓ κ' σ' (F ∪ T) (W ∪ T') n' ∧
      Strands.One (Equiv.addRight a) σ' ∧ n' q + 1 = m ∧ n' r + 1 = m ∧
      (∀ i, count ℓ T i ≤ if i < m then 8 else 0) ∧
      ∀ i, count ℓ T' i ≤ if i < m then 8 else 0 := by
  rcases h with h | h
  · obtain ⟨κ', σ', T, T', n', C', o, e1, e2, c1, c2⟩ := C.line hqr B one hU hN h
    exact ⟨κ', σ', T, T', n', C', o, e1, e2, fun i => (c1 i).trans (by split_ifs <;> omega),
      fun i => (c2 i).trans (by split_ifs <;> omega)⟩
  · exact C.line_wrap hqr B one hU hN hc hV h

omit [AddCommGroup A] in
theorem count_ne (T : Finset A) {i j : ℕ} (h : i ≠ j) : count ℓ T i + count ℓ T j ≤ T.card := by
  rw [count, count, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (by grind)
  · rw [Finset.disjoint_left]; grind

end HostLayers
