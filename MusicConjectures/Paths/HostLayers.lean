module

public import MusicConjectures.Paths.EdgeColours
public import MusicConjectures.Paths.Strands
public import Mathlib.Tactic.Abel

/-!
# A long cycle that joins the layers

The points of a finite commutative group lie in `m` layers, and the step `a` goes from each layer
to the next. One colour `p`, the *host*, is a Hamilton cycle that follows the step `a` almost
everywhere. The other colours in play, those of `Q`, stay in the layers and are one cycle in each.
A trade on the square `x, x + a, x + u, x + u + a` gives two edges `a` of the host to a colour of
`Q`, and joins its cycles in two layers that follow each other.

* `Setting`: what is asked of the colours at the start.
* `Core`: what stays true from one trade to the next, but for the host being one cycle.
* `Core.trade`: one more trade, one more gap closed.
* `State.pair`: two gaps in a row are closed with two trades, taken in one of two orders, that keep
  the host in one piece (`Strands.one_or_one`).
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A ι : Type*} [AddCommGroup A] {G : SimpleGraph A} {κ₀ κ : Sym2 A → ι} {p q : ι}
  {Q : Set ι} {a x u : A} {m : ℕ} {ℓ : A → ℕ} {U : Finset A} {σ : A × Bool → A × Bool}
  {F : Finset A} {n : ι → ℕ}

/-- The point at an end of the strand that goes from `x` to `x + a`. -/
def pt (a : A) (e : A × Bool) : A := if e.2 then e.1 + a else e.1

/-- What is asked at the start: `ℓ` is the number of the layer, `U` the steps inside a layer. -/
structure Setting (G : SimpleGraph A) (κ₀ : Sym2 A → ι) (p : ι) (Q : Set ι) (a : A) (m : ℕ)
    (ℓ : A → ℕ) (U : Finset A) : Prop where
  out : p ∉ Q
  step : a + a ≠ 0
  far : ∀ u ∈ U, u ≠ 0 ∧ u ≠ a ∧ u + a ≠ 0
  up : ∀ x, ℓ x + 1 < m → ℓ (x + a) = ℓ x + 1
  flat : ∀ u ∈ U, ∀ x, ℓ (x + u) = ℓ x
  two : ∀ q ∈ Q, ∀ x, ∃ f ∈ U, ∃ h ∈ U, f ≠ h ∧ (part G κ₀ q).Adj x (x + f) ∧
    (part G κ₀ q).Adj x (x + h)
  edge : ∀ q ∈ Q, ∀ x y, (part G κ₀ q).Adj x y → ℓ x = ℓ y
  lift : ∀ q ∈ Q, ∀ u ∈ U, ∀ x, ℓ x + 1 < m → (part G κ₀ q).Adj x (x + u) →
    (part G κ₀ q).Adj (x + a) (x + a + u)
  whole : ∀ q ∈ Q, ∀ β : A → Bool, (∀ x y, (part G κ₀ q).Adj x y → β x = β y) →
    ∀ x y, ℓ x = ℓ y → β x = β y

/-- What stays true after some trades. `σ` says how the strands of the host are joined, `F` is the
set of the points touched so far, and the colour `q` has closed the gaps below `n q`. -/
structure Core (G : SimpleGraph A) (κ₀ : Sym2 A → ι) (p : ι) (Q : Set ι) (a : A) (ℓ : A → ℕ)
    (κ : Sym2 A → ι) (σ : A × Bool → A × Bool) (F : Finset A) (n : ι → ℕ) : Prop where
  fair : Fair G κ
  join : Joining σ
  link : ∀ e, (part G κ p).Adj (pt a e) (pt a (σ e))
  shape : ∀ y β, σ (y, β) = (y, !β) ∨ ∃ z, σ (y, β) = (z, β) ∧ z ≠ y + a ∧ y ≠ z + a
  free : ∀ v ∉ F, Whole σ v ∧ ∀ w, κ s(v, w) = κ₀ s(v, w)
  across : ∀ q ∈ Q, ∀ x y, (part G κ q).Adj x y →
    ℓ x = ℓ y ∨ (ℓ y = ℓ x + 1 ∧ ℓ x < n q) ∨ (ℓ x = ℓ y + 1 ∧ ℓ y < n q)
  glue : ∀ q ∈ Q, ∀ β : A → Bool, (∀ x y, (part G κ q).Adj x y → β x = β y) →
    ∀ x y, ℓ x = ℓ y ∨ (ℓ y = ℓ x + 1 ∧ ℓ x < n q) → β x = β y
  rest : ∀ i, i ≠ p → i ∉ Q → part G κ i = part G κ₀ i

/-- Only the strand from `v` has the edge from `v` to `v + a`. -/
theorem Core.eq_of_edge (C : Core G κ₀ p Q a ℓ κ σ F n) (ha : a + a ≠ 0) {e : A × Bool} {v : A}
    (h : s(pt a e, pt a (σ e)) = s(v, v + a)) : e.1 = v := by
  obtain ⟨y, β⟩ := e
  rcases C.shape y β with h' | ⟨z, h', h1, h2⟩
  · rw [h', Sym2.eq_iff] at h
    cases β <;> simp only [pt, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
      ite_false] at h ⊢
    · rcases h with ⟨h, -⟩ | ⟨h, h3⟩
      · exact h
      · exact absurd (by rw [h, add_assoc] at h3; simpa using h3) ha
    · rcases h with ⟨h, h3⟩ | ⟨-, h3⟩
      · exact absurd (by rw [h3, add_assoc] at h; simpa using h) ha
      · exact h3
  · rw [h', Sym2.eq_iff] at h
    exfalso
    cases β <;> simp only [pt, ite_true, Bool.false_eq_true, ite_false, add_left_inj] at h
    · rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩
      exacts [h1 h, h2 h]
    · rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩
      exacts [h1 h.symm, h2 h.symm]

variable [DecidableEq A]

omit [AddCommGroup A] in
theorem exch_comm {a b : A} (h : a ≠ b) : exch σ a b = exch σ b a := by
  funext e
  by_cases h1 : e.1 = a
  · simp [exch, h1, h]
  · simp [exch, h1]

/-- **One more trade** closes one more gap for the colour `q`. -/
theorem Core.trade [Finite A] [DecidableEq ι] (B : Setting G κ₀ p Q a m ℓ U)
    (C : Core G κ₀ p Q a ℓ κ σ F n) (hq : q ∈ Q) (hx : ℓ x = n q) (hm : n q + 1 < m) (hu : u ∈ U)
    (w1 : Whole σ x) (w2 : Whole σ (x + u)) (e1 : (part G κ q).Adj x (x + u))
    (e2 : (part G κ q).Adj (x + a) (x + u + a)) :
    Core G κ₀ p Q a ℓ (trade κ p q x (x + a) (x + u) (x + u + a)) (exch σ x (x + u))
      (F ∪ {x, x + a, x + u, x + u + a}) (Function.update n q (n q + 1)) := by
  obtain ⟨u0, u1, u2⟩ := B.far u hu
  have hpq : p ≠ q := fun h => B.out (h ▸ hq)
  have hxu : x ≠ x + u := fun h => u0 (by simpa using h.symm)
  have l1 : ℓ (x + a) = n q + 1 := by rw [B.up x (by omega), hx]
  have l2 : ℓ (x + u) = n q := by rw [B.flat u hu, hx]
  have l3 : ℓ (x + u + a) = n q + 1 := by rw [B.up _ (by omega), l2]
  have p1 : (part G κ p).Adj x (x + a) := by simpa [pt, w1 false] using C.link (x, false)
  have p2 : (part G κ p).Adj (x + u) (x + u + a) := by
    simpa [pt, w2 false] using C.link (x + u, false)
  have S : Square G κ p q x (x + a) (x + u) (x + u + a) :=
    ⟨p1, p2, e1, e2, fun h => u2 (by rw [add_assoc] at h; simpa using h.symm),
      fun h => u1 (by simpa using h.symm)⟩
  have Pq := fun {v w} => S.symm.part_trade (v := v) (u := w) hpq.symm
  rw [← S.trade_symm] at Pq
  refine ⟨C.fair.trade S hpq, C.join.exch hxu w1 w2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, β⟩
    rw [S.part_trade hpq]
    by_cases h1 : y = x
    · subst h1
      rw [exch_left]
      cases β <;> simp [pt]
    by_cases h2 : y = x + u
    · subst h2
      rw [exch_right hxu]
      cases β <;> simp [pt]
    rw [exch_of_ne (e := (y, β)) h1 h2]
    exact Or.inl ⟨C.link _, fun h => h1 (C.eq_of_edge B.step h),
      fun h => h2 (C.eq_of_edge B.step h)⟩
  · intro y β
    by_cases h1 : y = x
    · subst h1
      exact Or.inr ⟨_, exch_left β, fun h => u1 (by simpa using h),
        fun h => u2 (by rw [add_assoc] at h; simpa using h.symm)⟩
    by_cases h2 : y = x + u
    · subst h2
      exact Or.inr ⟨_, exch_right hxu β, fun h => u2 (by rw [add_assoc] at h; simpa using h.symm),
        fun h => u1 (by simpa using h)⟩
    rw [exch_of_ne (e := (y, β)) h1 h2]
    exact C.shape y β
  · intro v hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨hF, h1, h2, h3, h4⟩ := hv
    obtain ⟨g1, g2⟩ := C.free v hF
    refine ⟨g1.exch h1 h3, fun w => ?_⟩
    rw [← g2]
    simp [EdgeColours.trade, h1, h2, h3, h4]
  · intro r hr y z h
    by_cases hrq : r = q
    · subst hrq
      rw [Function.update_self]
      rcases Pq.1 h with ⟨h, -⟩ | h | h
      · have := C.across r hr y z h
        omega
      all_goals
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · have hrp : r ≠ p := fun h => B.out (h ▸ hr)
      rw [part_trade_other hrp hrq S] at h
      rw [Function.update_of_ne hrq]
      exact C.across r hr y z h
  · intro r hr β hβ
    by_cases hrq : r = q
    · subst hrq
      rw [Function.update_self]
      have old := C.glue r hr β (S.merge hpq C.fair (Z := fun v => decide (ℓ v ≤ n r))
        (fun v w h => decide_eq_decide.2 (by have := C.across r hr v w h; omega))
        (by simp [hx, l1]) hβ)
      have new : β x = β (x + a) := hβ _ _ (Pq.2 (Or.inr (Or.inl rfl)))
      intro y z h
      by_cases h' : ℓ y = ℓ z ∨ (ℓ z = ℓ y + 1 ∧ ℓ y < n r)
      · exact old y z h'
      · rw [old y x (Or.inl (by omega)), new, old (x + a) z (Or.inl (by omega))]
    · have hrp : r ≠ p := fun h => B.out (h ▸ hr)
      rw [Function.update_of_ne hrq]
      exact C.glue r hr β fun y z h => hβ y z (by rwa [part_trade_other hrp hrq S])
  · intro i h1 h2
    rw [part_trade_other h1 (fun h => h2 (h ▸ hq)) S, C.rest i h1 h2]

/-- The points touched by two trades in a row. -/
def nine (x f h a : A) : Finset A :=
  {x, x + f, x + h} ∪ {x + a, x + f + a, x + h + a} ∪ {x + a + a, x + f + a + a, x + h + a + a}

/-- **Two gaps in a row** are closed with the host in one piece, near a point `x` where nothing was
touched. -/
theorem Core.pair [Finite A] [DecidableEq ι] (B : Setting G κ₀ p Q a m ℓ U)
    (C : Core G κ₀ p Q a ℓ κ σ F n) (one : Strands.One (Equiv.addRight a) σ) (hq : q ∈ Q)
    (hx : ℓ x = n q) (hm : n q + 2 < m)
    (hF : ∀ f ∈ insert 0 U, x + f ∉ F ∧ x + f + a ∉ F ∧ x + f + a + a ∉ F) :
    ∃ f ∈ U, ∃ h ∈ U, ∃ κ' σ', Core G κ₀ p Q a ℓ κ' σ' (F ∪ nine x f h a)
      (Function.update n q (n q + 2)) ∧ Strands.One (Equiv.addRight a) σ' := by
  obtain ⟨f, hf, h, hh, hfh, e1, e2⟩ := B.two q hq x
  have key : ∀ f ∈ U, ∀ h ∈ U, f ≠ h → (part G κ₀ q).Adj x (x + f) →
      (part G κ₀ q).Adj x (x + h) → ∃ κ', Core G κ₀ p Q a ℓ κ'
        (exch (exch σ (x + f) x) (x + a) (x + h + a)) (F ∪ nine x f h a)
        (Function.update n q (n q + 2)) := by
    intro f hf h hh hfh e1 e2
    have z := hF 0 (Finset.mem_insert_self _ _)
    have z1 := hF f (Finset.mem_insert_of_mem hf)
    have z2 := hF h (Finset.mem_insert_of_mem hh)
    rw [add_zero] at z
    have move : ∀ {v w}, v ∉ F → ((part G κ q).Adj v w ↔ (part G κ₀ q).Adj v w) := fun hv => by
      simp only [part, (C.free _ hv).2]
    have r : ∀ u, x + a + u = x + u + a := fun u => by abel
    have r' : ∀ u, x + a + a + u = x + u + a + a := fun u => by abel
    have f1 := B.lift q hq f hf x (by omega) e1
    have h1 := B.lift q hq h hh x (by omega) e2
    have la : ℓ (x + a) = n q + 1 := by rw [B.up x (by omega), hx]
    have h2 := B.lift q hq h hh (x + a) (by omega) h1
    rw [r] at f1 h1
    rw [r'] at h2
    have C1 := C.trade B hq hx (by omega) hf (C.free _ z.1).1 (C.free _ z1.1).1
      ((move z.1).2 e1) ((move z.2.1).2 f1)
    have lf : ℓ (x + f) = n q := by rw [B.flat f hf, hx]
    have lh : ℓ (x + h) = n q := by rw [B.flat h hh, hx]
    have lfa : ℓ (x + f + a) = n q + 1 := by rw [B.up _ (by omega), lf]
    have lha : ℓ (x + h + a) = n q + 1 := by rw [B.up _ (by omega), lh]
    have laa : ℓ (x + a + a) = n q + 2 := by rw [B.up _ (by omega), la]
    have lhaa : ℓ (x + h + a + a) = n q + 2 := by rw [B.up _ (by omega), lha]
    have ne : ∀ {v w}, ℓ v ≠ ℓ w → v ≠ w := fun h h' => h (congrArg ℓ h')
    have hd : x + h ≠ x + f := fun h => hfh (add_left_cancel h).symm
    have hxh : x + h ≠ x := fun h' => (B.far h hh).1 (by simpa using h')
    have hq' : p ≠ q := fun h => B.out (h ▸ hq)
    -- the edges for the second trade were not touched by the first
    have keep : ∀ {v w}, (part G κ q).Adj v w → s(v, w) ≠ s(x, x + f) →
        s(v, w) ≠ s(x + a, x + f + a) → (part G (EdgeColours.trade κ p q x (x + a) (x + f)
          (x + f + a)) q).Adj v w := by
      intro v w hv h3 h4
      refine ⟨hv.1, ?_⟩
      unfold EdgeColours.trade
      split_ifs with g1 g2
      · rfl
      · exact absurd g2 (by tauto)
      · exact hv.2
    have wa : Whole σ (x + a) := (C.free _ z.2.1).1
    have wha : Whole σ (x + h + a) := (C.free _ z2.2.1).1
    have C2 := C1.trade (x := x + a) (u := h) B hq
      (by rw [Function.update_self, la]) (by rw [Function.update_self]; omega) hh
      (wa.exch (ne (by omega)) (ne (by omega)))
      (by rw [r]; exact wha.exch (ne (by omega)) (ne (by omega)))
      (by
        rw [r]
        refine keep ((move z.2.1).2 h1) (fun g => ?_) (fun g => ?_)
        · rcases Sym2.eq_iff.1 g with ⟨g, -⟩ | ⟨g, -⟩ <;> exact ne (by omega) g
        · rcases Sym2.eq_iff.1 g with ⟨-, g⟩ | ⟨g, g'⟩
          · exact hd (add_right_cancel g)
          · exact hxh (add_right_cancel g'))
      (by
        rw [r h]
        refine keep ((move z.2.2).2 h2) (fun g => ?_) (fun g => ?_) <;>
          rcases Sym2.eq_iff.1 g with ⟨g, -⟩ | ⟨g, -⟩ <;> exact ne (by omega) g)
    rw [r h, Function.update_self, Function.update_idem] at C2
    have hxf : x + f ≠ x := fun h' => (B.far f hf).1 (by simpa using h')
    rw [exch_comm hxf]
    have big : F ∪ {x, x + a, x + f, x + f + a} ∪ {x + a, x + a + a, x + h + a, x + h + a + a} ⊆
        F ∪ nine x f h a := by
      intro v
      simp only [nine, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact ⟨_, C2.fair, C2.join, C2.link, C2.shape, fun v hv => C2.free v fun h' => hv (big h'),
      C2.across, C2.glue, C2.rest⟩
  have z := hF 0 (Finset.mem_insert_self _ _)
  have z1 := hF f (Finset.mem_insert_of_mem hf)
  have z2 := hF h (Finset.mem_insert_of_mem hh)
  rw [add_zero] at z
  have la : ℓ (x + a) = n q + 1 := by rw [B.up x (by omega), hx]
  have lf : ℓ (x + f) = n q := by rw [B.flat f hf, hx]
  have lh : ℓ (x + h) = n q := by rw [B.flat h hh, hx]
  have lfa : ℓ (x + f + a) = n q + 1 := by rw [B.up _ (by omega), lf]
  have lha : ℓ (x + h + a) = n q + 1 := by rw [B.up _ (by omega), lh]
  have := one_or_one C.join one (a := x + f) (b := x) (c := x + h)
    (fun h' => (B.far f hf).1 (by simpa using h')) (fun h' => hfh (add_left_cancel h'))
    (fun h' => (B.far h hh).1 (by simpa using h'.symm))
    ⟨(C.free _ z1.1).1, (C.free _ z1.2.1).1⟩ ⟨(C.free _ z.1).1, (C.free _ z.2.1).1⟩
    ⟨(C.free _ z2.1).1, (C.free _ z2.2.1).1⟩ (by
      intro v hv w hw g
      have g := congrArg ℓ g
      simp only [List.mem_cons, List.not_mem_nil, or_false, Equiv.coe_addRight] at hv hw g
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> omega)
  rcases this with o | o
  · obtain ⟨κ', C'⟩ := key f hf h hh hfh e1 e2
    exact ⟨f, hf, h, hh, κ', _, C', o⟩
  · obtain ⟨κ', C'⟩ := key h hh f hf hfh.symm e2 e1
    exact ⟨h, hh, f, hf, κ', _, C', o⟩

/-! ### Closing all the gaps -/

/-- How many points of `F` are in the layer `i`. -/
def count (ℓ : A → ℕ) (F : Finset A) (i : ℕ) : ℕ := (F.filter fun v => ℓ v = i).card

omit [AddCommGroup A] in
theorem count_union (F F' : Finset A) (i : ℕ) :
    count ℓ (F ∪ F') i ≤ count ℓ F i + count ℓ F' i := by
  rw [count, Finset.filter_union]
  exact Finset.card_union_le _ _

/-- Three points in each of three layers. -/
theorem count_nine (B : Setting G κ₀ p Q a m ℓ U) {f h : A} (hf : f ∈ U) (hh : h ∈ U)
    (hm : ℓ x + 2 < m) (i : ℕ) :
    count ℓ (nine x f h a) i ≤ if ℓ x ≤ i ∧ i ≤ ℓ x + 2 then 3 else 0 := by
  have l0 : ∀ v ∈ ({x, x + f, x + h} : Finset A), ℓ v = ℓ x := by
    simp [B.flat f hf, B.flat h hh]
  have l1 : ∀ v ∈ ({x + a, x + f + a, x + h + a} : Finset A), ℓ v = ℓ x + 1 := by
    have := l0
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at this ⊢
    refine ⟨?_, ?_, ?_⟩ <;> rw [B.up _ (by omega)] <;> omega
  have l2 : ∀ v ∈ ({x + a + a, x + f + a + a, x + h + a + a} : Finset A), ℓ v = ℓ x + 2 := by
    have := l1
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at this ⊢
    refine ⟨?_, ?_, ?_⟩ <;> rw [B.up _ (by omega)] <;> omega
  have one : ∀ (T : Finset A) (g : ℕ), T.card ≤ 3 → (∀ v ∈ T, ℓ v = g) →
      count ℓ T i ≤ if i = g then 3 else 0 := by
    intro T g hT hg
    split_ifs with h
    · exact (Finset.card_filter_le _ _).trans hT
    · rw [count, Finset.filter_false_of_mem fun v hv => by rw [hg v hv]; exact fun h' => h h'.symm]
      simp
  have c := (count_union ({x, x + f, x + h} ∪ {x + a, x + f + a, x + h + a})
    {x + a + a, x + f + a + a, x + h + a + a} i (ℓ := ℓ))
  have c' := (count_union {x, x + f, x + h} {x + a, x + f + a, x + h + a} i (ℓ := ℓ))
  have c0 := one _ _ Finset.card_le_three l0
  have c1 := one _ _ Finset.card_le_three l1
  have c2 := one _ _ Finset.card_le_three l2
  rw [nine]
  split_ifs at c0 c1 c2 ⊢ <;> omega

/-- **Room.** If little was touched in three layers in a row, some place there is free. -/
theorem exists_free [Fintype A] (B : Setting G κ₀ p Q a m ℓ U) (F : Finset A) {g : ℕ}
    (hm : g + 2 < m)
    (room : (U.card + 1) * (count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2)) <
      count ℓ Finset.univ g) :
    ∃ x, ℓ x = g ∧ ∀ f ∈ insert 0 U, x + f ∉ F ∧ x + f + a ∉ F ∧ x + f + a + a ∉ F := by
  by_contra hcon
  push Not at hcon
  let T : A → Finset A := fun f =>
    ((F.filter fun v => ℓ v = g).image fun v => v - f) ∪
    ((F.filter fun v => ℓ v = g + 1).image fun v => v - a - f) ∪
    ((F.filter fun v => ℓ v = g + 2).image fun v => v - a - a - f)
  have hT : ∀ f, (T f).card ≤ count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2) := fun f =>
    (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)) Finset.card_image_le)
  have sub : (Finset.univ.filter fun v => ℓ v = g) ⊆ (insert 0 U).biUnion T := by
    intro x hx
    have hx : ℓ x = g := by simpa using hx
    obtain ⟨f, hf, h⟩ := hcon x hx
    have lf : ℓ (x + f) = g := by
      rcases Finset.mem_insert.1 hf with rfl | hf
      · rw [add_zero, hx]
      · rw [B.flat f hf, hx]
    have l1 : ℓ (x + f + a) = g + 1 := by rw [B.up _ (by omega), lf]
    have l2 : ℓ (x + f + a + a) = g + 2 := by rw [B.up _ (by omega), l1]
    refine Finset.mem_biUnion.2 ⟨f, hf, ?_⟩
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    by_cases h1 : x + f ∈ F
    · exact Or.inl (Or.inl ⟨_, ⟨h1, lf⟩, by abel⟩)
    by_cases h2 : x + f + a ∈ F
    · exact Or.inl (Or.inr ⟨_, ⟨h2, l1⟩, by abel⟩)
    · exact Or.inr ⟨_, ⟨h h1 h2, l2⟩, by abel⟩
  have := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun f _ => hT f)
  have h2 := Nat.mul_le_mul_right (count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2))
    (Finset.card_insert_le (0 : A) U)
  exact absurd (this.trans h2) (not_le.2 room)

/-- **All the gaps of one colour from the gap `s` on**, two at a time. -/
theorem Core.close [Fintype A] [DecidableEq ι] (B : Setting G κ₀ p Q a m ℓ U)
    (C : Core G κ₀ p Q a ℓ κ σ F n) (one : Strands.One (Equiv.addRight a) σ) (hq : q ∈ Q)
    {s : ℕ} (hn : n q = s)
    (room : ∀ g, g + 2 < m → (U.card + 1) *
      (count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2) + 3) < count ℓ Finset.univ g) :
    ∀ t, s + 2 * t < m → ∃ κ' σ' F', Core G κ₀ p Q a ℓ κ' σ' F' (Function.update n q (s + 2 * t)) ∧
      Strands.One (Equiv.addRight a) σ' ∧ ∀ i, count ℓ F' i ≤ count ℓ F i +
        if i < s + 2 * t then 6 else if i = s + 2 * t then 3 else 0
  | 0, _ => ⟨κ, σ, F, by rw [mul_zero, add_zero, ← hn, Function.update_eq_self]; exact C, one,
      fun _ => Nat.le_add_right _ _⟩
  | t + 1, ht => by
    obtain ⟨κ', σ', F', C', one', h⟩ := Core.close B C one hq hn room t (by omega)
    have h0 := h (s + 2 * t)
    have h1 := h (s + 2 * t + 1)
    have h2 := h (s + 2 * t + 2)
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1 h2
    obtain ⟨x, hx, free⟩ := exists_free B F' (g := s + 2 * t) (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans_lt (room (s + 2 * t) (by omega)))
    obtain ⟨f, hf, h', hh, κ'', σ'', C'', one''⟩ := C'.pair B one' hq (x := x)
      (by rw [Function.update_self, hx]) (by rw [Function.update_self]; omega) free
    rw [Function.update_self, Function.update_idem] at C''
    refine ⟨κ'', σ'', _, C'', one'', fun i => ?_⟩
    have c1 := count_union F' (nine x f h' a) i (ℓ := ℓ)
    have c2 := count_nine B hf hh (x := x) (by omega) i
    have c3 := h i
    rw [hx] at c2
    split_ifs at c2 c3 ⊢ <;> omega

omit [DecidableEq A] in
/-- The host is one cycle. -/
theorem Core.host (C : Core G κ₀ p Q a ℓ κ σ F n) (one : Strands.One (Equiv.addRight a) σ) :
    EdgeColours.One G κ p := by
  intro β hβ v w
  refine one (fun e => β (pt a e)) ⟨?_, fun e => (hβ _ _ (C.link e)).symm⟩ (v, false) (w, false)
  rintro ⟨y, _ | _⟩ <;> simp [tie, pt]

omit [DecidableEq A] in
/-- A colour that has closed all the gaps is one cycle. -/
theorem Core.all (C : Core G κ₀ p Q a ℓ κ σ F n) (hq : q ∈ Q) (hn : n q + 1 = m)
    (lt : ∀ x, ℓ x < m) (ex : ∀ g < m, ∃ x, ℓ x = g) : EdgeColours.One G κ q := by
  intro β hβ
  have g := C.glue q hq β hβ
  have key : ∀ i < m, ∀ x y, ℓ x = 0 → ℓ y = i → β x = β y := by
    intro i
    induction i with
    | zero => exact fun _ x y h1 h2 => g x y (Or.inl (by omega))
    | succ i ih =>
      intro hi x y h1 h2
      obtain ⟨z, hz⟩ := ex i (by omega)
      exact (ih (by omega) x z h1 hz).trans (g z y (Or.inr (by omega)))
  intro x y
  obtain ⟨z, hz⟩ := ex 0 (by have := lt x; omega)
  exact (key _ (lt x) z x hz rfl).symm.trans (key _ (lt y) z y hz rfl)

/-- **Two colours in the layers**, both with the gaps below `s` closed: enough room in the layers
turns the host and the two colours into one cycle each, and leaves the other colours as they are,
if the number of the other gaps is even. -/
theorem Core.exists_one [Fintype A] [DecidableEq ι] {q r : ι} (hqr : q ≠ r)
    (B : Setting G κ₀ p {q, r} a m ℓ U) (C : Core G κ₀ p {q, r} a ℓ κ σ F n)
    (one : Strands.One (Equiv.addRight a) σ) {s t : ℕ} (hs : n q = s ∧ n r = s)
    (hm : m = s + 2 * t + 1) (lt : ∀ x, ℓ x < m)
    (room : ∀ g < m, (U.card + 1) * (F.card + 21) < count ℓ Finset.univ g) :
    ∃ κ, Fair G κ ∧ EdgeColours.One G κ p ∧ EdgeColours.One G κ q ∧ EdgeColours.One G κ r ∧
      ∀ i, i ≠ p → i ≠ q → i ≠ r → part G κ i = part G κ₀ i := by
  have three : ∀ g, count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2) ≤ F.card := by
    intro g
    rw [count, count, count, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (by grind)
    · rw [Finset.disjoint_left]; grind
    · rw [Finset.disjoint_left]; grind
  subst hm
  obtain ⟨κ₁, σ₁, F₁, C₁, one₁, h₁⟩ := C.close B one (q := q) (by simp) hs.1
    (fun g hg => (Nat.mul_le_mul_left _ (by have := three g; omega)).trans_lt (room g (by omega)))
    t (by omega)
  obtain ⟨κ₂, σ₂, F₂, C₂, one₂, -⟩ := C₁.close B one₁ (q := r) (by simp)
    (by rw [Function.update_of_ne hqr.symm, hs.2])
    (fun g hg => (Nat.mul_le_mul_left _ (by
      have := three g
      have h0 := h₁ g
      have h1 := h₁ (g + 1)
      have h2 := h₁ (g + 2)
      split_ifs at h0 h1 h2 <;> omega)).trans_lt (room g (by omega)))
    t (by omega)
  have ex : ∀ g < s + 2 * t + 1, ∃ x, ℓ x = g := fun g hg => by
    have : 0 < count ℓ Finset.univ g := (Nat.zero_le _).trans_lt (room g hg)
    obtain ⟨x, hx⟩ := Finset.card_pos.1 this
    exact ⟨x, by simpa using hx⟩
  exact ⟨κ₂, C₂.fair, C₂.host one₂,
    C₂.all (by simp) (by rw [Function.update_of_ne hqr, Function.update_self]) lt ex,
    C₂.all (by simp) (by rw [Function.update_self]) lt ex,
    fun i h1 h2 h3 => C₂.rest i h1 (by simp [h2, h3])⟩

end HostLayers
