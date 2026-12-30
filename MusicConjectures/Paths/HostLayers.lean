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
* `Core.pair`: two gaps in a row are closed with two trades, taken in one of two orders, that keep
  the host in one piece (`Strands.one_or_one`).
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands

variable {A ι : Type*} [AddCommGroup A] {G : SimpleGraph A} {κ₀ κ : Sym2 A → ι} {p q : ι}
  {Q : Set ι} {a x u : A} {m : ℕ} {ℓ : A → ℕ} {U : Finset A} {σ : A × Bool → A × Bool}
  {F W : Finset A} {n : ι → ℕ} {X : ι → SimpleGraph A}

/-- The point at an end of the strand that goes from `x` to `x + a`. -/
def pt (a : A) (e : A × Bool) : A := if e.2 then e.1 + a else e.1

/-- What is asked at the start: `ℓ` is the number of the layer, `U` the steps inside a layer. -/
structure Setting (G : SimpleGraph A) (κ₀ : Sym2 A → ι) (p : ι) (Q : Set ι) (a : A) (m : ℕ)
    (ℓ : A → ℕ) (U : Finset A) : Prop where
  out : p ∉ Q
  step : a + a ≠ 0
  far : ∀ u ∈ U, u ≠ 0 ∧ u ≠ a ∧ u + a ≠ 0
  fair : Fair G κ₀
  up : ∀ x, ℓ x + 1 < m → ℓ (x + a) = ℓ x + 1
  flat : ∀ u ∈ U, ∀ x, ℓ (x + u) = ℓ x
  two : ∀ q ∈ Q, ∀ x, ∃ f ∈ U, ∃ h ∈ U, f ≠ h ∧ (part G κ₀ q).Adj x (x + f) ∧
    (part G κ₀ q).Adj x (x + h)
  lift : ∀ q ∈ Q, ∀ u ∈ U, ∀ x, ℓ x + 1 < m → (part G κ₀ q).Adj x (x + u) →
    (part G κ₀ q).Adj (x + a) (x + a + u)

/-- What stays true after some trades. `σ` says how the strands of the host are joined. The colours
at a point have changed only for the points of `F`, and all strands are whole but those of `W`. The
colour `q` has joined the layers up to the number `n q`, and `X` has the colours that take no
part. -/
structure Core (G : SimpleGraph A) (κ₀ : Sym2 A → ι) (X : ι → SimpleGraph A) (p : ι) (Q : Set ι)
    (a : A) (ℓ : A → ℕ) (κ : Sym2 A → ι) (σ : A × Bool → A × Bool) (F W : Finset A)
    (n : ι → ℕ) : Prop where
  fair : Fair G κ
  join : Joining σ
  link : ∀ e, (part G κ p).Adj (pt a e) (pt a (σ e))
  shape : ∀ y β, σ (y, β) = (y, !β) ∨ ∃ z, σ (y, β) = (z, β) ∧ z ≠ y + a ∧ y ≠ z + a
  free : ∀ v ∉ F, ∀ w, κ s(v, w) = κ₀ s(v, w)
  wh : ∀ v ∉ W, Whole σ v
  across : ∀ q ∈ Q, ∀ x y, (part G κ q).Adj x y →
    ℓ x = ℓ y ∨ (ℓ x ≤ n q ∧ ℓ y ≤ n q)
  glue : ∀ q ∈ Q, ∀ β : A → Bool, (∀ x y, (part G κ q).Adj x y → β x = β y) →
    ∀ x y, ℓ x = ℓ y ∨ (ℓ x ≤ n q ∧ ℓ y ≤ n q) → β x = β y
  rest : ∀ i, i ≠ p → i ∉ Q → part G κ i = X i

/-- Only the strand from `v` has the edge from `v` to `v + a`. -/
theorem Core.eq_of_edge (C : Core G κ₀ X p Q a ℓ κ σ F W n) (ha : a + a ≠ 0) {e : A × Bool} {v : A}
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

/-- **One more trade** joins one more layer for the colour `q`: one end of the edge `x, x + a` is
in this layer, and the other in a layer that `q` has joined. -/
theorem Core.trade_of [Finite A] [DecidableEq ι] (B : Setting G κ₀ p Q a m ℓ U)
    (C : Core G κ₀ X p Q a ℓ κ σ F W n) (hq : q ∈ Q)
    (hx : (ℓ x ≤ n q ∧ ℓ (x + a) = n q + 1) ∨ (ℓ x = n q + 1 ∧ ℓ (x + a) ≤ n q))
    (hu : u ∈ U) (w1 : Whole σ x) (w2 : Whole σ (x + u)) (e1 : (part G κ q).Adj x (x + u))
    (e2 : (part G κ q).Adj (x + a) (x + u + a)) :
    Core G κ₀ X p Q a ℓ (trade κ p q x (x + a) (x + u) (x + u + a)) (exch σ x (x + u))
      (F ∪ {x, x + a, x + u, x + u + a}) (W ∪ {x, x + u}) (Function.update n q (n q + 1)) := by
  obtain ⟨u0, u1, u2⟩ := B.far u hu
  have hpq : p ≠ q := fun h => B.out (h ▸ hq)
  have hxu : x ≠ x + u := fun h => u0 (by simpa using h.symm)
  have l2 : ℓ (x + u) = ℓ x := B.flat u hu x
  have l3 : ℓ (x + u + a) = ℓ (x + a) := by rw [add_right_comm, B.flat u hu]
  have p1 : (part G κ p).Adj x (x + a) := by simpa [pt, w1 false] using C.link (x, false)
  have p2 : (part G κ p).Adj (x + u) (x + u + a) := by
    simpa [pt, w2 false] using C.link (x + u, false)
  have S : Square G κ p q x (x + a) (x + u) (x + u + a) :=
    ⟨p1, p2, e1, e2, fun h => u2 (by rw [add_assoc] at h; simpa using h.symm),
      fun h => u1 (by simpa using h.symm)⟩
  have Pq := fun {v w} => S.symm.part_trade (v := v) (u := w) hpq.symm
  rw [← S.trade_symm] at Pq
  refine ⟨C.fair.trade S hpq, C.join.exch hxu w1 w2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro v hv w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨hF, h1, h2, h3, h4⟩ := hv
    rw [← C.free v hF]
    simp [EdgeColours.trade, h1, h2, h3, h4]
  · intro v hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact (C.wh v hv.1).exch hv.2.1 hv.2.2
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
        (by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · simp [h1, h2]) hβ)
      have new : β x = β (x + a) := hβ _ _ (Pq.2 (Or.inr (Or.inl rfl)))
      have low : ∀ y, ℓ y ≤ n r + 1 → β y = β x := fun y h => by
        by_cases h' : ℓ y = ℓ x ∨ (ℓ y ≤ n r ∧ ℓ x ≤ n r)
        · exact old y x h'
        · rw [new]; exact old y (x + a) (by omega)
      rintro y z (h | ⟨h1, h2⟩)
      · exact old y z (Or.inl h)
      · rw [low y h1, low z h2]
    · have hrp : r ≠ p := fun h => B.out (h ▸ hr)
      rw [Function.update_of_ne hrq]
      exact C.glue r hr β fun y z h => hβ y z (by rwa [part_trade_other hrp hrq S])
  · intro i h1 h2
    rw [part_trade_other h1 (fun h => h2 (h ▸ hq)) S, C.rest i h1 h2]

/-- One more trade between two layers that follow each other. -/
theorem Core.trade [Finite A] [DecidableEq ι] (B : Setting G κ₀ p Q a m ℓ U)
    (C : Core G κ₀ X p Q a ℓ κ σ F W n) (hq : q ∈ Q) (hx : ℓ x = n q) (hm : n q + 1 < m)
    (hu : u ∈ U) (w1 : Whole σ x) (w2 : Whole σ (x + u)) (e1 : (part G κ q).Adj x (x + u))
    (e2 : (part G κ q).Adj (x + a) (x + u + a)) :
    Core G κ₀ X p Q a ℓ (EdgeColours.trade κ p q x (x + a) (x + u) (x + u + a)) (exch σ x (x + u))
      (F ∪ {x, x + a, x + u, x + u + a}) (W ∪ {x, x + u}) (Function.update n q (n q + 1)) :=
  C.trade_of B hq (Or.inl ⟨hx.le, by rw [B.up x (by omega), hx]⟩) hu w1 w2 e1 e2

/-- The points whose colours change with two trades in a row. -/
def touched (x f h a : A) : Finset A :=
  {x, x + f} ∪ {x + a, x + f + a, x + h + a} ∪ {x + a + a, x + h + a + a}

theorem touched_eq (F : Finset A) (x f h a : A) :
    F ∪ {x, x + a, x + f, x + f + a} ∪ {x + a, x + a + a, x + h + a, x + h + a + a} =
      F ∪ touched x f h a := by
  ext v
  simp only [touched, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The strands that two trades in a row join in a new way. -/
def moved (x f h a : A) : Finset A := {x, x + f} ∪ {x + a, x + h + a}

/-- **Two gaps in a row** are closed with the host in one piece, near a point `x` where the
strands from `x` and from its two neighbours are whole in two layers. -/
theorem Core.pair [Finite A] [DecidableEq ι] (B : Setting G κ₀ p Q a m ℓ U)
    (C : Core G κ₀ X p Q a ℓ κ σ F W n) (one : Strands.One (Equiv.addRight a) σ) (hq : q ∈ Q)
    (hx : ℓ x = n q) (hm : n q + 2 < m) {f h : A} (hf : f ∈ U) (hh : h ∈ U) (hfh : f ≠ h)
    (e1 : (part G κ₀ q).Adj x (x + f)) (e2 : (part G κ₀ q).Adj x (x + h))
    (z : x ∉ W ∧ x + a ∉ W) (z1 : x + f ∉ W ∧ x + f + a ∉ W) (z2 : x + h ∉ W ∧ x + h + a ∉ W)
    (hF : x ∉ F ∧ x + a ∉ F ∧ x + a + a ∉ F) :
    ∃ f ∈ U, ∃ h ∈ U, ∃ κ' σ', Core G κ₀ X p Q a ℓ κ' σ' (F ∪ touched x f h a)
      (W ∪ moved x f h a) (Function.update n q (n q + 2)) ∧
        Strands.One (Equiv.addRight a) σ' := by
  have wh : ∀ {v}, v ∉ W → Whole σ v := fun hv => C.wh _ hv
  have key : ∀ f ∈ U, ∀ h ∈ U, f ≠ h → (part G κ₀ q).Adj x (x + f) →
      (part G κ₀ q).Adj x (x + h) → x + f ∉ W → x + h + a ∉ W → ∃ κ', Core G κ₀ X p Q a ℓ κ'
        (exch (exch σ (x + f) x) (x + a) (x + h + a)) (F ∪ touched x f h a)
        (W ∪ moved x f h a) (Function.update n q (n q + 2)) := by
    intro f hf h hh hfh e1 e2 z1 z2
    have move : ∀ {v w}, v ∉ F → ((part G κ q).Adj v w ↔ (part G κ₀ q).Adj v w) :=
      fun hv => by simp only [part, C.free _ hv]
    have r : ∀ u, x + a + u = x + u + a := fun u => by abel
    have r' : ∀ u, x + a + a + u = x + u + a + a := fun u => by abel
    have f1 := B.lift q hq f hf x (by omega) e1
    have h1 := B.lift q hq h hh x (by omega) e2
    have la : ℓ (x + a) = n q + 1 := by rw [B.up x (by omega), hx]
    have h2 := B.lift q hq h hh (x + a) (by omega) h1
    rw [r] at f1 h1
    rw [r'] at h2
    have C1 := C.trade B hq hx (by omega) hf (wh z.1) (wh z1)
      ((move hF.1).2 e1) ((move hF.2.1).2 f1)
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
    have wa : Whole σ (x + a) := (wh z.2)
    have wha : Whole σ (x + h + a) := (wh z2)
    have C2 := C1.trade (x := x + a) (u := h) B hq
      (by rw [Function.update_self, la]) (by rw [Function.update_self]; omega) hh
      (wa.exch (ne (by omega)) (ne (by omega)))
      (by rw [r]; exact wha.exch (ne (by omega)) (ne (by omega)))
      (by
        rw [r]
        refine keep ((move hF.2.1).2 h1) (fun g => ?_) (fun g => ?_)
        · rcases Sym2.eq_iff.1 g with ⟨g, -⟩ | ⟨g, -⟩ <;> exact ne (by omega) g
        · rcases Sym2.eq_iff.1 g with ⟨-, g⟩ | ⟨g, g'⟩
          · exact hd (add_right_cancel g)
          · exact hxh (add_right_cancel g'))
      (by
        rw [r h]
        refine keep ((move hF.2.2).2 h2) (fun g => ?_) (fun g => ?_) <;>
          rcases Sym2.eq_iff.1 g with ⟨g, -⟩ | ⟨g, -⟩ <;> exact ne (by omega) g)
    rw [r h, Function.update_self, Function.update_idem] at C2
    have hxf : x + f ≠ x := fun h' => (B.far f hf).1 (by simpa using h')
    rw [exch_comm hxf]
    rw [touched_eq, Finset.union_assoc W] at C2
    exact ⟨_, C2⟩
  have la : ℓ (x + a) = n q + 1 := by rw [B.up x (by omega), hx]
  have lf : ℓ (x + f) = n q := by rw [B.flat f hf, hx]
  have lh : ℓ (x + h) = n q := by rw [B.flat h hh, hx]
  have lfa : ℓ (x + f + a) = n q + 1 := by rw [B.up _ (by omega), lf]
  have lha : ℓ (x + h + a) = n q + 1 := by rw [B.up _ (by omega), lh]
  have := one_or_one C.join one (a := x + f) (b := x) (c := x + h)
    (fun h' => (B.far f hf).1 (by simpa using h')) (fun h' => hfh (add_left_cancel h'))
    (fun h' => (B.far h hh).1 (by simpa using h'.symm))
    ⟨wh z1.1, wh z1.2⟩ ⟨wh z.1, wh z.2⟩ ⟨wh z2.1, wh z2.2⟩ (by
      intro v hv w hw g
      have g := congrArg ℓ g
      simp only [List.mem_cons, List.not_mem_nil, or_false, Equiv.coe_addRight] at hv hw g
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> omega)
  rcases this with o | o
  · obtain ⟨κ', C'⟩ := key f hf h hh hfh e1 e2 z1.1 z2.2
    exact ⟨f, hf, h, hh, κ', _, C', o⟩
  · obtain ⟨κ', C'⟩ := key h hh f hf hfh.symm e2 e1 z2.1 z1.2
    exact ⟨h, hh, f, hf, κ', _, C', o⟩

/-! ### Closing all the gaps -/

/-- How many points of `F` are in the layer `i`. -/
def count (ℓ : A → ℕ) (F : Finset A) (i : ℕ) : ℕ := (F.filter fun v => ℓ v = i).card

omit [AddCommGroup A] in
theorem count_union (F F' : Finset A) (i : ℕ) :
    count ℓ (F ∪ F') i ≤ count ℓ F i + count ℓ F' i := by
  rw [count, Finset.filter_union]
  exact Finset.card_union_le _ _

omit [AddCommGroup A] [DecidableEq A] in
/-- A set in one layer. -/
theorem count_layer {T : Finset A} {g c : ℕ} (hT : T.card ≤ c) (hg : ∀ v ∈ T, ℓ v = g) (i : ℕ) :
    count ℓ T i ≤ if i = g then c else 0 := by
  split_ifs with h
  · exact (Finset.card_filter_le _ _).trans hT
  · rw [count, Finset.filter_false_of_mem fun v hv => by rw [hg v hv]; exact fun h' => h h'.symm]
    simp

/-- Two trades in a row change the colours of at most three points in a layer, and move two strands
in each of two layers. -/
theorem count_touched (B : Setting G κ₀ p Q a m ℓ U) {f h : A} (hf : f ∈ U) (hh : h ∈ U)
    (hm : ℓ x + 2 < m) (i : ℕ) :
    count ℓ (touched x f h a) i ≤
        (if i = ℓ x then 2 else if i = ℓ x + 1 then 3 else if i = ℓ x + 2 then 2 else 0) ∧
      count ℓ (moved x f h a) i ≤ if i = ℓ x ∨ i = ℓ x + 1 then 2 else 0 := by
  have lf := B.flat f hf x
  have lh := B.flat h hh x
  have la := B.up x (by omega)
  have lfa := B.up (x + f) (by omega)
  have lha := B.up (x + h) (by omega)
  have laa := B.up (x + a) (by omega)
  have lhaa := B.up (x + h + a) (by omega)
  have l0 : ∀ v ∈ ({x, x + f} : Finset A), ℓ v = ℓ x := by simp [lf]
  have l1 : ∀ v ∈ ({x + a, x + f + a, x + h + a} : Finset A), ℓ v = ℓ x + 1 := by
    simp [la, lfa, lha, lf, lh]
  have l1' : ∀ v ∈ ({x + a, x + h + a} : Finset A), ℓ v = ℓ x + 1 := by simp [la, lha, lh]
  have l2 : ∀ v ∈ ({x + a + a, x + h + a + a} : Finset A), ℓ v = ℓ x + 2 := by
    simp [laa, lhaa, la, lha, lh]
  have c := count_union ({x, x + f} ∪ {x + a, x + f + a, x + h + a}) {x + a + a, x + h + a + a} i
    (ℓ := ℓ)
  have c' := count_union {x, x + f} {x + a, x + f + a, x + h + a} i (ℓ := ℓ)
  have d := count_union {x, x + f} {x + a, x + h + a} i (ℓ := ℓ)
  have c0 := count_layer Finset.card_le_two l0 i
  have c1 := count_layer Finset.card_le_three l1 i
  have c1' := count_layer Finset.card_le_two l1' i
  have c2 := count_layer Finset.card_le_two l2 i
  rw [touched, moved]
  constructor <;> split_ifs at c0 c1 c1' c2 ⊢ <;> omega

/-- **Room.** If little was touched in three layers in a row, some place there is free. A strand
that is not whole spoils its own place and those of its two neighbours in the colour `q`. -/
theorem exists_free [Fintype A] (B : Setting G κ₀ p Q a m ℓ U) (F W : Finset A) (hq : q ∈ Q)
    {g : ℕ} (hm : g + 2 < m)
    (room : 3 * (count ℓ W g + count ℓ W (g + 1)) +
      (count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2)) < count ℓ Finset.univ g) :
    ∃ x, ℓ x = g ∧ ∃ f ∈ U, ∃ h ∈ U, f ≠ h ∧ (part G κ₀ q).Adj x (x + f) ∧
      (part G κ₀ q).Adj x (x + h) ∧ (x ∉ W ∧ x + a ∉ W) ∧ (x + f ∉ W ∧ x + f + a ∉ W) ∧
      (x + h ∉ W ∧ x + h + a ∉ W) ∧ x ∉ F ∧ x + a ∉ F ∧ x + a + a ∉ F := by
  classical
  let near : A → Finset A := fun v => insert v ((part G κ₀ q).neighborSet v).toFinset
  have hnear : ∀ v, (near v).card ≤ 3 := fun v => by
    refine (Finset.card_insert_le _ _).trans ?_
    have h := B.fair q v
    rw [Set.encard_eq_coe_toFinset_card] at h
    have h : ((part G κ₀ q).neighborSet v).toFinset.card = 2 := by exact_mod_cast h
    omega
  let V : Finset A := (W.filter fun v => ℓ v = g) ∪
    (W.filter fun v => ℓ v = g + 1).image fun v => v - a
  let T : Finset A := (F.filter fun v => ℓ v = g) ∪
    ((F.filter fun v => ℓ v = g + 1).image fun v => v - a) ∪
    ((F.filter fun v => ℓ v = g + 2).image fun v => v - a - a)
  have hV : V.card ≤ count ℓ W g + count ℓ W (g + 1) :=
    (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
  have hT : T.card ≤ count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2) :=
    (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add le_rfl Finset.card_image_le)) Finset.card_image_le)
  have small : (V.biUnion near ∪ T).card < count ℓ Finset.univ g := by
    have h1 := Finset.card_union_le (V.biUnion near) T
    have h2 := Finset.card_biUnion_le_card_mul V near 3 fun v _ => hnear v
    omega
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have hx : ℓ x = g := by simpa using hx
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hx'
  obtain ⟨h1, h2⟩ := hx'
  have la : ∀ y, ℓ y = g → ℓ (y + a) = g + 1 := fun y hy => by rw [B.up y (by omega), hy]
  -- the strands that are met are whole
  have wh : ∀ y, ℓ y = g → x ∈ near y → y ∉ W ∧ y + a ∉ W := fun y hy hn =>
    ⟨fun h => h1 y (by simp [V, h, hy]) hn, fun h => h1 y (by
      simp only [V, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨_, ⟨h, la y hy⟩, add_sub_cancel_right _ _⟩) hn⟩
  obtain ⟨f, hf, h, hh, hfh, e1, e2⟩ := B.two q hq x
  refine ⟨x, hx, f, hf, h, hh, hfh, e1, e2, wh x hx (by simp [near]),
    wh _ (by rw [B.flat f hf, hx]) (by simp [near, e1.symm]),
    wh _ (by rw [B.flat h hh, hx]) (by simp [near, e2.symm]), fun h' => h2 ?_, fun h' => h2 ?_,
    fun h' => h2 ?_⟩ <;> simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  · exact Or.inl (Or.inl ⟨h', hx⟩)
  · exact Or.inl (Or.inr ⟨_, ⟨h', la x hx⟩, by abel⟩)
  · exact Or.inr ⟨_, ⟨h', by rw [B.up _ (by rw [la x hx]; omega), la x hx]⟩, by abel⟩

/-- **All the gaps of one colour from the gap `s` on**, two at a time. The colours change at the
points of `T`, and the strands of `T'` are moved. -/
theorem Core.close [Fintype A] [DecidableEq ι] (B : Setting G κ₀ p Q a m ℓ U)
    (C : Core G κ₀ X p Q a ℓ κ σ F W n) (one : Strands.One (Equiv.addRight a) σ) (hq : q ∈ Q)
    {s : ℕ} (hn : n q = s)
    (room : ∀ g, s ≤ g → g + 2 < m → 3 * (count ℓ W g + count ℓ W (g + 1)) +
      (count ℓ F g + count ℓ F (g + 1) + count ℓ F (g + 2)) + 2 < count ℓ Finset.univ g) :
    ∀ t, s + 2 * t < m → ∃ κ' σ' T T', Core G κ₀ X p Q a ℓ κ' σ' (F ∪ T) (W ∪ T')
        (Function.update n q (s + 2 * t)) ∧ Strands.One (Equiv.addRight a) σ' ∧
      (∀ i, count ℓ T i ≤ (if s ≤ i ∧ i < s + 2 * t then 2 else 0) +
        if s < i ∧ i ≤ s + 2 * t then 2 else 0) ∧
      ∀ i, count ℓ T' i ≤ if s ≤ i ∧ i < s + 2 * t then 2 else 0
  | 0, _ => ⟨κ, σ, ∅, ∅, by
      rw [mul_zero, add_zero, ← hn, Function.update_eq_self, Finset.union_empty,
        Finset.union_empty]
      exact C, one, fun _ => by simp [count], fun _ => by simp [count]⟩
  | t + 1, ht => by
    obtain ⟨κ', σ', T, T', C', one', h, h'⟩ := Core.close B C one hq hn room t (by omega)
    obtain ⟨x, hx, f, hf, k, hk, hfk, e1, e2, z, z1, z2, zF⟩ :=
      exists_free B (F ∪ T) (W ∪ T') hq (g := s + 2 * t) (by omega) (by
        have r := room (s + 2 * t) (by omega) (by omega)
        have k0 := count_union F T (s + 2 * t) (ℓ := ℓ)
        have k1 := count_union F T (s + 2 * t + 1) (ℓ := ℓ)
        have k2 := count_union F T (s + 2 * t + 2) (ℓ := ℓ)
        have k3 := count_union W T' (s + 2 * t) (ℓ := ℓ)
        have k4 := count_union W T' (s + 2 * t + 1) (ℓ := ℓ)
        have h0 : count ℓ T (s + 2 * t) ≤ 2 := (h _).trans (by split_ifs <;> omega)
        have h1 : count ℓ T (s + 2 * t + 1) ≤ 0 := (h _).trans (by split_ifs <;> omega)
        have h2 : count ℓ T (s + 2 * t + 2) ≤ 0 := (h _).trans (by split_ifs <;> omega)
        have h3 : count ℓ T' (s + 2 * t) ≤ 0 := (h' _).trans (by split_ifs <;> omega)
        have h4 : count ℓ T' (s + 2 * t + 1) ≤ 0 := (h' _).trans (by split_ifs <;> omega)
        omega)
    obtain ⟨f, hf, k, hk, κ'', σ'', C'', one''⟩ := C'.pair B one' hq (x := x)
      (by rw [Function.update_self, hx]) (by rw [Function.update_self]; omega) hf hk hfk e1 e2 z z1
      z2 zF
    rw [Function.update_self, Function.update_idem, Finset.union_assoc, Finset.union_assoc] at C''
    refine ⟨κ'', σ'', _, _, C'', one'', fun i => ?_, fun i => ?_⟩
    · have c1 := count_union T (touched x f k a) i (ℓ := ℓ)
      have c2 := (count_touched B hf hk (x := x) (by omega) i).1
      have c3 := h i
      rw [hx] at c2
      split_ifs at c2 c3 ⊢ <;> omega
    · have c1 := count_union T' (moved x f k a) i (ℓ := ℓ)
      have c2 := (count_touched B hf hk (x := x) (by omega) i).2
      have c3 := h' i
      rw [hx] at c2
      split_ifs at c2 c3 ⊢ <;> omega

omit [DecidableEq A] in
/-- The host is one cycle. -/
theorem Core.host (C : Core G κ₀ X p Q a ℓ κ σ F W n) (one : Strands.One (Equiv.addRight a) σ) :
    EdgeColours.One G κ p := by
  intro β hβ v w
  refine one (fun e => β (pt a e)) ⟨?_, fun e => (hβ _ _ (C.link e)).symm⟩ (v, false) (w, false)
  rintro ⟨y, _ | _⟩ <;> simp [tie, pt]

omit [DecidableEq A] in
/-- A colour that has closed all the gaps is one cycle. -/
theorem Core.all (C : Core G κ₀ X p Q a ℓ κ σ F W n) (hq : q ∈ Q) (lt : ∀ x, ℓ x ≤ n q) :
    EdgeColours.One G κ q :=
  fun β hβ x y => C.glue q hq β hβ x y (Or.inr ⟨lt x, lt y⟩)

omit [DecidableEq A] in
/-- **New numbers for the classes**: those that are joined get the same number. -/
theorem Core.relabel (C : Core G κ₀ X p Q a ℓ κ σ F W n) {ℓ' : A → ℕ}
    (h : ∀ q ∈ Q, ∀ x y, ℓ' x = ℓ' y ↔ ℓ x = ℓ y ∨ (ℓ x ≤ n q ∧ ℓ y ≤ n q)) :
    Core G κ₀ X p Q a ℓ' κ σ F W fun _ => 0 :=
  ⟨C.fair, C.join, C.link, C.shape, C.free, C.wh,
    fun q hq x y h' => Or.inl ((h q hq x y).2 (C.across q hq x y h')),
    fun q hq β hβ x y h' => C.glue q hq β hβ x y ((h q hq x y).1 (by omega)), C.rest⟩

end HostLayers
