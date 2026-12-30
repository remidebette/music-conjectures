module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours
public import MusicConjectures.Paths.PairedLayers
public import MusicConjectures.Paths.SwitchedCrossing

/-!
# Steps taken two by two, with two classes for each pair

`a`, `b`, `c`, `d` are four steps that generate a finite commutative group. The steps `a` and `b`
generate a subgroup `H` with two classes, and the steps `c` and `d` a subgroup `L` with two classes.
In each class of `H`, `a` and `b` give two cycles that go through it, and `c` and `d` do the same in
each class of `L` (four neighbours, `FourNeighbours.lean`). A trade on a square of an edge of the
first pair and an edge of the second joins two classes of `H` and two classes of `L` at the same
time. Two trades are enough.

The smallest example that the theorems named in `EightNeighbours.lean` leave has 16 elements:
triples `(i, j, k)` with `i` modulo 4, `j` and `k` modulo 2, and the steps (1, 0, 0), (1, 0, 1) for
one pair, (1, 1, 0), (1, 1, 1) for the other. No two of these steps generate the group. On a note
clock there is only one subgroup with two classes, so there are no such pairs.

These theorems are parts of the case of eight neighbours of a question of B. Alspach (Research
problem 59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4).

* `layers`: a graph for each class of `H`; `doubled`: the same graph in both.
* `Link`: a square where a colour of `H` and a colour of `L` can trade.
* `exists_links`: the copies can be placed so that two trades suit the four colours.
* **`isHamiltonDecomposableInto_of_index_two`**: the graph of the four steps splits into four
  Hamilton cycles. Nothing is asked of the size of the group.
-/

@[expose] public section

namespace PairedSteps

open SimpleGraph EdgeColours ColourSwitch

variable {A : Type*} [AddCommGroup A] {a b c d ρ σ x y z s t : A} {H L : AddSubgroup A}

/-! ### A graph in both classes -/

/-- The graph `C` on `H`, and the graph `C'`, also on `H`, moved by `ρ`. -/
def layers (C C' : SimpleGraph H) (ρ : A) : SimpleGraph A where
  Adj x y := ∃ u v : H, (C.Adj u v ∧ x = u ∧ y = v) ∨ (C'.Adj u v ∧ x = u + ρ ∧ y = v + ρ)
  symm := ⟨fun _ _ ⟨u, v, h⟩ => ⟨v, u, h.imp (fun h => ⟨h.1.symm, h.2.symm⟩)
    fun h => ⟨h.1.symm, h.2.symm⟩⟩⟩
  loopless := ⟨fun x ⟨u, v, h⟩ => by
    rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
    exacts [h.ne (Subtype.ext (h1.symm.trans h2)),
      h.ne (Subtype.ext (add_right_cancel (h1.symm.trans h2)))]⟩

/-- The graph `C` on `H`, and its copy moved by `ρ`. -/
abbrev doubled (C : SimpleGraph H) (ρ : A) : SimpleGraph A := layers C C ρ

variable {C D C' D' : SimpleGraph H} {E E' : SimpleGraph L}

theorem adj_of_adj {u v : H} (h : C.Adj u v) : (layers C C' ρ).Adj u v :=
  ⟨u, v, Or.inl ⟨h, rfl, rfl⟩⟩

theorem adj_of_adj_add {u v : H} (h : C'.Adj u v) : (layers C C' ρ).Adj (u + ρ) (v + ρ) :=
  ⟨u, v, Or.inr ⟨h, rfl, rfl⟩⟩

theorem layers_adj_coe (hρ : ρ ∉ H) {u : H} :
    (layers C C' ρ).Adj u y ↔ ∃ v : H, C.Adj u v ∧ y = v := by
  constructor
  · rintro ⟨u', v, ⟨h, h1, h2⟩ | ⟨h, h1, -⟩⟩
    · exact ⟨v, by rwa [Subtype.ext h1], h2⟩
    · exact absurd ((H.add_mem_cancel_left u'.2).1 (h1 ▸ u.2)) hρ
  · rintro ⟨v, h, rfl⟩
    exact adj_of_adj h

theorem layers_adj_add (hρ : ρ ∉ H) {u : H} :
    (layers C C' ρ).Adj (u + ρ) y ↔ ∃ v : H, C'.Adj u v ∧ y = v + ρ := by
  constructor
  · rintro ⟨u', v, ⟨h, h1, -⟩ | ⟨h, h1, h2⟩⟩
    · exact absurd ((H.add_mem_cancel_left u.2).1 (h1 ▸ u'.2)) hρ
    · exact ⟨v, by rwa [Subtype.ext (add_right_cancel h1)], h2⟩
  · rintro ⟨v, h, rfl⟩
    exact adj_of_adj_add h

theorem exists_place (hH : H.index = 2) (hρ : ρ ∉ H) (x : A) : ∃ u : H, x = u ∨ x = u + ρ := by
  by_cases hx : x ∈ H
  · exact ⟨⟨x, hx⟩, Or.inl rfl⟩
  · refine ⟨⟨x - ρ, ?_⟩, Or.inr (by simp)⟩
    rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two hH]
    simp [hx, hρ]

theorem encard_layers (hH : H.index = 2) (hρ : ρ ∉ H) (h : ∀ u, (C.neighborSet u).encard = 2)
    (h' : ∀ u, (C'.neighborSet u).encard = 2) (x : A) :
    ((layers C C' ρ).neighborSet x).encard = 2 := by
  obtain ⟨u, rfl | rfl⟩ := exists_place hH hρ x
  · have e : (layers C C' ρ).neighborSet u = Subtype.val '' C.neighborSet u := by
      ext y
      simp only [mem_neighborSet, layers_adj_coe hρ, Set.mem_image, eq_comm]
    rw [e, Subtype.val_injective.encard_image, h]
  · have e : (layers C C' ρ).neighborSet (u + ρ) =
        (fun v : H => (v : A) + ρ) '' C'.neighborSet u := by
      ext y
      simp only [mem_neighborSet, layers_adj_add hρ, Set.mem_image, eq_comm]
    rw [e, Function.Injective.encard_image
      (fun v w h => Subtype.ext (add_right_cancel h)), h']

theorem encard_doubled (hH : H.index = 2) (hρ : ρ ∉ H)
    (h : ∀ u, (C.neighborSet u).encard = 2) (x : A) :
    ((doubled C ρ).neighborSet x).encard = 2 := encard_layers hH hρ h h x

theorem mem_iff_of_adj (h : (layers C C' ρ).Adj x y) : x ∈ H ↔ y ∈ H := by
  obtain ⟨u, v, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := h
  · simp
  · rw [H.add_mem_cancel_left u.2, H.add_mem_cancel_left v.2]

theorem eq_of_mem_iff (hH : H.index = 2) (hρ : ρ ∉ H) (h : C.Connected)
    (h' : C'.Connected) {β : A → Bool}
    (hβ : ∀ x y, (layers C C' ρ).Adj x y → β x = β y) (hxy : x ∈ H ↔ y ∈ H) : β x = β y := by
  obtain ⟨u, rfl | rfl⟩ := exists_place hH hρ x <;> obtain ⟨v, rfl | rfl⟩ := exists_place hH hρ y
  · exact of_connected h (Q := fun w => β u = β w)
      (fun w w' e h => h.trans (hβ _ _ (adj_of_adj e))) rfl v
  · exact absurd ((H.add_mem_cancel_left v.2).1 (hxy.1 u.2)) hρ
  · exact absurd ((H.add_mem_cancel_left u.2).1 (hxy.2 v.2)) hρ
  · exact of_connected h' (Q := fun w => β (u + ρ) = β (w + ρ))
      (fun w w' e h => h.trans (hβ _ _ (adj_of_adj_add e))) rfl v

theorem disjoint_layers (hH : H.index = 2) (hρ : ρ ∉ H) (h : Disjoint C D)
    (h' : Disjoint C' D') : Disjoint (layers C C' ρ) (layers D D' ρ) := by
  refine disjoint_left.2 fun x y e1 e2 => ?_
  obtain ⟨u, rfl | rfl⟩ := exists_place hH hρ x
  · obtain ⟨v, h1, rfl⟩ := (layers_adj_coe hρ).1 e1
    obtain ⟨w, h2, e⟩ := (layers_adj_coe hρ).1 e2
    exact disjoint_left.1 h _ _ h1 (Subtype.ext e ▸ h2)
  · obtain ⟨v, h1, rfl⟩ := (layers_adj_add hρ).1 e1
    obtain ⟨w, h2, e⟩ := (layers_adj_add hρ).1 e2
    exact disjoint_left.1 h' _ _ h1 (Subtype.ext (add_right_cancel e) ▸ h2)

theorem disjoint_doubled (hH : H.index = 2) (hρ : ρ ∉ H) (h : Disjoint C D) :
    Disjoint (doubled C ρ) (doubled D ρ) := disjoint_layers hH hρ h h

theorem sup_layers (hH : H.index = 2) (hρ : ρ ∉ H) (ha : a ∈ H) (hb : b ∈ H)
    (h : C ⊔ D = circulantGraph {⟨a, ha⟩, ⟨b, hb⟩})
    (h' : C' ⊔ D' = circulantGraph {⟨a, ha⟩, ⟨b, hb⟩}) :
    layers C C' ρ ⊔ layers D D' ρ = circulantGraph {a, b} := by
  have h0 := h
  have key : ∀ {C D : SimpleGraph H}, C ⊔ D = circulantGraph {⟨a, ha⟩, ⟨b, hb⟩} → ∀ u v : H,
      C.Adj u v ∨ D.Adj u v ↔ (circulantGraph {a, b}).Adj (u : A) v := by
    intro C D h u v
    rw [← sup_adj, h]
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      AddSubgroup.coe_sub]
  have mem : ∀ {x y}, (circulantGraph {a, b}).Adj x y → (x ∈ H ↔ y ∈ H) := by
    intro x y h
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have : x - y ∈ H := by
      rcases h.2 with (h | h) | (h | h)
      · exact h ▸ ha
      · exact h ▸ hb
      · rw [← neg_sub, h]; exact H.neg_mem ha
      · rw [← neg_sub, h]; exact H.neg_mem hb
    rw [← sub_add_cancel x y, H.add_mem_cancel_left this]
  have move : ∀ {x y : A}, (circulantGraph {a, b}).Adj (x + ρ) (y + ρ) ↔
      (circulantGraph {a, b}).Adj x y := by
    intro x y; simp [circulantGraph_adj]
  ext x y
  rw [sup_adj]
  obtain ⟨u, rfl | rfl⟩ := exists_place hH hρ x
  · rw [layers_adj_coe hρ, layers_adj_coe hρ, ← exists_or]
    constructor
    · rintro ⟨v, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      exacts [(key h0 u v).1 (Or.inl h), (key h0 u v).1 (Or.inr h)]
    · intro h
      have := (key h0 u ⟨y, (mem h).1 u.2⟩).2 h
      exact ⟨⟨y, _⟩, this.imp (⟨·, rfl⟩) (⟨·, rfl⟩)⟩
  · rw [layers_adj_add hρ, layers_adj_add hρ, ← exists_or]
    constructor
    · rintro ⟨v, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      exacts [move.2 ((key h' u v).1 (Or.inl h)), move.2 ((key h' u v).1 (Or.inr h))]
    · intro h
      obtain ⟨v, rfl | rfl⟩ := exists_place hH hρ y
      · exact absurd ((H.add_mem_cancel_left u.2).1 ((mem h).2 v.2)) hρ
      · exact ⟨v, ((key h' u v).2 (move.1 h)).imp (⟨·, rfl⟩) (⟨·, rfl⟩)⟩

theorem sup_doubled (hH : H.index = 2) (hρ : ρ ∉ H) (ha : a ∈ H) (hb : b ∈ H)
    (h : C ⊔ D = circulantGraph {⟨a, ha⟩, ⟨b, hb⟩}) :
    doubled C ρ ⊔ doubled D ρ = circulantGraph {a, b} := sup_layers hH hρ ha hb h h

/-! ### Squares of an edge of each pair -/

/-- A square at `z` in `H` and `L`, with two edges of the colour `C` in the two classes of `H`, and
two edges of the colour `E` in the two classes of `L`. -/
def Link (C : SimpleGraph H) (E : SimpleGraph L) (ρ σ : A) : Prop :=
  ∃ z ∈ H, z ∈ L ∧ ∃ s ∈ H, s ∉ L ∧ ∃ t ∈ L, t ∉ H ∧
    (doubled C ρ).Adj z (z + s) ∧ (doubled C ρ).Adj (z + t) (z + t + s) ∧
      (doubled E σ).Adj z (z + t) ∧ (doubled E σ).Adj (z + s) (z + s + t)

theorem Link.symm (h : Link C E ρ σ) : Link E C σ ρ :=
  let ⟨z, h1, h2, s, h3, h4, t, h5, h6, h7, h8, h9, h10⟩ := h
  ⟨z, h2, h1, t, h5, h6, s, h3, h4, h9, h10, h7, h8⟩

/-- An edge of step `s` at `z`, in the class of `z`. -/
def Has (C : SimpleGraph H) (s z : A) : Prop := ∃ u v : H, C.Adj u v ∧ z = u ∧ z + s = v

theorem Has.adj (h : Has C s z) : (doubled C ρ).Adj z (z + s) := by
  obtain ⟨u, v, h, h1, h2⟩ := h
  rw [h1] at h2 ⊢
  rw [h2]; exact adj_of_adj h

theorem Has.adj_add (h : Has C s z) (e : x = z + ρ) : (doubled C ρ).Adj x (x + s) := by
  obtain ⟨u, v, h, h1, h2⟩ := h
  rw [e, add_right_comm, h2, h1]; exact adj_of_adj_add h

/-- Of two parts that fill a subgroup, one meets its translate by `b - a` or by `-b - a`, if both
have points that differ by an element made of `a + a` and `b + b`. -/
theorem exists_pair {K : AddSubgroup A} {P Q : A → Prop} (all : ∀ z ∈ K, P z ∨ Q z) (hx : x ∈ K)
    (hP : P x) (hQ : Q y) (h1 : b - a ∈ K) (h2 : -b - a ∈ K)
    (gen : y - x ∈ AddSubgroup.closure {a + a, b + b}) :
    ∃ b', (b' = b ∨ b' = -b) ∧ ∃ z ∈ K, (P z ∧ P (z + (b' - a))) ∨ (Q z ∧ Q (z + (b' - a))) := by
  by_contra! no
  have flip : ∀ {b'}, (b' = b ∨ b' = -b) → b' - a ∈ K → ∀ z ∈ K, (P z ↔ ¬ P (z + (b' - a))) :=
    fun hb he z hz => ⟨(no _ hb z hz).1, fun h => (all z hz).resolve_right fun h' =>
      (no _ hb z hz).2 h' ((all _ (K.add_mem hz he)).resolve_left h)⟩
  have f1 := flip (Or.inl rfl) h1
  have f2 := flip (Or.inr rfl) h2
  have b2 : b + b ∈ K := by
    have := K.sub_mem h1 h2
    rwa [show b - a - (-b - a) = b + b by abel] at this
  have a2 : a + a ∈ K := by
    have := K.neg_mem (K.add_mem h1 h2)
    rwa [show -(b - a + (-b - a)) = a + a by abel] at this
  have key : ∀ g ∈ AddSubgroup.closure {a + a, b + b}, g ∈ K ∧ ∀ z ∈ K, (P z ↔ P (z + g)) := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · refine ⟨a2, fun z hz => ?_⟩
        have k := K.add_mem hz a2
        rw [f1 _ k, f2 _ (K.add_mem k h1), not_not,
          show z + (a + a) + (b - a) + (-b - a) = z by abel]
      · refine ⟨b2, fun z hz => ?_⟩
        rw [f1 _ hz, f2 _ (K.add_mem hz b2), show z + (b + b) + (-b - a) = z + (b - a) by abel]
    | zero => exact ⟨K.zero_mem, fun z _ => by rw [add_zero]⟩
    | add g h _ _ ih ih' =>
      exact ⟨K.add_mem ih.1 ih'.1, fun z hz => by
        rw [ih.2 z hz, ih'.2 _ (K.add_mem hz ih.1), add_assoc]⟩
    | neg g _ ih =>
      exact ⟨K.neg_mem ih.1, fun z hz => by
        rw [ih.2 _ (K.add_mem hz (K.neg_mem ih.1)), neg_add_cancel_right]⟩
  obtain ⟨k, h⟩ := key _ gen
  have hy : y ∈ K := by have := K.add_mem hx k; rwa [add_sub_cancel] at this
  have py : P y := by have := (h x hx).1 hP; rwa [add_sub_cancel] at this
  exact (all _ (K.add_mem hy h1)).elim ((f1 y hy).1 py) ((no b (Or.inl rfl) y hy).2 hQ)

theorem Has.neg (h : Has C s (z - s)) : Has C (-s) z := by
  obtain ⟨u, v, h, h1, h2⟩ := h
  exact ⟨v, u, h.symm, by rw [← h2, sub_add_cancel], by rw [← h1, sub_eq_add_neg]⟩

theorem link (hz : z ∈ H ⊓ L) (hs : s ∈ H ∧ s ∉ L) (ht : t ∈ L ∧ t ∉ H) (h1 : Has C s z)
    (h2 : Has C s x) (e : z + t = x + ρ) (h3 : Has E t z) (h4 : Has E t y) (e' : z + s = y + σ) :
    Link C E ρ σ :=
  ⟨z, hz.1, hz.2, s, hs.1, hs.2, t, ht.1, ht.2, h1.adj, h2.adj_add e, h3.adj, h4.adj_add e'⟩

/-- `Mixed`, for elements of the whole group. -/
theorem of_mixed (h : Mixed (L.addSubgroupOf H) C D) : ∃ s, (s ∈ H ∧ s ∉ L) ∧
    (∃ z ∈ H ⊓ L, Has C s z) ∧ (∃ z ∈ H ⊓ L, Has D s z) ∧ ∀ z ∈ H, Has C s z ∨ Has D s z := by
  obtain ⟨s, hs, ⟨x, hx, h1⟩, ⟨y, hy, h2⟩, h3⟩ := h
  exact ⟨s, ⟨s.2, hs⟩, ⟨x, ⟨x.2, hx⟩, _, _, h1, rfl, rfl⟩, ⟨y, ⟨y.2, hy⟩, _, _, h2, rfl, rfl⟩,
    fun z hz => (h3 ⟨z, hz⟩).imp (⟨_, _, ·, rfl, rfl⟩) (⟨_, _, ·, rfl, rfl⟩)⟩

/-- `Plain`, for elements of the whole group. -/
theorem of_plain (h : Plain (L.addSubgroupOf H) C D) : ∃ a b, (a ∈ H ∧ a ∉ L) ∧ (b ∈ H ∧ b ∉ L) ∧
    (∀ z ∈ H, Has C a z) ∧ (∀ z ∈ H, Has D b z) ∧ ∀ z ∈ H, z ∈ AddSubgroup.zmultiples b := by
  obtain ⟨a, ha, b, hb, h1, h2, -, h4⟩ := h
  refine ⟨a, b, ⟨a.2, ha⟩, ⟨b.2, hb⟩, fun z hz => ⟨_, _, h1 ⟨z, hz⟩, rfl, rfl⟩,
    fun z hz => ⟨_, _, h2 ⟨z, hz⟩, rfl, rfl⟩, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (h4 ⟨z, hz⟩)
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simpa using congrArg Subtype.val hn⟩

/-- One pair has its edges step by step, and the other mixes them. -/
theorem exists_links_of_plain (hL : L.index = 2) (h : Plain (L.addSubgroupOf H) C D)
    (h' : Mixed (H.addSubgroupOf L) E E') : ∃ ρ ∉ H, ∃ σ ∉ L,
      (Link C E ρ σ ∧ Link D E' ρ σ) ∨ (Link C E' ρ σ ∧ Link D E ρ σ) := by
  obtain ⟨a, b, ha, hb, h1, h2, gen⟩ := of_plain h
  obtain ⟨t, ht, ⟨x, hx, hP⟩, ⟨y, hy, hQ⟩, all⟩ := of_mixed h'
  rw [inf_comm] at hx hy
  have two : ∀ {x y}, x + y ∈ L ↔ (x ∈ L ↔ y ∈ L) := AddSubgroup.add_mem_iff_of_index_two hL
  have b2 : b + b ∈ L := two.2 Iff.rfl
  have e1 : b - a ∈ H ⊓ L :=
    ⟨H.sub_mem hb.1 ha.1, by rw [sub_eq_add_neg]; exact two.2 (by simp [ha.2, hb.2])⟩
  have e2 : -b - a ∈ H ⊓ L :=
    ⟨H.sub_mem (H.neg_mem hb.1) ha.1, by rw [sub_eq_add_neg]; exact two.2 (by simp [ha.2, hb.2])⟩
  have even : ∀ z ∈ H ⊓ L, z ∈ AddSubgroup.closure {a + a, b + b} := fun z hz => by
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (gen z hz.1)
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · rw [mul_comm, mul_smul, two_zsmul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) m
    · refine absurd ?_ hb.2
      have h := hz.2
      rw [add_smul, one_smul, mul_comm, mul_smul, two_zsmul] at h
      exact (L.add_mem_cancel_left (L.zsmul_mem b2 m)).1 h
  obtain ⟨b', hb', z, hz, h⟩ := exists_pair (K := H ⊓ L) (fun z hz => all z hz.2) hx hP hQ e1 e2
    (even _ ((H ⊓ L).sub_mem hy hx))
  have nb : b' ∈ H ∧ b' ∉ L := by
    rcases hb' with rfl | rfl
    exacts [hb, ⟨H.neg_mem hb.1, by simpa using hb.2⟩]
  have hD : ∀ z ∈ H, Has D b' z := fun z hz => by
    rcases hb' with rfl | rfl
    exacts [h2 z hz, (h2 _ (H.sub_mem hz hb.1)).neg]
  have e : z + b' = z + (b' - a) + a := by abel
  refine ⟨t, ht.2, a, ha.2, ?_⟩
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inr ⟨link hy ha ht (h1 y hy.1) (h1 y hy.1) rfl hQ hQ rfl,
      link hz nb ht (hD z hz.1) (hD z hz.1) rfl h3 h4 e⟩
  · exact Or.inl ⟨link hx ha ht (h1 x hx.1) (h1 x hx.1) rfl hP hP rfl,
      link hz nb ht (hD z hz.1) (hD z hz.1) rfl h3 h4 e⟩

/-- **Two trades suit the four colours.** -/
theorem exists_links (hH : H.index = 2) (hL : L.index = 2)
    (h : Mixed (L.addSubgroupOf H) C D ∨ Plain (L.addSubgroupOf H) C D)
    (h' : Mixed (H.addSubgroupOf L) E E' ∨ Plain (H.addSubgroupOf L) E E') : ∃ ρ ∉ H, ∃ σ ∉ L,
      (Link C E ρ σ ∧ Link D E' ρ σ) ∨ (Link C E' ρ σ ∧ Link D E ρ σ) := by
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨s, hs, ⟨x, hx, h1⟩, ⟨y, hy, h2⟩, h3⟩ := of_mixed h
    obtain ⟨t, ht, ⟨x', hx', h1'⟩, ⟨y', hy', h2'⟩, h3'⟩ := of_mixed h'
    rw [inf_comm] at hx' hy'
    refine ⟨t, ht.2, s, hs.2, ?_⟩
    have mk : ∀ {F : SimpleGraph H} {F' : SimpleGraph L} {z}, z ∈ H ⊓ L → Has F s z → Has F' t z →
        Link F F' t s := fun hz k k' => link hz hs ht k k rfl k' k' rfl
    -- `C` meets `E` and `D` meets `E'`, or `C` meets `E'` and `D` meets `E`
    by_contra! no
    rcases h3' x hx.2 with k | k
    · rcases h3' y hy.2 with k' | k'
      · rcases h3 y' hy'.1 with l | l
        · exact no.2 (mk hy' l h2') (mk hy h2 k')
        · exact no.1 (mk hx h1 k) (mk hy' l h2')
      · exact no.1 (mk hx h1 k) (mk hy h2 k')
    · rcases h3' y hy.2 with k' | k'
      · exact no.2 (mk hx h1 k) (mk hy h2 k')
      · rcases h3 x' hx'.1 with l | l
        · exact no.1 (mk hx' l h1') (mk hy h2 k')
        · exact no.2 (mk hx h1 k) (mk hx' l h1')
  · obtain ⟨σ, hσ, ρ, hρ, h⟩ := exists_links_of_plain hH h' h
    exact ⟨ρ, hρ, σ, hσ, h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.2.symm, h.1.symm⟩⟩
  · exact exists_links_of_plain hL h h'
  · obtain ⟨a, b, ha, hb, h1, h2, -⟩ := of_plain h
    obtain ⟨c, d, hc, hd, h3, h4, -⟩ := of_plain h'
    have two : ∀ {x y}, x + y ∈ L ↔ (x ∈ L ↔ y ∈ L) := AddSubgroup.add_mem_iff_of_index_two hL
    have two' : ∀ {x y}, x + y ∈ H ↔ (x ∈ H ↔ y ∈ H) := AddSubgroup.add_mem_iff_of_index_two hH
    have e1 : d - c ∈ H := by rw [sub_eq_add_neg]; exact two'.2 (by simp [hc.2, hd.2])
    have e2 : b - a ∈ L := by rw [sub_eq_add_neg]; exact two.2 (by simp [ha.2, hb.2])
    have o : (0 : A) ∈ H ⊓ L := zero_mem _
    exact ⟨c, hc.2, a, ha.2, Or.inl
      ⟨link o ha hc (h1 0 o.1) (h1 0 o.1) rfl (h3 0 o.2) (h3 0 o.2) rfl,
        link o hb hd (h2 0 o.1) (h2 _ e1) (by abel) (h4 0 o.2) (h4 _ e2) (by abel)⟩⟩

/-! ### Four cycles -/

open Classical in
/-- The two classes of a subgroup, numbered. -/
noncomputable def side (K : AddSubgroup A) (x : A) : ℕ := if x ∈ K then 0 else 1

theorem side_le (K : AddSubgroup A) (x : A) : side K x ≤ 1 := by
  unfold side; split_ifs <;> omega

theorem side_eq {K : AddSubgroup A} : side K x = side K y ↔ (x ∈ K ↔ y ∈ K) := by
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp [side, hx, hy]

/-- A colour made of two connected graphs on `H`, one for each class, is one tour in each class. -/
theorem upto_layers {ι : Type*} {G : SimpleGraph A} {κ : Sym2 A → ι} {i : ι} (hH : H.index = 2)
    (hρ : ρ ∉ H) (conn : C.Connected) (conn' : C'.Connected) (e : part G κ i = layers C C' ρ) :
    Upto G κ i (side H) 0 := by
  constructor
  · intro v u h
    rw [e] at h
    exact Or.inl (side_eq.2 (mem_iff_of_adj h))
  · intro β hβ v u h
    rw [e] at hβ
    refine eq_of_mem_iff hH hρ conn conn' hβ (side_eq.1 ?_)
    omega

theorem upto_doubled {ι : Type*} {G : SimpleGraph A} {κ : Sym2 A → ι} {i : ι} (hH : H.index = 2)
    (hρ : ρ ∉ H) (conn : C.Connected) (e : part G κ i = doubled C ρ) :
    Upto G κ i (side H) 0 := upto_layers hH hρ conn conn e

theorem index_addSubgroupOf (hL : L.index = 2) (hσ : σ ∈ H ∧ σ ∉ L) :
    (L.addSubgroupOf H).index = 2 := by
  refine AddSubgroup.index_eq_two_iff.2 ⟨⟨σ, hσ.1⟩, fun u => ?_⟩
  simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add]
  rw [AddSubgroup.add_mem_iff_of_index_two hL]
  simp only [Xor, hσ.2]
  tauto

/-- **Four steps, two by two.** The steps `a` and `b` generate a subgroup with two classes, and so
do the steps `c` and `d`; together the four generate the group. -/
theorem isHamiltonDecomposableInto_of_index_two [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (h1 : (AddSubgroup.closure {a, b}).index = 2) (h2 : (AddSubgroup.closure {c, d}).index = 2)
    (gen : AddSubgroup.closure {a, b, c, d} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  set H := AddSubgroup.closure {a, b} with hH
  set L := AddSubgroup.closure {c, d} with hL
  have aH : a ∈ H := AddSubgroup.subset_closure (by simp)
  have bH : b ∈ H := AddSubgroup.subset_closure (by simp)
  have cL : c ∈ L := AddSubgroup.subset_closure (by simp)
  have dL : d ∈ L := AddSubgroup.subset_closure (by simp)
  -- neither subgroup holds the other
  have big : ∀ K : AddSubgroup A, K.index = 2 → H ≤ K → L ≤ K → False := fun K hK k1 k2 => by
    have : AddSubgroup.closure {a, b, c, d} ≤ K := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl | rfl | rfl)
      exacts [k1 aH, k1 bH, k2 cL, k2 dL]
    rw [gen, top_le_iff] at this
    rw [this, AddSubgroup.index_top] at hK
    omega
  obtain ⟨s, hs⟩ := not_le_iff_exists_mem_notMem.1 fun h => big L h2 h le_rfl
  obtain ⟨t, ht⟩ := not_le_iff_exists_mem_notMem.1 fun h => big H h1 le_rfl h
  obtain ⟨S, vS, s1, s2⟩ := (ab.restrict aH bH).good (closure_pair_eq_top a b)
  obtain ⟨T, vT, t1, t2⟩ := (cd.restrict cL dL).good (closure_pair_eq_top c d)
  obtain ⟨ρ, hρ, σ, hσ, h⟩ := exists_links h1 h2
    (mixed_or_plain (ab.restrict aH bH) (closure_pair_eq_top a b) vS s1 s2
      (index_addSubgroupOf h2 hs))
    (mixed_or_plain (cd.restrict cL dL) (closure_pair_eq_top c d) vT t1 t2
      (index_addSubgroupOf h1 ht))
  obtain ⟨κ, k0, k1, k2, k3⟩ := exists_colour_of_pairs ac ad bc bd
    (disjoint_doubled h1 hρ (disjoint_switched (ab.restrict aH bH) (S := S)))
    (sup_doubled h1 hρ aH bH (sup_switched (ab.restrict aH bH)))
    (disjoint_doubled h2 hσ (disjoint_switched (cd.restrict cL dL) (S := T)))
    (sup_doubled h2 hσ cL dL (sup_switched (cd.restrict cL dL)))
  have fair : Fair (circulantGraph {a, b, c, d}) κ := by
    intro i
    fin_cases i
    · exact k0 ▸ encard_doubled h1 hρ (encard_neighborSet (ab.restrict aH bH) vS)
    · exact k1 ▸ encard_doubled h1 hρ (encard_neighborSet (ab.restrict aH bH).symm vS.symm)
    · exact k2 ▸ encard_doubled h2 hσ (encard_neighborSet (cd.restrict cL dL) vT)
    · exact k3 ▸ encard_doubled h2 hσ (encard_neighborSet (cd.restrict cL dL).symm vT.symm)
  have corner : ∀ {C : SimpleGraph H} {E : SimpleGraph L} {p q : Fin 4},
      part (circulantGraph {a, b, c, d}) κ p = doubled C ρ →
      part (circulantGraph {a, b, c, d}) κ q = doubled E σ → Link C E ρ σ →
      Corner (circulantGraph {a, b, c, d}) κ (side L) (side H) 0 p q := by
    rintro C E p q e e' ⟨z, z1, z2, s, s1, s2, t, t1, t2, l1, l2, l3, l4⟩
    refine ⟨z, z + s, z + t, z + t + s, ⟨by rwa [e], by rwa [e], by rwa [e'], ?_, ?_, ?_⟩, ?_, ?_,
      ?_, ?_⟩
    · rw [e', add_right_comm]; exact l4
    · intro h
      rw [add_assoc, left_eq_add] at h
      exact t2 (by rw [eq_neg_of_add_eq_zero_left h]; exact H.neg_mem s1)
    · intro h
      exact t2 (add_left_cancel h ▸ s1)
    · simp [side, z2]
    · simp [side, L.add_mem_cancel_left z2, s2]
    · simp [side, z1]
    · simp [side, H.add_mem_cancel_left z1, t2]
  obtain ⟨κ', f, o⟩ := exists_one_of_corners (p := 0) (p' := 1) (q := 2) (q' := 3) fair (by decide)
    ⟨upto_doubled h1 hρ s1 k0, upto_doubled h1 hρ s2 k1⟩
    ⟨upto_doubled h2 hσ t1 k2, upto_doubled h2 hσ t2 k3⟩ (side_le L) (side_le H)
    fun k hk => by
      obtain rfl : k = 0 := by omega
      exact h.imp (fun h => ⟨corner k0 k2 h.1, corner k1 k3 h.2⟩)
        fun h => ⟨corner k0 k3 h.1, corner k1 k2 h.2⟩
  refine isHamiltonDecomposableInto f fun i => ?_
  fin_cases i
  exacts [o.1, o.2.1, o.2.2.1, o.2.2.2]

end PairedSteps

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, two pairs of steps with two classes each.** -/
theorem isHamiltonDecomposableInto_of_index_two [DecidableEq A] {S : Finset A} (eight : S.card = 8)
    (neg : ∀ x ∈ S, -x ∈ S) (gen : AddSubgroup.closure (S : Set A) = ⊤) {a b c d : A} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b) (cd : Steps c d) (ac : Steps a c)
    (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (h1 : (AddSubgroup.closure {a, b}).index = 2) (h2 : (AddSubgroup.closure {c, d}).index = 2) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  refine PairedSteps.isHamiltonDecomposableInto_of_index_two ab cd ac ad bc bd h1 h2 ?_
  rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
  intro x hx
  have mem : ∀ y ∈ ({a, b, c, d} : Set A), y ∈ AddSubgroup.closure {a, b, c, d} := fun y hy =>
    AddSubgroup.subset_closure hy
  rcases (EdgeColours.mem_iff_of_eight eight neg ha hb hc hd ab cd ac ad bc bd x).1 hx with h | h
  · exact mem x (by simpa using h)
  · exact neg_mem_iff.1 (mem (-x) (by simpa using h))

end EightSteps
