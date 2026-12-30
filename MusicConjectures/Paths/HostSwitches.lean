module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours
public import KnownResultsPaperLib.Combinatorics.Graph.HamiltonUnion
public import Mathlib.GroupTheory.OrderOfElement
public import MusicConjectures.Paths.HostTurn

/-!
# Two steps that generate the group carry two others

`a`, `b`, `c`, `d` are four steps of a finite commutative group. The steps `a` and `b` give two
Hamilton cycles, by switching the two colours on the squares whose corners are in `S`
(`ColourSwitch.lean`). The steps `c` and `d` generate a subgroup `K`, and the classes of `K` are the
layers; in each, `c` and `d` give two cycles that go through it. The cycle that has most of the
edges of step `a` is the host of `HostLayers.lean`: it joins the layers.

These theorems are parts of the case of eight neighbours
of a question of B. Alspach (Research problem 59, *Discrete Math.* 50 (1984) p. 115,
doi:10.1016/0012-365X(84)90041-4).

* `strands`: how the strands of the host are joined at the start.
* `exists_layer`: the number of the layer of each element.
* **`isHamiltonDecomposableInto_of_host`**: if the layers are large enough for the number of
  switched squares (`Room`), the graph of the four steps splits into four Hamilton cycles.
* **`isHamiltonDecomposableInto_of_pair`**: the same with the numbers of tours of `a` and `b`
  instead of the number of switched squares.
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands ColourSwitch

variable {A : Type*} [AddCommGroup A] {a b c d : A} {S : Set A}

/-! ### The host -/

open Classical in
/-- The joining of the strands of step `a` in the graph `switched a b S`. -/
noncomputable def strands (b : A) (S : Set A) (e : A × Bool) : A × Bool :=
  if e.1 ∈ S then (e.1 + b, e.2) else if e.1 - b ∈ S then (e.1 - b, e.2) else (e.1, !e.2)

theorem strands_cases (y : A) (β : Bool) :
    (y ∈ S ∧ strands b S (y, β) = (y + b, β)) ∨
      (y ∉ S ∧ y - b ∈ S ∧ strands b S (y, β) = (y - b, β)) ∨
      (y ∉ S ∧ y - b ∉ S ∧ strands b S (y, β) = (y, !β)) := by
  by_cases h1 : y ∈ S
  · simp [strands, h1]
  · by_cases h2 : y - b ∈ S <;> simp [strands, h1, h2]

theorem strands_joining (st : Steps a b) (hS : Valid a b S) : Joining (strands b S) := by
  have hb := st.symm.left_ne
  constructor
  · rintro ⟨y, β⟩
    rcases strands_cases (b := b) (S := S) y β with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩ <;> rw [h]
    · simp [strands, h1, (hS y h1).2]
    · simp [strands, h2]
    · simp [strands, h1, h2]
  · rintro ⟨y, β⟩
    rcases strands_cases (b := b) (S := S) y β with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩ <;>
      rw [h] <;> simp [hb]

theorem strands_link (st : Steps a b) (e : A × Bool) :
    (switched a b S).Adj (pt a e) (pt a (strands b S e)) := by
  obtain ⟨y, β⟩ := e
  rw [switched_adj st]
  rcases strands_cases (b := b) (S := S) y β with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩ <;>
    rw [h] <;> cases β
  · exact Or.inr (Or.inl ⟨rfl, Or.inl h1⟩)
  · exact Or.inr (Or.inl ⟨by simp only [pt, ite_true]; abel, Or.inr (by simpa [pt] using h1)⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h2⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨by simp only [pt, ite_true]; abel, Or.inr ?_⟩))
    simp only [pt, ite_true]
    rwa [show y + a - b - a = y - b by abel]
  · exact Or.inl ⟨rfl, h1, h2⟩
  · refine Or.inr (Or.inr (Or.inl ⟨by simp [pt], ?_⟩))
    simp only [pt, ite_true, add_sub_cancel_right]
    exact ⟨h1, h2⟩

theorem strands_shape (st : Steps a b) (y : A) (β : Bool) :
    strands b S (y, β) = (y, !β) ∨
      ∃ z, strands b S (y, β) = (z, β) ∧ z ≠ y + a ∧ y ≠ z + a := by
  have h1 := st.ne
  have h2 := st.ne_neg
  rcases strands_cases (b := b) (S := S) y β with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · refine Or.inr ⟨_, h, fun h' => h1 (add_left_cancel h').symm, fun h' => h2 ?_⟩
    rw [add_assoc] at h'
    rw [add_comm]
    simpa using h'
  · refine Or.inr ⟨_, h, fun h' => h2 ?_, fun h' => h1 ?_⟩
    · rw [sub_eq_iff_eq_add, add_assoc] at h'
      simpa using h'
    · rw [← sub_eq_iff_eq_add, sub_right_inj] at h'
      exact h'
  · exact Or.inl h

theorem strands_one (st : Steps a b) (conn : (switched a b S).Connected) :
    Strands.One (Equiv.addRight a) (strands b S) := by
  intro P hP
  have t : ∀ x, P (x + a, false) = P (x, true) := fun x => hP.1 (x, true)
  have t' : ∀ x, P (x, false) = P (x - a, true) := fun x => by
    rw [← t, sub_add_cancel]
  have link : ∀ e, P (pt a (strands b S e), false) = P (pt a e, false) := by
    have : ∀ e : A × Bool, P (pt a e, false) = P e := by
      rintro ⟨x, _ | _⟩
      exacts [rfl, t x]
    exact fun e => by rw [this, this, hP.2]
  have step : ∀ x y, (switched a b S).Adj x y → P (x, false) = P (y, false) := by
    have key : ∀ x y, (y = x + a ∧ x ∉ S ∧ x - b ∉ S) ∨ (y = x + b ∧ (x ∈ S ∨ x - a ∈ S)) →
        P (x, false) = P (y, false) := by
      rintro x y (⟨rfl, h1, h2⟩ | ⟨rfl, h | h⟩)
      · simpa [pt, strands, h1, h2] using (link (x, false)).symm
      · simpa [pt, strands, h] using (link (x, false)).symm
      · have := (link (x - a, true)).symm
        simp only [pt, strands, h, ite_true, sub_add_cancel] at this
        rw [this]
        congr 2
        abel
    intro x y h
    rcases (switched_adj st).1 h with h' | h' | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact key _ _ (Or.inl h')
    · exact key _ _ (Or.inr h')
    · exact (key _ _ (Or.inl ⟨(sub_add_cancel x a).symm, h'⟩)).symm
    · exact (key _ _ (Or.inr ⟨(sub_add_cancel x b).symm, h'⟩)).symm
  have all : ∀ x y, P (x, false) = P (y, false) := by
    intro x y
    obtain ⟨w⟩ := conn.preconnected x y
    induction w with
    | nil => rfl
    | cons h _ ih => exact (step _ _ h).trans ih
  have low : ∀ e : A × Bool, P e = P (0, false) := by
    rintro ⟨x, _ | _⟩
    · exact all _ _
    · rw [← t]; exact all _ _
  exact fun e e' => (low e).trans (low e').symm

/-! ### The layers -/

/-- The classes of `K` in the order of the multiples of `a`. -/
theorem exists_layer [Finite A] {K : AddSubgroup A} (gen : K ⊔ AddSubgroup.zmultiples a = ⊤) :
    ∃ ℓ : A → ℕ, (∀ x, ℓ x < K.index) ∧ (∀ x, x - ℓ x • a ∈ K) ∧
      ∀ x, ∀ i < K.index, x - i • a ∈ K → ℓ x = i := by
  classical
  let z : A ⧸ K := a
  have top : AddSubgroup.zmultiples z = ⊤ := by
    have h : (K ⊔ AddSubgroup.zmultiples a).map (QuotientAddGroup.mk' K) = ⊤ := by
      rw [gen]
      exact AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective K)
    rwa [AddSubgroup.map_sup, AddMonoidHom.map_zmultiples, (AddSubgroup.map_eq_bot_iff _).2
      (by rw [QuotientAddGroup.ker_mk']), bot_sup_eq] at h
  have ord : addOrderOf z = K.index := by
    rw [← Nat.card_zmultiples, top, AddSubgroup.card_top]
    rfl
  have mem : ∀ (x : A) (i : ℕ), x - i • a ∈ K ↔ i • z = x := fun x i => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, neg_add_eq_sub]
  have ex : ∀ x : A, ∃ i < K.index, x - i • a ∈ K := fun x => by
    have h : (x : A ⧸ K) ∈ AddSubgroup.zmultiples z := top ▸ AddSubgroup.mem_top _
    rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at h
    obtain ⟨i, hi, h⟩ := h
    exact ⟨i, ord ▸ Finset.mem_range.1 hi, (mem x i).2 h⟩
  choose ℓ h1 h2 using ex
  refine ⟨ℓ, h1, h2, fun x i hi h => ?_⟩
  exact nsmul_injOn_Iio_addOrderOf (x := z) (by simpa [ord] using h1 x) (by simpa [ord] using hi)
    (((mem x _).1 (h2 x)).trans ((mem x i).1 h).symm)

/-- The number of layers is odd, or `m a` is not the difference of two of the steps `0`, `±c`,
`±d`, where `m` is the number of layers; and the layers are large enough for `s` switched
squares. -/
def Room (a c d : A) (s : ℕ) : Prop :=
  ((AddSubgroup.closure {c, d}).index % 2 = 1 ∧
      5 * (2 * s + 21) < Nat.card (AddSubgroup.closure {c, d})) ∨
    ((AddSubgroup.closure {c, d}).index % 2 = 0 ∧
      5 * (4 * s + 29) < Nat.card (AddSubgroup.closure {c, d}) ∧
      ∀ u ∈ ({0, c, -c, d, -d} : Set A), ∀ v ∈ ({0, c, -c, d, -d} : Set A),
        (AddSubgroup.closure {c, d}).index • a + u ≠ v)

/-- **Two steps that generate carry two others.** -/
theorem isHamiltonDecomposableInto_of_host [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d) (hS : Valid a b S)
    (one : (switched a b S).Connected) (two : (switched b a S).Connected)
    (gen : AddSubgroup.closure {c, d} ⊔ AddSubgroup.zmultiples a = ⊤)
    (room : Room a c d S.ncard) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  classical
  have := Fintype.ofFinite A
  rw [Room] at room
  set K := AddSubgroup.closure {c, d} with hK
  obtain ⟨ℓ, lt, mem, uniq⟩ := exists_layer gen
  have cK : c ∈ K := AddSubgroup.subset_closure (by simp)
  have dK : d ∈ K := AddSubgroup.subset_closure (by simp)
  have flat : ∀ k ∈ K, ∀ x, ℓ (x + k) = ℓ x := fun k hk x =>
    uniq _ _ (lt x) (by rw [add_sub_right_comm]; exact K.add_mem (mem x) hk)
  have flat' : ∀ k ∈ K, ∀ x, ℓ (x - k) = ℓ x := fun k hk x => by
    rw [sub_eq_add_neg, flat _ (K.neg_mem hk)]
  have up : ∀ x, ℓ x + 1 < K.index → ℓ (x + a) = ℓ x + 1 := fun x hx =>
    uniq _ _ hx (by
      rw [add_smul, one_smul, add_sub_add_right_eq_sub]; exact mem x)
  -- the two cycles of the subgroup
  let c' : K := ⟨c, cK⟩
  let d' : K := ⟨d, dK⟩
  have cd' : Steps c' d' := ⟨fun h => cd.left (congrArg Subtype.val h),
    fun h => cd.right (congrArg Subtype.val h), fun h => cd.ne (congrArg Subtype.val h),
    fun h => cd.ne_neg (congrArg Subtype.val h)⟩
  have top : AddSubgroup.closure {c', d'} = ⊤ := by
    have h := AddSubgroup.closure_closure_coe_preimage (k := ({c, d} : Set A))
    rw [← h]
    congr 1
    ext k
    simp [c', d', Subtype.ext_iff]
  obtain ⟨R, hR, r1, r2⟩ := cd'.good top
  -- the same in every layer
  let T : Set A := {x | (⟨x - ℓ x • a, mem x⟩ : K) ∈ R}
  have hT : ∀ (x : A) (k : K), x + k ∈ T ↔ (⟨x - ℓ x • a, mem x⟩ + k : K) ∈ R := fun x k => by
    simp only [T, Set.mem_ofPred_eq, flat _ k.2]
    rw [show (⟨x + k - ℓ x • a, _⟩ : K) = ⟨x - ℓ x • a, mem x⟩ + k from
      Subtype.ext (by simp only [AddSubgroup.coe_add]; abel)]
  have hTa : ∀ x, ℓ x + 1 < K.index → (x + a ∈ T ↔ x ∈ T) := fun x hx => by
    simp only [T, Set.mem_ofPred_eq, up x hx]
    rw [show (⟨x + a - (ℓ x + 1) • a, _⟩ : K) = ⟨x - ℓ x • a, mem x⟩ from
      Subtype.ext (by simp only [add_smul, one_smul]; abel)]
  have vT : Valid c d T := fun x hx => ⟨fun h => (hR _ hx).1 ((hT x c').1 h),
    fun h => (hR _ hx).2 ((hT x d').1 h)⟩
  -- moving an edge along `a`
  have lift : ∀ {c d : A}, c ∈ K → d ∈ K → Steps c d → ∀ u ∈ K, ∀ x, ℓ x + 1 < K.index →
      (switched c d T).Adj x (x + u) → (switched c d T).Adj (x + a) (x + a + u) := by
    intro c d cK dK cd u hu x hx h
    rw [switched_adj cd] at h ⊢
    have m : ∀ k ∈ K, (x + a - k ∈ T ↔ x - k ∈ T) := fun k hk => by
      rw [show x + a - k = x - k + a by abel]
      exact hTa _ (by rw [flat' _ hk]; exact hx)
    have m2 : x + a - c - d ∈ T ↔ x - c - d ∈ T := by
      have := m (c + d) (K.add_mem cK dK)
      rwa [← sub_sub, ← sub_sub] at this
    have m3 : x + a - d - c ∈ T ↔ x - d - c ∈ T := by
      have := m (d + c) (K.add_mem dK cK)
      rwa [← sub_sub, ← sub_sub] at this
    rw [hTa x hx, m c cK, m d dK, m2, m3]
    simpa only [sub_eq_add_neg, add_right_inj] using h
  -- each colour goes through each layer
  have whole : ∀ {c d : A} (cK : c ∈ K) (dK : d ∈ K), Steps c d →
      (switched (⟨c, cK⟩ : K) ⟨d, dK⟩ R).Connected → ∀ β : A → Bool,
      (∀ x y, (switched c d T).Adj x y → β x = β y) → ∀ x y, ℓ x = ℓ y → β x = β y := by
    intro c d cK dK cd conn β hβ x y hxy
    let f : K → A := fun k => x + (k - ⟨x - ℓ x • a, mem x⟩ : K)
    have fT : ∀ k, f k ∈ T ↔ k ∈ R := fun k => by rw [hT, add_sub_cancel]
    have cd'' : Steps (⟨c, cK⟩ : K) ⟨d, dK⟩ := ⟨fun h => cd.left (congrArg Subtype.val h),
      fun h => cd.right (congrArg Subtype.val h), fun h => cd.ne (congrArg Subtype.val h),
      fun h => cd.ne_neg (congrArg Subtype.val h)⟩
    have fa : ∀ k k' : K, f (k + k') = f k + k' := fun k k' => by
      simp only [f, AddSubgroup.coe_sub, AddSubgroup.coe_add]; abel
    have fs : ∀ k k' : K, f (k - k') = f k - k' := fun k k' => by
      simp only [f, AddSubgroup.coe_sub]; abel
    have adj : ∀ k k', (switched (⟨c, cK⟩ : K) ⟨d, dK⟩ R).Adj k k' →
        (switched c d T).Adj (f k) (f k') := by
      intro k k' h
      rw [switched_adj cd''] at h
      rw [switched_adj cd]
      have e1 := fs k ⟨c, cK⟩
      have e2 := fs k ⟨d, dK⟩
      have e3 := fs (k - ⟨c, cK⟩) ⟨d, dK⟩
      have e4 := fs (k - ⟨d, dK⟩) ⟨c, cK⟩
      rw [e1] at e3
      rw [e2] at e4
      simp only at e1 e2 e3 e4
      rw [← e3, ← e4, ← e1, ← e2, fT, fT, fT, fT, fT]
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inl ⟨fa _ _, h⟩
      · exact Or.inr (Or.inl ⟨fa _ _, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    have all : ∀ k k', β (f k) = β (f k') := by
      intro k k'
      obtain ⟨w⟩ := conn.preconnected k k'
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hβ _ _ (adj _ _ h)).trans ih
    have g1 : f ⟨x - ℓ x • a, mem x⟩ = x := by simp [f]
    have g2 : f ⟨y - ℓ y • a, mem y⟩ = y := by
      simp only [f, AddSubgroup.coe_sub, hxy]; abel
    rw [← g1, ← g2]
    exact all _ _
  -- the four colours
  let H : Fin 4 → SimpleGraph A :=
    ![switched a b S, switched b a S, switched c d T, switched d c T]
  have hab := sup_switched (S := S) ab
  have hcd := sup_switched (S := T) cd
  have ha := ab.left_ne
  have far : ∀ {x y}, (circulantGraph {a, b}).Adj x y → ¬ (circulantGraph {c, d}).Adj x y := by
    intro x y h1 h2
    have e1 : ∀ {u v : A}, Steps u v → x - y = u → x - y = v → False :=
      fun s h1 h2 => s.ne (h1.symm.trans h2)
    have e2 : ∀ {u v : A}, Steps u v → x - y = u → y - x = v → False :=
      fun s h1 h2 => s.ne_neg (by rw [← h1, ← h2]; abel)
    have e3 : ∀ {u v : A}, Steps u v → y - x = u → x - y = v → False :=
      fun s h1 h2 => s.ne_neg (by rw [← h1, ← h2]; abel)
    have e4 : ∀ {u v : A}, Steps u v → y - x = u → y - x = v → False :=
      fun s h1 h2 => s.ne (h1.symm.trans h2)
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1.2 with (h | h) | (h | h) <;> rcases h2.2 with (h' | h') | (h' | h')
    exacts [e1 ac h h', e1 ad h h', e2 ac h h', e2 ad h h', e1 bc h h', e1 bd h h', e2 bc h h',
      e2 bd h h', e3 ac h h', e3 ad h h', e4 ac h h', e4 ad h h', e3 bc h h', e3 bd h h',
      e4 bc h h', e4 bd h h']
  have l0 : switched a b S ≤ circulantGraph {a, b} := hab ▸ le_sup_left
  have l1 : switched b a S ≤ circulantGraph {a, b} := hab ▸ le_sup_right
  have l2 : switched c d T ≤ circulantGraph {c, d} := hcd ▸ le_sup_left
  have l3 : switched d c T ≤ circulantGraph {c, d} := hcd ▸ le_sup_right
  have cross : ∀ {X Y : SimpleGraph A}, X ≤ circulantGraph {a, b} → Y ≤ circulantGraph {c, d} →
      Disjoint X Y := fun h1 h2 => disjoint_left.2 fun x y h h' => far (h1 h) (h2 h')
  have disj : Pairwise fun i j => Disjoint (H i) (H j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact disjoint_switched ab
      | exact (disjoint_switched ab).symm
      | exact disjoint_switched cd
      | exact (disjoint_switched cd).symm
      | exact cross ‹_› ‹_›
      | exact (cross ‹_› ‹_›).symm
  have sup : ⨆ i, H i = circulantGraph {a, b, c, d} := by
    have e : circulantGraph {a, b, c, d} = circulantGraph {a, b} ⊔ circulantGraph {c, d} := by
      ext x y
      simp only [circulantGraph_adj, sup_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e, ← hab, ← hcd]
    ext x y
    simp [H, iSup_adj, Fin.exists_fin_succ, or_assoc]
  obtain ⟨κ₀, hκ⟩ := exists_colour (0 : Fin 4) disj sup
  have k0 : part (circulantGraph {a, b, c, d}) κ₀ 0 = switched a b S := hκ 0
  have k1 : part (circulantGraph {a, b, c, d}) κ₀ 1 = switched b a S := hκ 1
  have k2 : part (circulantGraph {a, b, c, d}) κ₀ 2 = switched c d T := hκ 2
  have k3 : part (circulantGraph {a, b, c, d}) κ₀ 3 = switched d c T := hκ 3
  let U : Finset A := {c, -c, d, -d}
  have UK : ∀ u ∈ U, u ∈ K := by simp [U, cK, dK]
  have near : ∀ {c d : A}, Steps c d → c ∈ U → -c ∈ U → d ∈ U → -d ∈ U → Valid c d T → ∀ x,
      ∃ f ∈ U, ∃ h ∈ U, f ≠ h ∧ (switched c d T).Adj x (x + f) ∧
        (switched c d T).Adj x (x + h) := by
    intro c d cd h1 h2 h3 h4 vT x
    obtain ⟨v, w, hvw, e⟩ := Set.encard_eq_two.1 (encard_neighborSet cd vT x)
    have key : ∀ y, (switched c d T).Adj x y → ∃ f ∈ U, y = x + f := by
      intro y h
      rcases (switched_adj cd).1 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [⟨_, h1, h⟩, ⟨_, h3, h⟩, ⟨_, h2, by rw [h]; abel⟩, ⟨_, h4, by rw [h]; abel⟩]
    have hv : (switched c d T).Adj x v := by rw [← mem_neighborSet, e]; simp
    have hw : (switched c d T).Adj x w := by rw [← mem_neighborSet, e]; simp
    obtain ⟨f, hf, rfl⟩ := key v hv
    obtain ⟨h, hh, rfl⟩ := key w hw
    exact ⟨f, hf, h, hh, fun h => hvw (by rw [h]), hv, hw⟩
  have layer : ∀ x y, (circulantGraph {c, d}).Adj x y → ℓ x = ℓ y := by
    intro x y h
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have : y - x ∈ K := by
      rcases h.2 with (h | h) | (h | h)
      · rw [← neg_sub, h]; exact K.neg_mem cK
      · rw [← neg_sub, h]; exact K.neg_mem dK
      · rw [h]; exact cK
      · rw [h]; exact dK
    simpa using (flat _ this x).symm
  have B : Setting (circulantGraph {a, b, c, d}) κ₀ 0 {2, 3} a K.index ℓ U := by
    refine ⟨by simp, ab.left, ?_, up, fun u hu => flat u (UK u hu), ?_, ?_, ?_, ?_⟩
    · have hc := cd.left_ne
      have hd := cd.symm.left_ne
      intro u hu
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨hc, ac.ne.symm, by rw [add_comm]; exact ac.ne_neg⟩
      · exact ⟨neg_ne_zero.2 hc, fun h => ac.ne_neg (by rw [← h]; simp),
          fun h => ac.ne (by rw [neg_add_eq_zero] at h; exact h.symm)⟩
      · exact ⟨hd, ad.ne.symm, by rw [add_comm]; exact ad.ne_neg⟩
      · exact ⟨neg_ne_zero.2 hd, fun h => ad.ne_neg (by rw [← h]; simp),
          fun h => ad.ne (by rw [neg_add_eq_zero] at h; exact h.symm)⟩
    · rintro q (rfl | rfl) x
      · rw [k2]; exact near cd (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) vT x
      · rw [k3]
        exact near cd.symm (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) vT.symm x
    · rintro q (rfl | rfl) x y h
      · rw [k2] at h; exact layer x y (l2 h)
      · rw [k3] at h; exact layer x y (l3 h)
    · rintro q (rfl | rfl) u hu x hx h
      · rw [k2] at h ⊢; exact lift cK dK cd u (UK u hu) x hx h
      · rw [k3] at h ⊢; exact lift dK cK cd.symm u (UK u hu) x hx h
    · rintro q (rfl | rfl) β hβ
      · rw [k2] at hβ; exact whole cK dK cd r1 β hβ
      · rw [k3] at hβ; exact whole dK cK cd.symm r2 β hβ
  let F : Finset A := S.toFinset ∪ S.toFinset.image (· + b)
  have hF : F.card ≤ 2 * S.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    change (S.toFinset ∪ S.toFinset.image (· + b)).card ≤ _
    have h1 := Finset.card_union_le S.toFinset (S.toFinset.image (· + b))
    have h2 := Finset.card_image_le (s := S.toFinset) (f := (· + b))
    omega
  have fair : Fair (circulantGraph {a, b, c, d}) κ₀ := by
    intro i v
    fin_cases i
    · change ((part _ κ₀ 0).neighborSet v).encard = 2
      rw [k0]; exact encard_neighborSet ab hS v
    · change ((part _ κ₀ 1).neighborSet v).encard = 2
      rw [k1]; exact encard_neighborSet ab.symm hS.symm v
    · change ((part _ κ₀ 2).neighborSet v).encard = 2
      rw [k2]; exact encard_neighborSet cd vT v
    · change ((part _ κ₀ 3).neighborSet v).encard = 2
      rw [k3]; exact encard_neighborSet cd.symm vT.symm v
  have C : Core (circulantGraph {a, b, c, d}) κ₀ 0 {2, 3} a ℓ κ₀ (strands b S) F fun _ => 0 := by
    refine ⟨fair, strands_joining ab hS, fun e => by rw [k0]; exact strands_link ab e,
      strands_shape ab, fun v hv => ⟨fun β => ?_, fun _ => rfl⟩,
      fun q hq x y h => Or.inl (B.edge q hq x y h),
      fun q hq β hβ x y h => B.whole q hq β hβ x y (h.resolve_right (by simp)), fun _ _ _ => rfl⟩
    simp only [F, Finset.mem_union, Set.mem_toFinset, Finset.mem_image, not_or, not_exists,
      not_and] at hv
    have h2 : v - b ∉ S := fun h => hv.2 _ h (sub_add_cancel v b)
    simp [strands, hv.1, h2]
  have cardU : U.card ≤ 4 := Finset.card_le_four
  have cardK : ∀ g < K.index, Nat.card K ≤ count ℓ Finset.univ g := fun g hg => by
    rw [count, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun k : K => g • a + k) (fun k _ => ?_)
      fun k _ k' _ h => Subtype.ext (add_left_cancel h)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact uniq _ _ hg (by simp)
  have mU : ∀ u ∈ insert 0 U, u ∈ ({0, c, -c, d, -d} : Set A) := by simp [U]
  obtain ⟨κ, f, o0, o2, o3, rest⟩ := exists_one (by decide) B C (strands_one ab one) cardU lt cardK
    (room.imp (fun h => ⟨h.1, by have := h.2; omega⟩) fun h =>
      ⟨h.1, by have := h.2.1; omega, flat _ (K.nsmul_index_mem a),
        fun u hu v hv => h.2.2 u (mU u hu) v (mU v hv)⟩)
  refine EdgeColours.isHamiltonDecomposableInto f fun i => ?_
  fin_cases i
  · exact o0
  · intro β hβ x y
    change ∀ v w, (part _ κ 1).Adj v w → _ at hβ
    rw [rest 1 (by decide) (by decide) (by decide), k1] at hβ
    obtain ⟨w⟩ := two.preconnected x y
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hβ _ _ h).trans ih
  · exact o2
  · exact o3

/-! ### Few switched squares -/

/-- Two steps that generate need no more switched squares than one of them makes tours, up to the
direction of the steps. -/
theorem exists_few_switches [Finite A] (st : Steps a b) (gen : AddSubgroup.closure {a, b} = ⊤) :
    ∃ a' b', (a' = a ∨ a' = -a) ∧ (b' = b ∨ b' = -b) ∧ ∃ S : Set A, Valid a' b' S ∧
      (switched a' b' S).Connected ∧ (switched b' a' S).Connected ∧
      S.ncard ≤ max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index := by
  have few : ∀ {a b : A} {L c : ℤ} {H : ℕ}, Grid a b L H c → Steps a b → Int.gcd c L ≤ H + 1 →
      ∃ b', (b' = b ∨ b' = -b) ∧ ∃ S : Set A, Valid a b' S ∧ (switched a b' S).Connected ∧
        (switched b' a S).Connected ∧ S.ncard ≤ H + 1 := by
    intro a b L c H G st h
    have card : ∀ {b : A} {c : ℤ} {N w}, Grid.Shape L H c N w →
        (Grid.corners a b N w).ncard ≤ H + 1 := by
      intro b c N w hs
      have e : Grid.corners a b N w = (fun i => place a b i (w i)) '' (Finset.range N : Set ℕ) := by
        ext x
        simp [Grid.corners, eq_comm]
      have h1 : N ≤ H + 1 := by
        rcases hs with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      rw [e]
      refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
      rwa [Set.ncard_coe_finset, Finset.card_range]
    rcases G.goodShape st h with ⟨N, w, hs, h1, h2, h3⟩ | ⟨N, w, hs, h1, h2, h3⟩
    · exact ⟨b, Or.inl rfl, _, h1, h2, h3, card hs⟩
    · exact ⟨-b, Or.inr rfl, _, h1, h2, h3, card hs⟩
  obtain ⟨L, H, c, G, i⟩ := exists_grid_index st gen
  obtain ⟨L', H', c', G', i'⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  rw [i, i']
  by_cases h : Int.gcd c L ≤ H + 1
  · obtain ⟨b', hb, S, h1, h2, h3, h4⟩ := few G st h
    exact ⟨a, b', Or.inl rfl, hb, S, h1, h2, h3, h4.trans (le_max_left _ _)⟩
  · have h1 := Nat.le_of_dvd (by omega) (G.gcd_dvd G')
    have h2 := Nat.le_of_dvd (by omega) (G'.gcd_dvd G)
    obtain ⟨a', ha, S, h1, h2, h3, h4⟩ := few G' st.symm (by omega)
    exact ⟨a', b, ha, Or.inl rfl, S, h1.symm, h3, h2, h4.trans (le_max_right _ _)⟩

theorem Room.mono {s t : ℕ} (h : Room a c d t) (st : s ≤ t) : Room a c d s :=
  h.imp (fun h => ⟨h.1, by have := h.2; omega⟩) fun h => ⟨h.1, by have := h.2.1; omega, h.2.2⟩

theorem Room.neg {s : ℕ} (h : Room a c d s) : Room (-a) c d s :=
  h.imp id fun h => ⟨h.1, h.2.1, fun u hu v hv e => h.2.2 v hv u hu (by rw [← e, smul_neg]; abel)⟩

/-- **Four steps, two of which generate the group.** The two others generate a subgroup whose
classes are joined by the step `a`. If this subgroup is large enough for the numbers of tours of `a`
and `b`, the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_pair [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (gen : AddSubgroup.closure {a, b} = ⊤)
    (join : AddSubgroup.closure {c, d} ⊔ AddSubgroup.zmultiples a = ⊤)
    (room : Room a c d (max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  obtain ⟨a', b', ha, hb, S, h1, h2, h3, h4⟩ := exists_few_switches ab gen
  have e : circulantGraph {a, b, c, d} = circulantGraph {a', b', c, d} := by
    ext x y
    have f : ∀ u : A, (x - y = -u ↔ y - x = u) ∧ (y - x = -u ↔ x - y = u) := fun u => by
      constructor <;> rw [← neg_inj, neg_sub, neg_neg]
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [f] <;> tauto
  have flip : ∀ {u v : A}, Steps u v → Steps (-u) v := fun h => h.symm.neg.symm
  rw [e]
  have ab' : Steps a' b' := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [ab, ab.neg, flip ab, flip ab.neg]
  have side : ∀ {u : A}, Steps a u → Steps a' u := fun h => by
    rcases ha with rfl | rfl
    exacts [h, flip h]
  have side' : ∀ {u : A}, Steps b u → Steps b' u := fun h => by
    rcases hb with rfl | rfl
    exacts [h, flip h]
  refine isHamiltonDecomposableInto_of_host ab' cd (side ac) (side ad) (side' bc) (side' bd) h1 h2
    h3 ?_ (Room.mono ?_ h4)
  · rcases ha with rfl | rfl
    · exact join
    · rwa [AddSubgroup.zmultiples_neg]
  · rcases ha with rfl | rfl
    exacts [room, room.neg]

end HostLayers
