module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours
public import KnownResultsPaperLib.Combinatorics.Graph.HamiltonUnion
public import Mathlib.GroupTheory.OrderOfElement
public import MusicConjectures.Paths.HostGrid

/-!
# Two steps that generate the group carry two others

`a`, `b`, `c`, `d` are four steps of a finite commutative group. The steps `a` and `b` give two
Hamilton cycles, by switching the two colours on the squares whose corners are in `S`
(`ColourSwitch.lean`). The steps `c` and `d` generate a subgroup `K`, and the classes of `K` are the
layers; in each, `c` and `d` give two cycles that go through it. The cycle that has most of the
edges of step `a` joins the layers of each row, and the one that has most of the edges of step `b`
joins the rows (`HostGrid.lean`).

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

/-- The classes of `K` in the order of the multiples of `a`, for the elements that are reached. -/
theorem exists_layer [Finite A] (K : AddSubgroup A) (a : A) :
    ∃ ℓ : A → ℕ, (∀ x ∈ K ⊔ AddSubgroup.zmultiples a, ℓ x < addOrderOf (a : A ⧸ K) ∧
      x - ℓ x • a ∈ K) ∧ ∀ x, ∀ i < addOrderOf (a : A ⧸ K), x - i • a ∈ K → ℓ x = i := by
  classical
  have mem : ∀ (x : A) (i : ℕ), x - i • a ∈ K ↔ i • (a : A ⧸ K) = x := fun x i => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, neg_add_eq_sub]
  have ex : ∀ x : A, ∃ i, x ∈ K ⊔ AddSubgroup.zmultiples a →
      i < addOrderOf (a : A ⧸ K) ∧ x - i • a ∈ K := fun x => by
    by_cases hx : x ∈ K ⊔ AddSubgroup.zmultiples a
    · obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
      have h : ((y + z : A) : A ⧸ K) ∈ AddSubgroup.zmultiples (a : A ⧸ K) := by
        obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff y).2 hy, zero_add]
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, rfl⟩
      rw [mem_zmultiples_iff_mem_range_addOrderOf, Finset.mem_image] at h
      obtain ⟨i, hi, h⟩ := h
      exact ⟨i, fun _ => ⟨Finset.mem_range.1 hi, (mem _ i).2 h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose ℓ h using ex
  refine ⟨ℓ, h, fun x i hi hx => ?_⟩
  have hx' : x ∈ K ⊔ AddSubgroup.zmultiples a := by
    rw [← sub_add_cancel x (i • a)]
    exact AddSubgroup.add_mem_sup hx (AddSubgroup.nsmul_mem_zmultiples a i)
  exact nsmul_injOn_Iio_addOrderOf (x := (a : A ⧸ K)) (h x hx').1 hi
    (((mem x _).1 (h x hx').2).trans ((mem x i).1 hx).symm)

/-- **Room.** `K` is the subgroup that `c` and `d` generate. Its classes lie in rows, joined by the
step `a`, and the rows are joined by the step `b`. The classes are large enough for `s` switched
squares, and a step that goes round an even number of classes or of rows does not end at the
difference of two of `0`, `±c`, `±d` (`GridRoom`, in `HostGrid.lean`). -/
def Room (a b c d : A) (s : ℕ) : Prop :=
  GridRoom a b (addOrderOf (a : A ⧸ AddSubgroup.closure {c, d}))
    (addOrderOf (b : A ⧸ (AddSubgroup.closure {c, d} ⊔ AddSubgroup.zmultiples a)))
    {0, c, -c, d, -d} (Nat.card (AddSubgroup.closure {c, d})) (2 * s)

/-- **Two steps that generate carry two others.** -/
theorem isHamiltonDecomposableInto_of_host [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d) (hS : Valid a b S)
    (one : (switched a b S).Connected) (two : (switched b a S).Connected)
    (gen : AddSubgroup.closure {a, b} = ⊤) (room : Room a b c d S.ncard) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  classical
  have := Fintype.ofFinite A
  rw [Room] at room
  set K := AddSubgroup.closure {c, d} with hK
  set K' := K ⊔ AddSubgroup.zmultiples a with hK'
  set m₁ := addOrderOf (a : A ⧸ K) with hm₁
  set m₂ := addOrderOf (b : A ⧸ K') with hm₂
  have cK : c ∈ K := AddSubgroup.subset_closure (by simp)
  have dK : d ∈ K := AddSubgroup.subset_closure (by simp)
  have aK : a ∈ K' := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a)
  have KK : K ≤ K' := le_sup_left
  have top' : ∀ x, x ∈ K' ⊔ AddSubgroup.zmultiples b := fun x => by
    have h : AddSubgroup.closure {a, b} ≤ K' ⊔ AddSubgroup.zmultiples b := by
      rw [AddSubgroup.closure_le]
      rintro y (rfl | rfl)
      exacts [AddSubgroup.mem_sup_left aK,
        AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)]
    exact h (gen ▸ AddSubgroup.mem_top x)
  -- the place and the row of each class
  obtain ⟨ℓ, l1, l2⟩ := exists_layer K a
  obtain ⟨k, k1, k2⟩ := exists_layer K' b
  let i : A → ℕ := fun x => ℓ (x - k x • b)
  let e : A → A := fun x => k x • b + i x • a
  have lt : ∀ x, i x < m₁ ∧ k x < m₂ := fun x =>
    ⟨(l1 _ (k1 x (top' x)).2).1, (k1 x (top' x)).1⟩
  have mem : ∀ x, x - e x ∈ K := fun x => by
    have := (l1 _ (k1 x (top' x)).2).2
    rwa [sub_sub] at this
  have uniq : ∀ x, ∀ s < m₁, ∀ g < m₂, x - (g • b + s • a) ∈ K → i x = s ∧ k x = g := by
    intro x s hs g hg h
    rw [← sub_sub] at h
    have h1 : k x = g := k2 x g hg (by
      rw [← sub_add_cancel (x - g • b) (s • a)]
      exact K'.add_mem (KK h) (K'.nsmul_mem aK s))
    exact ⟨l2 _ s hs (by rw [h1]; exact h), h1⟩
  have flat : ∀ u ∈ K, ∀ x, i (x + u) = i x ∧ k (x + u) = k x := fun u hu x =>
    uniq _ _ (lt x).1 _ (lt x).2 (by rw [add_sub_right_comm]; exact K.add_mem (mem x) hu)
  have eflat : ∀ u ∈ K, ∀ x, e (x + u) = e x := fun u hu x => by
    simp only [e, (flat u hu x).1, (flat u hu x).2]
  have eflat' : ∀ u ∈ K, ∀ x, e (x - u) = e x := fun u hu x => by
    rw [sub_eq_add_neg, eflat _ (K.neg_mem hu)]
  have up : ∀ x, i x + 1 < m₁ → i (x + a) = i x + 1 ∧ k (x + a) = k x := fun x hx =>
    uniq _ _ hx _ (lt x).2 (by
      have : x + a - (k x • b + (i x + 1) • a) = x - e x := by
        simp only [e, add_smul, one_smul]; abel
      rw [this]; exact mem x)
  have up' : ∀ x, k x + 1 < m₂ → i (x + b) = i x ∧ k (x + b) = k x + 1 := fun x hx =>
    uniq _ _ (lt x).1 _ hx (by
      have : x + b - ((k x + 1) • b + i x • a) = x - e x := by
        simp only [e, add_smul, one_smul]; abel
      rw [this]; exact mem x)
  have ea : ∀ x, i x + 1 < m₁ → e (x + a) = e x + a := fun x hx => by
    simp only [e, up x hx, add_smul, one_smul]; abel
  have eb : ∀ x, k x + 1 < m₂ → e (x + b) = e x + b := fun x hx => by
    simp only [e, up' x hx, add_smul, one_smul]; abel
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
  let T : Set A := {x | (⟨x - e x, mem x⟩ : K) ∈ R}
  have hT : ∀ (x : A) (k : K), x + k ∈ T ↔ (⟨x - e x, mem x⟩ + k : K) ∈ R := fun x k => by
    simp only [T, Set.mem_ofPred_eq, eflat _ k.2]
    rw [show (⟨x + k - e x, _⟩ : K) = ⟨x - e x, mem x⟩ + k from
      Subtype.ext (by simp only [AddSubgroup.coe_add]; abel)]
  have hTa : ∀ {t x}, e (x + t) = e x + t → (x + t ∈ T ↔ x ∈ T) := fun {t x} hx => by
    simp only [T, Set.mem_ofPred_eq, hx]
    rw [show (⟨x + t - (e x + t), _⟩ : K) = ⟨x - e x, mem x⟩ from
      Subtype.ext (by simp only []; abel)]
  have vT : Valid c d T := fun x hx => ⟨fun h => (hR _ hx).1 ((hT x c').1 h),
    fun h => (hR _ hx).2 ((hT x d').1 h)⟩
  -- moving an edge along `a` or `b`
  have lift : ∀ {t c d : A}, c ∈ K → d ∈ K → Steps c d → ∀ u, ∀ x, e (x + t) = e x + t →
      (switched c d T).Adj x (x + u) → (switched c d T).Adj (x + t) (x + t + u) := by
    intro t c d cK dK cd u x hx h
    rw [switched_adj cd] at h ⊢
    have m : ∀ k ∈ K, (x + t - k ∈ T ↔ x - k ∈ T) := fun k hk => by
      rw [add_sub_right_comm]
      exact hTa (by rw [← add_sub_right_comm, eflat' _ hk, eflat' _ hk, hx])
    have m2 : x + t - c - d ∈ T ↔ x - c - d ∈ T := by
      have := m (c + d) (K.add_mem cK dK)
      rwa [← sub_sub, ← sub_sub] at this
    have m3 : x + t - d - c ∈ T ↔ x - d - c ∈ T := by
      have := m (d + c) (K.add_mem dK cK)
      rwa [← sub_sub, ← sub_sub] at this
    rw [hTa hx, m c cK, m d dK, m2, m3]
    simpa only [sub_eq_add_neg, add_right_inj] using h
  -- each colour goes through each layer
  have whole : ∀ {c d : A} (cK : c ∈ K) (dK : d ∈ K), Steps c d →
      (switched (⟨c, cK⟩ : K) ⟨d, dK⟩ R).Connected → ∀ β : A → Bool,
      (∀ x y, (switched c d T).Adj x y → β x = β y) → ∀ x y, e x = e y → β x = β y := by
    intro c d cK dK cd conn β hβ x y hxy
    let f : K → A := fun k => x + (k - ⟨x - e x, mem x⟩ : K)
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
    have g1 : f ⟨x - e x, mem x⟩ = x := by simp [f]
    have g2 : f ⟨y - e y, mem y⟩ = y := by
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
  have l0' : switched a b S ≤ circulantGraph {a, b} := hab ▸ le_sup_left
  have l1' : switched b a S ≤ circulantGraph {a, b} := hab ▸ le_sup_right
  have l2' : switched c d T ≤ circulantGraph {c, d} := hcd ▸ le_sup_left
  have l3' : switched d c T ≤ circulantGraph {c, d} := hcd ▸ le_sup_right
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
  have k0' : part (circulantGraph {a, b, c, d}) κ₀ 0 = switched a b S := hκ 0
  have k1' : part (circulantGraph {a, b, c, d}) κ₀ 1 = switched b a S := hκ 1
  have k2' : part (circulantGraph {a, b, c, d}) κ₀ 2 = switched c d T := hκ 2
  have k3' : part (circulantGraph {a, b, c, d}) κ₀ 3 = switched d c T := hκ 3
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
  have layer : ∀ x y, (circulantGraph {c, d}).Adj x y → i x = i y ∧ k x = k y := by
    intro x y h
    simp only [circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have : y - x ∈ K := by
      rcases h.2 with (h | h) | (h | h)
      · rw [← neg_sub, h]; exact K.neg_mem cK
      · rw [← neg_sub, h]; exact K.neg_mem dK
      · rw [h]; exact cK
      · rw [h]; exact dK
    have := flat _ this x
    rw [add_sub_cancel] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have cardU : U.card ≤ 4 := Finset.card_le_four
  have away : ∀ {a : A}, Steps a c → Steps a d → ∀ u ∈ U, u ≠ 0 ∧ u ≠ a ∧ u + a ≠ 0 := by
    intro a ac ad u hu
    have hc := cd.left_ne
    have hd := cd.symm.left_ne
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨hc, ac.ne.symm, by rw [add_comm]; exact ac.ne_neg⟩
    · exact ⟨neg_ne_zero.2 hc, fun h => ac.ne_neg (by rw [← h]; simp),
        fun h => ac.ne (by rw [neg_add_eq_zero] at h; exact h.symm)⟩
    · exact ⟨hd, ad.ne.symm, by rw [add_comm]; exact ad.ne_neg⟩
    · exact ⟨neg_ne_zero.2 hd, fun h => ad.ne_neg (by rw [← h]; simp),
        fun h => ad.ne (by rw [neg_add_eq_zero] at h; exact h.symm)⟩
  have ma : m₁ • a ∈ K := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hm₁, addOrderOf_nsmul_eq_zero]
  have mb : m₂ • b ∈ K' := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hm₂, addOrderOf_nsmul_eq_zero]
  have B : Grid (circulantGraph {a, b, c, d}) κ₀ 0 1 2 3 a b m₁ m₂ i k U := by
    refine ⟨by decide, ⟨ab.left, ab.right⟩, fun u hu => ⟨away ac ad u hu, away bc bd u hu⟩, cardU,
      lt, up, fun x hx => (up' x hx).2, fun u hu => flat u (UK u hu), ?_, ?_, ?_,
      fun x => flat _ ma x, fun x hx => ?_⟩
    · rintro q (rfl | rfl) x
      · rw [k2']; exact near cd (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) vT x
      · rw [k3']
        exact near cd.symm (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) vT.symm x
    · rintro q (rfl | rfl) u - x hx h
      · rw [k2'] at h ⊢; exact lift cK dK cd u x (ea x hx) h
      · rw [k3'] at h ⊢; exact lift dK cK cd.symm u x (ea x hx) h
    · rintro q (rfl | rfl) u - x hx h
      · rw [k2'] at h ⊢; exact lift cK dK cd u x (eb x hx) h
      · rw [k3'] at h ⊢; exact lift dK cK cd.symm u x (eb x hx) h
    · have h := (k1 x (top' x)).2
      rw [hx, zero_smul, sub_zero] at h
      exact k2 _ 0 (by have := (lt x).2; omega) (by
        rw [zero_smul, sub_zero]; exact K'.add_mem h mb)
  -- the strands that are cut at the start
  let F : A → Finset A := fun b => S.toFinset ∪ S.toFinset.image (· + b)
  have hF : ∀ b, (F b).card ≤ 2 * S.ncard := fun b => by
    rw [Set.ncard_eq_toFinset_card']
    change (S.toFinset ∪ S.toFinset.image (· + b)).card ≤ _
    have h1 := Finset.card_union_le S.toFinset (S.toFinset.image (· + b))
    have h2 := Finset.card_image_le (s := S.toFinset) (f := (· + b))
    omega
  have wh : ∀ b, ∀ v ∉ F b, Whole (strands b S) v := fun b v hv β => by
    simp only [F, Finset.mem_union, Set.mem_toFinset, Finset.mem_image, not_or, not_exists,
      not_and] at hv
    have h2 : v - b ∉ S := fun h => hv.2 _ h (sub_add_cancel v b)
    simp [strands, hv.1, h2]
  have fair : Fair (circulantGraph {a, b, c, d}) κ₀ := by
    intro i v
    fin_cases i
    · change ((part _ κ₀ 0).neighborSet v).encard = 2
      rw [k0']; exact encard_neighborSet ab hS v
    · change ((part _ κ₀ 1).neighborSet v).encard = 2
      rw [k1']; exact encard_neighborSet ab.symm hS.symm v
    · change ((part _ κ₀ 2).neighborSet v).encard = 2
      rw [k2']; exact encard_neighborSet cd vT v
    · change ((part _ κ₀ 3).neighborSet v).encard = 2
      rw [k3']; exact encard_neighborSet cd.symm vT.symm v
  have same : ∀ x y, i x = i y ∧ k x = k y → e x = e y := fun x y h => by
    simp only [e, h.1, h.2]
  have C : Core (circulantGraph {a, b, c, d}) κ₀ (part (circulantGraph {a, b, c, d}) κ₀) 0 {2, 3} a
      (label m₁ m₂ i k 0) κ₀ (strands b S) ∅ (F b) fun _ => 0 := by
    refine ⟨fair, strands_joining ab hS, fun e => by rw [k0']; exact strands_link ab e,
      strands_shape ab, fun _ _ _ => rfl, wh b, fun q hq x y h => Or.inl ?_,
      fun q hq β hβ x y h => ?_, fun _ _ _ => rfl⟩
    · have h1 : i x = i y ∧ k x = k y := by
        rcases hq with rfl | rfl
        · rw [k2'] at h; exact layer x y (l2' h)
        · rw [k3'] at h; exact layer x y (l3' h)
      simp only [label, h1.1, h1.2]
    · have h1 := same x y (label_zero lt (by omega))
      rcases hq with rfl | rfl
      · rw [k2'] at hβ; exact whole cK dK cd r1 β hβ x y h1
      · rw [k3'] at hβ; exact whole dK cK cd.symm r2 β hβ x y h1
  have cell : ∀ s < m₁, ∀ g < m₂,
      Nat.card K ≤ (Finset.univ.filter fun v => i v = s ∧ k v = g).card := fun s hs g hg => by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun u : K => g • b + s • a + u) (fun u _ => ?_)
      fun u _ u' _ h => Subtype.ext (add_left_cancel h)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact uniq _ s hs g hg (by simp)
  have D : (↑(insert 0 U) : Set A) = {0, c, -c, d, -d} := by simp [U]
  obtain ⟨κ, f, o⟩ := exists_one_grid B cell (by rw [D]; exact room) (hF b) (hF a) C
    (strands_one ab one) (strands_joining ab.symm hS.symm)
    (fun e => by rw [k1']; exact strands_link ab.symm e) (strands_shape ab.symm) (wh a)
    (strands_one ab.symm two)
  exact EdgeColours.isHamiltonDecomposableInto f (by
    intro i
    fin_cases i
    exacts [o.1, o.2.1, o.2.2.1, o.2.2.2])

/-! ### Few switched squares -/

/-- Two steps that generate need no more switched squares than one of them makes tours, up to the
direction of the steps. -/
theorem exists_few_switches [Finite A] (st : Steps a b) (gen : AddSubgroup.closure {a, b} = ⊤) :
    ∃ a' b', (a' = a ∨ a' = -a) ∧ (b' = b ∨ b' = -b) ∧ ∃ S : Set A, Valid a' b' S ∧
      (switched a' b' S).Connected ∧ (switched b' a' S).Connected ∧
      S.ncard ≤ max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index := by
  have few : ∀ {a b : A} {L c : ℤ} {H : ℕ}, ColourSwitch.Grid a b L H c → Steps a b →
      Int.gcd c L ≤ H + 1 →
      ∃ b', (b' = b ∨ b' = -b) ∧ ∃ S : Set A, Valid a b' S ∧ (switched a b' S).Connected ∧
        (switched b' a S).Connected ∧ S.ncard ≤ H + 1 := by
    intro a b L c H G st h
    have card : ∀ {b : A} {c : ℤ} {N w}, ColourSwitch.Grid.Shape L H c N w →
        (ColourSwitch.Grid.corners a b N w).ncard ≤ H + 1 := by
      intro b c N w hs
      have e : ColourSwitch.Grid.corners a b N w =
          (fun i => place a b i (w i)) '' (Finset.range N : Set ℕ) := by
        ext x
        simp [ColourSwitch.Grid.corners, eq_comm]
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

theorem Room.mono {s t : ℕ} (h : Room a b c d t) (st : s ≤ t) : Room a b c d s :=
  ⟨h.1.imp (fun h => ⟨h.1, h.2.imp id fun h => by omega⟩)
      fun h => ⟨h.1, h.2.1.imp id fun h => by omega, by have := h.2.2.1; omega, h.2.2.2⟩,
    h.2.imp (fun h => ⟨h.1, h.2.imp id fun h => by omega⟩)
      fun h => ⟨h.1, h.2.1.imp id fun h => by omega, by have := h.2.2.1; omega, h.2.2.2⟩⟩

theorem Room.neg_left {s : ℕ} (h : Room a b c d s) : Room (-a) b c d s := by
  unfold Room at h ⊢
  have key : ∀ H H' : AddSubgroup A, H = H' → addOrderOf (b : A ⧸ H) = addOrderOf (b : A ⧸ H') := by
    rintro H _ rfl
    rfl
  rw [key _ (AddSubgroup.closure {c, d} ⊔ AddSubgroup.zmultiples a)
    (by rw [AddSubgroup.zmultiples_neg]), QuotientAddGroup.mk_neg, addOrderOf_neg]
  exact ⟨h.1.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, fun u hu v hv e =>
    h.2.2.2 v hv u hu (by rw [← e, smul_neg]; abel)⟩, h.2⟩

theorem Room.neg_right {s : ℕ} (h : Room a b c d s) : Room a (-b) c d s := by
  unfold Room at h ⊢
  rw [QuotientAddGroup.mk_neg, addOrderOf_neg]
  exact ⟨h.1, h.2.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, fun u hu v hv e =>
    h.2.2.2 v hv u hu (by rw [← e, smul_neg]; abel)⟩⟩

/-- **Four steps, two of which generate the group.** The two others generate a subgroup whose
classes are joined by the step `a`. If this subgroup is large enough for the numbers of tours of `a`
and `b`, the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_pair [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (gen : AddSubgroup.closure {a, b} = ⊤)
    (room : Room a b c d (max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index)) :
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
  have gen' : AddSubgroup.closure {a', b'} = ⊤ := by
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    have m : a' ∈ AddSubgroup.closure {a', b'} := AddSubgroup.subset_closure (by simp)
    have m' : b' ∈ AddSubgroup.closure {a', b'} := AddSubgroup.subset_closure (by simp)
    rintro y (rfl | rfl)
    · rcases ha with rfl | rfl
      exacts [m, neg_mem_iff.1 m]
    · rcases hb with rfl | rfl
      exacts [m', neg_mem_iff.1 m']
  refine isHamiltonDecomposableInto_of_host ab' cd (side ac) (side ad) (side' bc) (side' bd) h1 h2
    h3 gen' (Room.mono ?_ h4)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [room, room.neg_right, room.neg_left, room.neg_left.neg_right]

end HostLayers
