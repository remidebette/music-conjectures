module

public import MusicConjectures.Paths.BundleMatching
public import Mathlib.Data.Fintype.Perm

/-!
# Heights for two bundles, by an average

`s` has order 4. Squares of two bundles have twelve different ends at most. Their heights are free,
but the squares of one bundle must have different labels. A column of a third bundle with both ends
taken has two blocked heights, or one. It is bad if they differ by 2.

* **`exists_labels`**: for some choice of the heights, a third at most of the columns with both ends
  taken are bad. Give the labels by a permutation of the integers modulo 4 for each bundle: a column
  is bad for a third of the pairs of permutations at most.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Strands

/-! ### The average -/

/-- What is bad for a third of the choices at most is bad a third of the time at most, for some
choice. -/
theorem exists_third {ι P : Type*} [Fintype P] [Nonempty P] (J : Finset ι) (bad : ι → P → Prop)
    (h : ∀ i ∈ J, ∀ S : Finset P, (∀ p ∈ S, bad i p) → 3 * S.card ≤ Fintype.card P) :
    ∃ p, ∀ J' ⊆ J, (∀ i ∈ J', bad i p) → 3 * J'.card ≤ J.card := by
  classical
  replace h : ∀ i ∈ J, 3 * (Finset.univ.filter (bad i)).card ≤ Fintype.card P := fun i hi =>
    h i hi _ fun p hp => (Finset.mem_filter.1 hp).2
  suffices H : ∃ p, 3 * (J.filter fun i => bad i p).card ≤ J.card by
    obtain ⟨p, hp⟩ := H
    exact ⟨p, fun J' h1 h2 => le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun i hi =>
      Finset.mem_filter.2 ⟨h1 hi, h2 i hi⟩)) hp⟩
  by_contra H
  push Not at H
  have h1 : ∑ p : P, J.card < ∑ p : P, 3 * (J.filter fun i => bad i p).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => H p
  have h2 : ∑ p : P, (J.filter fun i => bad i p).card =
      ∑ i ∈ J, (Finset.univ.filter (bad i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 := Finset.sum_le_sum h
  rw [← Finset.mul_sum, h2] at h1
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h3
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
  omega

/-- The labels of the bundle `b`. -/
def sel (b : Bool) (p : Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4)) : Equiv.Perm (ZMod 4) :=
  if b then p.1 else p.2

theorem card_same : ∀ i i' δ : ZMod 4, i ≠ i' →
    (Finset.univ.filter fun π : Equiv.Perm (ZMod 4) => π i' = π i + δ).card ≤ 8 := by
  decide +kernel

theorem card_value : ∀ i t : ZMod 4,
    (Finset.univ.filter fun π : Equiv.Perm (ZMod 4) => π i = t).card ≤ 8 := by
  decide +kernel

/-- Two different squares have a given difference of labels for a third of the choices at most. -/
theorem card_bad {b b' : Bool} {i i' : ZMod 4} (ne : (b, i) ≠ (b', i')) (δ : ZMod 4) :
    3 * (Finset.univ.filter fun p => sel b' p i' = sel b p i + δ).card ≤
      Fintype.card (Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4)) := by
  have c24 : Fintype.card (Equiv.Perm (ZMod 4)) = 24 := by
    rw [Fintype.card_perm, ZMod.card]; rfl
  have cc : (Finset.univ : Finset (Equiv.Perm (ZMod 4))).card = 24 := by
    rw [Finset.card_univ, c24]
  have row : ∀ R : Equiv.Perm (ZMod 4) → Equiv.Perm (ZMod 4) → Prop, [DecidableRel R] →
      (∀ u, (Finset.univ.filter (R u)).card ≤ 8) →
      (Finset.univ.filter fun p : Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4) => R p.1 p.2).card
        ≤ 24 * 8 := by
    intro R _ h
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine (Finset.sum_le_card_nsmul Finset.univ _ 8 fun u _ => ?_).trans (by rw [cc]; rfl)
    rw [← Finset.card_filter]
    exact h u
  have swap : ∀ R : Equiv.Perm (ZMod 4) → Equiv.Perm (ZMod 4) → Prop, [DecidableRel R] →
      (∀ u, (Finset.univ.filter fun v => R v u).card ≤ 8) →
      (Finset.univ.filter fun p : Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4) => R p.1 p.2).card
        ≤ 24 * 8 := by
    intro R _ h
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine (Finset.sum_le_card_nsmul Finset.univ _ 8 fun u _ => ?_).trans (by rw [cc]; rfl)
    rw [← Finset.card_filter]
    exact h u
  rw [Fintype.card_prod, c24]
  cases b <;> cases b'
  · have := row (fun _ v => v i' = v i + δ) fun _ => card_same i i' δ fun h => ne (by rw [h])
    simp only [sel, Bool.false_eq_true, ite_false]; omega
  · have := swap (fun u v => u i' = v i + δ) fun u => card_value i' (u i + δ)
    simp only [sel, Bool.false_eq_true, ite_false, ite_true]; omega
  · have := row (fun u v => v i' = u i + δ) fun u => card_value i' (u i + δ)
    simp only [sel, Bool.false_eq_true, ite_false, ite_true]; omega
  · have := swap (fun u _ => u i' = u i + δ) fun _ => card_same i i' δ fun h => ne (by rw [h])
    simp only [sel, ite_true]; omega

/-! ### The places -/

section places

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {s : A}

/-- The places that the squares of a bundle take. -/
def used (ν : Equiv.Perm A) (B : Finset A) : Finset A := B ∪ B.image ν

open Classical in
/-- The columns where the places `Z` block two heights that differ by 2. -/
noncomputable def opp (s : A) (ν : Equiv.Perm A) (Z : Finset A)
    (K : Finset (A ⧸ AddSubgroup.zmultiples s)) : Finset (A ⧸ AddSubgroup.zmultiples s) :=
  K.filter fun q => ∃ a ∈ Z, cls s a = q ∧ ν a + (2 : ℤ) • s ∈ Z

theorem mem_opp {ν : Equiv.Perm A} {Z : Finset A} {K : Finset (A ⧸ AddSubgroup.zmultiples s)}
    {q : A ⧸ AddSubgroup.zmultiples s} :
    q ∈ opp s ν Z K ↔ q ∈ K ∧ ∃ a ∈ Z, cls s a = q ∧ ν a + (2 : ℤ) • s ∈ Z := by
  rw [opp, Finset.mem_filter]

variable {ν : Equiv.Perm A} {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
  {x : A ⧸ AddSubgroup.zmultiples s → A} {E : Finset (A ⧸ AddSubgroup.zmultiples s)}

theorem free_image (s0 : s ≠ 0) (hx : ∀ q, cls s (x q) = q) : Free s (E.image x) := by
  intro a ha hb
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨q', -, h⟩ := Finset.mem_image.1 hb
  have h1 : q' = q := by rw [← hx q', h, cls_add_self, hx]
  rw [h1] at h
  exact s0 (by simpa using h.symm)

theorem cls_used (hμ : ∀ a, cls s (ν a) = μ (cls s a))
    (hx : ∀ q, cls s (x q) = q) {a : A} (ha : a ∈ used ν (E.image x)) :
    (cls s a ∈ E ∧ a = x (cls s a)) ∨ ∃ e ∈ E, a = ν (x e) ∧ cls s a = μ e := by
  simp only [used, Finset.mem_union, Finset.mem_image] at ha
  rcases ha with ⟨q, h1, rfl⟩ | ⟨-, ⟨q, h1, rfl⟩, rfl⟩
  · left; rw [hx]; exact ⟨h1, rfl⟩
  · right; exact ⟨q, h1, rfl, by rw [hμ, hx]⟩

variable [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]

theorem used_ends (hμ : ∀ a, cls s (ν a) = μ (cls s a))
    (hx : ∀ q, cls s (x q) = q) {a : A} (ha : a ∈ used ν (E.image x)) : cls s a ∈ ends μ E := by
  rcases cls_used hμ hx ha with ⟨h, -⟩ | ⟨e, h, -, h2⟩
  · exact mem_ends.2 (Or.inl h)
  · exact mem_ends.2 (Or.inr ⟨e, h, h2.symm⟩)

/-- One place at most in each class. -/
theorem used_inj (hμ : ∀ a, cls s (ν a) = μ (cls s a))
    (hx : ∀ q, cls s (x q) = q) (dis : Disjoint E (E.image μ)) {a b : A}
    (ha : a ∈ used ν (E.image x)) (hb : b ∈ used ν (E.image x)) (h : cls s a = cls s b) :
    a = b := by
  have no : ∀ q ∈ E, ∀ e ∈ E, q ≠ μ e := fun q hq e he h' =>
    Finset.disjoint_left.1 dis hq (Finset.mem_image.2 ⟨e, he, h'.symm⟩)
  rcases cls_used hμ hx ha with ⟨h1, h2⟩ | ⟨e, h1, h2, h3⟩ <;>
    rcases cls_used hμ hx hb with ⟨h4, h5⟩ | ⟨e', h4, h5, h6⟩
  · rw [h2, h5, h]
  · exact absurd (h.trans h6) (no _ h1 _ h4)
  · exact absurd (h.symm.trans h3) (no _ h4 _ h1)
  · have : e = e' := μ.injective (by rw [← h3, ← h6, h])
    rw [h2, h5, this]

/-- One place at most in each class, for two bundles. -/
theorem Spread.used_inj {ν' : Equiv.Perm A} {μ' : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
    {x' : A ⧸ AddSubgroup.zmultiples s → A} {E' : Finset (A ⧸ AddSubgroup.zmultiples s)}
    (sp : Spread μ μ' E E') (hμ : ∀ a, cls s (ν a) = μ (cls s a))
    (hμ' : ∀ a, cls s (ν' a) = μ' (cls s a)) (hx : ∀ q, cls s (x q) = q)
    (hx' : ∀ q, cls s (x' q) = q) :
    ∀ a ∈ used ν (E.image x) ∪ used ν' (E'.image x'),
      ∀ b ∈ used ν (E.image x) ∪ used ν' (E'.image x'), cls s a = cls s b → a = b := by
  intro a ha b hb h
  rcases Finset.mem_union.1 ha with h1 | h1 <;> rcases Finset.mem_union.1 hb with h2 | h2
  · exact LiftedTours.used_inj hμ hx sp.left h1 h2 h
  · exact absurd (used_ends hμ' hx' h2) (Finset.disjoint_left.1 sp.both (h ▸ used_ends hμ hx h1))
  · exact absurd (used_ends hμ' hx' h1) (Finset.disjoint_left.1 sp.both (h ▸ used_ends hμ hx h2))
  · exact LiftedTours.used_inj hμ' hx' sp.right h1 h2 h

end places

/-! ### The heights -/

section heights

variable {A : Type*} [AddCommGroup A] {s : A} {l : A → ZMod 4}

theorem label_add_zsmul (hl : ∀ a, l (a + s) = l a + 1) (a : A) (z : ℤ) :
    l (a + z • s) = l a + z := by
  induction z with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul, ← add_assoc, hl, ih]; push_cast; ring
  | pred n ih =>
    have h := hl (a + (-(n : ℤ) - 1) • s)
    rw [show a + (-(n : ℤ) - 1) • s + s = a + (-(n : ℤ)) • s by module, ih] at h
    push_cast at h ⊢
    linear_combination -h

variable [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]

/-- **Heights for two bundles.** The labels of the squares of each bundle are different. A third at
most of the columns with both ends taken have two blocked heights that differ by 2. -/
theorem exists_labels [Finite A] (order : ∀ y : ℤ, y • s = 0 ↔ (4 : ℤ) ∣ y)
    {ν₀ : Equiv.Perm A} {μ₀ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
    (comm₀ : ∀ a, ν₀ (a + s) = ν₀ a + s) (hμ₀ : ∀ a, cls s (ν₀ a) = μ₀ (cls s a))
    (fix : ∀ q, μ₀ q ≠ q) {ν : Bool → Equiv.Perm A}
    {μ : Bool → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
    (comm : ∀ b a, ν b (a + s) = ν b a + s) (hμ : ∀ b a, cls s (ν b a) = μ b (cls s a))
    {l : Bool → A → ZMod 4} (hl : ∀ b a, l b (a + s) = l b a + 1)
    {E : Bool → Finset (A ⧸ AddSubgroup.zmultiples s)} (K : Finset (A ⧸ AddSubgroup.zmultiples s))
    (nc : ∀ q ∈ K, ∀ b, ¬ (cols (μ b) (E b)).Adj q (μ₀ q))
    (sp : Spread (μ true) (μ false) (E true) (E false)) (cE : ∀ b, (E b).card ≤ 4) :
    ∃ x : Bool → A ⧸ AddSubgroup.zmultiples s → A, (∀ b q, cls s (x b q) = q) ∧
      (∀ b, Set.InjOn (fun q => l b (x b q)) (E b)) ∧
      3 * (opp s ν₀ (used (ν true) ((E true).image (x true)) ∪
          used (ν false) ((E false).image (x false))) K).card ≤
        (conf μ₀ (ends (μ true) (E true) ∪ ends (μ false) (E false)) K).card := by
  classical
  have goz : ∀ {ν : Equiv.Perm A}, (∀ a, ν (a + s) = ν a + s) → ∀ (z : ℤ) a,
      ν (a + z • s) = ν a + z • s := by
    intro ν h z a
    induction z with
    | zero => simp
    | succ n ih => rw [add_smul, one_smul, ← add_assoc, h, ih, add_assoc]
    | pred n ih =>
      have h1 := h (a + (-(n : ℤ) - 1) • s)
      rw [show a + (-(n : ℤ) - 1) • s + s = a + (-(n : ℤ)) • s by module, ih] at h1
      rw [← add_right_cancel_iff (a := s), ← h1]; module
  -- a place with label 0 in each class
  have ex : ∀ b q, ∃ a, cls s a = q ∧ l b a = 0 := fun b q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨a + (-(l b a).val : ℤ) • s, (cls_eq.2 ⟨_, rfl⟩).symm, ?_⟩
    rw [label_add_zsmul (hl b)]; push_cast; simp
  choose z hz lz using ex
  -- numbers for the squares
  have nu : ∀ b, ∃ n : A ⧸ AddSubgroup.zmultiples s → ZMod 4, Set.InjOn n (E b) := fun b => by
    obtain ⟨n⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (E b) ≤ Fintype.card (ZMod 4) by simpa using cE b)
    refine ⟨fun q => if h : q ∈ E b then n ⟨q, h⟩ else 0, fun q hq q' hq' h => ?_⟩
    simp only [Finset.mem_coe.1 hq, Finset.mem_coe.1 hq', dite_true] at h
    exact congrArg Subtype.val (n.injective h)
  choose n hn using nu
  let x : Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4) → Bool → A ⧸ AddSubgroup.zmultiples s → A :=
    fun p b q => z b q + ((sel b p (n b q)).val : ℤ) • s
  have hx : ∀ p b q, cls s (x p b q) = q := fun p b q =>
    (cls_eq.2 ⟨_, rfl⟩ : cls s (z b q) = _).symm.trans (hz b q)
  let Z := fun p => used (ν true) ((E true).image (x p true)) ∪
    used (ν false) ((E false).image (x p false))
  let V := ends (μ true) (E true) ∪ ends (μ false) (E false)
  have Zi : ∀ p, ∀ a ∈ Z p, ∀ b ∈ Z p, cls s a = cls s b → a = b := fun p =>
    sp.used_inj (hμ true) (hμ false) (hx p true) (hx p false)
  have ZV : ∀ p, ∀ a ∈ Z p, cls s a ∈ V := fun p a ha => by
    rcases Finset.mem_union.1 ha with h | h
    · exact Finset.mem_union_left _ (used_ends (hμ _) (hx p _) h)
    · exact Finset.mem_union_right _ (used_ends (hμ _) (hx p _) h)
  -- the place taken in a class, for all choices
  have pl : ∀ v ∈ V, ∃ b e c, e ∈ E b ∧ cls s c = v ∧ (v = e ∨ v = μ b e) ∧
      ∀ p, c + ((sel b p (n b e)).val : ℤ) • s ∈ Z p := by
    intro v hv
    have inZ : ∀ b p a, a ∈ used (ν b) ((E b).image (x p b)) → a ∈ Z p := by
      rintro (_ | _) p a ha
      exacts [Finset.mem_union_right _ ha, Finset.mem_union_left _ ha]
    have go : ∀ b, v ∈ ends (μ b) (E b) → ∃ e c, e ∈ E b ∧ cls s c = v ∧ (v = e ∨ v = μ b e) ∧
        ∀ p, c + ((sel b p (n b e)).val : ℤ) • s ∈ Z p := by
      intro b h
      rcases mem_ends.1 h with h | ⟨e, he, rfl⟩
      · exact ⟨v, z b v, h, hz b v, Or.inl rfl, fun p => inZ b p _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))⟩
      · refine ⟨e, ν b (z b e), he, by rw [hμ, hz], Or.inr rfl, fun p => inZ b p _
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ he, ?_⟩))⟩
        exact goz (comm b) _ _
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨e, c, h⟩ := go true h; exact ⟨true, e, c, h⟩
    · obtain ⟨e, c, h⟩ := go false h; exact ⟨false, e, c, h⟩
  let bad : A ⧸ AddSubgroup.zmultiples s → Equiv.Perm (ZMod 4) × Equiv.Perm (ZMod 4) → Prop :=
    fun q p => ∃ a ∈ Z p, cls s a = q ∧ ν₀ a + (2 : ℤ) • s ∈ Z p
  obtain ⟨p, hp⟩ := exists_third (conf μ₀ V K) bad fun q hq S hS => by
    obtain ⟨hqK, h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨b, e, c, he, hc, hv, hZ⟩ := pl _ h1
    obtain ⟨b', e', c', he', hc', hv', hZ'⟩ := pl _ h2
    have ne : (b, n b e) ≠ (b', n b' e') := by
      intro h
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      obtain rfl := hn b he he' h
      have no := fun h => nc q hqK b (cols_adj.2 ⟨(fix q).symm, h⟩)
      rcases hv with rfl | rfl <;> rcases hv' with h' | h'
      exacts [fix _ h', no (Or.inl ⟨he, h'⟩),
        no (Or.inr ⟨by rwa [h'], (congrArg (μ b) h').symm⟩), fix _ h']
    obtain ⟨y, hy⟩ := cls_eq.1 (show cls s (ν₀ c + (2 : ℤ) • s) = cls s c' by
      rw [hc', ← hc, ← hμ₀]; exact (cls_eq.2 ⟨_, rfl⟩).symm)
    refine le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card ?_)) (card_bad ne (-(y : ZMod 4)))
    intro p hp
    obtain ⟨a, ha, h3, h4⟩ := hS p hp
    have cz : ∀ (a : A) (y : ℤ), cls s (a + y • s) = cls s a := fun a y =>
      (cls_eq.2 ⟨y, rfl⟩).symm
    have e1 := Zi p _ ha _ (hZ p) (by rw [h3, cz, hc])
    have e2 := Zi p _ h4 _ (hZ' p) (by rw [cz, cz, hc', hμ₀, h3])
    rw [e1, goz comm₀, hy] at e2
    have e3 : (((sel b p (n b e)).val : ℤ) - y - ((sel b' p (n b' e')).val : ℤ)) • s = 0 := by
      have : ν₀ c + ((sel b p (n b e)).val : ℤ) • s + (2 : ℤ) • s -
        (ν₀ c + (2 : ℤ) • s + y • s + ((sel b' p (n b' e')).val : ℤ) • s) = 0 := sub_eq_zero.2 e2
      rw [← this]; module
    have e4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast (order _).1 e3)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    push_cast at e4
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq] at e4
    linear_combination -e4
  refine ⟨x p, hx p, fun b q hq q' hq' h => ?_, ?_⟩
  · simp only [x, label_add_zsmul (hl b), lz, zero_add] at h
    have h' : sel b p (n b q) = sel b p (n b q') := by simpa using h
    exact hn b hq hq' ((sel b p).injective h')
  · refine hp _ (fun q hq => ?_) fun q hq => (mem_opp.1 hq).2
    obtain ⟨h1, a, h2, h3, h4⟩ := mem_opp.1 hq
    refine Finset.mem_filter.2 ⟨h1, h3 ▸ ZV p a h2, ?_⟩
    have := ZV p _ h4
    rwa [(cls_eq.2 ⟨_, rfl⟩ : cls s (ν₀ a) = _).symm, hμ₀, h3] at this

end heights

end LiftedTours
