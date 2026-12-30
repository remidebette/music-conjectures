module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Numbering a group that two steps generate

`a` and `b` generate a finite commutative group. Its elements are numbered so that every element but
the first has a lower neighbour `x - a` or `x - b`, and at least half of them have the first kind,
and at least half the second. So a tree that joins all the elements can take as many edges of each
kind as we like, within these limits.

* `exists_coords`: every element is `j a + t b` in one way, with `j` and `t` below their bounds.
* **`exists_order`**: the numbering.
* `exists_choice`: two disjoint lists taken from two sets (Hall's theorem).
-/

@[expose] public section

namespace HostLayers

variable {Q : Type*} [AddCommGroup Q] {a b : Q}

/-- Every element is `j a + t b` in one way. -/
theorem exists_coords [Finite Q] (gen : AddSubgroup.closure {a, b} = ⊤) :
    ∃ m n, n = addOrderOf b ∧ Nat.card Q = m * n ∧ ∃ e : Q ≃ Fin m × Fin n,
      ∀ x, x = ((e x).1 : ℕ) • a + ((e x).2 : ℕ) • b := by
  have := Fintype.ofFinite Q
  let B := AddSubgroup.zmultiples b
  -- `a` generates the quotient
  have ord : addOrderOf (a : Q ⧸ B) = B.index := by
    rw [← Nat.card_zmultiples, AddSubgroup.index]
    have : AddSubgroup.zmultiples (a : Q ⧸ B) = ⊤ := by
      have h := congrArg (AddSubgroup.map (QuotientAddGroup.mk' B)) gen
      rw [AddMonoidHom.map_closure, Set.image_pair,
        AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective B)] at h
      have hb : QuotientAddGroup.mk' B b = 0 :=
        (QuotientAddGroup.eq_zero_iff b).2 (AddSubgroup.mem_zmultiples b)
      rw [hb, Set.pair_comm, AddSubgroup.closure_insert_zero] at h
      rw [← h, AddSubgroup.zmultiples_eq_closure]
      rfl
    rw [this]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  let f : Fin B.index × Fin (addOrderOf b) → Q := fun p => (p.1 : ℕ) • a + (p.2 : ℕ) • b
  have inj : Function.Injective f := by
    rintro ⟨j, t⟩ ⟨j', t'⟩ h
    simp only [f] at h
    have h1 : (j : ℕ) = j' := by
      have h' := congrArg (QuotientAddGroup.mk' B) h
      have hb : ∀ n : ℕ, QuotientAddGroup.mk' B (n • b) = 0 := fun n =>
        (QuotientAddGroup.eq_zero_iff _).2 (B.nsmul_mem (AddSubgroup.mem_zmultiples b) n)
      rw [map_add, map_add, hb, hb, add_zero, add_zero, map_nsmul, map_nsmul] at h'
      exact nsmul_injOn_Iio_addOrderOf (x := (a : Q ⧸ B)) (by rw [ord]; exact j.2)
        (by rw [ord]; exact j'.2) h'
    rw [h1, add_right_inj] at h
    exact Prod.ext (Fin.ext h1) (Fin.ext (nsmul_injOn_Iio_addOrderOf (x := b) t.2 t'.2 h))
  have card : Fintype.card (Fin B.index × Fin (addOrderOf b)) = Fintype.card Q := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_zmultiples,
      ← Nat.card_eq_fintype_card, B.index_mul_card]
  have card' : Nat.card Q = B.index * addOrderOf b := by
    rw [Nat.card_eq_fintype_card, ← card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have bij := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩
  exact ⟨_, _, rfl, card', (Equiv.ofBijective f bij).symm, fun x =>
    ((Equiv.ofBijective f bij).apply_symm_apply x).symm⟩

/-- A numbering `num`. The elements of `P` have the lower neighbour `x - a`, those of `P'` have
`x - b`, and `w` is the last element. -/
structure Order (a b : Q) (num : Q → ℕ) (P P' : Finset Q) (w : Q) : Prop where
  inj : Function.Injective num
  low : ∀ x ∈ P, num (x - a) < num x
  low' : ∀ x ∈ P', num (x - b) < num x
  cover : ∀ x, num x ≠ 0 → x ∈ P ∨ x ∈ P'
  half : Nat.card Q ≤ 2 * P.card
  half' : Nat.card Q ≤ 2 * P'.card
  last : ∀ x, num x ≤ num w
  mem : w ∈ P ∧ w ∈ P'
  square : 3 ≤ Nat.card Q → w - b ∈ P ∧ w - a ∈ P' ∧ (w - a ∈ P → Nat.card Q + 1 ≤ 2 * P.card) ∧
    (w - b ∈ P' → Nat.card Q + 1 ≤ 2 * P'.card)
  ne : a = -b → a = b

theorem card_filter_fin (n c : ℕ) :
    (Finset.univ.filter fun t : Fin n => c ≤ (t : ℕ)).card = n - c := by
  have h1 : (Finset.univ.filter fun t : Fin n => c ≤ (t : ℕ)).map Fin.valEmbedding =
      Finset.Ico c n := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    exact ⟨fun ⟨t, h, e⟩ => ⟨e ▸ h, e ▸ t.2⟩, fun h => ⟨⟨v, h.2⟩, h.1, rfl⟩⟩
  rw [← Finset.card_map, h1, Nat.card_Ico]

/-- **The numbering.** -/
theorem exists_order [Finite Q] (gen : AddSubgroup.closure {a, b} = ⊤) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ a', (a' = a ∨ a' = -a) ∧ ∃ num P P' w, Order a' b num P P' w := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨m, n, hn, card, e, he⟩ := exists_coords gen
  have n0 : 0 < n := hn ▸ addOrderOf_pos b
  have m0 : 0 < m := by
    by_contra h
    have : 0 < Nat.card Q := Nat.card_pos
    rw [card, show m = 0 by omega, zero_mul] at this
    exact absurd this (lt_irrefl 0)
  have n2 : 2 ≤ n := by
    by_contra h
    exact hb (AddMonoid.addOrderOf_eq_one_iff.1 (by omega : addOrderOf b = 1))
  have uniq : ∀ x (j : Fin m) (t : Fin n), x = (j : ℕ) • a + (t : ℕ) • b → e x = (j, t) := by
    intro x j t h
    have h1 := he (e.symm (j, t))
    rw [e.apply_symm_apply] at h1
    rw [h, ← h1, e.apply_symm_apply]
  have cardP : ∀ S : Finset (Fin m × Fin n), (Finset.univ.filter fun x => e x ∈ S).card = S.card :=
    fun S => by
      rw [← Finset.card_map e.toEmbedding]
      congr 1
      ext p
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨x, h, h'⟩ => h' ▸ h, fun h => ⟨e.symm p, by simpa using h, by simp⟩⟩
  by_cases m1 : m = 1
  · -- `b` generates
    have j0 : ∀ x, ((e x).1 : ℕ) = 0 := fun x => by have := (e x).1.2; omega
    have he' : ∀ x, x = ((e x).2 : ℕ) • b := fun x => by
      have := he x
      rwa [j0, zero_smul, zero_add] at this
    have uniq' : ∀ x (t : ℕ), t < n → x = t • b → ((e x).2 : ℕ) = t := fun x t ht h => by
      rw [uniq x ⟨0, m0⟩ ⟨t, ht⟩ (by rw [zero_smul, zero_add]; exact h)]
    -- the smaller of the two directions
    obtain ⟨a', ha', c, c1, c2, hca⟩ : ∃ a', (a' = a ∨ a' = -a) ∧ ∃ c, 1 ≤ c ∧ 2 * c ≤ n ∧
        a' = c • b := by
      have h1 := he' a
      have h2 := (e a).2.2
      have h3 : ((e a).2 : ℕ) ≠ 0 := fun h => ha (by rw [h1, h, zero_smul])
      generalize ((e a).2 : ℕ) = c at h1 h2 h3
      by_cases h : 2 * c ≤ n
      · exact ⟨a, Or.inl rfl, c, by omega, h, h1⟩
      · refine ⟨-a, Or.inr rfl, n - c, by omega, by omega, ?_⟩
        rw [h1, neg_eq_iff_add_eq_zero, ← add_smul, show c + (n - c) = n by omega, hn,
          addOrderOf_nsmul_eq_zero]
    have sub : ∀ x (r : ℕ), r ≤ ((e x).2 : ℕ) → ((e (x - r • b)).2 : ℕ) = (e x).2 - r := by
      intro x r hr
      refine uniq' _ _ (by have := (e x).2.2; omega) ?_
      nth_rw 1 [he' x]
      rw [sub_eq_iff_eq_add, ← add_smul, Nat.sub_add_cancel hr]
    have sub1 : ∀ x, 1 ≤ ((e x).2 : ℕ) → ((e (x - b)).2 : ℕ) = (e x).2 - 1 := fun x h => by
      have := sub x 1 h
      rwa [one_smul] at this
    have cardF : ∀ r, (Finset.univ.filter fun x => r ≤ ((e x).2 : ℕ)).card = n - r := by
      intro r
      have := cardP (Finset.univ ×ˢ (Finset.univ.filter fun t : Fin n => r ≤ (t : ℕ)))
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_filter_fin] at this
      rw [← one_mul (n - r), ← m1, ← this]
      congr 1
      ext x
      simp
    let w : Q := (n - 1) • b
    have hw : ((e w).2 : ℕ) = n - 1 := uniq' _ _ (by omega) rfl
    refine ⟨a', ha', fun x => (e x).2, Finset.univ.filter fun x => c ≤ ((e x).2 : ℕ),
      Finset.univ.filter fun x => 1 ≤ ((e x).2 : ℕ), w, ?_⟩
    refine ⟨fun x y h => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x => ?_,
      ⟨?_, ?_⟩, fun h3 => ⟨?_, ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · rw [he' x, he' y, show ((e x).2 : ℕ) = (e y).2 from h]
    · have hx : c ≤ ((e x).2 : ℕ) := by simpa using hx
      simp only [hca, sub x c hx]
      omega
    · have hx : 1 ≤ ((e x).2 : ℕ) := by simpa using hx
      simp only [sub1 x hx]
      omega
    · right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [ne_eq] at hx
      omega
    · rw [cardF c, card, m1]; omega
    · rw [cardF 1, card, m1]; omega
    · have := (e x).2.2
      simp only [hw]
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw]; omega
    all_goals
      have card' : Nat.card Q = n := by rw [card, m1, one_mul]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [sub1 w (by omega), hw]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hca, sub w c (by omega), hw]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [hca, sub w c (by omega), hw] at h
      rw [cardF c, card']; omega
    · rw [cardF 1, card']; omega
    · -- `c b = - b` only when `c = 1`
      have h1 : (c + 1) • b = 0 := by rw [add_smul, one_smul, ← hca, h, neg_add_cancel]
      have h2 := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h1)
      have : c = 1 := by omega
      rw [hca, this, one_smul]
  · -- columns
    have m2 : 2 ≤ m := by omega
    have subb : ∀ x, 1 ≤ ((e x).2 : ℕ) → ((e (x - b)).1 : ℕ) = (e x).1 ∧
        ((e (x - b)).2 : ℕ) = (e x).2 - 1 := by
      intro x hx
      have := uniq (x - b) (e x).1 ⟨(e x).2 - 1, by have := (e x).2.2; omega⟩ (by
        nth_rw 1 [he x]
        obtain ⟨r, hr⟩ : ∃ r, ((e x).2 : ℕ) = r + 1 := ⟨(e x).2 - 1, by omega⟩
        simp only [hr, Nat.add_sub_cancel, add_smul, one_smul]
        abel)
      rw [this]
      exact ⟨rfl, rfl⟩
    have suba : ∀ x, 1 ≤ ((e x).1 : ℕ) → ((e (x - a)).1 : ℕ) = (e x).1 - 1 ∧
        ((e (x - a)).2 : ℕ) = (e x).2 := by
      intro x hx
      have := uniq (x - a) ⟨(e x).1 - 1, by have := (e x).1.2; omega⟩ (e x).2 (by
        nth_rw 1 [he x]
        obtain ⟨r, hr⟩ : ∃ r, ((e x).1 : ℕ) = r + 1 := ⟨(e x).1 - 1, by omega⟩
        simp only [hr, Nat.add_sub_cancel, add_smul, one_smul]
        abel)
      rw [this]
      exact ⟨rfl, rfl⟩
    have cardA : (Finset.univ.filter fun x => 1 ≤ ((e x).1 : ℕ)).card = (m - 1) * n := by
      have := cardP ((Finset.univ.filter fun t : Fin m => 1 ≤ (t : ℕ)) ×ˢ Finset.univ)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_filter_fin] at this
      rw [← this]
      congr 1
      ext x
      simp
    have cardB : (Finset.univ.filter fun x => 1 ≤ ((e x).2 : ℕ)).card = m * (n - 1) := by
      have := cardP (Finset.univ ×ˢ (Finset.univ.filter fun t : Fin n => 1 ≤ (t : ℕ)))
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_filter_fin] at this
      rw [← this]
      congr 1
      ext x
      simp
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have e1 : m' + 2 - 1 = m' + 1 := rfl
    have e2 : n - 1 = n' + 1 := by omega
    rw [e1] at cardA
    rw [e2] at cardB
    let w : Q := (m' + 1) • a + (n - 1) • b
    have hw : e w = (⟨m' + 1, by omega⟩, ⟨n - 1, by omega⟩) := uniq _ _ _ rfl
    have w1 : ((e w).1 : ℕ) = m' + 1 := by rw [hw]
    have w2 : ((e w).2 : ℕ) = n' + 1 := by rw [hw]; exact e2
    have bnd : ∀ x, ((e x).1 : ℕ) ≤ m' + 1 ∧ ((e x).2 : ℕ) ≤ n' + 1 := fun x =>
      ⟨by have := (e x).1.2; omega, by have := (e x).2.2; omega⟩
    refine ⟨a, Or.inl rfl, fun x => (e x).1 * n + (e x).2,
      Finset.univ.filter fun x => 1 ≤ ((e x).1 : ℕ),
      Finset.univ.filter fun x => 1 ≤ ((e x).2 : ℕ), w, ?_⟩
    refine ⟨fun x y h => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x => ?_,
      ⟨?_, ?_⟩, fun _ => ⟨?_, ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · have h : ((e x).1 : ℕ) * n + (e x).2 = (e y).1 * n + (e y).2 := h
      have hx := (e x).2.2
      have hy := (e y).2.2
      have h1 : ((e x).1 : ℕ) = (e y).1 := by
        have := congrArg (· / n) h
        simp only [mul_comm _ n] at this
        rwa [Nat.mul_add_div n0, Nat.mul_add_div n0, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
          add_zero, add_zero] at this
      rw [h1, Nat.add_left_cancel_iff] at h
      rw [he x, he y, h1, h]
    · have hx : 1 ≤ ((e x).1 : ℕ) := by simpa using hx
      simp only [(suba x hx).1, (suba x hx).2]
      obtain ⟨r, hr⟩ : ∃ r, ((e x).1 : ℕ) = r + 1 := ⟨(e x).1 - 1, by omega⟩
      rw [hr, Nat.add_sub_cancel, add_mul]
      omega
    · have hx : 1 ≤ ((e x).2 : ℕ) := by simpa using hx
      simp only [(subb x hx).1, (subb x hx).2]
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra h
      have h1 : ((e x).1 : ℕ) = 0 := by omega
      have h2 : ((e x).2 : ℕ) = 0 := by omega
      exact hx (by simp only [h1, h2]; omega)
    · rw [cardA, card]; ring_nf; nlinarith [Nat.zero_le (m' * n')]
    · rw [cardB, card, hn']; ring_nf; nlinarith [Nat.zero_le (m' * n')]
    · simp only [w1, w2]
      exact add_le_add (Nat.mul_le_mul_right n (bnd x).1) (bnd x).2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w1]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w2]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(subb w (by omega)).1, w1]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(suba w (by omega)).2, w2]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [(suba w (by omega)).1, w1] at h
      obtain ⟨r, rfl⟩ : ∃ r, m' = r + 1 := ⟨m' - 1, by omega⟩
      rw [cardA, card, hn']
      ring_nf
      nlinarith [Nat.zero_le (r * n')]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [(subb w (by omega)).2, w2] at h
      obtain ⟨r, rfl⟩ : ∃ r, n' = r + 1 := ⟨n' - 1, by omega⟩
      rw [cardB, card, hn']
      ring_nf
      nlinarith [Nat.zero_le (r * m')]
    · -- `a` is not a multiple of `b`
      exfalso
      have h1 := uniq a ⟨1, by omega⟩ ⟨0, n0⟩ (by simp)
      have h2 := uniq a ⟨0, m0⟩ ⟨n - 1, by omega⟩ (by
        have h3 : n • b = 0 := hn ▸ addOrderOf_nsmul_eq_zero b
        obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
        rw [zero_smul, zero_add, h, neg_eq_iff_add_eq_zero, add_comm]
        rwa [add_smul, one_smul] at h3)
      rw [h1] at h2
      simp at h2

/-- **Two disjoint lists** of `q` elements each, from two sets that are large enough. -/
theorem exists_choice {V : Type*} [DecidableEq V] {P P' : Finset V} {q : ℕ} (h : q ≤ P.card)
    (h' : q ≤ P'.card) (u : 2 * q ≤ (P ∪ P').card) :
    ∃ f : Fin q ⊕ Fin q → V, Function.Injective f ∧ (∀ i, f (Sum.inl i) ∈ P) ∧
      ∀ i, f (Sum.inr i) ∈ P' := by
  let T : Fin q ⊕ Fin q → Finset V := Sum.elim (fun _ => P) fun _ => P'
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).1 fun s => by
    by_cases h1 : ∃ i, Sum.inl i ∈ s
    · obtain ⟨i, hi⟩ := h1
      by_cases h2 : ∃ i, Sum.inr i ∈ s
      · obtain ⟨j, hj⟩ := h2
        have c : s.card ≤ 2 * q := by
          have := Finset.card_le_univ s
          rw [Fintype.card_sum, Fintype.card_fin] at this
          omega
        refine c.trans (u.trans (Finset.card_le_card fun v hv => ?_))
        rcases Finset.mem_union.1 hv with hv | hv
        exacts [Finset.mem_biUnion.2 ⟨_, hi, hv⟩, Finset.mem_biUnion.2 ⟨_, hj, hv⟩]
      · have c : s.card ≤ q := by
          have : s ⊆ Finset.univ.image Sum.inl := by
            rintro (j | j) hj
            · simp
            · exact absurd ⟨j, hj⟩ h2
          have := (Finset.card_le_card this).trans Finset.card_image_le
          rwa [Finset.card_univ, Fintype.card_fin] at this
        exact c.trans (h.trans (Finset.card_le_card fun v hv => Finset.mem_biUnion.2 ⟨_, hi, hv⟩))
    · by_cases h2 : ∃ i, Sum.inr i ∈ s
      · obtain ⟨i, hi⟩ := h2
        have c : s.card ≤ q := by
          have : s ⊆ Finset.univ.image Sum.inr := by
            rintro (j | j) hj
            · exact absurd ⟨j, hj⟩ h1
            · simp
          have := (Finset.card_le_card this).trans Finset.card_image_le
          rwa [Finset.card_univ, Fintype.card_fin] at this
        exact c.trans (h'.trans (Finset.card_le_card fun v hv => Finset.mem_biUnion.2 ⟨_, hi, hv⟩))
      · have : s = ∅ := by
          ext v
          rcases v with j | j
          · simpa using fun hj => h1 ⟨j, hj⟩
          · simpa using fun hj => h2 ⟨j, hj⟩
        simp [this]
  exact ⟨f, inj, fun i => hf (Sum.inl i), fun i => hf (Sum.inr i)⟩

end HostLayers
