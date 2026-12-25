module

public import KnownResults.Combinatorics.Graph.IGraphPart

/-!
# Bicirculants from I-graphs

**`SimpleGraph.isHamiltonian_bicirculant_of_igraph`**: if the theorem on I-graphs holds (`SimpleGraph.IGraphTheorem`),
then every connected bicirculant with one spoke at each vertex and the same number of steps in its two copies, at least
one, has a Hamilton cycle, unless it is `G(n, 2)` with `n ≡ 5 (mod 6)`.

One step of each copy gives an I-graph on a part of the notes. If one choice of the two steps gives a Hamiltonian one,
all the other steps can be added to its cycle. If no choice does, the steps are linked by doublings: `a`, `c` in the
first copy and `b`, `d` in the second one are such that `b = ±2a`, `c = ±2b`, `d = ±2c`, `a = ±2d`, so `15a = 0` or `17a
= 0`, and only 17 notes are possible (`SimpleGraph.addOrderOf_eq_seventeen`). When half the circle is a step, a path is
enough.

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, "On the Hamiltonian bicirculants", preprint,
[arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1), Proposition 4.1, pp. 13–15, for the statement. We could not
verify the paths used there between two vertices of the second copy of `G(n, 2)` (p. 14), because an exhaustive search
found none between some of them for `n = 11`; the choice of another pair of steps is used here instead and needs no
such path.
-/

@[expose] public section

namespace SimpleGraph

variable {n : ℕ} {R S T : Set (ZMod n)} {s a b c d : ZMod n}

private theorem order_of_double [NeZero n] {N : ℕ} (hN : N % 6 = 5) (h : b = 2 • a ∨ b = -(2 • a))
    (hcard : Nat.card (AddSubgroup.closure {a, b}) = N) :
    addOrderOf a = N ∧ addOrderOf b = N ∧ AddSubgroup.zmultiples b = AddSubgroup.zmultiples a ∧
      AddSubgroup.closure {a, b} = AddSubgroup.zmultiples a := by
  have hb : b ∈ AddSubgroup.zmultiples a := by
    rcases h with rfl | rfl
    · exact AddSubgroup.nsmul_mem_zmultiples a 2
    · exact AddSubgroup.neg_mem _ (AddSubgroup.nsmul_mem_zmultiples a 2)
  have hcl : AddSubgroup.closure {a, b} = AddSubgroup.zmultiples a := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_)
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.subset_closure (by simp)))
    rintro x (rfl | rfl)
    exacts [AddSubgroup.mem_zmultiples x, hb]
  have ha : addOrderOf a = N := by rw [← hcard, hcl, Nat.card_zmultiples]
  have hb' : addOrderOf b = N := by
    have h1 : addOrderOf (2 • a) = addOrderOf a :=
      Nat.Coprime.addOrderOf_nsmul (Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega))).symm
    rcases h with rfl | rfl
    · rw [h1, ha]
    · rw [addOrderOf_neg, h1, ha]
  refine ⟨ha, hb', ?_, hcl⟩
  refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hb) ?_
  rw [Nat.card_zmultiples, Nat.card_zmultiples, ha, hb']

/-- In an exceptional pair both steps have the same order, and generate the same subgroup. -/
theorem IsExceptional.order [NeZero n] (h : IsExceptional (Nat.card (AddSubgroup.closure {a, b})) a b) :
    addOrderOf a % 6 = 5 ∧ addOrderOf b = addOrderOf a ∧ AddSubgroup.zmultiples b = AddSubgroup.zmultiples a ∧
      AddSubgroup.closure {a, b} = AddSubgroup.zmultiples a := by
  obtain ⟨h1, h2 | h2⟩ := h
  · obtain ⟨h3, h4, h5, h6⟩ := order_of_double h1 h2 rfl
    exact ⟨by omega, by omega, h5, h6⟩
  · have hc : AddSubgroup.closure {b, a} = AddSubgroup.closure {a, b} := by rw [Set.pair_comm]
    obtain ⟨h3, h4, h5, h6⟩ := order_of_double h1 h2 (by rw [hc])
    exact ⟨by omega, by omega, h5.symm, by rw [← hc, h6, h5]⟩

/-- In a group of odd order the double determines an element, up to sign. -/
private theorem eq_or_eq_neg_of_double {N : ℕ} (hN : N % 2 = 1) {x y z : ZMod n} (hx : N • x = 0) (hz : N • z = 0)
    (h1 : y = 2 • x ∨ y = -(2 • x)) (h2 : y = 2 • z ∨ y = -(2 • z)) : x = z ∨ x = -z := by
  obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
  have key : ∀ {u : ZMod n}, (2 * k + 1) • u = 0 → u = (k + 1) • 2 • u := fun {u} hu => by
    rw [smul_smul, show (k + 1) * 2 = 2 * k + 1 + 1 by ring, add_nsmul, hu, zero_add, one_nsmul]
  have h : (2 • x : ZMod n) = 2 • z ∨ (2 • x : ZMod n) = -(2 • z) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact .inl (h1.symm.trans h2)
    · exact .inr (h1.symm.trans h2)
    · exact .inr (by rw [← h2, h1, neg_neg])
    · exact .inl (neg_injective (h1.symm.trans h2))
  rcases h with h | h
  · exact .inl (by rw [key hx, h, ← key hz])
  · exact .inr (by rw [key hx, h, smul_neg, ← key hz])

/-- One more doubling. -/
private theorem double_of_multiple {k : ℕ} (h : b = k • a ∨ b = -(k • a)) (h' : c = 2 • b ∨ c = -(2 • b)) :
    c = (2 * k) • a ∨ c = -((2 * k) • a) := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
    simp only [smul_neg, neg_neg, smul_smul, true_or, or_true]

/-- **Four steps in a ring of doublings: 17 notes.** -/
theorem addOrderOf_eq_seventeen [NeZero n] (hN : addOrderOf a % 6 = 5) (hac : ¬ (a = c ∨ a = -c))
    (hb : b = 2 • a ∨ b = -(2 • a)) (hc : c = 2 • b ∨ c = -(2 • b)) (hd : d = 2 • c ∨ d = -(2 • c))
    (ha : a = 2 • d ∨ a = -(2 • d)) : addOrderOf a = 17 := by
  have hc' : c = 4 • a ∨ c = -(4 • a) := double_of_multiple hb hc
  have hd' : d = 8 • a ∨ d = -(8 • a) := double_of_multiple hc' hd
  have ha' : a = 16 • a ∨ a = -(16 • a) := double_of_multiple hd' ha
  have h5 : addOrderOf a ≠ 5 := fun h5 => hac (by
    have h6 : 4 • a + a = 0 := by
      rw [← succ_nsmul]; have := addOrderOf_nsmul_eq_zero a; rwa [h5] at this
    rcases hc' with rfl | rfl
    · exact .inr (eq_neg_of_add_eq_zero_right h6)
    · exact .inl (eq_neg_of_add_eq_zero_right h6))
  rcases ha' with h | h
  · have h1 : addOrderOf a ∣ 15 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by
      have : 15 • a + a = a := by rw [← succ_nsmul]; exact h.symm
      simpa using this)
    have := Nat.le_of_dvd (by omega) h1
    have h2 : addOrderOf a = 5 ∨ addOrderOf a = 11 := by omega
    rcases h2 with h2 | h2
    · exact absurd h2 h5
    · rw [h2] at h1; omega
  · have h1 : addOrderOf a ∣ 17 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by
      rw [succ_nsmul]; nth_rewrite 2 [h]; exact add_neg_cancel _)
    have := Nat.le_of_dvd (by omega) h1
    have h2 : addOrderOf a = 5 ∨ addOrderOf a = 11 ∨ addOrderOf a = 17 := by omega
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 h5
    · rw [h2] at h1; omega
    · exact h2

/-- **Two steps of each copy that are exceptional in the four ways: the graph on 17 notes.** -/
theorem hasRichCycle_of_four [NeZero n] (hR : ∀ x ∈ R, -x ∈ R) (hT : ∀ x ∈ T, -x ∈ T) (hs : s ∈ S) (ha : a ∈ R)
    (hc : c ∈ R) (hb : b ∈ T) (hd : d ∈ T) (hac : ¬ (a = c ∨ a = -c)) (hbd : ¬ (b = d ∨ b = -d))
    (hex : ∀ x ∈ ({a, c} : Set (ZMod n)), ∀ y ∈ ({b, d} : Set (ZMod n)),
      IsExceptional (Nat.card (AddSubgroup.closure {x, y})) x y) : ∃ K, HasRichCycle R S T K s := by
  have hab := hex a (by simp) b (by simp)
  have had := hex a (by simp) d (by simp)
  have hcb := hex c (by simp) b (by simp)
  have hcd := hex c (by simp) d (by simp)
  obtain ⟨hN, ob, -, -⟩ := hab.order
  obtain ⟨-, od, -, -⟩ := had.order
  obtain ⟨-, oc, -, -⟩ := hcb.order
  have na : addOrderOf a • a = 0 := addOrderOf_nsmul_eq_zero a
  have nb : addOrderOf a • b = 0 := by rw [← ob]; exact addOrderOf_nsmul_eq_zero b
  have nd : addOrderOf a • d = 0 := by rw [← od]; exact addOrderOf_nsmul_eq_zero d
  have nc : addOrderOf a • c = 0 := by rw [← ob, oc]; exact addOrderOf_nsmul_eq_zero c
  have hodd : addOrderOf a % 2 = 1 := by omega
  have same : ∀ {x y z : ZMod n}, (y = 2 • x ∨ y = -(2 • x)) → (z = 2 • x ∨ z = -(2 • x)) → y = z ∨ y = -z := by
    rintro x y z (rfl | rfl) (rfl | rfl) <;> simp
  -- the ring of doublings, once its direction is known
  have key : ∀ {b d : ZMod n}, b ∈ T → d ∈ T → (b = 2 • a ∨ b = -(2 • a)) → (c = 2 • b ∨ c = -(2 • b)) →
      (d = 2 • c ∨ d = -(2 • c)) → (a = 2 • d ∨ a = -(2 • d)) → ∃ K, HasRichCycle R S T K s := by
    intro b d hb hd h1 h2 h3 h4
    have h17 := addOrderOf_eq_seventeen hN hac h1 h2 h3 h4
    have flip : ∀ {P : Set (ZMod n)}, (∀ x ∈ P, -x ∈ P) → ∀ {x y : ZMod n}, y ∈ P → (y = x ∨ y = -x) → x ∈ P := by
      rintro P hP x y hy (rfl | rfl)
      · exact hy
      · simpa using hP _ hy
    have hc' : c = 4 • a ∨ c = -(4 • a) := double_of_multiple h1 h2
    have hd' : d = 8 • a ∨ d = -(8 • a) := double_of_multiple hc' h3
    exact hasRichCycle_seventeen hs h17 ha (flip hR hc hc') (flip hT hb h1) (flip hT hd hd')
  rcases hab.2 with h1 | h1 <;> rcases had.2 with h2 | h2
  · exact absurd (same h1 h2) hbd
  · rcases hcb.2 with h3 | h3
    · exact absurd (eq_or_eq_neg_of_double hodd na nc h1 h3) hac
    · rcases hcd.2 with h4 | h4
      · exact key hb hd h1 h3 h4 h2
      · exact absurd (eq_or_eq_neg_of_double hodd nb nd h3 h4) hbd
  · rcases hcd.2 with h3 | h3
    · exact absurd (eq_or_eq_neg_of_double hodd na nc h2 h3) hac
    · rcases hcb.2 with h4 | h4
      · exact key hd hb h2 h3 h4 h1
      · exact absurd (eq_or_eq_neg_of_double hodd nb nd h4 h3) hbd
  · exact absurd (eq_or_eq_neg_of_double hodd nb nd h1 h2) hbd

/-- Among four steps or more, one is not its own opposite, nor `b` or its opposite. -/
private theorem exists_other [NeZero n] {P : Set (ZMod n)} (h0 : 0 ∉ P) (hP : 4 ≤ P.ncard) (b : ZMod n) :
    ∃ d ∈ P, d ≠ -d ∧ ¬ (b = d ∨ b = -d) := by
  have h1 : 1 < (P \ {b, -b}).ncard := by
    have h2 := Set.ncard_le_ncard_sdiff_add_ncard P {b, -b} (Set.toFinite _)
    have h3 := Set.ncard_insert_le b {-b}
    rw [Set.ncard_singleton] at h3
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 h1
  have key : ∀ x ∈ P \ {b, -b}, ¬ (b = x ∨ b = -x) := by
    rintro x ⟨-, hx⟩ (rfl | rfl) <;> simp at hx
  by_cases hx' : x = -x
  · by_cases hy' : y = -y
    · exact absurd (eq_of_eq_neg (fun h => h0 (h ▸ hx.1)) (fun h => h0 (h ▸ hy.1)) hx' hy') hxy
    · exact ⟨y, hy.1, hy', key y hy⟩
  · exact ⟨x, hx.1, hx', key x hx⟩

/-- **One spoke at each vertex**, from the theorem on I-graphs. -/
theorem isHamiltonian_bicirculant_of_igraph [NeZero n] (hI : IGraphTheorem) (hR : ∀ x ∈ R, -x ∈ R) (hT : ∀ x ∈ T,
    -x ∈ T)
    (hR0 : 0 ∉ R) (hT0 : 0 ∉ T) (hcard : R.ncard = T.ncard) (hne : R.Nonempty)
    (hconn : (bicirculant R {s} T).Connected)
    (hex : ¬ ∃ a b, R = {a, -a} ∧ T = {b, -b} ∧ IsExceptional n a b) : (bicirculant R {s} T).IsHamiltonian := by
  have hs : s ∈ ({s} : Set (ZMod n)) := rfl
  have hgen : AddSubgroup.closure (R ∪ T) = ⊤ := by
    have h1 := diffSpan_sup_eq_top hs hconn
    have h2 : HaarPath.diffSpan {s} = ⊥ := by
      rw [eq_bot_iff]
      refine HaarPath.diffSpan_le (r := s) ?_
      rintro x rfl; simp
    rwa [h2, bot_sup_eq] at h1
  have hup : ∀ {K : AddSubgroup (ZMod n)}, HasRichCycle R {s} T K s → (bicirculant R {s} T).IsHamiltonian :=
    fun h => h.isHamiltonian (by rw [hgen, sup_top_eq])
  -- half the circle in one copy is in the other one
  have half : ∀ {K : AddSubgroup (ZMod n)} {h : ZMod n} {E x y}, h ∈ R → h ∈ T → h = -h → h ∉ K →
      (∀ x ∈ R ∪ T, x ∈ K ∨ x = h) → PathOn (bicirculant R {s} T) (bicirculantPart K s) E x y →
      (bicirculant R {s} T).IsHamiltonian := by
    rintro K h E x y h1 h2 h3 h4 h5 ⟨p, hp, hX, -⟩
    refine isHamiltonian_bicirculant_of_half (s := s) h1 h2 K h4 (fun x => ?_) p hp (fun x => hX _) fun y => hX _
    have hcl : AddSubgroup.closure (R ∪ T) ≤ K ⊔ AddSubgroup.zmultiples h := (AddSubgroup.closure_le _).2 fun x hx => by
      rcases h5 x hx with h6 | rfl
      · exact AddSubgroup.mem_sup_left h6
      · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x)
    have hx : x ∈ K ⊔ AddSubgroup.zmultiples h := hcl (hgen ▸ AddSubgroup.mem_top x)
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    have h2 : h + h = 0 := by nth_rewrite 2 [h3]; exact add_neg_cancel h
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left
      rwa [mul_comm, mul_smul, two_smul, h2, smul_zero, add_zero]
    · right
      rwa [add_smul, mul_comm, mul_smul, two_smul, h2, smul_zero, zero_add, one_smul, add_sub_cancel_right]
  have h0 : ∀ x ∈ R ∪ T, x ≠ 0 := by
    rintro x (hx | hx) rfl
    exacts [hR0 hx, hT0 hx]
  by_cases hinv : ∀ x ∈ R ∪ T, x = -x
  · -- two notes
    obtain ⟨h, hh⟩ := hne
    have heq : ∀ x ∈ R ∪ T, x = h := fun x hx =>
      eq_of_eq_neg (h0 x hx) (h0 h (.inl hh)) (hinv x hx) (hinv h (.inl hh))
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := T) (by
      rw [← hcard]; exact Set.ncard_ne_zero_of_mem hh (Set.toFinite R))
    have h1 : PathOn (bicirculant R {s} T) {.inl 0} ∅ (.inl 0) (.inl 0) := ⟨.nil, .nil, by simp, by simp⟩
    have h2 : PathOn (bicirculant R {s} T) {.inr s} ∅ (.inr s) (.inr s) := ⟨.nil, .nil, by simp, by simp⟩
    refine half (K := ⊥) hh (heq y (.inr hy) ▸ hy) (hinv h (.inl hh)) (fun h3 => h0 h (.inl hh) h3)
      (fun x hx => .inr (heq x hx)) ((h1.join h2 (by simp) (show s - 0 ∈ ({s} : Set _) by simp)).congr fun v => ?_)
    rcases v with v | v
    · change v = 0 ↔ _; simp
    · change v - s = 0 ↔ _; simp [sub_eq_zero]
  -- each copy has a step that is not its own opposite
  have key : ∀ {P Q : Set (ZMod n)}, (∀ x ∈ P, -x ∈ P) → 0 ∉ Q → P.ncard = Q.ncard → (∃ x ∈ P, x ≠ -x) →
      ∃ x ∈ Q, x ≠ -x := by
    rintro P Q hP hQ0 hPQ ⟨x, hx, hx'⟩
    have h1 : 1 < Q.ncard := by
      rw [← hPQ, Set.one_lt_ncard_iff (Set.toFinite P)]
      exact ⟨x, -x, hx, hP x hx, hx'⟩
    obtain ⟨y, z, hy, hz, hyz⟩ := (Set.one_lt_ncard_iff (Set.toFinite Q)).1 h1
    by_contra! h2
    exact hyz (eq_of_eq_neg (fun h3 => hQ0 (h3 ▸ hy)) (fun h3 => hQ0 (h3 ▸ hz)) (h2 y hy) (h2 z hz))
  push Not at hinv
  obtain ⟨x, hx, hx'⟩ := hinv
  obtain ⟨⟨a, ha, ha2⟩, b, hb, hb2⟩ : (∃ x ∈ R, x ≠ -x) ∧ ∃ x ∈ T, x ≠ -x := by
    rcases hx with hx | hx
    · exact ⟨⟨x, hx, hx'⟩, key hR hT0 hcard ⟨x, hx, hx'⟩⟩
    · exact ⟨key hT hR0 hcard.symm ⟨x, hx, hx'⟩, x, hx, hx'⟩
  by_cases hall : ∃ a ∈ R, ∃ b ∈ T, a ≠ -a ∧ b ≠ -b ∧ ¬ IsExceptional (Nat.card (AddSubgroup.closure {a, b})) a b
  · obtain ⟨a, ha, b, hb, ha2, hb2, h⟩ := hall
    exact hup (hasRichCycle_of_igraph hI hs ha hb ha2 hb2 h)
  push Not at hall
  have hab := hall a ha b hb ha2 hb2
  have hsub : ∀ {P : Set (ZMod n)} {x : ZMod n}, (∀ x ∈ P, -x ∈ P) → x ∈ P → {x, -x} ⊆ P := by
    rintro P x hP hx y (rfl | rfl)
    exacts [hx, hP _ hx]
  by_cases h4 : 4 ≤ R.ncard
  · obtain ⟨c, hc, hc2, hac⟩ := exists_other hR0 h4 a
    obtain ⟨d, hd, hd2, hbd⟩ := exists_other hT0 (hcard ▸ h4) b
    obtain ⟨K, hK⟩ := hasRichCycle_of_four (S := {s}) hR hT hs ha hc hb hd hac hbd (by
      rintro x (rfl | rfl) y (rfl | rfl)
      exacts [hab, hall _ ha _ hd ha2 hd2, hall _ hc _ hb hc2 hb2, hall _ hc _ hd hc2 hd2])
    exact hup hK
  -- three steps at most
  have hfew : ∀ {P : Set (ZMod n)} {x : ZMod n}, (∀ x ∈ P, -x ∈ P) → 0 ∉ P → P.ncard < 4 → x ∈ P → x ≠ -x →
      ∀ y ∈ P, y ∉ ({x, -x} : Set (ZMod n)) → y = -y := by
    intro P x hP hP0 h5 hx hx2 y hy hyx
    by_contra hy2
    have h6 : ({x, -x, y, -y} : Set (ZMod n)).ncard = 4 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyx
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hy2]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hyx.2 h.symm, fun h => hyx.1 (neg_injective h).symm⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hx2, fun h => hyx.1 h.symm, fun h => hyx.2 (by rw [h, neg_neg])⟩
    have h7 := Set.ncard_le_ncard (s := {x, -x, y, -y}) (t := P) (by
      rintro z (rfl | rfl | rfl | rfl)
      exacts [hx, hP _ hx, hy, hP _ hy]) (Set.toFinite P)
    omega
  obtain ⟨hN, hord, hz, hcl⟩ := hab.order
  by_cases hRa : R ⊆ {a, -a}
  · have hR' : R = {a, -a} := hRa.antisymm (hsub hR ha)
    have hT' : T = {b, -b} := by
      refine (Set.eq_of_subset_of_ncard_le (hsub hT hb) ?_ (Set.toFinite T)).symm
      rw [← hcard, hR', Set.ncard_pair ha2, Set.ncard_pair hb2]
    refine absurd ⟨a, b, hR', hT', ?_⟩ hex
    have htop : AddSubgroup.closure {a, b} = ⊤ := by
      refine top_unique (hgen ▸ (AddSubgroup.closure_le _).2 ?_)
      have h5 : a ∈ AddSubgroup.closure {a, b} := AddSubgroup.subset_closure (by simp)
      have h6 : b ∈ AddSubgroup.closure {a, b} := AddSubgroup.subset_closure (by simp)
      rw [hR', hT']
      rintro x ((rfl | rfl) | (rfl | rfl))
      exacts [h5, AddSubgroup.neg_mem _ h5, h6, AddSubgroup.neg_mem _ h6]
    rwa [htop, AddSubgroup.card_top, Nat.card_zmod] at hab
  · -- half the circle is a step on both sides
    obtain ⟨h, hh, hha⟩ := Set.not_subset.1 hRa
    have hh2 := hfew hR hR0 (by omega) ha ha2 h hh hha
    have h3 : 2 < R.ncard := by
      have := Set.ncard_lt_ncard (s := {a, -a}) (t := R) ⟨hsub hR ha, hRa⟩ (Set.toFinite R)
      rwa [Set.ncard_pair ha2] at this
    obtain ⟨g, hg, hgb⟩ := Set.not_subset.1 fun h5 : T ⊆ {b, -b} => by
      have := Set.ncard_le_ncard h5 (Set.toFinite _)
      rw [Set.ncard_pair hb2] at this
      omega
    have hg2 := hfew hT hT0 (by omega) hb hb2 g hg hgb
    obtain rfl : g = h := eq_of_eq_neg (h0 g (.inr hg)) (h0 h (.inl hh)) hg2 hh2
    obtain ⟨E, x, y, hP⟩ := exists_pathOn_of_order (S := {s}) hs ha hb (by omega) hord hz
    refine half (K := AddSubgroup.zmultiples a) hh hg hh2 (fun h5 => ?_) (fun x hx => ?_) hP
    · have h6 : addOrderOf g ∣ addOrderOf a := by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h5
        refine addOrderOf_dvd_iff_nsmul_eq_zero.2 ?_
        rw [← hk, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
      have h7 : addOrderOf g ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by
        rw [two_nsmul]; nth_rewrite 2 [hh2]; exact add_neg_cancel g)
      rcases (Nat.dvd_prime Nat.prime_two).1 h7 with h8 | h8
      · exact h0 g (.inr hg) (AddMonoid.addOrderOf_eq_one_iff.1 h8)
      · rw [h8] at h6; omega
    · have ha' := AddSubgroup.mem_zmultiples a
      have hb' : b ∈ AddSubgroup.zmultiples a := hz ▸ AddSubgroup.mem_zmultiples b
      rcases hx with hx | hx
      · by_cases h5 : x ∈ ({a, -a} : Set (ZMod n))
        · rcases h5 with rfl | rfl
          exacts [.inl ha', .inl (AddSubgroup.neg_mem _ ha')]
        · exact .inr (eq_of_eq_neg (h0 x (.inl hx)) (h0 g (.inr hg)) (hfew hR hR0 (by omega) ha ha2 x hx h5) hh2)
      · by_cases h5 : x ∈ ({b, -b} : Set (ZMod n))
        · rcases h5 with rfl | rfl
          exacts [.inl hb', .inl (AddSubgroup.neg_mem _ hb')]
        · exact .inr (eq_of_eq_neg (h0 x (.inr hx)) (h0 g (.inr hg)) (hfew hT hT0 (by omega) hb hb2 x hx h5) hh2)

end SimpleGraph
