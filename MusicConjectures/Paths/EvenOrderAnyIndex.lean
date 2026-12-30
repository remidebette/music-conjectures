module

public import MusicConjectures.Paths.ColumnRooms
public import MusicConjectures.Paths.EvenOrderStep

/-!
# A step of even order, for any number of classes

* **`LiftedTours.isHamiltonDecomposableInto_of_even_step`**: `s` is an element of even order
  `m ≥ 8` of a finite commutative group, and there are at least `3 m - 2` classes modulo its
  multiples. Six elements, with the opposite of each, are in six different classes, none in the
  class of 0; with `s` they generate the group. The graph splits into four Hamilton cycles.

`EvenOrderStep.lean` has the case of an even number of classes, or of some odd number of tours. Here
the number of classes is odd and the three numbers of tours are even. Squares along a tree on the
classes make one tour of `s`, but their number has the wrong parity for the three bundles. So one
more square is needed. An odd cycle has two neighbours of the same colour, whatever the colouring
with two colours: one more square between them leaves one tour of `s` (`StepOne.insert`).

* `isHamiltonDecomposableInto_of_even_tours`: three bundles with even numbers of tours, and an odd
  number of classes.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ}

/-- **Three bundles modulo a step of order `m ≥ 8`**, each with an even number of tours, and an odd
number of classes, at least `3 m - 2`. -/
theorem isHamiltonDecomposableInto_of_even_tours [Finite A] {G : SimpleGraph A} (h8 : 8 ≤ m)
    (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (hd : 3 * m ≤ d + 2) (odd : Odd d)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s m d (p r) (c r))
    (ev : ∀ r, Even (Int.gcd (c r) m))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  -- the bundle with the most tours first
  let G' : Fin 3 → ℕ := fun r => Int.gcd (c r) m
  let τ := Tuple.sort G'
  have mono : Monotone (G' ∘ τ) := Tuple.monotone_sort G'
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans τ
  have σ1 : σ 1 = τ 1 := congrArg τ (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
  have σ0 : σ 0 = τ 2 := congrArg τ (Equiv.swap_apply_left _ _)
  have σ2 : σ 2 = τ 0 := congrArg τ (Equiv.swap_apply_right _ _)
  let g : Fin 3 → ℕ := fun r => Int.gcd (c (σ r)) m
  have g01 : g 1 ≤ g 0 := by
    simp only [g, σ0, σ1]; exact mono (show (1 : Fin 3) ≤ 2 by decide)
  have g12 : g 2 ≤ g 1 := by
    simp only [g, σ1, σ2]; exact mono (show (0 : Fin 3) ≤ 1 by decide)
  have dvd : ∀ r, g r ∣ m := fun r => by
    exact_mod_cast Int.gcd_dvd_right (c (σ r)) (m : ℤ)
  have pos : ∀ r, 0 < g r := fun r => Nat.pos_of_dvd_of_pos (dvd r) (by omega)
  have nz : ∀ r, NeZero (g r) := fun r => ⟨(pos r).ne'⟩
  have ev' : ∀ r, Even (g r) := fun r => ev _
  have le : ∀ r, g r ≤ m := fun r => Nat.le_of_dvd (by omega) (dvd r)
  have part : ∀ r, g r = m ∨ 2 * g r = m ∨ 3 * g r = m ∨ 4 * g r ≤ m := fun r => by
    obtain ⟨t, ht⟩ := dvd r
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t) with rfl | rfl | rfl | rfl | h
    · omega
    · omega
    · omega
    · omega
    · right; right; right
      calc 4 * g r = g r * 4 := mul_comm _ _
        _ ≤ g r * t := Nat.mul_le_mul_left _ h
        _ = m := ht.symm
  choose ν hν using fun r => (T (σ r)).exists_along
  choose μ round hμ using fun r => (hν r).exists_round (T (σ r)) (by omega)
  choose L H using fun r => (hν r).exists_bundle (T (σ r))
  have cN : Fintype.card (A ⧸ AddSubgroup.zmultiples s) = d := by
    rw [← Nat.card_eq_fintype_card, hN]
  have move : ∀ r k, μ r k ≠ k := fun r k h => by
    obtain ⟨q, hq⟩ : ∃ q, q ≠ k := by
      have : Nontrivial (A ⧸ AddSubgroup.zmultiples s) :=
        Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact exists_ne k
    obtain ⟨i, hi⟩ := round r k q
    exact hq (hi.symm.trans (Function.iterate_fixed h i))
  obtain ⟨K, q₀, -, n0, tree, sum, ring, c1, c2, -, ⟨j₁, j1, l1, r1⟩, j₂, j2, l2, r2⟩ :=
    exists_columns (m := m) (g₁ := g 1) (g₂ := g 2) round move h8 (pos 1) (pos 2)
      (by have := le 1; omega) (by have := le 1; omega)
      g12 (by have := part 1; omega) (by have := part 2; omega)
  obtain ⟨κ, two, same⟩ := ring (cN ▸ odd)
  have l1 : j₁ * g 1 ≤ m := by
    rcases l1 with rfl | ⟨-, h⟩
    exacts [(one_mul _).trans_le (le 1), h]
  have l2 : j₂ * g 2 ≤ m := by
    rcases l2 with rfl | ⟨-, h⟩
    exacts [(one_mul _).trans_le (le 2), h]
  -- the columns with one more
  let K' : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s) := ![insert q₀ (K 0), K 1, K 2]
  have c0 : (K' 0).card = (K 0).card + 1 := Finset.card_insert_of_notMem n0
  have sub' : ∀ r, K r ⊆ K' r :=
    forall_fin_three.2 ⟨Finset.subset_insert _ _, subset_rfl, subset_rfl⟩
  rw [Fin.sum_univ_three, cN] at sum
  obtain ⟨x, hx, one, ap⟩ := exists_column_heights (g := g) H (T 0).order (by omega) hμ (round 0)
    move (K := K') (by
      have h0 := ev' 0
      have h1 := ev' 1
      have h2 := ev' 2
      have := le 0
      have := le 1
      have := pos 0
      rw [c0]
      rw [Nat.even_iff] at h0 h1 h2
      rw [Nat.odd_iff] at odd ⊢
      omega) c1 c2 j1 j2 l1 l2 r1 r2
  have xi : ∀ r, Function.Injective (x r) := fun r q q' e => by rw [← hx r q, e, hx]
  have s0 : s ≠ 0 := (T 0).step_ne (by omega)
  have y1 : StepOne s ν fun r => (K r).image (x r) :=
    stepOne_of_tree hμ hx tree (by rw [Fin.sum_univ_three, cN]; exact sum) fun r r' a ha b hb =>
      ap r r' a (Finset.image_subset_image (sub' r) ha) b (Finset.image_subset_image (sub' r') hb)
  have y2 : StepOne s ν fun r => (K' r).image (x r) := by
    refine y1.insert (κ := κ) (r₀ := 0) (a₀ := x 0 q₀)
      (fun r => Finset.image_subset_image (sub' r))
      (forall_fin_three.2 ⟨fun a ha => ?_, fun a ha => Or.inl ha, fun a ha => Or.inl ha⟩)
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      (fun h => n0 ((xi 0).mem_finset_image.1 h)) (fun r a ha => ?_)
      (by rw [hμ, hx]; exact same) ap
    · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 ha
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Finset.mem_image_of_mem _ h1)
    · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 ha
      rw [hμ, hx]; exact two r q h1
  refine isHamiltonDecomposableInto_of_squares (p := fun r => p (σ r)) (c := fun r => c (σ r))
    (by omega) (by omega) (fun r => T (σ r)) (fun r r' h => dis _ _ (σ.injective.ne h))
    (fun v w => ?_) hν (fun r => free_image s0 (hx r)) ap one y2
  rw [hG, σ.surjective.exists]

/-- **A step of even order.** The six steps `L` are in six different classes modulo `s`, none of
them the class of 0. With `s`, of even order `m ≥ 8`, they generate the group, and the multiples of
`s` have index `3 m - 2` or more. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_even_step [Finite A] {L : Finset A} (six : L.card = 6)
    (neg : ∀ x ∈ L, -x ∈ L) (even : Even (addOrderOf s)) (h8 : 8 ≤ addOrderOf s)
    (index : 3 * addOrderOf s ≤ (AddSubgroup.zmultiples s).index + 2)
    (zero : ∀ x ∈ L, x ∉ AddSubgroup.zmultiples s)
    (sep : ∀ x ∈ L, ∀ y ∈ L, x - y ∈ AddSubgroup.zmultiples s → x = y)
    (gen : AddSubgroup.closure (insert s (L : Set A)) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert s (L : Set A))) 4 := by
  obtain ⟨-, C, p, c, T, apart, hC, hG⟩ := exists_three_bundles six neg
    (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) zero sep gen
  have dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')) := fun r r' hr => by
    rw [disjoint_left]
    exact fun v w a b => apart r r' hr (hC r v w a) (hC r' v w b)
  by_cases par : Even (AddSubgroup.zmultiples s).index ∨
      ∃ r, Odd (Int.gcd (c r) (addOrderOf s : ℤ))
  · exact isHamiltonDecomposableInto_of_even_bundles even h8 rfl index T par dis hG
  · rw [not_or, not_exists] at par
    exact isHamiltonDecomposableInto_of_even_tours h8 rfl index (Nat.not_even_iff_odd.1 par.1) T
      (fun r => Nat.not_odd_iff_even.1 (par.2 r)) dis hG

end LiftedTours
