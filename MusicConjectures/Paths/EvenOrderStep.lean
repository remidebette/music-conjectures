module

public import MusicConjectures.Paths.BundleEven
public import MusicConjectures.Paths.BundleTreeAny
public import MusicConjectures.Paths.OddOrderStep

/-!
# Three bundles modulo a step of even order

* **`LiftedTours.isHamiltonDecomposableInto_of_even_bundles`**: `s` is an element of even order
  `m ≥ 8` of a finite commutative group, and there are at least `3 m - 2` classes modulo its
  multiples. Three bundles of tours over the classes and the edges of `s` make a graph. If the
  number of classes is even, or some bundle has an odd number of tours, the graph splits into four
  Hamilton cycles. The other case, and the theorem on steps, are in `EvenOrderAnyIndex.lean`.

The proof is the one for an odd order (`OddOrderStep.lean`), with one difference. A square on a
bundle of tours joins two tours or, sometimes, splits one, so the number of squares on a bundle has
the parity of the number of tours but one. For a bundle with an odd number `g` of tours, `g`
squares also make one tour, one on each (`BundleChain.lean`). This gives the freedom to
correct the parity of the bundle with the most tours, if some number of tours is odd or the number
of classes is even.

* `exists_order`: which bundle comes first, and whether the last one gets one square more.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ}

/-- What the numbers of tours `a`, `b`, `c` of the bundles 0, 1, 2 must satisfy, when the bundle 2
gets `c - 1 + e` squares. -/
structure Counts (m d a b c e : ℕ) : Prop where
  one : b = m ∨ 2 * b ≤ m
  two : e = 0 ∧ ((a = m ∧ b = m ∧ c = m) ∨ 2 * c = m ∨ 3 * c ≤ m) ∨
    e = 1 ∧ (2 * c = m ∨ 4 * c = m ∨ 6 * c ≤ m)
  odd : e = 1 → Odd c
  half : e = 1 → 2 * c = m → a = m
  zero : ∀ n, n + b + c + e = d + 1 → (2 ≤ a ∧ a ≤ n + 1 ∧ Odd (n + a)) ∨
    (Odd a ∧ a ≤ n ∧ Even (n + a))

private theorem dvd_cases {m g : ℕ} (h0 : 0 < m) (h : g ∣ m) : g = m ∨ 2 * g = m ∨ 3 * g ≤ m := by
  obtain ⟨t, rfl⟩ := h
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | h
  · simp at h0
  · simp
  · right; left; ring
  · right; right; rw [mul_comm 3]; exact Nat.mul_le_mul_left _ h

private theorem odd_dvd_cases {m g : ℕ} (h0 : 0 < m) (even : Even m) (h : g ∣ m) (o : Odd g) :
    2 * g = m ∨ 4 * g = m ∨ 6 * g ≤ m := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨j, rfl⟩ : Even t := (Nat.even_mul.1 even).resolve_left (Nat.not_even_iff_odd.2 o)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | h
  · simp at h0
  · left; ring
  · right; left; ring
  · right; right; rw [mul_comm 6]; exact Nat.mul_le_mul_left _ (by omega)

private theorem counts_of_sorted {a b c : ℕ} (h8 : 8 ≤ m) (even : Even m) (hd : 3 * m ≤ d + 2)
    (ha : a ∣ m) (hb : b ∣ m) (hc : c ∣ m) (hab : b ≤ a) (hbc : c ≤ b)
    (par : Even d ∨ Odd a ∨ Odd b ∨ Odd c) :
    ∃ e, Counts m d a b c e ∨ Counts m d a c b e := by
  have m0 : 0 < m := by omega
  have pa := Nat.pos_of_dvd_of_pos ha m0
  have pc := Nat.pos_of_dvd_of_pos hc m0
  have a1 := dvd_cases m0 ha
  have b1 := dvd_cases m0 hb
  have c1 := dvd_cases m0 hc
  have a2 := odd_dvd_cases m0 even ha
  have b2 := odd_dvd_cases m0 even hb
  have c2 := odd_dvd_cases m0 even hc
  have b1' : b = m ∨ 2 * b ≤ m := by clear a1 c1 a2 b2 c2 par; omega
  have c1' : c = m ∨ 2 * c ≤ m := by clear a1 b1 a2 b2 c2 par; omega
  have c0 : (a = m ∧ b = m ∧ c = m) ∨ 2 * c = m ∨ 3 * c ≤ m := by
    have := Nat.le_of_dvd m0 ha
    have := Nat.le_of_dvd m0 hb
    clear a1 b1 b1' c1' a2 b2 c2 par
    omega
  have am := Nat.le_of_dvd m0 ha
  clear b1 c1 ha hb hc
  simp only [Nat.odd_iff, Nat.even_iff] at *
  by_cases h : a % 2 = 1
  · have a3 : 2 * a ≤ m := by have := a2 h; omega
    clear a1 a2 b2 par b1' c1'
    by_cases h' : a = 1 ∧ d % 2 = 1
    · have b3 : b = 1 := by omega
      have c3 : c = 1 := by omega
      obtain ⟨rfl, hd'⟩ := h'
      subst b3 c3
      refine ⟨1, Or.inl ⟨by omega, by omega, fun _ => odd_one, by omega, fun n hn =>
        Or.inr ⟨odd_one, by omega, Nat.even_iff.2 (by omega)⟩⟩⟩
    · refine ⟨0, Or.inl ⟨by omega, Or.inl ⟨rfl, c0⟩, by omega, by omega, fun n hn => ?_⟩⟩
      clear c0 c2
      simp only [Nat.odd_iff, Nat.even_iff]; omega
  have par' : (d + b + c) % 2 = 0 ∨ c % 2 = 1 ∨ b % 2 = 1 := by clear a1 a2 b2 c2 b1' c1' c0; omega
  clear a2 par
  by_cases h1 : (d + b + c) % 2 = 0
  · refine ⟨0, Or.inl ⟨b1', Or.inl ⟨rfl, c0⟩, by omega, by omega, fun n hn => ?_⟩⟩
    clear a1 b2 c2 b1' c1' c0 par'
    simp only [Nat.odd_iff, Nat.even_iff]; omega
  clear c0
  by_cases h2 : c % 2 = 1
  · have c3 := c2 h2
    clear b2 c2 par'
    refine ⟨1, Or.inl ⟨b1', Or.inr ⟨rfl, c3⟩, fun _ => Nat.odd_iff.2 h2, by omega,
      fun n hn => ?_⟩⟩
    have : 2 * c ≤ m := by omega
    clear a1 b1' c1' c3
    simp only [Nat.odd_iff, Nat.even_iff]; omega
  · have h3 : b % 2 = 1 := by omega
    have b3 := b2 h3
    clear b2 c2 par'
    refine ⟨1, Or.inr ⟨c1', Or.inr ⟨rfl, b3⟩, fun _ => Nat.odd_iff.2 h3, by omega,
      fun n hn => ?_⟩⟩
    have : 2 * b ≤ m := by omega
    clear a1 b1' c1' b3
    simp only [Nat.odd_iff, Nat.even_iff]; omega

/-- The bundles in a good order. -/
theorem exists_order {G : Fin 3 → ℕ} (h8 : 8 ≤ m) (even : Even m) (hd : 3 * m ≤ d + 2)
    (dvd : ∀ r, G r ∣ m) (par : Even d ∨ ∃ r, Odd (G r)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (e : ℕ), Counts m d (G (σ 0)) (G (σ 1)) (G (σ 2)) e := by
  let τ := Tuple.sort G
  have mono : Monotone (G ∘ τ) := Tuple.monotone_sort G
  have p : Even d ∨ Odd (G (τ 2)) ∨ Odd (G (τ 1)) ∨ Odd (G (τ 0)) := by
    refine par.imp_right fun ⟨r, hr⟩ => ?_
    obtain ⟨i, rfl⟩ := τ.surjective r
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [hr]
  obtain ⟨e, h | h⟩ := counts_of_sorted h8 even hd (dvd _) (dvd _) (dvd _)
    (mono (show (1 : Fin 3) ≤ 2 by decide)) (mono (show (0 : Fin 3) ≤ 1 by decide)) p
  · refine ⟨(Equiv.swap 0 2).trans τ, e, ?_⟩
    simpa [Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 3) ≠ 0 by decide)
      (show (1 : Fin 3) ≠ 2 by decide)] using h
  · refine ⟨((Equiv.swap 1 2).trans (Equiv.swap 0 2)).trans τ, e, ?_⟩
    simpa [Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide), Equiv.swap_apply_of_ne_of_ne
      (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide)] using h

/-- **Three bundles modulo a step of even order `m ≥ 8`**, with at least `3 m - 2` classes. The
number of classes is even, or some number of tours is odd. -/
theorem isHamiltonDecomposableInto_of_even_bundles [Finite A] {G : SimpleGraph A} (even : Even m)
    (h8 : 8 ≤ m) (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (hd : 3 * m ≤ d + 2)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s m d (p r) (c r))
    (par : Even d ∨ ∃ r, Odd (Int.gcd (c r) m))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  have dvd' : ∀ r, Int.gcd (c r) m ∣ m := fun r => by
    exact_mod_cast Int.gcd_dvd_right (c r) (m : ℤ)
  obtain ⟨σ, e, K⟩ := exists_order (G := fun r => Int.gcd (c r) m) h8 even hd dvd' par
  let g : Fin 3 → ℕ := fun r => Int.gcd (c (σ r)) m
  have pos : ∀ r, 0 < g r := fun r => Nat.pos_of_dvd_of_pos (dvd' (σ r)) (by omega)
  have nz : ∀ r, NeZero (g r) := fun r => ⟨(pos r).ne'⟩
  choose ν hν using fun r => (T (σ r)).exists_along
  choose μ round hμ using fun r => (hν r).exists_round (T (σ r)) (by omega)
  choose L H using fun r => (hν r).exists_bundle (T (σ r))
  have cN : Fintype.card (A ⧸ AddSubgroup.zmultiples s) = d := by
    rw [← Nat.card_eq_fintype_card, hN]
  obtain ⟨o, col, up, ρ, E, dec, hE, c1, c2, h1, h2⟩ := exists_tree_any round (g := g) (e := e) h8
    (by rw [cN]; exact hd) pos K.one K.two
  have total : (E 0).card + g 1 + g 2 + e = d + 1 := by
    have : (Finset.univ.erase o).card = ∑ r, (E r).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ) (by simp)]
      refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
      ext q; simp [hE]
    rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, cN,
      Fin.sum_univ_three] at this
    omega
  have c0 := K.zero _ total
  have move : ∀ k, μ 0 k ≠ k := fun k h => by
    obtain ⟨q, hq⟩ : ∃ q, q ≠ k := by
      have : Nontrivial (A ⧸ AddSubgroup.zmultiples s) :=
        Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact exists_ne k
    obtain ⟨i, hi⟩ := round 0 k q
    exact hq (hi.symm.trans (Function.iterate_fixed h i))
  have full : g 0 = m → Odd ((E 0).card + g 0) := fun h => by
    rcases c0 with h' | h'
    · exact h'.2.2
    · exact absurd even (Nat.not_even_iff_odd.2 (h ▸ h'.1))
  have R : Frame s ν μ o col up ρ := ⟨fun r => (hν r).comm (T (σ r)), hμ, dec⟩
  have e01 : e = 0 ∨ e = 1 := K.two.imp And.left And.left
  obtain ⟨x, hx, ap, one⟩ := R.exists_heights_any (g := g) H (T 0).order (by omega) (round 0) move
    hE c0 c1 (by
      rcases e01 with h | h
      · left; omega
      · right; exact ⟨by omega, K.odd h⟩) h1 (by
      rcases h2 with h2 | ⟨a, b, e0, h2⟩ | ⟨a, e1, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨⟨h8, a, full a⟩, Or.inl ⟨b, by omega, h2⟩⟩
      · have a0 := K.half e1 a
        exact Or.inr ⟨⟨h8, a0, full a0⟩, Or.inr ⟨a, h2⟩⟩)
  refine isHamiltonDecomposableInto_of_parents (p := fun r => p (σ r)) (c := fun r => c (σ r))
    (by omega) (by omega) (fun r => T (σ r)) (fun r r' h => dis _ _ (σ.injective.ne h))
    (fun v w => ?_) hν hx (ρ := ρ) (fun q hq => ?_) ap fun r => ?_
  · rw [hG, σ.surjective.exists]
  · rw [R.cls_step, hx]; exact dec q hq
  · have : bases ν col up x o r = (E r).image (base ν col up x) := by
      ext a
      simp only [mem_bases, Finset.mem_image, hE, and_assoc]
    rw [this]; exact one r

end LiftedTours
