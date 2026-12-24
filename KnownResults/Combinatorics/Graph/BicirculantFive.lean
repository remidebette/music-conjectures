module

public import KnownResults.Combinatorics.Graph.BicirculantNine

/-!
# Bicirculants: five components, one step twice the other

**`SimpleGraph.SpokeRing.hasRichCycle_of_five`**: a step `a` of the first copy goes through five cells of a
bicirculant, and a
step `b` of the second copy goes to the cell of `2 • a`. The five cells then have a cycle through them all, with two
edges
inside each copy. Without the spokes beyond the first one, this is the pattern of the Petersen graph, which has no such
cycle.

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, "On the hamiltonicity problem of bicirculants: a reduction to
cyclic
Haar graphs", preprint, [arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), Section 5, pp. 13–18, where this case
is part of a larger one. The cycle written here is ours.
-/

@[expose] public section

namespace SimpleGraph.SpokeRing

variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}

theorem hasRichCycle_of_five (h : SpokeRing S K s N w) (ha : a ∈ R) (hb : b ∈ T) (hb0 : b ≠ 0) (hab : b - 2 • a ∈ K)
    (hdis : ∀ i j : ℕ, i < j → j ≤ 4 → ∀ x, x - i • a ∈ K → x - j • a ∉ K)
    (hcov : ∀ x, x ∈ K ⊔ AddSubgroup.zmultiples a ↔ ∃ j ≤ 4, x - j • a ∈ K) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have h4 := h.four_le
  obtain ⟨m, hm⟩ := h.even
  have ha0 : a ≠ 0 := by rintro rfl; exact hdis 0 1 (by omega) (by omega) 0 (by simp) (by simp)
  have hper : ∀ c q, ringAt w c (q + N) = ringAt w c q := fun c q => (h.ringAt_eq_iff).2 (by simp)
  have hd : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
      Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) := by
    intro i j hi hj hij
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact disjoint_bicirculantCell (hdis i j h1 (by omega) (i • a) (by simp))
    · exact (disjoint_bicirculantCell (hdis j i h1 (by omega) (j • a) (by simp))).symm
  have hne : ∀ {i j : ℕ} {p q}, i < 5 → j < 5 → i ≠ j → ringAt w (i • a) p ≠ ringAt w (j • a) q := fun h1 h2 h3 h5 =>
    Set.disjoint_left.1 (hd _ _ h1 h2 h3) (h.ringAt_mem _ _) (by rw [h5]; exact h.ringAt_mem _ _)
  have hA : ∀ (i : ℕ) {p}, Even p → (bicirculant R S T).Adj (ringAt w (i • a) p) (ringAt w ((i + 1) • a) p) :=
    fun i p hp => by rw [succ_nsmul]; exact h.adj_left hp ha ha0 _
  have hBs : ∀ (i : ℕ) {p q}, Odd p → (∀ c, ringAt w (c + (b - 2 • a)) p = ringAt w c q) →
      (bicirculant R S T).Adj (ringAt w (i • a) p) (ringAt w ((i + 2) • a) q) := fun i p q hp hq => by
    rw [← hq, add_nsmul, add_assoc, add_sub_cancel]; exact h.adj_right hp hb hb0 _
  have hcell : ∀ {J : ℕ → ℕ} {p q : ℕ → ℕ}, (∀ t ≤ 7, J t ≤ 4) →
      (∀ j ≤ 4, ∀ k, ∃ t ≤ 7, J t = j ∧ ∃ i, p t ≤ i ∧ i ≤ q t ∧ i % N = k % N) →
      {v | ∃ t ≤ 7, ∃ i, p t ≤ i ∧ i ≤ q t ∧ ringAt w (J t • a) i = v} =
        bicirculantPart (K ⊔ AddSubgroup.zmultiples a) s := fun {J p q} h1 h2 => by
    rw [← iUnion_cell_eq hcov]
    ext v
    constructor
    · rintro ⟨t, ht, i, -, -, rfl⟩
      exact ⟨_, h1 t ht, h.ringAt_mem _ _⟩
    · rintro ⟨j, hj, hv⟩
      obtain ⟨k, rfl⟩ := (h.mem_cell_iff _).1 hv
      obtain ⟨t, ht, rfl, i, h3, h5, h6⟩ := h2 j hj k
      exact ⟨t, ht, i, h3, h5, (h.ringAt_eq_iff).2 h6⟩
  have hsym : ∀ {i j i' j' : ℕ} {p p' q q'}, i < 5 → i' < 5 → j' < 5 → i ≠ i' → i ≠ j' →
      s(ringAt w (i • a) p, ringAt w (j • a) q) ≠ s(ringAt w (i' • a) p', ringAt w (j' • a) q') :=
    fun h1 h2 h3 h5 h6 h7 => (Sym2.eq_iff.1 h7).elim (fun h8 => hne h1 h2 h5 h8.1) fun h8 => hne h1 h3 h6 h8.1
  by_cases hk : b - 2 • a = 0
  · have hB : ∀ (i : ℕ) {p}, Odd p → (bicirculant R S T).Adj (ringAt w (i • a) p) (ringAt w ((i + 2) • a) p) :=
      fun i p hp => hBs i hp fun c => by rw [hk, add_zero]
    have o1 : Odd (1 + N) := ⟨m, by omega⟩
    have d2 : Even 2 := even_two
    have d3 : Odd 3 := by decide
    have d4 : Even 4 := by decide
    obtain ⟨E, hE, hl, -⟩ := h.exists_cycleOn_arcs (R := R) (T := T) (l := 7) (by omega)
      (c := fun t => ([0, 2, 1, 3, 4, 2, 3, 1].getD t 0 : ℕ) • a)
      (p := fun t => [2, 4, 4, 4, 4, 2, 2, 2].getD t 0)
      (q := fun t => [1 + N, 1 + N, 1 + N, 1 + N, 3 + N, 3, 3, 3].getD t 0)
      (f := fun t => [false, true, false, true, false, true, false, true].getD t false)
      (fun t ht => by interval_cases t <;> simp <;> omega)
      (fun t t' h1 h2 => by
        interval_cases t' <;> interval_cases t <;>
          first
          | exact .inl (hd _ _ (by decide) (by decide) (by decide))
          | exact .inr ⟨rfl, 2, by simp; omega⟩)
      (fun t ht => by
        interval_cases t
        · exact hB 0 o1
        · exact (hA 1 d4).symm
        · exact hB 1 o1
        · exact hA 3 d4
        · change (bicirculant R S T).Adj (ringAt w (4 • a) (3 + N)) (ringAt w (2 • a) 3)
          rw [hper]; exact (hB 2 d3).symm
        · exact hA 2 d2
        · exact (hB 1 d3).symm)
      (hA 0 even_two).symm
    rw [hcell (J := fun t => [0, 2, 1, 3, 4, 2, 3, 1].getD t 0) (fun t ht => by interval_cases t <;> simp) (by
      intro j hj k
      obtain ⟨i, h1, h2, h3⟩ := h.exists_mem_window 1 k
      obtain ⟨i', h1', h2', h3'⟩ := h.exists_mem_window 3 k
      interval_cases j
      · exact ⟨0, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i ≤ 3
        · exact ⟨7, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
        · exact ⟨2, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i ≤ 3
        · exact ⟨5, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
        · exact ⟨1, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i ≤ 3
        · exact ⟨6, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
        · exact ⟨3, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · exact ⟨4, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩)] at hE
    exact hE.hasRichCycle (hl 1 (by omega)) (hl 3 (by omega))
      (hsym (i := 2) (j := 1) (i' := 3) (j' := 4) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hl 0 (by omega)) (hl 2 (by omega))
      (hsym (i := 0) (j := 2) (i' := 1) (j' := 3) (by omega) (by omega) (by omega) (by omega) (by omega))
      ⟨h.isLeft_ringAt d4, h.isLeft_ringAt d4, h.isLeft_ringAt d4,
        h.isLeft_ringAt d4⟩
      ⟨h.isRight_ringAt o1, h.isRight_ringAt o1, h.isRight_ringAt o1, h.isRight_ringAt o1⟩
  · obtain ⟨β, b1, b2, b3, b4⟩ := h.exists_shift hab odd_one 1
    obtain ⟨γ, c1, c2, c3, c4⟩ := h.exists_shift hab b3 β
    have hfix : ∀ p, Odd p → (∀ c, ringAt w (c + (b - 2 • a)) p = ringAt w c p) → False := fun p hp h1 => by
      obtain ⟨x, hx⟩ := h.exists_inr hp
      have h2 := h1 0
      rw [hx, hx] at h2
      exact hk (by simpa using Sum.inr_injective h2)
    have b5 : β ≠ 1 + N := fun h1 => hfix 1 odd_one fun c => by rw [b4, h1, hper]
    have c5 : γ ≠ β + N := fun h1 => hfix β b3 fun c => by rw [c4, h1, hper]
    have hB1 : ∀ i : ℕ, (bicirculant R S T).Adj (ringAt w (i • a) (1 + N)) (ringAt w ((i + 2) • a) β) := fun i => by
      rw [hper]; exact hBs i odd_one b4
    have hB2 : ∀ i : ℕ, (bicirculant R S T).Adj (ringAt w (i • a) β) (ringAt w ((i + 2) • a) γ) := fun i => hBs i b3 c4
    obtain ⟨β', hβ'⟩ := b3
    obtain ⟨γ', hγ'⟩ := c3
    have e1 : Even (β + 1) := ⟨β' + 1, by omega⟩
    have e2 : Even (γ - 1) := ⟨γ', by omega⟩
    have e3 : Even (β + N - 1) := ⟨β' + m, by omega⟩
    have o1 : Odd (1 + N) := ⟨m, by omega⟩
    have oβ : Odd β := ⟨β', hβ'⟩
    have oγ : Odd γ := ⟨γ', hγ'⟩
    obtain ⟨E, hE, hl, -⟩ := h.exists_cycleOn_arcs (R := R) (T := T) (l := 7) (by omega)
      (c := fun t => ([0, 2, 4, 3, 1, 2, 3, 1].getD t 0 : ℕ) • a)
      (p := fun t => [2, β, γ, β, β + 1, β + 1, γ, 2].getD t 0)
      (q := fun t => [1 + N, β, γ - 1 + N, γ - 1, 1 + N, β + N - 1, β + N - 1, β].getD t 0)
      (f := fun t => [false, false, false, true, true, false, true, true].getD t false)
      (fun t ht => by interval_cases t <;> simp <;> omega)
      (fun t t' h1 h2 => by
        interval_cases t' <;> interval_cases t <;>
          first
          | exact .inl (hd _ _ (by decide) (by decide) (by decide))
          | exact .inr ⟨rfl, 2, by simp; omega⟩
          | exact .inr ⟨rfl, β, by simp; omega⟩)
      (fun t ht => by
        interval_cases t
        · exact hB1 0
        · exact hB2 2
        · change (bicirculant R S T).Adj (ringAt w (4 • a) (γ - 1 + N)) (ringAt w (3 • a) (γ - 1))
          rw [hper]; exact (hA 3 e2).symm
        · exact (hB1 1).symm
        · exact hA 1 e1
        · exact hA 2 e3
        · exact (hB2 1).symm)
      (hA 0 even_two).symm
    rw [hcell (J := fun t => [0, 2, 4, 3, 1, 2, 3, 1].getD t 0) (fun t ht => by interval_cases t <;> simp) (by
      intro j hj k
      obtain ⟨i, h1, h2, h3⟩ := h.exists_mem_window 1 k
      obtain ⟨i', h1', h2', h3'⟩ := h.exists_mem_window (β - 1) k
      obtain ⟨i'', h1'', h2'', h3''⟩ := h.exists_mem_window (γ - 1) k
      interval_cases j
      · exact ⟨0, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i ≤ β
        · exact ⟨7, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
        · exact ⟨4, by omega, rfl, i, by simp; omega, by simp; omega, h3⟩
      · by_cases h5 : i' ≤ β
        · exact ⟨1, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩
        · exact ⟨5, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩
      · by_cases h5 : i' ≤ γ - 1
        · exact ⟨3, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩
        · exact ⟨6, by omega, rfl, i', by simp; omega, by simp; omega, h3'⟩
      · exact ⟨2, by omega, rfl, i'', by simp; omega, by simp; omega, h3''⟩)] at hE
    have e2' : Even (γ - 1 + N) := e2.add ⟨m, hm⟩
    exact hE.hasRichCycle (hl 2 (by omega)) (hl 4 (by omega))
      (hsym (i := 4) (j := 3) (i' := 1) (j' := 2) (by omega) (by omega) (by omega) (by omega) (by omega))
      (hl 0 (by omega)) (hl 6 (by omega))
      (hsym (i := 0) (j := 2) (i' := 3) (j' := 1) (by omega) (by omega) (by omega) (by omega) (by omega))
      ⟨h.isLeft_ringAt e2', h.isLeft_ringAt e2, h.isLeft_ringAt e1, h.isLeft_ringAt e1⟩
      ⟨h.isRight_ringAt o1, h.isRight_ringAt oβ, h.isRight_ringAt oγ, h.isRight_ringAt oβ⟩

end SimpleGraph.SpokeRing
