module

public import KnownResults.Combinatorics.Graph.SpokeRing

/-!
# Bicirculants: rows of components

The spokes of a bicirculant join it into components, the *cells*; `K` is the subgroup of the cell of `0`. A step `a` of
the first copy that leaves `K` puts cells in a row. Two cases where the cells of a row have a cycle through them all,
with two edges inside each copy (`SimpleGraph.HasRichCycle`):

* **`SimpleGraph.SpokeRing.hasRichCycle_of_chord`**: a step `b` of the second copy stays in `K`, and is not its own
  opposite. Two steps in a row, by `b` twice, give the two strands.
* **`SimpleGraph.SpokeRing.hasRichCycle_of_odd`**: a step `b` of the second copy goes to the next cell, as `a` does, and
  the number of cells is odd.

**Source.** S. Bonvicini, T. Pisanski and A. Žitnik, "On the Hamiltonian bicirculants", preprint,
[arXiv:2510.23420](https://arxiv.org/abs/2510.23420) (v1), Case 1 of the proof of Lemma 3.2, pp. 7–8, for the first;
"On the hamiltonicity problem of bicirculants: a reduction to cyclic Haar graphs", preprint,
[arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), Case 1 of the proof of Lemma 5.6, pp. 17–18, for the
second. The strands are written here on a ring of any even length.
-/

@[expose] public section

namespace SimpleGraph.SpokeRing

variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}

/-- Two neighbours of the place `1` across the ring, in order. -/
private theorem exists_chords (h : SpokeRing S K s N w) (hb : b ∈ T) (hbK : b ∈ K) (hb2 : b ≠ -b) :
    ∃ u v, 1 < u ∧ u < v ∧ v < N + 1 ∧ Odd u ∧ Odd v ∧
      (∀ c, (bicirculant R S T).Adj (ringAt w c 1) (ringAt w c u)) ∧
      ∀ c, (bicirculant R S T).Adj (ringAt w c 1) (ringAt w c v) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb2
  obtain ⟨i, h1, h2, h3, h4⟩ := h.exists_shift hbK odd_one 1
  obtain ⟨j, h5, h6, h7, h8⟩ := h.exists_shift (K.neg_mem hbK) odd_one 1
  obtain ⟨x, hx⟩ := h.exists_inr odd_one
  have hi : ∀ c, (bicirculant R S T).Adj (ringAt w c 1) (ringAt w c i) := fun c => by
    rw [← h4]; exact h.adj_right odd_one hb hb0 c
  have hj : ∀ c, (bicirculant R S T).Adj (ringAt w c 1) (ringAt w c j) := fun c => by
    rw [← h8]
    have := (h.adj_right (R := R) odd_one hb hb0 (c + -b)).symm
    rwa [neg_add_cancel_right] at this
  have hN : ringAt w 0 (1 + N) = ringAt w 0 1 := (h.ringAt_eq_iff).2 (by simp)
  have hi' : i ≠ 1 + N := by rintro rfl; exact (hi 0).ne hN.symm
  have hj' : j ≠ 1 + N := by rintro rfl; exact (hj 0).ne hN.symm
  have hij : i ≠ j := by
    rintro rfl
    have h9 := (h4 0).trans (h8 0).symm
    rw [hx, hx] at h9
    exact hb2 (by simpa using Sum.inr_injective h9)
  rcases Nat.lt_or_gt_of_ne hij with h9 | h9
  · exact ⟨i, j, h1, h9, by omega, h3, h7, hi, hj⟩
  · exact ⟨j, i, h5, h9, by omega, h7, h3, hj, hi⟩

/-- **A row of cells, with inner chords in each cell.** -/
theorem hasRichCycle_of_chord [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (haK : a ∉ K) (hb : b ∈ T)
    (hbK : b ∈ K) (hb2 : b ≠ -b) : HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have ha0 : a ≠ 0 := fun h => haK (h ▸ K.zero_mem)
  have h4 := h.four_le
  obtain ⟨u, v, hu, huv, hv, hu', hv', hcu, hcv⟩ := h.exists_chords (R := R) hb hbK hb2
  obtain ⟨u', rfl⟩ := hu'
  obtain ⟨v', rfl⟩ := hv'
  have hN := h.even
  obtain ⟨l, hdis, hcov⟩ := exists_translates K a
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hl => haK ?_
    obtain ⟨j, hj, h⟩ := (hcov a).1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a))
    obtain rfl : j = 0 := by omega
    simpa using h
  have hZ : ∀ i j, i < j → j ≤ m + 1 → Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) :=
    fun i j hij hj => disjoint_bicirculantCell fun h => hdis i j hij hj (i • a) (by simp) h
  -- a path through a cell, for each of the two pairs of ends
  have hA : ∀ c, ∃ E, PathOn (bicirculant R S T) (bicirculantCell K s c) E (ringAt w c 2)
      (ringAt w c (2 * u' + 1 + 1)) ∧ s(ringAt w c (N + 1), ringAt w c (2 * u' + 1)) ∈ E := by
    intro c
    obtain ⟨E1, h1⟩ := h.arc R T c (p := 2 * u' + 1 + 1) (q := N + 1) (by omega) (by omega)
    obtain ⟨E2, h2⟩ := h.arc R T c (p := 2) (q := 2 * u' + 1) (by omega) (by omega)
    have e : ringAt w c (N + 1) = ringAt w c 1 := (h.ringAt_eq_iff).2 (by simp)
    have h3 := h1.join h2.symm (Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => by
      have := h.eq_of_window 1 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
      omega) (e ▸ hcu c)
    refine ⟨_, h3.symm.congr fun x => ?_, .inr rfl⟩
    rw [h.mem_cell_window 1]
    constructor
    · rintro ⟨i, hi, hi', hx⟩
      rcases Nat.lt_or_ge (2 * u' + 1) i with h5 | h5
      · exact .inl ⟨i, by omega, by omega, hx⟩
      · exact .inr ⟨i, by omega, by omega, hx⟩
    · rintro (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) <;> exact ⟨i, by omega, by omega, hx⟩
  have hB : ∀ c, ∃ E, PathOn (bicirculant R S T) (bicirculantCell K s c) E (ringAt w c N)
      (ringAt w c (2 * v')) ∧ s(ringAt w c 1, ringAt w c (2 * v' + 1)) ∈ E := by
    intro c
    obtain ⟨E1, h1⟩ := h.arc R T c (p := 1) (q := 2 * v') (by omega) (by omega)
    obtain ⟨E2, h2⟩ := h.arc R T c (p := 2 * v' + 1) (q := N) (by omega) (by omega)
    have h3 := h1.symm.join h2 (Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => by
      have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
      omega) (hcv c)
    refine ⟨_, h3.symm.congr fun x => ?_, .inr rfl⟩
    rw [h.mem_cell_window 0]
    constructor
    · rintro ⟨i, hi, hi', hx⟩
      rcases Nat.lt_or_ge (2 * v') i with h5 | h5
      · exact .inr ⟨i, by omega, by omega, hx⟩
      · exact .inl ⟨i, by omega, by omega, hx⟩
    · rintro (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) <;> exact ⟨i, by omega, by omega, hx⟩
  -- the two strands
  have hC : ∀ c, ∃ X Y E F, X ∪ Y = bicirculantCell K s c ∧ Disjoint X Y ∧
      PathOn (bicirculant R S T) X E (ringAt w c 2) (ringAt w c N) ∧
      PathOn (bicirculant R S T) Y F (ringAt w c (2 * u' + 1 + 1)) (ringAt w c (2 * v')) := by
    intro c
    obtain ⟨E1, h1⟩ := h.arc R T c (p := 2) (q := 2 * u' + 1) (by omega) (by omega)
    obtain ⟨E2, h2⟩ := h.arc R T c (p := 1) (q := 1) le_rfl (by omega)
    obtain ⟨E3, h3⟩ := h.arc R T c (p := 2 * v' + 1) (q := N) (by omega) (by omega)
    obtain ⟨E4, h4⟩ := h.arc R T c (p := 2 * u' + 1 + 1) (q := 2 * v') (by omega) (by omega)
    have h5 := h1.join h2 (Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => by
      have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
      omega) (hcu c).symm
    have h6 := h5.join h3 (Set.disjoint_left.2 fun x hxx ⟨j, hj, hj', hx'⟩ => by
      rcases hxx with ⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩ <;>
      · have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
        omega) (hcv c)
    refine ⟨_, _, _, _, ?_, ?_, h6, h4⟩
    · ext x
      rw [h.mem_cell_window 0]
      constructor
      · rintro (((⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) | ⟨i, hi, hi', hx⟩) | ⟨i, hi, hi', hx⟩) <;>
          exact ⟨i, by omega, by omega, hx⟩
      · rintro ⟨i, hi, hi', hx⟩
        rcases Nat.lt_or_ge 1 i with h7 | h7
        · rcases Nat.lt_or_ge (2 * u' + 1) i with h8 | h8
          · rcases Nat.lt_or_ge (2 * v') i with h9 | h9
            · exact .inl (.inr ⟨i, by omega, by omega, hx⟩)
            · exact .inr ⟨i, by omega, by omega, hx⟩
          · exact .inl (.inl (.inl ⟨i, by omega, by omega, hx⟩))
        · exact .inl (.inl (.inr ⟨i, by omega, by omega, hx⟩))
    · refine Set.disjoint_left.2 fun x hxx ⟨j, hj, hj', hx'⟩ => ?_
      rcases hxx with (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) | ⟨i, hi, hi', hx⟩ <;>
      · have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
        omega
  -- the places where cell `j` is left
  let f : ℕ → ℕ := fun j => if Even j then 2 else N
  let g : ℕ → ℕ := fun j => if Even j then 2 * u' + 1 + 1 else 2 * v'
  have hf : ∀ j, Even (f j) := fun j => by unfold f; split_ifs <;> [exact even_two; exact hN]
  have hg : ∀ j, Even (g j) := fun j => by unfold g; split_ifs <;> [exact ⟨u' + 1, by omega⟩; exact even_two_mul _]
  have hfg : ∀ j c, ringAt w c (f j) ≠ ringAt w c (g j) := fun j c h7 => by
    unfold f g at h7
    split_ifs at h7 <;>
    · have := h.eq_of_window 0 (by omega) (by omega) (by omega) (by omega) h7
      omega
  obtain ⟨E0, h0, h0'⟩ := hA ((0 : ℕ) • a)
  have hlast : ∃ F r t, PathOn (bicirculant R S T) (bicirculantCell K s ((m + 1) • a)) F
      (ringAt w ((m + 1) • a) (f m)) (ringAt w ((m + 1) • a) (g m)) ∧ Odd r ∧ Odd t ∧
      s(ringAt w ((m + 1) • a) r, ringAt w ((m + 1) • a) t) ∈ F := by
    by_cases hm : Even m
    · obtain ⟨F, h1, h2⟩ := hA ((m + 1) • a)
      exact ⟨F, _, _, by simpa only [f, g, ite_eq_left hm] using h1, hN.add_one, odd_two_mul_add_one _, h2⟩
    · obtain ⟨F, h1, h2⟩ := hB ((m + 1) • a)
      exact ⟨F, _, _, by simpa only [f, g, ite_eq_right hm] using h1, odd_one, odd_two_mul_add_one _, h2⟩
  obtain ⟨F, r, t, hF, hr, ht, hrt⟩ := hlast
  obtain ⟨E, hE, hE0, hEF, hEj⟩ := exists_cycleOn_strands (G := bicirculant R S T) (l := m)
    (Z := fun j => bicirculantCell K s (j • a))
    (a := fun j => ringAt w (j • a) (f j)) (b := fun j => ringAt w (j • a) (g j))
    (a' := fun j => ringAt w (j • a) (f (j - 1))) (b' := fun j => ringAt w (j • a) (g (j - 1)))
    hZ (by simpa [f, g] using h0)
    (fun j hj _ => by
      obtain ⟨X, Y, E1, E2, h1, h2, h3, h5⟩ := hC (j • a)
      by_cases hj' : Even j
      · have h6 : ¬ Even (j - 1) := by
          rw [Nat.not_even_iff_odd]; exact Nat.Even.sub_odd hj hj' odd_one
        refine ⟨X, Y, E1, E2, h1, h2, ?_, ?_⟩
        · simpa only [f, ite_eq_left hj', ite_eq_right h6] using h3.symm
        · simpa only [g, ite_eq_left hj', ite_eq_right h6] using h5.symm
      · have h6 : Even (j - 1) := Nat.Odd.sub_odd (Nat.not_even_iff_odd.1 hj') odd_one
        refine ⟨X, Y, E1, E2, h1, h2, ?_, ?_⟩
        · simpa only [f, ite_eq_right hj', ite_eq_left h6] using h3
        · simpa only [g, ite_eq_right hj', ite_eq_left h6] using h5)
    (by simpa using hF)
    (fun j _ => by simpa only [Nat.add_sub_cancel, succ_nsmul] using h.adj_left (hf j) ha ha0 (j • a))
    (fun j _ => by simpa only [Nat.add_sub_cancel, succ_nsmul] using h.adj_left (hg j) ha ha0 (j • a))
    (by simpa using hfg m _)
  rw [iUnion_cell_eq hcov] at hE
  obtain ⟨h1, h2⟩ := hEj m le_rfl
  have hD := hZ 0 (m + 1) (by omega) le_rfl
  have hD' := hZ m (m + 1) (by omega) le_rfl
  refine hE.hasRichCycle h1 h2 (fun h3 => ?_) (hE0 h0') (hEF hrt) (fun h3 => ?_)
    ⟨h.isLeft_ringAt (hf _), h.isLeft_ringAt (hf _), h.isLeft_ringAt (hg _), h.isLeft_ringAt (hg _)⟩
    ⟨h.isRight_ringAt hN.add_one, h.isRight_ringAt (odd_two_mul_add_one _), h.isRight_ringAt hr,
      h.isRight_ringAt ht⟩
  · rcases Sym2.eq_iff.1 h3 with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact hfg m _ h5
    · exact Set.disjoint_left.1 hD' (h.ringAt_mem _ _) (by rw [h5]; exact h.ringAt_mem _ _)
  · rcases Sym2.eq_iff.1 h3 with ⟨h5, -⟩ | ⟨h5, -⟩ <;>
      exact Set.disjoint_left.1 hD (h.ringAt_mem _ _) (by rw [h5]; exact h.ringAt_mem _ _)

/-- **A row of an odd number of cells, joined by steps of both copies.** -/
theorem hasRichCycle_of_odd [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (haK : a ∉ K) (hb : b ∈ T)
    (hab : b - a ∈ K) (hodd : ∃ l : ℕ, Odd l ∧ l • a ∈ K) : HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have ha0 : a ≠ 0 := fun h => haK (h ▸ K.zero_mem)
  have hb0 : b ≠ 0 := by rintro rfl; exact haK (by simpa using hab)
  have h4 := h.four_le
  have hN := h.even
  obtain ⟨l, hdis, hcov⟩ := exists_translates K a
  -- the number of cells is odd, so at least 3
  obtain ⟨m, rfl, hm⟩ : ∃ m, l = m + 1 ∧ Odd m := by
    obtain ⟨j, hj, hj'⟩ := (hcov ((l + 1) • a)).1
      (AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem_zmultiples a _))
    have hl : (l + 1) • a ∈ K := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · simpa using hj'
      · exact absurd (by simp) (hdis 0 (l + 1 - j) (by omega) (by omega) ((l + 1 - j) • a)
          (by rw [sub_nsmul a (by omega)]; simpa [sub_eq_add_neg] using hj'))
    obtain ⟨k, hk, hk'⟩ := hodd
    have hmod : (k % (l + 1)) • a ∈ K := by
      have h1 : k • a = (k / (l + 1)) • ((l + 1) • a) + (k % (l + 1)) • a := by
        rw [← mul_nsmul', ← add_nsmul, Nat.div_add_mod']
      rw [h1] at hk'
      exact (K.add_mem_cancel_left (K.nsmul_mem hl _)).1 hk'
    have h0 : k % (l + 1) = 0 := by
      by_contra h0
      have := Nat.mod_lt k (show 0 < l + 1 by omega)
      exact hdis 0 (k % (l + 1)) (by omega) (by omega) ((k % (l + 1)) • a) (by simpa using hmod) (by simp)
    have h1 : Odd (l + 1) := Odd.of_dvd_nat hk (Nat.dvd_of_mod_eq_zero h0)
    have hl0 : l ≠ 0 := by rintro rfl; exact haK (by simpa using hl)
    exact ⟨l - 1, by omega, by obtain ⟨k, hk⟩ := h1; exact ⟨k - 1, by omega⟩⟩
  have hZ : ∀ i j, i < j → j ≤ m + 1 → Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) :=
    fun i j hij hj => disjoint_bicirculantCell fun h => hdis i j hij hj (i • a) (by simp) h
  -- where a step `b` arrives, seen from the next cell
  choose! φ hφ1 hφ2 hφ3 hφ4 using fun i (hi : Odd i) => h.exists_shift hab hi i
  let z : ℕ → ℕ := fun t => φ^[t] 1
  have hz : ∀ t, Odd (z t) := fun t => by
    induction t with
    | zero => exact odd_one
    | succ t ih => simpa only [z, Function.iterate_succ_apply'] using hφ3 _ ih
  have hzs : ∀ t, z (t + 1) = φ (z t) := fun t => Function.iterate_succ_apply' φ t 1
  have hz1 : ∀ t, z t < z (t + 1) := fun t => by rw [hzs]; exact hφ1 _ (hz t)
  have hz2 : ∀ t, z (t + 1) ≤ z t + N := fun t => by rw [hzs]; exact hφ2 _ (hz t)
  have hzadj : ∀ t c, (bicirculant R S T).Adj (ringAt w c (z t)) (ringAt w (c + a) (z (t + 1))) := fun t c => by
    have h1 := h.adj_right (R := R) (hz t) hb hb0 c
    rwa [show c + b = c + a + (b - a) by abel, hφ4 _ (hz t), ← hzs] at h1
  -- the place in the first copy where cell `j` is left
  let f : ℕ → ℕ := fun j => if Even j then z (j / 2) + 1 else z (j / 2 + 1) - 1
  have hf : ∀ j, Even (f j) := fun j => by
    unfold f
    split_ifs
    · exact (hz _).add_one
    · exact Nat.Odd.sub_odd (hz _) odd_one
  -- the two strands of a cell in the middle
  have hmid : ∀ j, 0 < j → j ≤ m → ∃ X Y E F, X ∪ Y = bicirculantCell K s (j • a) ∧ Disjoint X Y ∧
      PathOn (bicirculant R S T) X E (ringAt w (j • a) (f (j - 1))) (ringAt w (j • a) (f j)) ∧
      PathOn (bicirculant R S T) Y F (ringAt w (j • a) (z ((j + 1) / 2))) (ringAt w (j • a) (z (j / 2))) := by
    intro j hj _
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · have e1 : f (2 * t - 1) = z t - 1 := by
        have h1 : ¬ Even (2 * t - 1) := by rw [Nat.not_even_iff_odd]; exact ⟨t - 1, by omega⟩
        simp only [f, ite_eq_right h1]
        congr 2
        omega
      have e2 : f (2 * t) = z t + 1 := by simp [f]
      have e3 : (2 * t + 1) / 2 = t := by omega
      have e4 : 2 * t / 2 = t := by omega
      have h0 : 0 < z t := (hz t).pos
      obtain ⟨E1, h1⟩ := h.arc R T ((2 * t) • a) (p := z t + 1) (q := z t + N - 1) (by omega) (by omega)
      obtain ⟨E2, h2⟩ := h.arc R T ((2 * t) • a) (p := z t + N) (q := z t + N) (by omega) (by omega)
      have e5 : ringAt w ((2 * t) • a) (z t + N) = ringAt w ((2 * t) • a) (z t) := (h.ringAt_eq_iff).2 (by simp)
      have e6 : ringAt w ((2 * t) • a) (z t + N - 1) = ringAt w ((2 * t) • a) (z t - 1) :=
        (h.ringAt_eq_iff).2 (by rw [Nat.sub_add_comm h0, Nat.add_mod_right])
      rw [e5] at h2
      rw [e1, e2, e3, e4, ← e6]
      refine ⟨_, _, E1, E2, ?_, ?_, h1.symm, h2⟩
      · ext x
        rw [h.mem_cell_window (z t)]
        constructor
        · rintro (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) <;> exact ⟨i, by omega, by omega, hx⟩
        · rintro ⟨i, hi, hi', hx⟩
          rcases Nat.lt_or_ge i (z t + N) with h7 | h7
          · exact .inl ⟨i, by omega, by omega, hx⟩
          · exact .inr ⟨i, by omega, by omega, hx⟩
      · refine Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => ?_
        have := h.eq_of_window (z t) (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
        omega
    · have e1 : f (2 * t + 1 - 1) = z t + 1 := by simp [f]
      have e4 : (2 * t + 1) / 2 = t := by omega
      have e2 : f (2 * t + 1) = z (t + 1) - 1 := by
        have h1 : ¬ Even (2 * t + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one t
        simp only [f, ite_eq_right h1, e4]
      have e3 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      have h1 := hz1 t
      have h2 := hz2 t
      have h3 : z t + 2 ≤ z (t + 1) := by
        obtain ⟨i, hi⟩ := hz t
        obtain ⟨j, hj⟩ := hz (t + 1)
        omega
      obtain ⟨E1, h5⟩ := h.arc R T ((2 * t + 1) • a) (p := z t + 1) (q := z (t + 1) - 1) (by omega) (by omega)
      obtain ⟨E2, h6⟩ := h.arc R T ((2 * t + 1) • a) (p := z (t + 1)) (q := z t + N) (by omega) (by omega)
      have e5 : ringAt w ((2 * t + 1) • a) (z t + N) = ringAt w ((2 * t + 1) • a) (z t) :=
        (h.ringAt_eq_iff).2 (by simp)
      rw [e5] at h6
      rw [e1, e2, e3, e4]
      refine ⟨_, _, E1, E2, ?_, ?_, h5, h6⟩
      · ext x
        rw [h.mem_cell_window (z t)]
        constructor
        · rintro (⟨i, hi, hi', hx⟩ | ⟨i, hi, hi', hx⟩) <;> exact ⟨i, by omega, by omega, hx⟩
        · rintro ⟨i, hi, hi', hx⟩
          rcases Nat.lt_or_ge i (z (t + 1)) with h7 | h7
          · exact .inl ⟨i, by omega, by omega, hx⟩
          · exact .inr ⟨i, by omega, by omega, hx⟩
      · refine Set.disjoint_left.2 fun x ⟨i, hi, hi', hx⟩ ⟨j, hj, hj', hx'⟩ => ?_
        have := h.eq_of_window (z t) (by omega) (by omega) (by omega) (by omega) (hx.trans hx'.symm)
        omega
  -- the first and the last cell
  have hz0 : z 0 = 1 := rfl
  obtain ⟨E0, h0⟩ := h.arc R T ((0 : ℕ) • a) (p := z 0 + 1) (q := z 0 + N) (by omega) (by omega)
  have hc0 : {v | ∃ i, z 0 + 1 ≤ i ∧ i ≤ z 0 + N ∧ ringAt w ((0 : ℕ) • a) i = v} =
      bicirculantCell K s ((0 : ℕ) • a) := by
    ext x; exact (h.mem_cell_window (z 0) x).symm
  rw [hc0, show ringAt w ((0 : ℕ) • a) (z 0 + N) = ringAt w ((0 : ℕ) • a) (z 0) from
    (h.ringAt_eq_iff).2 (by simp)] at h0
  obtain ⟨t, rfl⟩ := hm
  have ht0 : 0 < z (t + 1) := (hz _).pos
  obtain ⟨F, hF⟩ := h.arc R T ((2 * t + 1 + 1) • a) (p := z (t + 1)) (q := z (t + 1) + N - 1) (by omega) (by omega)
  have hcl : {v | ∃ i, z (t + 1) ≤ i ∧ i ≤ z (t + 1) + N - 1 ∧ ringAt w ((2 * t + 1 + 1) • a) i = v} =
      bicirculantCell K s ((2 * t + 1 + 1) • a) := by
    ext x
    rw [h.mem_cell_window (z (t + 1) - 1)]
    constructor <;> rintro ⟨i, hi, hi', hx⟩ <;> exact ⟨i, by omega, by omega, hx⟩
  rw [hcl, show ringAt w ((2 * t + 1 + 1) • a) (z (t + 1) + N - 1) = ringAt w ((2 * t + 1 + 1) • a) (z (t + 1) - 1) from
    (h.ringAt_eq_iff).2 (by rw [Nat.sub_add_comm ht0, Nat.add_mod_right])] at hF
  have e1 : f (2 * t + 1) = z (t + 1) - 1 := by
    have h1 : ¬ Even (2 * t + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one t
    simp only [f, ite_eq_right h1]
    congr 2
    omega
  have hne : ∀ c i j, Even i → Odd j → ringAt w c i ≠ ringAt w c j := fun c i j hi hj h1 => by
    obtain ⟨x, hx⟩ := h.exists_inl hi
    obtain ⟨y, hy⟩ := h.exists_inr hj
    rw [hx, hy] at h1
    exact Sum.inl_ne_inr h1
  obtain ⟨E, hE, -, -, hEj⟩ := exists_cycleOn_strands (G := bicirculant R S T) (l := 2 * t + 1)
    (Z := fun j => bicirculantCell K s (j • a))
    (a := fun j => ringAt w (j • a) (f j)) (b := fun j => ringAt w (j • a) (z (j / 2)))
    (a' := fun j => ringAt w (j • a) (f (j - 1))) (b' := fun j => ringAt w (j • a) (z ((j + 1) / 2)))
    hZ (by simpa [f] using h0) hmid
    (by simpa [e1, show (2 * t + 1 + 1 + 1) / 2 = t + 1 by omega] using hF.symm)
    (fun j _ => by simpa only [Nat.add_sub_cancel, succ_nsmul] using h.adj_left (hf j) ha ha0 (j • a))
    (fun j _ => by
      simpa only [show (j + 1 + 1) / 2 = j / 2 + 1 by omega, succ_nsmul] using hzadj (j / 2) (j • a))
    (hne _ _ _ (hf _) (hz _))
  rw [iUnion_cell_eq hcov] at hE
  obtain ⟨h1, h2⟩ := hEj 0 (by omega)
  obtain ⟨h3, h5⟩ := hEj 1 (by omega)
  have hD := hZ 0 1 (by omega) (by omega)
  have hD' := hZ 0 2 (by omega) (by omega)
  have key : ∀ i i' i'' i₃ : ℕ, s(ringAt w ((0 : ℕ) • a) i, ringAt w ((0 + 1 : ℕ) • a) i') ≠
      s(ringAt w ((1 : ℕ) • a) i'', ringAt w ((1 + 1 : ℕ) • a) i₃) := fun i i' i'' i₃ h6 => by
    rcases Sym2.eq_iff.1 h6 with ⟨h7, -⟩ | ⟨h7, -⟩
    · exact Set.disjoint_left.1 hD (h.ringAt_mem _ _) (by rw [h7]; exact h.ringAt_mem _ _)
    · exact Set.disjoint_left.1 hD' (h.ringAt_mem _ _) (by rw [h7]; exact h.ringAt_mem _ _)
  exact hE.hasRichCycle h1 h3 (key _ _ _ _) h2 h5 (key _ _ _ _)
    ⟨h.isLeft_ringAt (hf _), h.isLeft_ringAt (hf _), h.isLeft_ringAt (hf _), h.isLeft_ringAt (hf _)⟩
    ⟨h.isRight_ringAt (hz _), h.isRight_ringAt (hz _), h.isRight_ringAt (hz _), h.isRight_ringAt (hz _)⟩

end SimpleGraph.SpokeRing
