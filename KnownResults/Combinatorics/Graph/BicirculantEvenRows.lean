module

public import KnownResults.Combinatorics.Graph.BicirculantRows

/-!
# Bicirculants: a row of an even number of components

The spokes of a bicirculant join it into components, the *cells*. Here a step `a` of the first copy and a step `b` of
the second copy both go from each cell to the next, and the number of cells is even. Going by `a` and `b` in turn, one
comes back to the first cell, moved by some element of the subgroup `K` of the cell of `0`. The ring of a cell is cut
into arcs that end at the places met by repeating this move; over one arc, a path goes through all the cells and visits
everything; and the last step of each path leads to the start of the next one.

* **`SimpleGraph.SpokeRing.hasRichCycle_of_even`**: the cells of the row have a cycle through them all, with two edges
  inside each copy.
* **`SimpleGraph.SpokeRing.hasRichCycle_of_next`**: the same for any number of cells, with `hasRichCycle_of_odd`.

**Source.** B. Alspach and C.-Q. Zhang, "Hamilton cycles in cubic Cayley graphs on dihedral groups", *Ars Combinatoria*
28 (1989), 101–108, Corollary 2.3, the case of an even number of rows, p. 103; used for bicirculants by S. Bonvicini,
T. Pisanski and A. Žitnik, "On the hamiltonicity problem of bicirculants: a reduction to cyclic Haar graphs", preprint,
[arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), Lemma 5.6, pp. 17–18. Cutting the ring into arcs replaces
their extension of a first cycle, tooth by tooth.
-/

@[expose] public section

namespace SimpleGraph.SpokeRing

variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}

/-- The ring cut into arcs, one for each element of the orbit of an odd place under the move by `k`. The arc `i` goes
from the even place `p i` to the odd place `q i`. -/
private theorem exists_arcs [NeZero n] (h : SpokeRing S K s N w) {k : ZMod n} (hk : k ∈ K) :
    ∃ (P : ℕ) (p q : ℕ → ℕ), 0 < P ∧ (P = 1 → k = 0) ∧ (∀ i, p i ≤ q i ∧ q i < p i + N ∧ Even (p i) ∧ Odd (q i)) ∧
      (∀ i c, ringAt w (c + k) (q i) = ringAt w c (q (i + 1))) ∧
      (∀ c, ringAt w c (q P) = ringAt w c (q 0)) ∧
      (∀ c i j x y, i < P → j < P → p i ≤ x → x ≤ q i → p j ≤ y → y ≤ q j → ringAt w c x = ringAt w c y → i = j) ∧
      ∀ c x, ∃ i < P, ∃ y, p i ≤ y ∧ y ≤ q i ∧ ringAt w c y = ringAt w c x := by
  classical
  have h4 := h.four_le
  choose! φ hφ1 hφ2 hφ3 hφ4 using fun i (hi : Odd i) => h.exists_shift hk hi N
  let q : ℕ → ℕ := fun t => φ^[t] (N + 1)
  have hqs : ∀ t, q (t + 1) = φ (q t) := fun t => Function.iterate_succ_apply' φ t _
  have hq : ∀ t, Odd (q t) := fun t => by
    induction t with
    | zero => exact h.even.add_one
    | succ t ih => rw [hqs]; exact hφ3 _ ih
  have hqN : ∀ t, N < q t := fun t => by
    cases t with
    | zero => exact Nat.lt_succ_self N
    | succ t => rw [hqs]; exact hφ1 _ (hq t)
  have hstep : ∀ i c, ringAt w (c + k) (q i) = ringAt w c (q (i + 1)) := fun i c => by
    rw [hqs]; exact hφ4 _ (hq i) c
  have hmul : ∀ i c, ringAt w (c + i • k) (q 0) = ringAt w c (q i) := fun i => by
    induction i with
    | zero => intro c; simp
    | succ i ih => intro c; rw [← hstep, ← ih, succ_nsmul]; congr 1; abel
  obtain ⟨x0, hx0⟩ := h.exists_inr (hq 0)
  have hqx : ∀ i c, ringAt w c (q i) = .inr (x0 + (c + i • k)) := fun i c => by rw [← hmul, hx0]
  -- the places of the orbit
  let O : ℕ → Prop := fun m => ∃ i, m % N = q i % N
  have hO : ∀ {m m'}, m % N = m' % N → O m → O m' := fun h1 ⟨i, hi⟩ => ⟨i, h1.symm.trans hi⟩
  have hOodd : ∀ {m}, O m → Odd m := fun {m} ⟨i, hi⟩ => by
    rw [← Nat.not_even_iff_odd, h.parity hi, Nat.not_even_iff_odd]; exact hq i
  let g : ℕ → ℕ := fun i => Nat.findGreatest O (q i - 1)
  have hOsub : ∀ i, O (q i - N) := fun i => ⟨i, by
    conv_rhs => rw [← Nat.sub_add_cancel (hqN i).le, Nat.add_mod_right]⟩
  have hg1 : ∀ i, q i - N ≤ g i := fun i => Nat.le_findGreatest (by omega) (hOsub i)
  have hg2 : ∀ i, O (g i) := fun i => Nat.findGreatest_spec (P := O) (by omega) (hOsub i)
  have hg3 : ∀ i, g i < q i := fun i => by
    have : g i ≤ q i - 1 := Nat.findGreatest_le _
    have := hqN i
    omega
  have hg4 : ∀ i m, g i < m → O m → q i ≤ m := fun i m h1 h2 => by
    by_contra h3
    exact Nat.findGreatest_is_greatest h1 (by omega) h2
  refine ⟨addOrderOf k, fun i => g i + 1, q, addOrderOf_pos k, fun h1 => AddMonoid.addOrderOf_eq_one_iff.1 h1,
    fun i => ⟨hg3 i, ?_, (hOodd (hg2 i)).add_one, hq i⟩, hstep, fun c => ?_, ?_, ?_⟩
  · have := hg1 i
    change q i < g i + 1 + N
    omega
  · rw [hqx, hqx, addOrderOf_nsmul_eq_zero, zero_nsmul]
  · -- two arcs that meet end at the same place
    have key : ∀ i j x y, g i + 1 ≤ x → x ≤ q i → g j + 1 ≤ y → y ≤ q j → x % N = y % N →
        q i - x ≤ q j - y → q i % N = q j % N := by
      intro i j x y h1 h2 h3 h5 h6 h7
      have h8 : (y + (q i - x)) % N = q i % N := by
        rw [Nat.add_mod, ← h6, ← Nat.add_mod]
        congr 1
        omega
      have h9 := hg4 j (y + (q i - x)) (by omega) ⟨i, h8⟩
      rw [← h8]
      congr 1
      omega
    intro c i j x y hi hj h1 h2 h3 h5 h6
    have h7 := (h.ringAt_eq_iff).1 h6
    have h8 : q i % N = q j % N := by
      rcases Nat.le_total (q i - x) (q j - y) with h9 | h9
      · exact key i j x y h1 h2 h3 h5 h7 h9
      · exact (key j i y x h3 h5 h1 h2 h7.symm h9).symm
    have h9 : ringAt w 0 (q i) = ringAt w 0 (q j) := (h.ringAt_eq_iff).2 h8
    rw [hqx, hqx] at h9
    have h10 : i • k = j • k := by simpa using Sum.inr_injective h9
    exact nsmul_injOn_Iio_addOrderOf hi hj h10
  · intro c x
    -- the first place of the orbit from `x` on
    have hex : ∃ m, x ≤ m ∧ O m := by
      obtain ⟨m, h1, -, h3⟩ := h.exists_mem_window x (q 0)
      exact ⟨m, h1.le, 0, h3⟩
    have hm1 := (Nat.find_spec hex).1
    have hm2 := (Nat.find_spec hex).2
    have hm3 : Nat.find hex ≤ x + N := by
      obtain ⟨m, h1, h2, h3⟩ := h.exists_mem_window x (q 0)
      exact (Nat.find_min' hex ⟨h1.le, 0, h3⟩).trans h2
    have hm4 : ∀ m, x ≤ m → O m → Nat.find hex ≤ m := fun m h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
    generalize Nat.find hex = m at hm1 hm2 hm3 hm4
    obtain ⟨i, hi⟩ := hm2
    have hi' : q (i % addOrderOf k) % N = m % N := by
      rw [hi, ← h.ringAt_eq_iff (c := 0), hqx, hqx, mod_addOrderOf_nsmul]
    have h1 := hqN (i % addOrderOf k)
    generalize hj : i % addOrderOf k = j at hi' h1
    have hjP : j < addOrderOf k := hj ▸ Nat.mod_lt _ (addOrderOf_pos k)
    have h2 : (q j - (m - x)) % N = x % N := by
      have h3 : q j - (m - x) + (m - x) ≡ x + (m - x) [MOD N] := by
        rw [Nat.sub_add_cancel (by omega), Nat.add_sub_cancel' hm1]; exact hi'
      exact Nat.ModEq.add_right_cancel' _ h3
    refine ⟨j, hjP, q j - (m - x), ?_, by omega, (h.ringAt_eq_iff).2 h2⟩
    by_contra h3
    change ¬ g j + 1 ≤ q j - (m - x) at h3
    have h5 : (x + (g j - (q j - (m - x)))) % N = g j % N := by
      rw [Nat.add_mod, ← h2, ← Nat.add_mod]
      congr 1
      omega
    have h6 := hm4 _ (Nat.le_add_right _ _) (hO h5.symm (hg2 j))
    have := hg3 j
    omega

/-- **A row of an even number of cells, joined by steps of both copies.** -/
theorem hasRichCycle_of_even [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (haK : a ∉ K) (hb : b ∈ T)
    (hab : b - a ∈ K) (hab0 : a + b ≠ 0) (heven : ∀ l : ℕ, l • a ∈ K → Even l) :
    HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  have ha0 : a ≠ 0 := fun h => haK (h ▸ K.zero_mem)
  have hb0 : b ≠ 0 := by rintro rfl; exact haK (by simpa using hab)
  obtain ⟨l, hdis, hcov⟩ := exists_translates K a
  have hl : (l + 1) • a ∈ K := by
    obtain ⟨j, hj, hj'⟩ := (hcov ((l + 1) • a)).1
      (AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem_zmultiples a _))
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simpa using hj'
    · exact absurd (by simp) (hdis 0 (l + 1 - j) (by omega) (by omega) ((l + 1 - j) • a)
        (by rw [sub_nsmul a (by omega)]; simpa [sub_eq_add_neg] using hj'))
  obtain ⟨r, hr⟩ := heven _ hl
  have hr0 : 0 < r := by omega
  have hZ : ∀ i j : ℕ, i ≤ l → j ≤ l → i ≠ j →
      Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) := by
    have key : ∀ i j : ℕ, i < j → j ≤ l →
        Disjoint (bicirculantCell K s (i • a)) (bicirculantCell K s (j • a)) :=
      fun i j hij hj => disjoint_bicirculantCell fun h => hdis i j hij hj (i • a) (by simp) h
    intro i j hi hj hij
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1 hj
    · exact (key j i h1 hi).symm
  -- the cells, met by `a` and `b` in turn
  have hcell : ∀ t : ℕ, bicirculantCell K s (t • (a + b)) = bicirculantCell K s ((2 * t) • a) := fun t =>
    bicirculantCell_congr (by
      convert K.nsmul_mem hab t using 1
      rw [mul_comm, mul_nsmul', two_nsmul, ← nsmul_sub]
      congr 1; abel)
  have hcell' : ∀ t : ℕ, bicirculantCell K s (t • (a + b) + a) = bicirculantCell K s ((2 * t + 1) • a) := fun t =>
    bicirculantCell_congr (by
      convert K.nsmul_mem hab t using 1
      rw [succ_nsmul, add_sub_add_right_eq_sub, mul_comm, mul_nsmul', two_nsmul, ← nsmul_sub]
      congr 1; abel)
  have hk : r • (a + b) ∈ K := by
    have h1 : r • (a + b) = (l + 1) • a + r • (b - a) := by
      rw [hr, add_nsmul, ← nsmul_add, ← nsmul_add]; congr 1; abel
    rw [h1]
    exact K.add_mem hl (K.nsmul_mem hab r)
  obtain ⟨P, p, q, hP, hP1, hpq, hshift, hper, hinj, hsurj⟩ := h.exists_arcs hk
  -- the two halves of a unit
  let A : ZMod n → ℕ → Set (ZMod n ⊕ ZMod n) := fun c i => {v | ∃ x, p i ≤ x ∧ x ≤ q i ∧ ringAt w c x = v}
  have hA : ∀ c i, A c i ⊆ bicirculantCell K s c := fun c i v ⟨x, _, _, hx⟩ => hx ▸ h.ringAt_mem c x
  have hunit : ∀ t i : ℕ, ∃ E, PathOn (bicirculant R S T) (A (t • (a + b)) i ∪ A (t • (a + b) + a) i) E
      (ringAt w (t • (a + b)) (q i)) (ringAt w (t • (a + b) + a) (q i)) ∧
      s(ringAt w (t • (a + b)) (p i), ringAt w (t • (a + b) + a) (p i)) ∈ E := by
    intro t i
    obtain ⟨h1, h2, h3, -⟩ := hpq i
    obtain ⟨E1, hE1⟩ := h.arc R T (t • (a + b)) h1 h2
    obtain ⟨E2, hE2⟩ := h.arc R T (t • (a + b) + a) h1 h2
    refine ⟨_, hE1.symm.join hE2 (Set.disjoint_of_subset (hA _ i) (hA _ i) (disjoint_bicirculantCell ?_))
      (h.adj_left h3 ha ha0 _), .inr rfl⟩
    rw [sub_add_cancel_left]
    exact fun h5 => haK (K.neg_mem_iff.1 h5)
  choose D hD hDmem using hunit
  -- units of different numbers are disjoint
  have hdisj : ∀ t i t' i' : ℕ, t < r → t' < r → i < P → i' < P → (t ≠ t' ∨ i ≠ i') →
      Disjoint (A (t • (a + b)) i ∪ A (t • (a + b) + a) i) (A (t' • (a + b)) i' ∪ A (t' • (a + b) + a) i') := by
    intro t i t' i' ht ht' hi hi' hne
    have harc : ∀ c, i ≠ i' → Disjoint (A c i) (A c i') := fun c h1 =>
      Set.disjoint_left.2 fun v ⟨x, hx, hx', hxv⟩ ⟨y, hy, hy', hyv⟩ =>
        h1 (hinj c i i' x y hi hi' hx hx' hy hy' (hxv.trans hyv.symm))
    have h1 : t ≠ t' → Disjoint (A (t • (a + b)) i) (A (t' • (a + b)) i') := fun h5 =>
      Set.disjoint_of_subset (hA _ i) (hA _ i') (by rw [hcell, hcell]; exact hZ _ _ (by omega) (by omega) (by omega))
    have h2 : Disjoint (A (t • (a + b)) i) (A (t' • (a + b) + a) i') :=
      Set.disjoint_of_subset (hA _ i) (hA _ i') (by rw [hcell, hcell']; exact hZ _ _ (by omega) (by omega) (by omega))
    have h3 : Disjoint (A (t • (a + b) + a) i) (A (t' • (a + b)) i') :=
      Set.disjoint_of_subset (hA _ i) (hA _ i') (by rw [hcell, hcell']; exact hZ _ _ (by omega) (by omega) (by omega))
    have h4 : t ≠ t' → Disjoint (A (t • (a + b) + a) i) (A (t' • (a + b) + a) i') := fun h5 =>
      Set.disjoint_of_subset (hA _ i) (hA _ i')
        (by rw [hcell', hcell']; exact hZ _ _ (by omega) (by omega) (by omega))
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    by_cases h5 : t = t'
    · subst h5
      have h6 := hne.resolve_left (by simp)
      exact ⟨⟨harc _ h6, h2⟩, h3, harc _ h6⟩
    · exact ⟨⟨h1 h5, h2⟩, h3, h4 h5⟩
  -- all the units in one row
  let x : ℕ → ZMod n ⊕ ZMod n := fun m => ringAt w ((m % r) • (a + b)) (q (m / r))
  let y : ℕ → ZMod n ⊕ ZMod n := fun m => ringAt w ((m % r) • (a + b) + a) (q (m / r))
  let Z : ℕ → Set (ZMod n ⊕ ZMod n) := fun m =>
    A ((m % r) • (a + b)) (m / r) ∪ A ((m % r) • (a + b) + a) (m / r)
  have hrP : 2 ≤ r * P := by
    rcases Nat.lt_or_ge 1 r with h1 | h1
    · exact Nat.mul_le_mul h1 hP
    · obtain rfl : r = 1 := by omega
      have : P ≠ 1 := fun h1 => hab0 (by simpa using hP1 h1)
      omega
  obtain ⟨L, hL⟩ : ∃ L, r * P = L + 2 := ⟨r * P - 2, by omega⟩
  have hdiv : ∀ m ≤ L + 1, m / r < P := fun m hm => Nat.div_lt_of_lt_mul (by omega)
  have hx : ∀ m, x m ∈ Z m := fun m => .inl ⟨_, (hpq _).1, le_rfl, rfl⟩
  have hy : ∀ m, y m ∈ Z m := fun m => .inr ⟨_, (hpq _).1, le_rfl, rfl⟩
  have hZd : ∀ i j, i < j → j ≤ L + 1 → Disjoint (Z i) (Z j) := fun i j hij hj =>
    hdisj _ _ _ _ (Nat.mod_lt _ hr0) (Nat.mod_lt _ hr0) (hdiv i (by omega)) (hdiv j hj) (by
      by_contra h1
      push Not at h1
      have h2 := Nat.div_add_mod i r
      have h3 := Nat.div_add_mod j r
      rw [h1.1, h1.2] at h2
      omega)
  have hlink : ∀ m, (bicirculant R S T).Adj (y m) (x (m + 1)) := by
    intro m
    have h1 := h.adj_right (R := R) (hpq (m / r)).2.2.2 hb hb0 ((m % r) • (a + b) + a)
    rw [add_assoc, ← succ_nsmul] at h1
    have h2 := Nat.div_add_mod m r
    have h3 := Nat.mod_lt m hr0
    rcases Nat.lt_or_ge (m % r + 1) r with h5 | h5
    · have h6 : (m + 1) % r = m % r + 1 := by
        rw [← h2, add_assoc, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_eq_of_lt h5]
      have h7 : (m + 1) / r = m / r := by
        rw [← h2, add_assoc, Nat.mul_add_div hr0, Nat.div_eq_of_lt h5, Nat.mul_add_div hr0, Nat.div_eq_of_lt h3]
      simpa only [x, h6, h7] using h1
    · have h8 : m + 1 = r * (m / r + 1) := by rw [Nat.mul_succ]; omega
      have h6 : (m + 1) % r = 0 := by rw [h8, Nat.mul_mod_right]
      have h7 : (m + 1) / r = m / r + 1 := by rw [h8, Nat.mul_div_cancel_left _ hr0]
      have h9 : m % r + 1 = r := by omega
      have h10 := hshift (m / r) 0
      rw [zero_add] at h10
      rw [h9, h10] at h1
      simpa only [x, h6, h7, zero_nsmul] using h1
  have hclose : (bicirculant R S T).Adj (y (L + 1)) (x 0) := by
    have h1 := hlink (L + 1)
    have h2 : x (L + 1 + 1) = x 0 := by
      have h3 : (L + 1 + 1) % r = 0 := by rw [show L + 1 + 1 = r * P by omega, Nat.mul_mod_right]
      have h4 : (L + 1 + 1) / r = P := by rw [show L + 1 + 1 = r * P by omega, Nat.mul_div_cancel_left _ hr0]
      simp only [x, h3, h4, hper, Nat.zero_mod, Nat.zero_div]
    rwa [h2] at h1
  obtain ⟨E, hE, hDE, hjoin, hEsub⟩ := PathOn.chain (G := bicirculant R S T) (l := L + 1) (Z := Z)
    (D := fun m => D (m % r) (m / r)) (x := x) (y := y) (fun m _ => hD _ _) hZd (fun m _ => hlink m)
  have hxy : x 0 ≠ y 0 := fun h1 => by
    have h2 : Disjoint (bicirculantCell K s ((0 % r) • (a + b))) (bicirculantCell K s ((0 % r) • (a + b) + a)) := by
      rw [hcell, hcell']; exact hZ _ _ (by simp) (by rw [Nat.zero_mod]; omega) (by omega)
    have h3 : x 0 ∈ bicirculantCell K s ((0 % r) • (a + b)) := h.ringAt_mem _ _
    have h5 : y 0 ∈ bicirculantCell K s ((0 % r) • (a + b) + a) := h.ringAt_mem _ _
    exact Set.disjoint_left.1 h2 h3 (h1 ▸ h5)
  have hne : ∀ i j, i < j → j ≤ L + 1 → ∀ v ∈ Z i, v ∉ Z j := fun i j h1 h2 v h3 =>
    Set.disjoint_left.1 (hZd i j h1 h2) h3
  have hnew : s(y (L + 1), x 0) ∉ E := by
    intro h1
    rcases hEsub _ h1 with ⟨j, hj, h2⟩ | ⟨j, hj, h2⟩
    · obtain ⟨c, -, hcX, hcE⟩ := hD (j % r) (j / r)
      have h3 : y (L + 1) ∈ Z j := (hcX _).1 (c.fst_mem_support_of_mem_edges ((hcE _).2 h2))
      have h5 : x 0 ∈ Z j := (hcX _).1 (c.snd_mem_support_of_mem_edges ((hcE _).2 h2))
      rcases Nat.lt_or_ge 0 j with h6 | h6
      · exact hne 0 j h6 hj _ (hx 0) h5
      · exact hne j (L + 1) (by omega) le_rfl _ h3 (hy _)
    · rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact hne j (L + 1) hj le_rfl _ (hy j) (h3 ▸ hy _)
      · rcases Nat.lt_or_ge 0 j with h6 | h6
        · exact hne 0 j h6 (by omega) _ (hx 0) (h3 ▸ hy j)
        · obtain rfl : j = 0 := by omega
          exact hxy h3
  have hcyc := hE.close hclose hnew
  -- the units fill the cells
  have hset : {v | ∃ j ≤ L + 1, v ∈ Z j} = {v | ∃ j ≤ l, v ∈ bicirculantCell K s (j • a)} := by
    ext v
    constructor
    · rintro ⟨m, -, h1 | h1⟩
      · exact ⟨2 * (m % r), by have := Nat.mod_lt m hr0; omega, hcell _ ▸ hA _ _ h1⟩
      · exact ⟨2 * (m % r) + 1, by have := Nat.mod_lt m hr0; omega, hcell' _ ▸ hA _ _ h1⟩
    · rintro ⟨j, hj, h1⟩
      have key : ∀ t i, t < r → i < P → ∃ m ≤ L + 1, m % r = t ∧ m / r = i := fun t i ht hi =>
        ⟨r * i + t, by
          have : r * (i + 1) ≤ r * P := Nat.mul_le_mul_left r hi
          rw [Nat.mul_succ] at this
          omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht],
          by rw [Nat.mul_add_div hr0, Nat.div_eq_of_lt ht, add_zero]⟩
      rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
      · rw [← hcell] at h1
        obtain ⟨z, rfl⟩ := (h.mem_cell_iff _).1 h1
        obtain ⟨i, hi, z', h2, h3, h5⟩ := hsurj (t • (a + b)) z
        obtain ⟨m, hm, rfl, rfl⟩ := key t i (by omega) hi
        exact ⟨m, hm, .inl ⟨z', h2, h3, h5⟩⟩
      · rw [← hcell'] at h1
        obtain ⟨z, rfl⟩ := (h.mem_cell_iff _).1 h1
        obtain ⟨i, hi, z', h2, h3, h5⟩ := hsurj (t • (a + b) + a) z
        obtain ⟨m, hm, rfl, rfl⟩ := key t i (by omega) hi
        exact ⟨m, hm, .inr ⟨z', h2, h3, h5⟩⟩
  rw [hset, iUnion_cell_eq hcov] at hcyc
  -- two edges in each copy
  have h1 := hDE 0 (by omega) (hDmem _ _)
  have h2 := hDE 1 (by omega) (hDmem _ _)
  have h3 := hjoin 0 (by omega)
  have hpZ : ∀ m, ringAt w ((m % r) • (a + b)) (p (m / r)) ∈ Z m := fun m => .inl ⟨_, le_rfl, (hpq _).1, rfl⟩
  have hpZ' : ∀ m, ringAt w ((m % r) • (a + b) + a) (p (m / r)) ∈ Z m := fun m => .inr ⟨_, le_rfl, (hpq _).1, rfl⟩
  refine hcyc.hasRichCycle (.inr h1) (.inr h2) (fun h5 => ?_) (.inl rfl) (.inr h3) (fun h5 => ?_)
    ⟨h.isLeft_ringAt (hpq _).2.2.1, h.isLeft_ringAt (hpq _).2.2.1, h.isLeft_ringAt (hpq _).2.2.1,
      h.isLeft_ringAt (hpq _).2.2.1⟩
    ⟨h.isRight_ringAt (hpq _).2.2.2, h.isRight_ringAt (hpq _).2.2.2, h.isRight_ringAt (hpq _).2.2.2,
      h.isRight_ringAt (hpq _).2.2.2⟩
  · rcases Sym2.eq_iff.1 h5 with ⟨h6, -⟩ | ⟨h6, -⟩
    · exact hne 0 1 (by omega) (by omega) _ (hpZ 0) (h6 ▸ hpZ 1)
    · exact hne 0 1 (by omega) (by omega) _ (hpZ 0) (h6 ▸ hpZ' 1)
  · rcases Sym2.eq_iff.1 h5 with ⟨h6, -⟩ | ⟨-, h6⟩
    · exact hne 0 (L + 1) (by omega) le_rfl _ (hy 0) (h6 ▸ hy _)
    · exact hxy h6

/-- **A row of cells joined by steps of both copies**, for any number of cells. The step `a` is not its own opposite. -/
theorem hasRichCycle_of_next [NeZero n] (h : SpokeRing S K s N w) (ha : a ∈ R) (haK : a ∉ K) (ha2 : a ≠ -a)
    (hb : b ∈ T) (hb' : -b ∈ T) (hab : b - a ∈ K) : HasRichCycle R S T (K ⊔ AddSubgroup.zmultiples a) s := by
  by_cases h1 : ∀ l : ℕ, l • a ∈ K → Even l
  · by_cases h2 : a + b = 0
    · have h3 : -b = a := neg_eq_of_add_eq_zero_left h2
      exact h.hasRichCycle_of_even ha haK (b := a) (h3 ▸ hb') (by simp) (fun h4 => ha2 (eq_neg_of_add_eq_zero_left h4))
        h1
    · exact h.hasRichCycle_of_even ha haK hb hab h2 h1
  · push Not at h1
    obtain ⟨l, h2, h3⟩ := h1
    exact h.hasRichCycle_of_odd ha haK hb hab ⟨l, h3, h2⟩

end SimpleGraph.SpokeRing
