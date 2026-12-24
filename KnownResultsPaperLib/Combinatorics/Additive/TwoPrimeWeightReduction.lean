module

public import KnownResultsPaperLib.Combinatorics.Additive.TwoPrimeWeightLevels

/-!
# Two reductions to a shorter cycle, for sets with a weight

* `good_of_slices`: if the transform of the weight vanishes at the points that `p` does not divide,
  the slices of the set modulo `p` have one common weight on the cycle shortened by `p`. When they
  are good (`Good`), so is the set.
* `good_of_del`: if, in the points of the set, the base-`q` digit of index `u` is determined by the
  lower ones, that digit can be deleted: the set obtained has a weight on the cycle shortened by
  `q`, and when it is good, so is the set.

**Source.** S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*,
arXiv:2612.15147v1, Lemma 4.2 p. 10 and Lemma 4.4 pp. 12-13.
-/

@[expose] public section

namespace TilingCanons.TwoPrime

variable {p q K H : ℕ} {S : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℝ}

theorem add_mul_modEq_iff {m n r r' a a' : ℕ} (hr : r < m) (hr' : r' < m) :
    r + m * a ≡ r' + m * a' [MOD m * n] ↔ r = r' ∧ a ≡ a' [MOD n] := by
  constructor
  · intro h
    have h1 : r = r' := by
      have := h.of_dvd (dvd_mul_right m n)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    subst h1
    exact ⟨rfl, Nat.ModEq.mul_left_cancel' (Nat.pos_of_ne_zero (by lia)).ne' h.add_left_cancel'⟩
  · rintro ⟨rfl, h⟩
    exact (h.mul_left' m).add_left r

/-! ### Slices -/

section Slice

/-- The slice of `S` in the class `c` modulo `p`, on the cycle shortened by `p`. -/
def slice (p c : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (S.filter fun s => s.1 % p = c).image fun s => (s.1 / p, s.2)

theorem sum_slice {R : Type*} [AddCommMonoid R] (c : ℕ) (g : ℕ × ℕ → R) :
    ∑ t ∈ slice p c S, g t = ∑ s ∈ S, if s.1 % p = c then g (s.1 / p, s.2) else 0 := by
  rw [slice, Finset.sum_image, Finset.sum_filter]
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
  have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
  have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 h')).2
  simp only [Prod.mk.injEq] at he h1 h2 ⊢
  exact ⟨by rw [← Nat.mod_add_div x p, ← Nat.mod_add_div x' p, h1, h2, he.1], he.2⟩

theorem slice_modEq_iff {c x z i : ℕ} (hc : c < p) :
    c + p * x ≡ z [MOD p ^ (i + 1)] ↔ z % p = c ∧ x ≡ z / p [MOD p ^ i] := by
  conv_lhs => rw [← Nat.mod_add_div z p, pow_succ']
  rw [add_mul_modEq_iff hc (Nat.mod_lt _ (by lia)), eq_comm]

theorem ker_slice {c : ℕ} (hc : c < p) (i x z : ℕ) : ker p (i + 2) (c + p * x) z =
    p * if z % p = c then ker p (i + 1) x (z / p) else 0 := by
  rw [ker_succ, ker_succ]
  simp only [slice_modEq_iff hc]
  by_cases h : z % p = c
  · simp only [h, true_and, ite_true]
    split_ifs <;> ring
  · simp [h]

theorem ker_slice_one {c : ℕ} (hc : c < p) (x z : ℕ) :
    ker p 1 (c + p * x) z + 1 = p * if z % p = c then 1 else 0 := by
  have h : c + p * x ≡ z [MOD p] ↔ z % p = c := by
    have h1 := (slice_modEq_iff (i := 0) (x := x) (z := z) hc).trans
      (and_iff_left (by simp [Nat.modEq_one]))
    rwa [zero_add, pow_one] at h1
  rw [ker_succ]
  simp only [pow_zero, Nat.modEq_one, ite_true, zero_add, pow_one, h]
  split_ifs <;> ring

theorem sum_slice_succ {c : ℕ} (hc : c < p) (i j x y : ℕ) :
    ∑ s ∈ S, ker p (i + 2) (c + p * x) s.1 * ker q j y s.2 =
      p * ∑ t ∈ slice p c S, ker p (i + 1) x t.1 * ker q j y t.2 := by
  rw [sum_slice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ker_slice hc]
  split_ifs <;> ring

theorem sum_slice_one {c : ℕ} (hc : c < p) (j x y : ℕ) :
    ∑ s ∈ S, ker p 1 (c + p * x) s.1 * ker q j y s.2 + ∑ s ∈ S, ker q j y s.2 =
      p * ∑ t ∈ slice p c S, ker q j y t.2 := by
  rw [sum_slice, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := ker_slice_one hc x s.1
  rw [← add_one_mul, h]
  split_ifs <;> ring

theorem sum_eq_sum_slice (hp : 0 < p) (g : ℕ → ℝ) :
    ∑ s ∈ S, g s.2 = ∑ c ∈ Finset.range p, ∑ t ∈ slice p c S, g t.2 := by
  simp only [sum_slice]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (Nat.mod_lt _ hp))]

theorem div_slice (hp : 0 < p) {c i j : ℕ} (hc : c < p) (hi : i ≠ 0) (h : Div p q S (i + 1) j) :
    Div p q (slice p c S) i j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  intro x y
  have h1 := h (c + p * x) y
  rw [sum_slice_succ hc] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hp.ne')

theorem div_slice_zero (hp : 0 < p) {c j : ℕ} (hc : c < p) (h : Div p q S 1 j)
    (h0 : Div p q S 0 j) : Div p q (slice p c S) 0 j := by
  intro x y
  have h1 := sum_slice_one (S := S) (q := q) hc j x y
  have h2 := h0 x y
  simp only [ker_zero, one_mul] at h2 ⊢
  rw [h (c + p * x) y, h2, add_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hp.ne')

theorem div_of_slice (hp : 0 < p) {i j : ℕ} (hi : i ≠ 0)
    (h : ∀ c < p, Div p q (slice p c S) i j) : Div p q S (i + 1) j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  intro x y
  have h1 := sum_slice_succ (S := S) (q := q) (Nat.mod_lt x hp) i j (x / p) y
  rw [Nat.mod_add_div] at h1
  rw [h1, h _ (Nat.mod_lt x hp), mul_zero]

theorem div_zero_of_slice (hp : 0 < p) {j : ℕ} (h : ∀ c < p, Div p q (slice p c S) 0 j) :
    Div p q S 0 j := by
  intro x y
  simp only [ker_zero, one_mul]
  rw [sum_eq_sum_slice hp (fun z => ker q j y z)]
  refine Finset.sum_eq_zero fun c hc => ?_
  simpa using h c (Finset.mem_range.1 hc) x y

theorem div_one_of_slice (hp : 0 < p) {j : ℕ} (h : ∀ c < p, Div p q (slice p c S) 0 j) :
    Div p q S 1 j := by
  intro x y
  have h1 := sum_slice_one (S := S) (q := q) (Nat.mod_lt x hp) j (x / p) y
  have h2 := div_zero_of_slice hp h x y
  have h3 := h _ (Nat.mod_lt x hp) x y
  simp only [ker_zero, one_mul] at h2 h3
  rwa [Nat.mod_add_div, h2, h3, mul_zero, add_zero] at h1

theorem card_eq_sum_slice (hp : 0 < p) :
    S.card = ∑ c ∈ Finset.range p, (slice p c S).card := by
  have h := sum_eq_sum_slice (S := S) hp fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- If the transform of a table vanishes, so does the table. -/
theorem eq_zero_of_tr1 {n : ℕ} {g : ℕ → ℝ} (hq : 1 < q) (h : ∀ b ≤ n, tr1 q n g b = 0) {j : ℕ}
    (hj : j ≤ n) : g j = 0 := by
  have hn : ∀ b ≤ n, 0 ≤ tr1 q n g b := fun b hb => (h b hb).ge
  have h0 : ∀ d ≤ n, avg q g d = 0 := by
    intro d hd
    induction hd using Nat.decreasingInduction with
    | self => exact h n le_rfl
    | of_succ k hk ih =>
      have h1 := mul_avg (p := q) (g := g) hk
      rw [ih, h k hk.le, mul_zero, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast (by lia : q ≠ 0))
  cases j with
  | zero => simpa using h0 0 (Nat.zero_le n)
  | succ j => exact eq_zero_of_avg hq hn (h0 0 (Nat.zero_le n)) (Nat.zero_le j) hj

theorem tr1_sub (n a : ℕ) (g g' : ℕ → ℝ) :
    tr1 q n (fun j => g j - g' j) a = tr1 q n g a - tr1 q n g' a := by
  simp only [tr1, sub_mul, Finset.sum_sub_distrib]

theorem tr1_shift {n a : ℕ} {g : ℕ → ℝ} (h : g 0 = g 1) (ha : a ≤ n) :
    p * tr1 p n (fun i => g (i + 1)) a = tr1 p (n + 1) g (a + 1) := by
  have h1 : ∀ d, p * avg p (fun i => g (i + 1)) d = avg p g (d + 1) := by
    intro d
    induction d with
    | zero =>
      rw [avg_succ, avg_zero, avg_zero, h]
      ring
    | succ d ih =>
      rw [avg_succ, mul_add, ih, avg_succ (d := d + 1)]
      ring
  rcases ha.eq_or_lt with rfl | hlt
  · exact h1 a
  · rw [tr1_of_lt hlt, tr1_of_lt (by lia), mul_sub, h1]
    ring

/-- The first two rows of the table agree when the transform vanishes off the multiples of `p`. -/
theorem row_eq (hq : 1 < q) (hrow : ∀ b ≤ H, tr p q (K + 1) H f 0 b = 0) {j : ℕ} (hj : j ≤ H) :
    f 0 j = f 1 j := by
  refine sub_eq_zero.1 (eq_zero_of_tr1 (g := fun j => f 0 j - f 1 j) hq (fun b hb => ?_) hj)
  rw [tr1_sub]
  have := hrow b hb
  rw [tr, tr1_of_lt (Nat.succ_pos K)] at this
  simpa using this

theorem IsWeight.slice (hp : 0 < p) (hq : 1 < q) (h : IsWeight p q (K + 1) H S f)
    (hrow : ∀ b ≤ H, tr p q (K + 1) H f 0 b = 0) {c : ℕ} (hc : c < p) :
    IsWeight p q K H (slice p c S) fun i j => f (i + 1) j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h01 := fun j hj => row_eq (j := j) hq hrow hj
  have htr : ∀ a ≤ K, ∀ b, p * tr p q K H (fun i j => f (i + 1) j) a b =
      tr p q (K + 1) H f (a + 1) b := by
    intro a ha b
    refine tr1_shift (g := fun i => tr1 q H (f i) b) ?_ ha
    exact Finset.sum_congr rfl fun j hj => by
      rw [h01 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have h10 : Div p q S 1 0 := h.div 1 (by lia) 0 (Nat.zero_le H) (by lia) (by
    rw [← h01 0 (Nat.zero_le H), h.zero]
    exact one_ne_zero)
  constructor
  · rw [← h01 0 (Nat.zero_le H), h.zero]
  · exact fun i j => h.nonneg _ _
  · intro i hi j hj hij hf
    have h1 := h.div (i + 1) (by lia) j hj (by lia) hf
    by_cases hi0 : i = 0
    · subst hi0
      exact div_slice_zero hp hc h1 (h.div 0 (Nat.zero_le _) j hj hij (by rwa [h01 j hj]))
    · exact div_slice hp hc hi0 h1
  · intro a ha b hb
    have h1 := h.tr_nonneg (a + 1) (by lia) b hb
    rw [← htr a ha b] at h1
    exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast hp)
  · have h1 := htr K le_rfl H
    rw [h.tr_card] at h1
    have h2 := sum_slice_one (S := S) (q := q) hc 0 0 0
    have h3 := h10 (c + p * 0) 0
    rw [h3] at h2
    simp only [ker_zero, Finset.sum_const, nsmul_eq_mul, mul_one, zero_add] at h2
    exact mul_left_cancel₀ hp0 (h1.trans h2)

/-- **First reduction** (Fan, Kiss, Lemma 4.2). -/
theorem good_of_slices (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : IsWeight p q (K + 1) H S f) (hrow : ∀ b ≤ H, tr p q (K + 1) H f 0 b = 0)
    (IH : ∀ c < p, Good p q K H (slice p c S)) : Good p q (K + 1) H S := by
  have hw := fun c hc => h.slice hp.pos hq.one_lt hrow (c := c) hc
  have hlev := fun c hc => levels_eq hp hq hpq (hw c hc) (hw 0 hp.pos) (IH c hc) (IH 0 hp.pos)
  have h10 : Div p q S 1 0 := h.div 1 (by lia) 0 (Nat.zero_le H) (by lia) (by
    rw [← row_eq hq.one_lt hrow (Nat.zero_le H), h.zero]
    exact one_ne_zero)
  set I := levL p q K (slice p 0 S) with hI
  set J := levR p q H (slice p 0 S) with hJ
  -- a level of the first slice is one of all the slices
  have hallL : ∀ i ∈ I, ∀ c < p, Div p q (slice p c S) i 0 := fun i hi c hc =>
    (mem_levL.1 ((hlev c hc).1 ▸ hi : i ∈ levL p q K (slice p c S))).2
  have hallR : ∀ j ∈ J, ∀ c < p, Div p q (slice p c S) 0 j := fun j hj c hc =>
    (mem_levR.1 ((hlev c hc).2 ▸ hj : j ∈ levR p q H (slice p c S))).2
  have hLsub : insert 1 (I.image (· + 1)) = levL p q (K + 1) S := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_image, mem_levL]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨by lia, h10⟩
      · have h1 := (mem_levL.1 hi).1
        exact ⟨by lia, div_of_slice hp.pos (by lia) (hallL i hi)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hi : i = 1
      · exact Or.inl hi
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by lia)
        exact Or.inr ⟨i, mem_levL.2 ⟨by lia, div_slice hp.pos hp.pos (by lia) h3⟩, rfl⟩
  have hLcard : (levL p q (K + 1) S).card = I.card + 1 := by
    rw [← hLsub, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      (add_left_injective 1)]
    rintro h1
    obtain ⟨i, hi, h2⟩ := Finset.mem_image.1 h1
    have := (mem_levL.1 hi).1
    lia
  have hcard : S.card = p ^ (I.card + 1) * q ^ J.card := by
    rw [card_eq_sum_slice hp.pos, Finset.sum_congr rfl fun c hc => by
      rw [(IH c (Finset.mem_range.1 hc)).t1, (hlev c (Finset.mem_range.1 hc)).1,
        (hlev c (Finset.mem_range.1 hc)).2], Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hJsub : J ⊆ levR p q H S := fun j hj =>
    mem_levR.2 ⟨(mem_levR.1 hj).1, div_zero_of_slice hp.pos (hallR j hj)⟩
  have hJeq : J = levR p q H S := by
    refine Finset.eq_of_subset_of_card_le hJsub ?_
    have h1 : q ^ (levR p q H S).card ∣ p ^ (I.card + 1) * q ^ J.card := hcard ▸ pow_levR_dvd hq.pos
    exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).1 (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).2 hpq.symm)) h1)
  refine ⟨by rw [hLcard, ← hJeq, hcard], fun i hi j hj => ?_, fun i hi j hj hij hd => ?_⟩
  · rw [← hJeq] at hj
    rw [← hLsub, Finset.mem_insert, Finset.mem_image] at hi
    rcases hi with rfl | ⟨i, hi, rfl⟩
    · exact div_one_of_slice hp.pos (hallR j hj)
    · refine div_of_slice hp.pos (by have := (mem_levL.1 hi).1; lia) fun c hc => ?_
      exact (IH c hc).t2 i ((hlev c hc).1 ▸ hi) j ((hlev c hc).2 ▸ hj)
  · by_cases hi0 : i = 0
    · subst hi0
      exact Or.inr (mem_levR.2 ⟨by lia, hd⟩)
    by_cases hi1 : i = 1
    · subst hi1
      exact Or.inl (mem_levL.2 ⟨by lia, h10⟩)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rcases (IH 0 hp.pos).mix i (by lia) j hj (by lia) (div_slice hp.pos hp.pos (by lia) hd)
      with h1 | h1
    · left
      rw [← hLsub]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h1)
    · exact Or.inr (hJeq ▸ h1)

end Slice

/-! ### Deleting a digit -/

section Del

/-- The number with its base-`q` digit of index `u` deleted. -/
def del (q u y : ℕ) : ℕ := y % q ^ u + q ^ u * (y / q ^ (u + 1))

variable {u : ℕ}

theorem del_modEq (y : ℕ) : del q u y ≡ y [MOD q ^ u] := by simp [del, Nat.ModEq]

theorem modEq_del_iff {b w y : ℕ} (hb : b ≤ u) :
    w ≡ del q u y [MOD q ^ b] ↔ w ≡ y [MOD q ^ b] :=
  have h := (del_modEq (q := q) (u := u) y).of_dvd (pow_dvd_pow q hb)
  ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩

/-- Above the deleted digit. -/
theorem modEq_succ_iff (hq : 0 < q) {b y y' : ℕ} (hb : u ≤ b) : y ≡ y' [MOD q ^ (b + 1)] ↔
    y ≡ y' [MOD q ^ (u + 1)] ∧ del q u y ≡ del q u y' [MOD q ^ b] := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h0 := fun m : ℕ => Nat.mod_lt y (pow_pos hq m)
  have h0' := fun m : ℕ => Nat.mod_lt y' (pow_pos hq m)
  have h1 : y ≡ y' [MOD q ^ (u + c + 1)] ↔ y % q ^ (u + 1) = y' % q ^ (u + 1) ∧
      y / q ^ (u + 1) ≡ y' / q ^ (u + 1) [MOD q ^ c] := by
    conv_lhs => rw [← Nat.mod_add_div y (q ^ (u + 1)), ← Nat.mod_add_div y' (q ^ (u + 1)),
      show u + c + 1 = u + 1 + c by ring, pow_add q (u + 1) c]
    exact add_mul_modEq_iff (h0 _) (h0' _)
  have h2 : del q u y ≡ del q u y' [MOD q ^ (u + c)] ↔ y % q ^ u = y' % q ^ u ∧
      y / q ^ (u + 1) ≡ y' / q ^ (u + 1) [MOD q ^ c] := by
    rw [pow_add]
    exact add_mul_modEq_iff (h0 _) (h0' _)
  rw [h1, h2]
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨h3, Nat.ModEq.of_dvd (pow_dvd_pow q (Nat.le_succ u)) h3, h4⟩
  · rintro ⟨h3, -, h4⟩
    exact ⟨h3, h4⟩

/-- `y` and `w` see the point `z` alike, `w` on the shortened cycle. -/
def Match (q u y w z : ℕ) : Prop :=
  (∀ b ≤ u, y ≡ z [MOD q ^ b] ↔ w ≡ del q u z [MOD q ^ b]) ∧
    ∀ b, u ≤ b → (y ≡ z [MOD q ^ (b + 1)] ↔ w ≡ del q u z [MOD q ^ b])

theorem Match.ker_low {y w z j : ℕ} (h : Match q u y w z) (hj : j ≤ u) :
    ker q j w (del q u z) = ker q j y z := by
  cases j with
  | zero => rfl
  | succ j => simp only [ker_succ, h.1 _ hj, h.1 j (by lia)]

theorem Match.ker_high {y w z j : ℕ} (h : Match q u y w z) (hj : u + 1 ≤ j) :
    q * ker q j w (del q u z) = ker q (j + 1) y z := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by lia)
  simp only [ker_succ, h.2 (j + 1) (by lia), h.2 j (by lia)]
  split_ifs <;> ring

/-- The base-`q` digit of index `u` of the second coordinate is determined by the lower ones. -/
def Determined (q u : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, s.2 ≡ s'.2 [MOD q ^ u] → s.2 ≡ s'.2 [MOD q ^ (u + 1)]

/-- The set with the digit deleted. -/
def delSet (q u : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := S.image fun s => (s.1, del q u s.2)

theorem injOn_del (hq : 0 < q) (hdet : Determined q u S) :
    Set.InjOn (fun s : ℕ × ℕ => (s.1, del q u s.2)) S := by
  rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
  simp only [Prod.mk.injEq] at he ⊢
  refine ⟨he.1, ?_⟩
  have h1 : y ≡ y' [MOD q ^ u] :=
    (del_modEq (q := q) (u := u) y).symm.trans (he.2 ▸ del_modEq (q := q) (u := u) y')
  have h2 := hdet _ h _ h' h1
  have h3 := he.2
  rw [del, del, show y % q ^ u = y' % q ^ u from h1] at h3
  have h4 := Nat.eq_of_mul_eq_mul_left (pow_pos hq u) (Nat.add_left_cancel h3)
  rw [← Nat.mod_add_div y (q ^ (u + 1)), ← Nat.mod_add_div y' (q ^ (u + 1)), h4,
    show y % q ^ (u + 1) = y' % q ^ (u + 1) from h2]

theorem sum_delSet {R : Type*} [AddCommMonoid R] (hq : 0 < q) (hdet : Determined q u S)
    (g : ℕ × ℕ → R) : ∑ t ∈ delSet q u S, g t = ∑ s ∈ S, g (s.1, del q u s.2) :=
  Finset.sum_image (injOn_del hq hdet)

theorem card_delSet (hq : 0 < q) (hdet : Determined q u S) : (delSet q u S).card = S.card :=
  Finset.card_image_of_injOn (injOn_del hq hdet)

theorem match_of_modEq (hq : 0 < q) (hdet : Determined q u S) {y : ℕ} {s₀ : ℕ × ℕ} (h₀ : s₀ ∈ S)
    (hy : y ≡ s₀.2 [MOD q ^ (u + 1)]) {s : ℕ × ℕ} (hs : s ∈ S) :
    Match q u y (del q u y) s.2 := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [modEq_del_iff hb]
    have h := (del_modEq (q := q) (u := u) y).of_dvd (pow_dvd_pow q hb)
    exact ⟨h.trans, h.symm.trans⟩
  · rw [modEq_succ_iff hq hb]
    refine and_iff_right_of_imp fun h => hy.trans (hdet _ h₀ _ hs ?_)
    have h1 := (modEq_del_iff le_rfl).1 (h.of_dvd (pow_dvd_pow q hb))
    exact (hy.of_dvd (pow_dvd_pow q (Nat.le_succ u))).symm.trans
      ((del_modEq (q := q) (u := u) y).symm.trans h1)

theorem exists_match (hq : 0 < q) (hdet : Determined q u S) (w : ℕ) :
    ∃ y, ∀ s ∈ S, Match q u y w s.2 := by
  by_cases h : ∃ s₀ ∈ S, w ≡ s₀.2 [MOD q ^ u]
  · obtain ⟨s₀, h₀, hw⟩ := h
    have hlt := Nat.mod_lt s₀.2 (pow_pos hq (u + 1))
    refine ⟨s₀.2 % q ^ (u + 1) + q ^ (u + 1) * (w / q ^ u), fun s hs => ?_⟩
    have h1 : del q u (s₀.2 % q ^ (u + 1) + q ^ (u + 1) * (w / q ^ u)) = w := by
      rw [del, Nat.add_mul_div_left _ _ (pow_pos hq _), Nat.div_eq_of_lt hlt, zero_add]
      have h2 : (s₀.2 % q ^ (u + 1) + q ^ (u + 1) * (w / q ^ u)) % q ^ u = w % q ^ u := by
        have h3 : s₀.2 % q ^ (u + 1) + q ^ (u + 1) * (w / q ^ u) ≡ s₀.2 [MOD q ^ (u + 1)] := by
          simp [Nat.ModEq]
        exact (h3.of_dvd (pow_dvd_pow q (Nat.le_succ u))).trans hw.symm
      rw [h2, Nat.mod_add_div]
    have h2 := match_of_modEq (y := s₀.2 % q ^ (u + 1) + q ^ (u + 1) * (w / q ^ u)) hq hdet h₀
      (by simp [Nat.ModEq]) hs
    rwa [h1] at h2
  · refine ⟨w, fun s hs => ⟨fun b hb => (modEq_del_iff hb).symm, fun b hb => ?_⟩⟩
    refine iff_of_false (fun h1 => h ⟨s, hs, h1.of_dvd (pow_dvd_pow q (by lia))⟩) fun h1 => h
      ⟨s, hs, (modEq_del_iff le_rfl).1 (h1.of_dvd (pow_dvd_pow q hb))⟩

theorem div_delSet_low (hq : 0 < q) (hdet : Determined q u S) {i j : ℕ} (hj : j ≤ u) :
    Div p q (delSet q u S) i j ↔ Div p q S i j := by
  constructor
  · intro h x y
    have h1 := h x (del q u y)
    rw [sum_delSet hq hdet] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun s _ => by
      congr 1
      exact (ker_congr ((del_modEq y).of_dvd (pow_dvd_pow q hj))
        ((del_modEq s.2).of_dvd (pow_dvd_pow q hj))).symm
  · intro h x w
    obtain ⟨y, hy⟩ := exists_match hq hdet w
    rw [sum_delSet hq hdet, ← h x y]
    exact Finset.sum_congr rfl fun s hs => by rw [(hy s hs).ker_low hj]

theorem div_delSet_high (hq : 0 < q) (hdet : Determined q u S) {i j : ℕ} (hj : u + 1 ≤ j) :
    Div p q (delSet q u S) i j ↔ Div p q S i (j + 1) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have key : ∀ x y w, (∀ s ∈ S, Match q u y w s.2) →
      ∑ s ∈ S, ker p i x s.1 * ker q (j + 1) y s.2 =
        q * ∑ s ∈ S, ker p i x s.1 * ker q j w (del q u s.2) := fun x y w h => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => by
      rw [← (h s hs).ker_high hj]
      ring
  constructor
  · intro h x y
    by_cases hy : ∃ s₀ ∈ S, y ≡ s₀.2 [MOD q ^ (u + 1)]
    · obtain ⟨s₀, h₀, hy⟩ := hy
      have h1 := h x (del q u y)
      rw [sum_delSet hq hdet] at h1
      rw [key x y _ fun s hs => match_of_modEq hq hdet h₀ hy hs, h1, mul_zero]
    · refine Finset.sum_eq_zero fun s hs => ?_
      rw [ker_succ, ite_eq_right, ite_eq_right, sub_zero, mul_zero]
      · exact fun h1 => hy ⟨s, hs, h1.of_dvd (pow_dvd_pow q hj)⟩
      · exact fun h1 => hy ⟨s, hs, h1.of_dvd (pow_dvd_pow q (by lia))⟩
  · intro h x w
    obtain ⟨y, hy⟩ := exists_match hq hdet w
    have h1 := h x y
    rw [key x y w hy] at h1
    rw [sum_delSet hq hdet]
    exact (mul_eq_zero.1 h1).resolve_left hq'

/-- At the determined digit, a divisor gives the divisors below. -/
theorem div_of_determined (hq : 1 < q) (hdet : Determined q u S) {i j : ℕ}
    (h : Div p q S i (u + 1)) (hj : j ≤ u) : Div p q S i j := by
  have hq0 : 0 < q := by lia
  -- the sums over the classes modulo `q ^ u` vanish
  have key : ∀ x r, ∑ s ∈ S, ker p i x s.1 * (if r ≡ s.2 [MOD q ^ u] then 1 else 0) = 0 := by
    intro x r
    by_cases hr : ∃ s₀ ∈ S, r ≡ s₀.2 [MOD q ^ u]
    · obtain ⟨s₀, h₀, hr⟩ := hr
      have hlow : s₀.2 + q ^ u ≡ s₀.2 [MOD q ^ u] := by simp [Nat.ModEq]
      have h1 := h x (s₀.2 + q ^ u)
      have h2 : ∀ s ∈ S, ker p i x s.1 * ker q (u + 1) (s₀.2 + q ^ u) s.2 =
          -(q : ℝ) ^ u * (ker p i x s.1 * (if r ≡ s.2 [MOD q ^ u] then 1 else 0)) := by
        intro s hs
        have h3 : ¬ s₀.2 + q ^ u ≡ s.2 [MOD q ^ (u + 1)] := fun h3 => by
          have h4 := h3.trans (hdet _ h₀ _ hs (hlow.symm.trans
            (h3.of_dvd (pow_dvd_pow q (Nat.le_succ u))))).symm
          have h5 : q ^ (u + 1) ∣ q ^ u := by
            have := (Nat.modEq_iff_dvd' (Nat.le_add_right s₀.2 (q ^ u))).1 h4.symm
            simpa using this
          exact absurd ((Nat.pow_dvd_pow_iff_le_right hq).1 h5) (by lia)
        have h4 : s₀.2 + q ^ u ≡ s.2 [MOD q ^ u] ↔ r ≡ s.2 [MOD q ^ u] :=
          ⟨fun h4 => hr.trans (hlow.symm.trans h4), fun h4 => hlow.trans (hr.symm.trans h4)⟩
        rw [ker_succ, ite_eq_right h3]
        simp only [h4]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum] at h1
      exact (mul_eq_zero.1 h1).resolve_left
        (neg_ne_zero.2 (pow_ne_zero _ (by exact_mod_cast hq0.ne')))
    · exact Finset.sum_eq_zero fun s hs => by
        rw [ite_eq_right fun h1 => hr ⟨s, hs, h1⟩, mul_zero]
  intro x y
  have h1 : ∀ s ∈ S, ker p i x s.1 * ker q j y s.2 = ∑ r ∈ Finset.range (q ^ u),
      ker q j y r * (ker p i x s.1 * (if r ≡ s.2 [MOD q ^ u] then 1 else 0)) := by
    intro s _
    have h2 : s.2 % q ^ u ≡ s.2 [MOD q ^ u] := Nat.mod_modEq _ _
    rw [Finset.sum_eq_single_of_mem (s.2 % q ^ u)
      (Finset.mem_range.2 (Nat.mod_lt _ (pow_pos hq0 u))), ite_eq_left h2,
      ker_congr (x := y) (x' := y) rfl (h2.of_dvd (pow_dvd_pow q hj))]
    · ring
    · intro r hr hne
      rw [ite_eq_right, mul_zero, mul_zero]
      intro h3
      exact hne (by rw [← h3, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)])
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ => by rw [← Finset.mul_sum, key, mul_zero]

/-- The table after the deletion, in one variable. -/
noncomputable def delTable (q u : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ u then g j + ((q : ℝ) - 1) * g (u + 1) else q * g (j + 1)

theorem avg_delTable_low {g : ℕ → ℝ} {d : ℕ} (hd : d ≤ u) :
    avg q (delTable q u g) d = avg q g d + (q : ℝ) ^ d * (((q : ℝ) - 1) * g (u + 1)) := by
  induction d with
  | zero => simp [delTable]
  | succ d ih =>
    rw [avg_succ, ih (by lia), avg_succ, delTable, ite_eq_left hd]
    ring

theorem avg_delTable_high {g : ℕ → ℝ} {d : ℕ} (hd : u ≤ d) :
    avg q (delTable q u g) d = avg q g (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [avg_delTable_low le_rfl, avg_succ]
    ring
  | succ d hd ih =>
    rw [avg_succ, ih, avg_succ (d := d + 1), delTable, ite_eq_right (by lia)]
    ring

theorem tr1_delTable {g : ℕ → ℝ} {n b : ℕ} (hu : u ≤ n) (hb : b ≤ n) :
    tr1 q n (delTable q u g) b = tr1 q (n + 1) g (if b < u then b else b + 1) := by
  split_ifs with h
  · rw [tr1_of_lt (by lia), tr1_of_lt (by lia), avg_delTable_low h.le, delTable,
      ite_eq_left (by lia)]
    ring
  · rcases hb.eq_or_lt with rfl | hlt
    · exact avg_delTable_high hu
    · rw [tr1_of_lt hlt, tr1_of_lt (by lia), avg_delTable_high (by lia), delTable,
        ite_eq_right (by lia)]
      ring

theorem not_div_zero_zero (hS : S.Nonempty) : ¬ Div p q S 0 0 := fun h => by
  have := h 0 0
  simp only [ker_zero, mul_one, Finset.sum_const, nsmul_eq_mul, Nat.cast_eq_zero] at this
  exact hS.card_ne_zero this

theorem IsWeight.del (hq : 1 < q) (hS : S.Nonempty) (h : IsWeight p q K (H + 1) S f)
    (hu : u ≤ H) (hdet : Determined q u S) :
    IsWeight p q K H (delSet q u S) fun i => delTable q u (f i) := by
  have hq0 : 0 < q := by lia
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hq.le)
  have htr : ∀ a, ∀ b ≤ H, tr p q K H (fun i => delTable q u (f i)) a b =
      tr p q K (H + 1) f a (if b < u then b else b + 1) := fun a b hb => by
    unfold tr
    congr 1
    funext i
    exact tr1_delTable hu hb
  constructor
  · have h0 : f 0 (u + 1) = 0 := by
      by_contra h1
      exact not_div_zero_zero hS (div_of_determined hq hdet
        (h.div 0 (Nat.zero_le K) (u + 1) (by lia) (by lia) h1) (Nat.zero_le u))
    simp [delTable, h0, h.zero]
  · intro i j
    unfold delTable
    split_ifs
    · exact add_nonneg (h.nonneg _ _) (mul_nonneg hq1 (h.nonneg _ _))
    · exact mul_nonneg (Nat.cast_nonneg q) (h.nonneg _ _)
  · intro i hi j hj hij hf
    unfold delTable at hf
    split_ifs at hf with hju
    · rw [div_delSet_low hq0 hdet hju]
      by_cases h1 : f i j = 0
      · refine div_of_determined hq hdet (h.div i hi (u + 1) (by lia) (by lia) fun h2 => ?_) hju
        simp [h1, h2] at hf
      · exact h.div i hi j (by lia) hij h1
    · rw [div_delSet_high hq0 hdet (by lia)]
      exact h.div i hi (j + 1) (by lia) (by lia) (right_ne_zero_of_mul hf)
  · intro a ha b hb
    rw [htr a b hb]
    exact h.tr_nonneg a ha _ (by split_ifs <;> lia)
  · rw [htr K H le_rfl, ite_eq_right (by lia), h.tr_card, card_delSet hq0 hdet]

/-- **Second reduction**: deleting a determined digit (Fan, Kiss, Lemma 4.4). -/
theorem good_of_del (hq : 1 < q) (hS : S.Nonempty) (hu : u ≤ H) (hdet : Determined q u S)
    (h : Good p q K H (delSet q u S)) : Good p q K (H + 1) S := by
  have hq0 : 0 < q := by lia
  have hlow := fun i j hj => div_delSet_low (p := p) (i := i) (j := j) hq0 hdet hj
  have hhigh := fun i j hj => div_delSet_high (p := p) (i := i) (j := j) hq0 hdet hj
  have hno : ¬ Div p q S 0 (u + 1) := fun h1 =>
    not_div_zero_zero hS (div_of_determined hq hdet h1 (Nat.zero_le u))
  have hL : levL p q K (delSet q u S) = levL p q K S := by
    ext i
    rw [mem_levL, mem_levL, hlow i 0 (Nat.zero_le u)]
  -- the levels for `q`, with the index `u + 1` left out
  let σ : ℕ → ℕ := fun j => if j ≤ u then j else j + 1
  have hσ : Function.Injective σ := fun a b hab => by
    dsimp only [σ] at hab
    split_ifs at hab <;> lia
  have hdiv : ∀ i j, Div p q (delSet q u S) i j ↔ Div p q S i (σ j) := fun i j => by
    dsimp only [σ]
    split_ifs with hj
    · exact hlow i j hj
    · exact hhigh i j (by lia)
  have hsurj : ∀ j ≤ H + 1, j ≠ u + 1 → ∃ j' ≤ H, σ j' = j ∧ (j' = 0 ↔ j = 0) := fun j hj hne => by
    by_cases hju : j ≤ u
    · exact ⟨j, by lia, by simp [σ, hju], Iff.rfl⟩
    · exact ⟨j - 1, by lia, by
        dsimp only [σ]
        rw [ite_eq_right (by lia)]
        lia, by lia⟩
  have hR : (levR p q H (delSet q u S)).image σ = levR p q (H + 1) S := by
    ext j
    simp only [Finset.mem_image, mem_levR]
    constructor
    · rintro ⟨j, ⟨hj, hd⟩, rfl⟩
      refine ⟨?_, (hdiv 0 j).1 hd⟩
      dsimp only [σ]
      split_ifs <;> lia
    · rintro ⟨hj, hd⟩
      obtain ⟨j', hj', rfl, h0⟩ := hsurj j hj.2 (by rintro rfl; exact hno hd)
      exact ⟨j', ⟨⟨by lia, hj'⟩, (hdiv 0 j').2 hd⟩, rfl⟩
  refine ⟨?_, fun i hi j hj => ?_, fun i hi j hj hij hd => ?_⟩
  · rw [← hR, Finset.card_image_of_injective _ hσ, ← hL, ← h.t1, card_delSet hq0 hdet]
  · rw [← hR] at hj
    obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
    exact (hdiv i j).1 (h.t2 i (hL ▸ hi) j hj')
  · by_cases hju : j = u + 1
    · subst hju
      left
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact hno hd
      exact mem_levL.2 ⟨by lia, div_of_determined hq hdet hd (Nat.zero_le u)⟩
    · obtain ⟨j', hj', rfl, h0⟩ := hsurj j hj hju
      rw [← hL, ← hR]
      exact (h.mix i hi j' hj' (by lia) ((hdiv i j').2 hd)).imp_right (Finset.mem_image_of_mem σ)

end Del

end TilingCanons.TwoPrime
