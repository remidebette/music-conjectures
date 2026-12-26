module

public import KnownResults.Combinatorics.Additive.TwoPrimeWeight
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The levels of a set, and sets that share a weight

The *levels* of a set `S` of pairs are the exponents `i` with `Φ_{p^i}` dividing its mask, and the
exponents `j` with `Φ_{q^j}`. `Good` collects what a tile satisfies: Coven and Meyerowitz's (T1) and
(T2), and that a mixed divisor `Φ_{p^i q^j}` comes from `Φ_{p^i}` or from `Φ_{q^j}`.

`levels_eq`: two good sets with a common weight have the same levels. The weight bounds the size of
two sets built from chosen digits (`digits`).

**Source.** S. Fan, G. Kiss, *pd-tilings of cyclic groups with two prime divisors*,
arXiv:2612.15147v1, Lemma 2.6 p. 8 and Lemma 3.1 p. 9.
-/

@[expose] public section

namespace TilingCanons.TwoPrime

variable {p q K H : ℕ} {S : Finset (ℕ × ℕ)} {f : ℕ → ℕ → ℝ}

/-! ### Splitting a class modulo `q ^ b` into `q` classes -/

theorem modEq_of_add_mul {b y e z : ℕ} (h : y + q ^ b * e ≡ z [MOD q ^ (b + 1)]) :
    y ≡ z [MOD q ^ b] := by
  have h1 := h.of_dvd (pow_dvd_pow q (Nat.le_succ b))
  exact (Nat.ModEq.symm (by simp [Nat.ModEq])).trans h1

theorem add_pow_modEq (q d y : ℕ) : y + q ^ d ≡ y [MOD q ^ d] := by simp [Nat.ModEq]

theorem not_add_pow_modEq (hq : 1 < q) (d y : ℕ) : ¬ y + q ^ d ≡ y [MOD q ^ (d + 1)] := fun h => by
  have h1 : q ^ (d + 1) ∣ q ^ d := by
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right y (q ^ d))).1 h.symm
  exact absurd ((Nat.pow_dvd_pow_iff_le_right hq).1 h1) (by lia)

theorem exists_digit (hq : 0 < q) {b y z : ℕ} (h : y ≡ z [MOD q ^ b]) :
    ∃ e < q, y + q ^ b * e ≡ z [MOD q ^ (b + 1)] := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.1 h)
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have h0 := Int.emod_nonneg k hq'
  refine ⟨(k % q).toNat, ?_, Nat.modEq_iff_dvd.2 ⟨k / q, ?_⟩⟩
  · have := Int.emod_lt_of_pos k (by exact_mod_cast hq : (0 : ℤ) < q)
    lia
  · push_cast at hk ⊢
    rw [Int.toNat_of_nonneg h0, pow_succ]
    have := Int.emod_add_mul_ediv k q
    linear_combination hk + (q : ℤ) ^ b * (-this)

theorem digit_unique {b y z e e' : ℕ} (hq : 0 < q) (he : e < q) (he' : e' < q)
    (h : y + q ^ b * e ≡ z [MOD q ^ (b + 1)]) (h' : y + q ^ b * e' ≡ z [MOD q ^ (b + 1)]) :
    e = e' := by
  have h1 := (h.trans h'.symm).add_left_cancel'
  rw [pow_succ] at h1
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.mul_left_cancel' (pow_pos hq b).ne' h1) he he'

theorem sum_ite_digit {R : Type*} [AddCommMonoid R] (hq : 0 < q) (b y z : ℕ) (r : R) :
    ∑ e ∈ Finset.range q, (if y + q ^ b * e ≡ z [MOD q ^ (b + 1)] then r else 0) =
      if y ≡ z [MOD q ^ b] then r else 0 := by
  by_cases h : y ≡ z [MOD q ^ b]
  · obtain ⟨e, he, h1⟩ := exists_digit hq h
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.2 he), ite_eq_left h1, ite_eq_left h]
    intro e' he' hne
    exact ite_eq_right fun h2 => hne (digit_unique hq (Finset.mem_range.1 he') he h2 h1)
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun e _ => ite_eq_right fun h1 => h (modEq_of_add_mul h1)

/-! ### Exchanging the two primes -/

/-- The set with its two coordinates exchanged. -/
def swap (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := S.map (Equiv.prodComm ℕ ℕ).toEmbedding

theorem sum_swap {R : Type*} [AddCommMonoid R] (g : ℕ × ℕ → R) :
    ∑ s ∈ swap S, g s = ∑ s ∈ S, g (s.2, s.1) := by simp [swap, Finset.sum_map]; rfl

@[simp] theorem card_swap : (swap S).card = S.card := by simp [swap]

@[simp] theorem mem_swap {s : ℕ × ℕ} : s ∈ swap S ↔ (s.2, s.1) ∈ S := by
  simp [swap, Prod.swap]

@[simp] theorem swap_swap : swap (swap S) = S := by ext ⟨x, y⟩; simp

theorem div_swap {i j : ℕ} : Div q p (swap S) j i ↔ Div p q S i j := by
  unfold Div
  rw [forall_comm]
  refine forall₂_congr fun x y => ?_
  rw [sum_swap]
  simp only [mul_comm]

theorem IsWeight.swap (h : IsWeight p q K H S f) :
    IsWeight q p H K (swap S) fun j i => f i j where
  zero := h.zero
  nonneg j i := h.nonneg i j
  div j hj i hi hij hf := div_swap.2 (h.div i hi j hj (by lia) hf)
  tr_nonneg b hb a ha := by
    rw [tr_swap]
    exact h.tr_nonneg a ha b hb
  tr_card := by
    rw [tr_swap, card_swap]
    exact h.tr_card

theorem swap_nonempty : (swap S).Nonempty ↔ S.Nonempty := Finset.map_nonempty

/-! ### Counting by classes -/

/-- The number of points of `S` in the class of `(x, y)` modulo `p ^ i` and `q ^ j`. -/
def cnt (p q : ℕ) (S : Finset (ℕ × ℕ)) (i j x y : ℕ) : ℕ :=
  (S.filter fun s => x ≡ s.1 [MOD p ^ i] ∧ y ≡ s.2 [MOD q ^ j]).card

theorem cnt_cast (i j x y : ℕ) : (cnt p q S i j x y : ℝ) = ∑ s ∈ S,
    (if x ≡ s.1 [MOD p ^ i] then (1 : ℝ) else 0) * if y ≡ s.2 [MOD q ^ j] then 1 else 0 := by
  rw [cnt, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp_all

theorem cnt_swap (i j x y : ℕ) : cnt q p (swap S) j i y x = cnt p q S i j x y := by
  have h : (cnt q p (swap S) j i y x : ℝ) = cnt p q S i j x y := by
    rw [cnt_cast, cnt_cast, sum_swap]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  exact_mod_cast h

@[simp] theorem cnt_zero_zero (x y : ℕ) : cnt p q S 0 0 x y = S.card := by
  simp [cnt, Nat.modEq_one]

theorem cnt_congr {i j x x' y y' : ℕ} (hx : x ≡ x' [MOD p ^ i]) (hy : y ≡ y' [MOD q ^ j]) :
    cnt p q S i j x y = cnt p q S i j x' y' := by
  unfold cnt
  congr 1
  exact Finset.filter_congr fun s _ => and_congr ⟨hx.symm.trans, hx.trans⟩ ⟨hy.symm.trans, hy.trans⟩

theorem cnt_mono {i i' j j' x y : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    cnt p q S i' j' x y ≤ cnt p q S i j x y :=
  Finset.card_le_card fun s hs => by
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.1.of_dvd (pow_dvd_pow p hi), hs.2.2.of_dvd (pow_dvd_pow q hj)⟩

theorem cnt_pos_iff {i j x y : ℕ} : 0 < cnt p q S i j x y ↔
    ∃ s ∈ S, x ≡ s.1 [MOD p ^ i] ∧ y ≡ s.2 [MOD q ^ j] := by
  simp [cnt, Finset.card_pos, Finset.Nonempty]

/-! ### Sums over a class -/

section Sum

/-- The sum of `g` over the points of a class. -/
def csum (p q : ℕ) (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (i j x y : ℕ) : ℕ :=
  ∑ s ∈ S, if x ≡ s.1 [MOD p ^ i] then (if y ≡ s.2 [MOD q ^ j] then g s else 0) else 0

variable {g : ℕ × ℕ → ℕ} {i j x y : ℕ}

theorem csum_eq_sum_left (hp : 0 < p) : csum p q S g i j x y =
    ∑ e ∈ Finset.range p, csum p q S g (i + 1) j (x + p ^ i * e) y := by
  unfold csum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => (sum_ite_digit hp i x s.1 _).symm

theorem csum_swap :
    csum q p (swap S) (fun s => g (s.2, s.1)) j i y x = csum p q S g i j x y := by
  rw [csum, sum_swap]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl

theorem csum_eq_sum_right (hq : 0 < q) : csum p q S g i j x y =
    ∑ e ∈ Finset.range q, csum p q S g i (j + 1) x (y + q ^ j * e) := by
  simpa only [csum_swap] using
    csum_eq_sum_left (S := swap S) (g := fun s => g (s.2, s.1)) (q := p) (j := i) (y := x) hq

theorem csum_eq_of_left {x' : ℕ} (hx : x ≡ x' [MOD p ^ i])
    (h : ∀ s ∈ S, x ≡ s.1 [MOD p ^ i] → y ≡ s.2 [MOD q ^ j] → x' ≡ s.1 [MOD p ^ (i + 1)]) :
    csum p q S g i j x y = csum p q S g (i + 1) j x' y := by
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases hy : y ≡ s.2 [MOD q ^ j]
  · have h1 : x ≡ s.1 [MOD p ^ i] ↔ x' ≡ s.1 [MOD p ^ (i + 1)] := ⟨fun h1 => h s hs h1 hy,
      fun h1 => hx.trans (h1.of_dvd (pow_dvd_pow p (Nat.le_succ i)))⟩
    simp only [h1]
  · simp [hy]

theorem csum_eq_of_right {y' : ℕ} (hy : y ≡ y' [MOD q ^ j])
    (h : ∀ s ∈ S, x ≡ s.1 [MOD p ^ i] → y ≡ s.2 [MOD q ^ j] → y' ≡ s.2 [MOD q ^ (j + 1)]) :
    csum p q S g i j x y = csum p q S g i (j + 1) x y' := by
  simpa only [csum_swap] using csum_eq_of_left (S := swap S) (g := fun s => g (s.2, s.1)) (q := p)
    (j := i) (y := x) hy fun s hs h1 h2 => h _ (mem_swap.1 hs) h2 h1

theorem cnt_eq_csum : cnt p q S i j x y = csum p q S (fun _ => 1) i j x y := by
  simp only [cnt, Finset.card_filter, csum, ite_and]

theorem cnt_eq_sum_right (hq : 0 < q) (i j x y : ℕ) :
    cnt p q S i j x y = ∑ e ∈ Finset.range q, cnt p q S i (j + 1) x (y + q ^ j * e) := by
  simpa only [cnt_eq_csum] using csum_eq_sum_right hq

theorem cnt_eq_sum_left (hp : 0 < p) (i j x y : ℕ) :
    cnt p q S i j x y = ∑ e ∈ Finset.range p, cnt p q S (i + 1) j (x + p ^ i * e) y := by
  simpa only [cnt_eq_csum] using csum_eq_sum_left hp

theorem cnt_eq_of_left {x' : ℕ} (hx : x ≡ x' [MOD p ^ i])
    (h : ∀ s ∈ S, x ≡ s.1 [MOD p ^ i] → y ≡ s.2 [MOD q ^ j] → x' ≡ s.1 [MOD p ^ (i + 1)]) :
    cnt p q S i j x y = cnt p q S (i + 1) j x' y := by
  simpa only [cnt_eq_csum] using csum_eq_of_left hx h

theorem cnt_eq_of_right {y' : ℕ} (hy : y ≡ y' [MOD q ^ j])
    (h : ∀ s ∈ S, x ≡ s.1 [MOD p ^ i] → y ≡ s.2 [MOD q ^ j] → y' ≡ s.2 [MOD q ^ (j + 1)]) :
    cnt p q S i j x y = cnt p q S i (j + 1) x y' := by
  simpa only [cnt_eq_csum] using csum_eq_of_right hy h

end Sum

/-! ### Divisors, by counts -/

theorem ker_succ_mul (p i x y : ℕ) : ker p (i + 1) x y = (p : ℝ) ^ i *
    (p * (if x ≡ y [MOD p ^ (i + 1)] then 1 else 0) - if x ≡ y [MOD p ^ i] then 1 else 0) := by
  rw [ker_succ]
  split_ifs <;> ring

theorem div_succ_zero_iff (hp : 0 < p) {i : ℕ} : Div p q S (i + 1) 0 ↔
    ∀ x y, p * cnt p q S (i + 1) 0 x y = cnt p q S i 0 x y := by
  refine forall₂_congr fun x y => ?_
  have h1 : ∑ s ∈ S, ker p (i + 1) x s.1 * ker q 0 y s.2 =
      (p : ℝ) ^ i * (p * cnt p q S (i + 1) 0 x y - cnt p q S i 0 x y) := by
    simp only [cnt_cast, ker_succ_mul, ker_zero, pow_zero, Nat.modEq_one, ite_true, mul_one,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h1, mul_eq_zero, or_iff_right (pow_ne_zero _ (by exact_mod_cast hp.ne')), sub_eq_zero]
  exact_mod_cast Iff.rfl

theorem div_zero_succ_iff (hq : 0 < q) {j : ℕ} : Div p q S 0 (j + 1) ↔
    ∀ x y, q * cnt p q S 0 (j + 1) x y = cnt p q S 0 j x y := by
  rw [← div_swap, div_succ_zero_iff hq, forall_comm]
  simp only [cnt_swap]

/-- The four-term relation of `Φ_{p^(i+1) q^(j+1)}`, summed. -/
theorem div_succ_succ_iff (hp : 0 < p) (hq : 0 < q) {i j : ℕ} : Div p q S (i + 1) (j + 1) ↔
    ∀ x y, p * q * cnt p q S (i + 1) (j + 1) x y + cnt p q S i j x y =
      q * cnt p q S i (j + 1) x y + p * cnt p q S (i + 1) j x y := by
  refine forall₂_congr fun x y => ?_
  have h1 : ∑ s ∈ S, ker p (i + 1) x s.1 * ker q (j + 1) y s.2 =
      (p : ℝ) ^ i * (q : ℝ) ^ j * ((p * q * cnt p q S (i + 1) (j + 1) x y + cnt p q S i j x y) -
        (q * cnt p q S i (j + 1) x y + p * cnt p q S (i + 1) j x y)) := by
    simp only [cnt_cast, ker_succ_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [h1, mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ hp') (pow_ne_zero _ hq')),
    sub_eq_zero]
  exact_mod_cast Iff.rfl

/-! ### Levels -/

open scoped Classical in
/-- The exponents `1 ≤ i ≤ K` with `Φ_{p^i}` dividing the mask. -/
noncomputable def levL (p q K : ℕ) (S : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.Icc 1 K).filter fun i => Div p q S i 0

open scoped Classical in
/-- The exponents `1 ≤ j ≤ H` with `Φ_{q^j}` dividing the mask. -/
noncomputable def levR (p q H : ℕ) (S : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.Icc 1 H).filter fun j => Div p q S 0 j

theorem mem_levL {i : ℕ} : i ∈ levL p q K S ↔ (1 ≤ i ∧ i ≤ K) ∧ Div p q S i 0 := by
  simp [levL]

theorem mem_levR {j : ℕ} : j ∈ levR p q H S ↔ (1 ≤ j ∧ j ≤ H) ∧ Div p q S 0 j := by
  simp [levR]

theorem levR_swap : levR q p K (swap S) = levL p q K S := by
  ext i
  rw [mem_levL, mem_levR, div_swap]

theorem levL_swap : levL q p H (swap S) = levR p q H S := by
  ext i
  rw [mem_levL, mem_levR, div_swap]

/-- What a tile satisfies. -/
structure Good (p q K H : ℕ) (S : Finset (ℕ × ℕ)) : Prop where
  t1 : S.card = p ^ (levL p q K S).card * q ^ (levR p q H S).card
  t2 : ∀ i ∈ levL p q K S, ∀ j ∈ levR p q H S, Div p q S i j
  mix : ∀ i ≤ K, ∀ j ≤ H, i + j ≠ 0 → Div p q S i j → i ∈ levL p q K S ∨ j ∈ levR p q H S

theorem Good.swap (h : Good p q K H S) : Good q p H K (swap S) where
  t1 := by rw [card_swap, levL_swap, levR_swap, mul_comm, h.t1]
  t2 j hj i hi := div_swap.2 (h.t2 i (levR_swap ▸ hi) j (levL_swap ▸ hj))
  mix j hj i hi hij h1 := by
    rw [levL_swap, levR_swap]
    exact (h.mix i hi j hj (by lia) (div_swap.1 h1)).symm

/-- The levels give a divisor of the size. -/
theorem pow_levR_dvd (hq : 0 < q) : q ^ (levR p q H S).card ∣ S.card := by
  have key : ∀ b ≤ H, ∀ y, q ^ ((levR p q H S).filter (b < ·)).card ∣ cnt p q S 0 b 0 y := by
    intro b hb
    induction hb using Nat.decreasingInduction with
    | self =>
      intro y
      rw [Finset.filter_false_of_mem fun j hj => by have := (mem_levR.1 hj).1; lia]
      simp
    | of_succ b hb ih =>
      intro y
      by_cases h : b + 1 ∈ levR p q H S
      · have h1 : (levR p q H S).filter (b < ·) =
            insert (b + 1) ((levR p q H S).filter (b + 1 < ·)) := by
          grind
        rw [h1, Finset.card_insert_of_notMem (by simp), pow_succ',
          ← (div_zero_succ_iff hq).1 (mem_levR.1 h).2 0 y]
        exact mul_dvd_mul_left _ (ih y)
      · have h1 : (levR p q H S).filter (b < ·) = (levR p q H S).filter (b + 1 < ·) := by
          refine Finset.filter_congr fun j hj => ⟨fun h2 => ?_, fun h2 => by lia⟩
          exact lt_of_le_of_ne h2 fun h3 => h (h3 ▸ hj)
        rw [h1, cnt_eq_sum_right hq]
        exact Finset.dvd_sum fun e _ => ih _
  have h0 := key 0 (Nat.zero_le H) 0
  rwa [cnt_zero_zero, Finset.filter_true_of_mem fun j hj => Nat.pos_of_ne_zero fun h1 => by
    have := (mem_levR.1 hj).1
    lia] at h0

theorem pow_levL_dvd (hp : 0 < p) : p ^ (levL p q K S).card ∣ S.card := by
  have h := pow_levR_dvd (p := q) (H := K) (S := swap S) hp
  rwa [levR_swap, card_swap] at h

/-! ### Sets of chosen digits -/

/-- The numbers below `p ^ k` whose digit of index `i - 1` is free for `i ∈ I`, and zero
otherwise. -/
def digits (p : ℕ) (I : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => if k + 1 ∈ I then
      (digits p I k ×ˢ Finset.range p).image fun u => u.1 + p ^ k * u.2 else digits p I k

theorem lt_of_mem_digits (hp : 0 < p) {I : Finset ℕ} {k d : ℕ} (hd : d ∈ digits p I k) :
    d < p ^ k := by
  induction k generalizing d with
  | zero => simp_all [digits]
  | succ k ih =>
    rw [digits] at hd
    split_ifs at hd with h
    · obtain ⟨⟨a, e⟩, hae, rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨ha, he⟩ := Finset.mem_product.1 hae
      have h1 := ih ha
      have h2 : p ^ k * (e + 1) ≤ p ^ k * p :=
        Nat.mul_le_mul_left _ (Finset.mem_range.1 he)
      rw [pow_succ]
      dsimp only
      lia
    · exact (ih hd).trans_le (Nat.pow_le_pow_right hp (Nat.le_succ k))

theorem injOn_digits (hp : 0 < p) (I : Finset ℕ) (k : ℕ) :
    Set.InjOn (fun u : ℕ × ℕ => u.1 + p ^ k * u.2) (digits p I k ×ˢ Finset.range p : Finset _) := by
  rintro ⟨a, e⟩ h ⟨a', e'⟩ h' hs
  have ha := lt_of_mem_digits hp (Finset.mem_product.1 (Finset.mem_coe.1 h)).1
  have ha' := lt_of_mem_digits hp (Finset.mem_product.1 (Finset.mem_coe.1 h')).1
  dsimp only at hs ha ha'
  have h1 : a = a' := by
    have := congrArg (· % p ^ k) hs
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
  subst h1
  have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp k) (Nat.add_left_cancel hs)
  rw [h2]

theorem card_digits (hp : 0 < p) (I : Finset ℕ) (k : ℕ) :
    (digits p I k).card = p ^ (I.filter fun i => 1 ≤ i ∧ i ≤ k).card := by
  induction k with
  | zero =>
    rw [Finset.filter_false_of_mem fun i _ => by lia]
    simp [digits]
  | succ k ih =>
    rw [digits]
    split_ifs with h
    · have h1 : (I.filter fun i => 1 ≤ i ∧ i ≤ k + 1) =
          insert (k + 1) (I.filter fun i => 1 ≤ i ∧ i ≤ k) := by
        grind
      rw [Finset.card_image_of_injOn (injOn_digits hp I k), Finset.card_product, ih,
        Finset.card_range, h1, Finset.card_insert_of_notMem (by simp), pow_succ]
    · rw [ih]
      congr 2
      refine Finset.filter_congr fun j hj => ⟨fun h2 => by lia, fun h2 => ⟨h2.1, ?_⟩⟩
      refine Nat.le_of_lt_succ (lt_of_le_of_ne h2.2 ?_)
      rintro rfl
      exact h hj

theorem digits_nonempty (hp : 0 < p) (I : Finset ℕ) (k : ℕ) : (digits p I k).Nonempty := by
  rw [← Finset.card_pos, card_digits hp]
  exact pow_pos hp _

/-- A free digit makes the kernel sum vanish. -/
theorem sum_ker_digits (hp : 0 < p) {I : Finset ℕ} {i k : ℕ} (hi : i ∈ I) (h1 : 1 ≤ i)
    (hik : i ≤ k) (x : ℕ) : ∑ d ∈ digits p I k, ker p i x d = 0 := by
  induction k with
  | zero => lia
  | succ k ih =>
    rw [digits]
    split_ifs with h
    · rw [Finset.sum_image (injOn_digits hp I k), Finset.sum_product]
      rcases hik.eq_or_lt with rfl | hlt
      · refine Finset.sum_eq_zero fun d _ => ?_
        simp only [ker_succ, Finset.sum_sub_distrib]
        have h2 := sum_ite_digit hp k d x ((p : ℝ) ^ (k + 1))
        simp only [Nat.ModEq.comm (n := p ^ (k + 1)) (a := x),
          Nat.ModEq.comm (n := p ^ k) (a := x)]
        rw [h2]
        have h3 : ∀ e ∈ Finset.range p, (if d + p ^ k * e ≡ x [MOD p ^ k] then (p : ℝ) ^ k else 0) =
            if d ≡ x [MOD p ^ k] then (p : ℝ) ^ k else 0 := fun e _ => by
          have : d + p ^ k * e ≡ x [MOD p ^ k] ↔ d ≡ x [MOD p ^ k] := by simp [Nat.ModEq]
          simp only [this]
        rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        split_ifs <;> ring
      · have hik' : i ≤ k := Nat.le_of_lt_succ hlt
        have h2 : ∀ d ∈ digits p I k, ∑ e ∈ Finset.range p, ker p i x (d + p ^ k * e) =
            p * ker p i x d := fun d _ => by
          rw [Finset.sum_congr rfl fun e _ => ker_congr (x' := x) (y' := d) rfl
            ((Nat.modEq_iff_dvd' (by simp)).2
              (by simpa using (pow_dvd_pow p hik').mul_right e)).symm]
          simp
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ih hik', mul_zero]
    · refine ih (Nat.lt_succ_iff.1 (lt_of_le_of_ne hik ?_))
      rintro rfl
      exact h hi

theorem div_product {A B : Finset ℕ} {i j : ℕ}
    (h : (∀ x, ∑ a ∈ A, ker p i x a = 0) ∨ ∀ y, ∑ b ∈ B, ker q j y b = 0) :
    Div p q (A ×ˢ B) i j := by
  intro x y
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rcases h with h | h
  · rw [h, zero_mul]
  · rw [h, mul_zero]

/-- The bound that a weight gives for chosen digits. -/
theorem IsWeight.card_le_digits (h : IsWeight p q K H S f) (hp : 0 < p) (hq : 0 < q)
    {I J : Finset ℕ} (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ K) (hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ H)
    (hf : ∀ i ≤ K, ∀ j ≤ H, i + j ≠ 0 → f i j ≠ 0 → i ∈ I ∨ j ∈ J) :
    S.card ≤ p ^ I.card * q ^ J.card := by
  have h1 := h.card_le ((digits_nonempty hp I K).product (digits_nonempty hq J H))
    fun i hi j hj hij hfij => div_product <| (hf i hi j hj hij hfij).imp
      (fun h2 x => sum_ker_digits hp h2 (hI i h2).1 hi x)
      fun h2 y => sum_ker_digits hq h2 (hJ j h2).1 hj y
  rwa [Finset.card_product, card_digits hp, card_digits hq, Finset.filter_true_of_mem hI,
    Finset.filter_true_of_mem hJ] at h1

theorem pow_mul_pow_inj (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b c d : ℕ}
    (h : p ^ a * q ^ b = p ^ c * q ^ d) : a = c ∧ b = d := by
  have hcop : ∀ m n, (p ^ m).Coprime (q ^ n) := fun m n =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have h1 : p ^ a = p ^ c := Nat.dvd_antisymm
    ((hcop a d).dvd_of_dvd_mul_right (h ▸ dvd_mul_right _ _))
    ((hcop c b).dvd_of_dvd_mul_right (h ▸ dvd_mul_right _ _))
  have h2 : a = c := Nat.pow_right_injective hp.two_le h1
  subst h2
  exact ⟨rfl, Nat.pow_right_injective hq.two_le
    (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) h)⟩

/-- **Good sets with a common weight have the same levels** (Fan, Kiss, Lemma 3.1). -/
theorem levels_eq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {S' : Finset (ℕ × ℕ)}
    (h : IsWeight p q K H S f) (h' : IsWeight p q K H S' f) (hS : Good p q K H S)
    (hS' : Good p q K H S') :
    levL p q K S = levL p q K S' ∧ levR p q H S = levR p q H S' := by
  classical
  have hcard : S.card = S'.card := by exact_mod_cast h.tr_card.symm.trans h'.tr_card
  obtain ⟨ha, hb⟩ := pow_mul_pow_inj hp hq hpq (hS.t1.symm.trans (hcard.trans hS'.t1))
  set I := levL p q K S
  set I' := levL p q K S'
  set J := levR p q H S
  set J' := levR p q H S'
  have hI : ∀ i ∈ I ∪ I', 1 ≤ i ∧ i ≤ K := fun i hi =>
    (Finset.mem_union.1 hi).elim (fun h1 => (mem_levL.1 h1).1) fun h1 => (mem_levL.1 h1).1
  have hJ : ∀ j ∈ J ∪ J', 1 ≤ j ∧ j ≤ H := fun i hi =>
    (Finset.mem_union.1 hi).elim (fun h1 => (mem_levR.1 h1).1) fun h1 => (mem_levR.1 h1).1
  have hmix : ∀ i ≤ K, ∀ j ≤ H, i + j ≠ 0 → f i j ≠ 0 → (i ∈ I ∨ j ∈ J) ∧ (i ∈ I' ∨ j ∈ J') :=
    fun i hi j hj hij hf => ⟨hS.mix i hi j hj hij (h.div i hi j hj hij hf),
      hS'.mix i hi j hj hij (h'.div i hi j hj hij hf)⟩
  have h1 := h.card_le_digits hp.pos hq.pos hI
    (J := J ∩ J') (fun j hj => hJ j (Finset.mem_union_left _ (Finset.mem_inter.1 hj).1))
    fun i hi j hj hij hf => by
      have := hmix i hi j hj hij hf
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
  have h2 := h.card_le_digits hp.pos hq.pos
    (I := I ∩ I') (fun j hj => hI j (Finset.mem_union_left _ (Finset.mem_inter.1 hj).1)) hJ
    fun i hi j hj hij hf => by
      have := hmix i hi j hj hij hf
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
  have hIc := Finset.card_union_add_card_inter I I'
  have hJc := Finset.card_union_add_card_inter J J'
  have hprod : p ^ (I ∪ I').card * q ^ (J ∩ J').card * (p ^ (I ∩ I').card * q ^ (J ∪ J').card) =
      S.card * S.card := by
    calc _ = p ^ ((I ∪ I').card + (I ∩ I').card) * q ^ ((J ∪ J').card + (J ∩ J').card) := by ring
      _ = _ := by
        rw [hIc, hJc, ← ha, ← hb, hS.t1]
        ring
  have hpos : 0 < S.card := by
    rw [hS.t1]
    exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have h3 : p ^ (I ∪ I').card * q ^ (J ∩ J').card = S.card := by
    refine le_antisymm ?_ h1
    by_contra hcon
    rw [not_le] at hcon
    exact absurd hprod (Nat.mul_lt_mul_of_lt_of_le hcon h2 (hpos.trans_le h2)).ne'
  obtain ⟨h4, h5⟩ := pow_mul_pow_inj hp hq hpq (h3.trans hS.t1)
  have h6 : I = I ∪ I' := Finset.eq_of_subset_of_card_le Finset.subset_union_left h4.le
  have h7 : I' = I ∪ I' := Finset.eq_of_subset_of_card_le Finset.subset_union_right
    (h4.le.trans ha.le)
  have h8 : J ∩ J' = J := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h5.ge
  have h9 : J ∩ J' = J' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (hb.ge.trans h5.ge)
  exact ⟨h6.trans h7.symm, h8.symm.trans h9⟩

end TilingCanons.TwoPrime
