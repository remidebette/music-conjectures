module

public import MusicConjectures.Chords.PairCounts

/-!
# The numbers of walks, computed all at once

For four notes, the nerve determines a chord with no period when no exchange of two notes keeps the
numbers of walks between notes (`pairRigid_of_swaps`, with `PairCounts`).

Lean's kernel computes these numbers for all the intervals at once: the numbers of walks of `m`
steps are the digits, in a large base `X`, of the `m`-th power of one number modulo `X ^ n - 1`
(`walks_eq_digit`). `noSwap` is the test on these digits (`pairRigid_of_noSwap`).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-! ### The numbers of walks as digits -/

omit [NeZero n] in
/-- The number of degrees shared by the chords `0` and `d`, counted on pairs of notes. -/
theorem sum_share_indicator (A : Finset (ZMod n)) (d : ZMod n) :
    share A 0 d = ∑ a ∈ A, ∑ b ∈ A, if b - a = d then 1 else 0 := by
  have : share A 0 d = (A.filter fun a => a + d ∈ A).card := by
    unfold share
    refine (card_bij (fun a _ => 0 - a) (fun a ha => ?_) (fun a _ b _ hab => ?_)
      (fun v hv => ?_)).symm
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
      exact mem_inter.mpr ⟨mem_image_of_mem _ h₁, mem_image.mpr ⟨a + d, h₂, by ring⟩⟩
    · exact sub_right_injective hab
    · obtain ⟨h₁, h₂⟩ := mem_inter.mp hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h₁
      obtain ⟨b, hb, hbe⟩ := mem_image.mp h₂
      refine ⟨a, mem_filter.mpr ⟨ha, ?_⟩, rfl⟩
      have : a + d = b := by linear_combination hbe
      rwa [this]
  rw [this, card_filter]
  refine sum_congr rfl fun a _ => ?_
  have e1 : ∀ b, (b - a = d) ↔ (a + d = b) := fun b =>
    ⟨fun h => by rw [← h]; ring, fun h => by rw [← h]; ring⟩
  simp only [e1, sum_ite_eq]

/-- The numbers of shared degrees, summed against a map that turns sums into products. -/
theorem sum_share_mul {R : Type*} [CommSemiring R] (A : Finset (ZMod n)) (χ : ZMod n → R)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) :
    ∑ d, (share A 0 d : R) * χ d = (∑ a ∈ A, χ a) * ∑ a ∈ A, χ (-a) := by
  have h := sum_share_indicator A
  calc ∑ d, (share A 0 d : R) * χ d
      = ∑ d, ∑ a ∈ A, ∑ b ∈ A, if b - a = d then χ d else 0 := by
        refine sum_congr rfl fun d _ => ?_
        rw [h d]; push_cast
        rw [sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
    _ = ∑ a ∈ A, ∑ b ∈ A, χ (b - a) := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        simp
    _ = _ := by
        rw [sum_mul_sum, sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
        rw [sub_eq_add_neg, hχ]

/-- The numbers of walks of `m` steps, summed against a map that turns sums into products. -/
theorem sum_walks_mul {R : Type*} [CommSemiring R] (A : Finset (ZMod n)) (χ : ZMod n → R)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (h0 : χ 0 = 1) (m : ℕ) :
    ∑ d, (walks A m 0 d : R) * χ d = ((∑ a ∈ A, χ a) * ∑ a ∈ A, χ (-a)) ^ m := by
  induction m with
  | zero => simp [walks, h0]
  | succ m ih =>
    rw [pow_succ, ← ih, ← sum_share_mul A χ hχ, sum_mul_sum]
    simp only [walks]
    push_cast
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight z)]
    refine sum_congr rfl fun d _ => ?_
    have : share A z (d + z) = share A 0 d := by
      have := share_add A 0 d z
      rwa [zero_add] at this
    rw [Equiv.coe_addRight, this, hχ]
    ring

/-- The digits of a number written in base `X`. -/
theorem digit_of_sum (X : ℕ) (hX : 0 < X) : ∀ (N : ℕ) (f : ℕ → ℕ), (∀ i, f i < X) →
    ∀ j < N, (∑ i ∈ range N, f i * X ^ i) / X ^ j % X = f j
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | N + 1, f, hf, j, hj => by
    have h : ∑ i ∈ range (N + 1), f i * X ^ i
        = f 0 + X * ∑ i ∈ range N, f (i + 1) * X ^ i := by
      rw [sum_range_succ', mul_sum, add_comm, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [h]
    cases j with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hX,
        Nat.div_eq_of_lt (hf 0), zero_add]
      exact digit_of_sum X hX N (fun i => f (i + 1)) (fun i => hf _) j (by omega)

/-- The number whose powers modulo `X ^ n - 1` hold the numbers of walks. -/
def walkCode (A : Finset (ZMod n)) (X : ℕ) : ℕ :=
  (∑ a ∈ A, X ^ a.val) * ∑ a ∈ A, X ^ (-a).val

/-- The number of walks of `m` steps over the interval `d` is a digit of the `m`-th power of
`walkCode A X` modulo `X ^ n - 1`. -/
theorem walks_eq_digit (A : Finset (ZMod n)) (X m : ℕ) (hn : 2 ≤ n)
    (hX : (A.card * A.card) ^ m < X) (d : ZMod n) :
    walks A m 0 d = walkCode A X ^ m % (X ^ n - 1) / X ^ d.val % X := by
  have hX0 : 0 < X := by omega
  have total : ∑ d, walks A m 0 d = (A.card * A.card) ^ m := by
    have := sum_walks_mul (R := ℕ) A (fun _ => 1) (fun _ _ => rfl) rfl m
    simpa using this
  have hlt : ∀ d, walks A m 0 d < X := fun d =>
    lt_of_le_of_lt (total ▸ single_le_sum (f := fun d => walks A m 0 d)
      (fun _ _ => Nat.zero_le _) (mem_univ d)) hX
  have hXn : 1 < X ^ n ∨ X = 1 := by
    rcases Nat.lt_or_ge 1 X with h | h
    · exact Or.inl (Nat.one_lt_pow (NeZero.ne n) h)
    · exact Or.inr (by omega)
  rcases hXn with hXn | rfl
  swap
  · rw [Nat.mod_one]; exact Nat.lt_one_iff.mp (hlt d)
  have hX1 : 1 < X := by
    by_contra h
    have : X = 1 := by omega
    rw [this, one_pow] at hXn
    exact lt_irrefl _ hXn
  set M := X ^ n - 1 with hM
  -- the sum of the digits against the powers of `X`, as a number
  set S := ∑ d : ZMod n, walks A m 0 d * X ^ d.val with hS
  have hpow : ((X : ZMod M)) ^ n = 1 := by
    have : ((X ^ n - 1 + 1 : ℕ) : ZMod M) = 1 := by
      rw [← hM, Nat.cast_add, ZMod.natCast_self]; simp
    rw [Nat.sub_add_cancel hXn.le] at this
    simpa using this
  have hmod : (S : ZMod M) = ((walkCode A X ^ m : ℕ) : ZMod M) := by
    have := sum_walks_mul (R := ZMod M) A (fun d => (X : ZMod M) ^ d.val)
      (fun a b => by rw [ZMod.val_add, ← pow_add]; exact (pow_eq_pow_mod _ hpow).symm) (by simp) m
    rw [hS, walkCode]
    push_cast
    exact this
  have hSlt : S < M := by
    have h1 : S ≤ ∑ d : ZMod n, walks A m 0 d * X ^ (n - 1) := by
      refine sum_le_sum fun d _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX0 ?_)
      have := ZMod.val_lt d
      omega
    rw [← sum_mul, total] at h1
    have h2 : (A.card * A.card) ^ m * X ^ (n - 1) ≤ (X - 1) * X ^ (n - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : X * X ^ (n - 1) = X ^ n := by
      rw [← pow_succ']; congr 1; omega
    have h4 : 1 < X ^ (n - 1) := Nat.one_lt_pow (by omega) hX1
    rw [Nat.sub_mul, one_mul, h3] at h2
    omega
  have hSeq : walkCode A X ^ m % M = S := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod
    rw [← Nat.mod_eq_of_lt hSlt]
    exact this.symm
  rw [hSeq]
  have hrange : S = ∑ i ∈ range n, walks A m 0 (i : ZMod n) * X ^ i := by
    rw [hS]
    refine sum_bij' (fun d _ => d.val) (fun i _ => (i : ZMod n)) ?_ ?_ ?_ ?_ ?_
    · exact fun d _ => mem_range.mpr (ZMod.val_lt d)
    · exact fun i _ => mem_univ _
    · exact fun d _ => ZMod.natCast_zmod_val d
    · exact fun i hi => ZMod.val_cast_of_lt (mem_range.mp hi)
    · exact fun d _ => by rw [ZMod.natCast_zmod_val]
  rw [hrange, digit_of_sum X hX0 n _ (fun i => hlt _) d.val (ZMod.val_lt d),
    ZMod.natCast_zmod_val]

/-! ### Four notes -/

/-- For four notes it is enough that no exchange of two notes keeps the numbers of walks from these
two notes to each of the others. -/
theorem pairRigid_of_swaps {A : Finset (ZMod n)} (hA : A.card = 4)
    (h : ∀ i ∈ A, ∀ l ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ l → i ≠ j → i ≠ k → l ≠ j → l ≠ k → j ≠ k →
      (∀ m, walks A m 0 (i - j) = walks A m 0 (i - k)) →
        ¬ ∀ m, walks A m 0 (l - j) = walks A m 0 (l - k)) : PairRigid A := by
  rintro f hf hinj hw ⟨i, hi, hfi⟩ j hj
  by_contra hjk
  have hij : i ≠ j := fun hij => hjk (hij ▸ hfi)
  set k := f j with hk
  have hkA : k ∈ A := hf j hj
  have hik : i ≠ k := fun hik => hij (hinj (mem_coe.mpr hi) (mem_coe.mpr hj) (by rw [hfi, ← hk, hik]))
  have hjk' : j ≠ k := fun h => hjk h.symm
  -- the fourth note
  have hc : (A \ {i, j, k}).card = 1 := by
    rw [card_sdiff_of_subset (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption), hA,
      card_eq_three.mpr ⟨i, j, k, hij, hik, hjk', rfl⟩]
  obtain ⟨l, hl⟩ := card_eq_one.mp hc
  have hlm : l ∈ A \ {i, j, k} := hl ▸ mem_singleton_self l
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hlm
  obtain ⟨hlA, hli, hlj, hlk⟩ := hlm
  have cases : ∀ x ∈ A, x = i ∨ x = j ∨ x = k ∨ x = l := by
    intro x hx
    by_cases hx' : x ∈ ({i, j, k} : Finset (ZMod n))
    · simp only [mem_insert, mem_singleton] at hx'; tauto
    · have : x ∈ A \ {i, j, k} := mem_sdiff.mpr ⟨hx, hx'⟩
      rw [hl, mem_singleton] at this; tauto
  have fne : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x ≠ f y := fun x hx y hy hxy hf' =>
    hxy (hinj (mem_coe.mpr hx) (mem_coe.mpr hy) hf')
  have swap : ∀ m x y, walks A m 0 (x - y) = walks A m 0 (y - x) := fun m x y => by
    rw [← walks_neg A m (x - y), neg_sub]
  have h₁ : ∀ m, walks A m 0 (i - j) = walks A m 0 (i - k) := fun m => by
    rw [← hw i hi j hj m, hfi]
  refine h i hi l hlA j hj k hkA (Ne.symm hli) hij hik hlj hlk hjk' h₁ fun m => ?_
  have hfk_i : f k ≠ i := fun h' => fne k hkA i hi hik.symm (h'.trans hfi.symm)
  have hfk_k : f k ≠ k := fun h' => fne k hkA j hj hjk'.symm (h'.trans hk)
  have hfl_i : f l ≠ i := fun h' => fne l hlA i hi hli (h'.trans hfi.symm)
  have hfl_k : f l ≠ k := fun h' => fne l hlA j hj hlj (h'.trans hk)
  have hflk : f l ≠ f k := fne l hlA k hkA hlk
  rcases cases (f k) (hf k hkA) with h' | h' | h' | h'
  · exact absurd h' hfk_i
  · -- the two notes are exchanged
    have hl' : f l = l := by
      rcases cases (f l) (hf l hlA) with h'' | h'' | h'' | h''
      · exact absurd h'' hfl_i
      · exact absurd (h''.trans h'.symm) hflk
      · exact absurd h'' hfl_k
      · exact h''
    rw [← hw l hlA j hj m, hl']
  · exact absurd h' hfk_k
  · -- the three notes turn
    have hl' : f l = j := by
      rcases cases (f l) (hf l hlA) with h'' | h'' | h'' | h''
      · exact absurd h'' hfl_i
      · exact h''
      · exact absurd h'' hfl_k
      · exact absurd (h''.trans h'.symm) hflk
    rw [← hw l hlA j hj m, hl', ← hw j hj k hkA m, h', swap m k l]

/-- Whether two intervals have different numbers of walks, for one of the powers in `L`. -/
def differ (X : ℕ) (L : List ℕ) (d d' : ℕ) : Bool :=
  L.any fun r => r / X ^ d % X != r / X ^ d' % X

/-- Whether none of the six exchanges of two notes among `p`, `q`, `r`, `t` keeps the numbers of
walks listed in `L`. -/
def noSwap (X : ℕ) (L : List ℕ) (p q r t : ZMod n) : Bool :=
  (differ X L (p - r).val (p - t).val || differ X L (q - r).val (q - t).val) &&
  (differ X L (p - q).val (p - t).val || differ X L (r - q).val (r - t).val) &&
  (differ X L (p - q).val (p - r).val || differ X L (t - q).val (t - r).val) &&
  (differ X L (q - p).val (q - t).val || differ X L (r - p).val (r - t).val) &&
  (differ X L (q - p).val (q - r).val || differ X L (t - p).val (t - r).val) &&
  (differ X L (r - p).val (r - q).val || differ X L (t - p).val (t - q).val)

/-- The numbers that hold the walks of one to `K` steps in the cover of `A`. -/
def walkCodes (A : Finset (ZMod n)) (X K : ℕ) : List ℕ :=
  (List.range K).map fun m => walkCode A X ^ (m + 1) % (X ^ n - 1)

/-- The computation shows that a chord of four notes is determined by its nerve. -/
theorem pairRigid_of_noSwap (hn : 2 ≤ n) (X K : ℕ) (hX : 16 ^ K < X) {p q r t : ZMod n}
    (hc : ({p, q, r, t} : Finset (ZMod n)).card = 4)
    (h : noSwap X (walkCodes {p, q, r, t} X K) p q r t = true) :
    PairRigid ({p, q, r, t} : Finset (ZMod n)) := by
  set A : Finset (ZMod n) := {p, q, r, t} with hA
  have key : ∀ d d' : ZMod n, (∀ m, walks A m 0 d = walks A m 0 d') →
      differ X (walkCodes A X K) d.val d'.val = false := by
    intro d d' hd
    rw [differ, List.any_eq_false]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    have hm' : m + 1 ≤ K := List.mem_range.mp hm
    have hX' : (A.card * A.card) ^ (m + 1) < X := by
      rw [hc]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hm') hX
    rw [← walks_eq_digit A X (m + 1) hn hX' d, ← walks_eq_digit A X (m + 1) hn hX' d', hd (m + 1)]
    simp
  refine pairRigid_of_swaps hc ?_
  intro i hi l hl j hj k hk hil hij hik hlj hlk hjk h₁ h₂
  have k₁ := key _ _ h₁
  have k₂ := key _ _ h₂
  have k₃ := key _ _ fun m => (h₁ m).symm
  have k₄ := key _ _ fun m => (h₂ m).symm
  simp only [noSwap, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨c₁, c₂⟩, c₃⟩, c₄⟩, c₅⟩, c₆⟩ := h
  rw [hA] at hi hl hj hk
  simp only [mem_insert, mem_singleton] at hi hl hj hk
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl <;>
    first
    | exact hil rfl
    | (rcases hj with rfl | rfl | rfl | rfl <;>
        first
        | exact hij rfl
        | exact hlj rfl
        | (rcases hk with rfl | rfl | rfl | rfl <;>
            first
            | exact hik rfl
            | exact hlk rfl
            | exact hjk rfl
            | simp_all))

end OrbitCover
