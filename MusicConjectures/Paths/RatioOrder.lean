module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Orders of `ℤ/p` whose steps are `± 1` and `± κ` in turn, for `κ = 5` and `κ = 7`

The good ratios of `notes/problems/gillibert-fair-traversal.md` ("Two levels whose steps are in a
good ratio"), beyond those with an order of `0, …, p - 1` as integers. The orders are those of
`scripts/fair_pq_two_levels.py`.

An order is given by a table, for all `p = P m + s` at once: a beginning `A`, a block `B` of `P`
integers moved by `0, e P, …, e P (m - 1)`, with `e = ± 1`, and an end `C`. Its steps are steps of
integers once `C` is moved by `e p`. `exists_order_of_table` reduces to finitely many checks on
fixed lists of integers that it works for every `m`.

That it goes through every residue is seen by counting. For `f` on `ℤ/p`, the sum of `f` over the
order and its sum over `ℤ/p` differ by a sum that telescopes along the blocks, so by a fixed
combination of values of `f` at fixed integers. The lists `U` and `V` record the telescoping: `B` is
`0, e, …, e (P - 1)` with the elements of `V` moved forwards by `e P` and those of `U` moved
backwards.

Ours (no source): the tables and the proofs.
-/

@[expose] public section

namespace RatioOrder

open List

/-- The steps of the list are `± a`, `± b`, `± a`, … in turn. -/
def Alt (a b : ℤ) : List ℤ → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => (y = x + a ∨ x = y + a) ∧ Alt b a (y :: l)

instance decidableAlt : ∀ (a b : ℤ) (l : List ℤ), Decidable (Alt a b l)
  | _, _, [] => isTrue trivial
  | _, _, [_] => isTrue trivial
  | a, b, x :: y :: l =>
    have := decidableAlt b a (y :: l)
    inferInstanceAs (Decidable ((y = x + a ∨ x = y + a) ∧ Alt b a (y :: l)))

/-- The list moved by `v`. -/
def sh (v : ℤ) (l : List ℤ) : List ℤ := l.map (· + v)

theorem alt_sh (v : ℤ) : ∀ (l : List ℤ) (a b : ℤ), Alt a b l → Alt a b (sh v l)
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: l, a, b, h =>
    ⟨by rcases h.1 with h1 | h1 <;> [left; right] <;> linarith, alt_sh v (y :: l) b a h.2⟩

/-- Two lists with alternating steps, glued at a common element `h`. -/
theorem alt_append {h : ℤ} {t : List ℤ} : ∀ (l : List ℤ) (a b : ℤ), Alt a b (l ++ [h]) →
    Alt (if l.length % 2 = 0 then a else b) (if l.length % 2 = 0 then b else a) (h :: t) →
      Alt a b (l ++ h :: t)
  | [], _, _, _, h2 => by simpa using h2
  | [x], a, b, h1, h2 => ⟨h1.1, by simpa using h2⟩
  | x :: y :: l, a, b, h1, h2 => by
    refine ⟨h1.1, alt_append (y :: l) b a h1.2 ?_⟩
    simp only [length_cons] at h2 ⊢
    rcases Nat.mod_two_eq_zero_or_one l.length with h3 | h3
    · simpa [show (l.length + 1) % 2 = 1 by omega, show (l.length + 1 + 1) % 2 = 0 by omega] using h2
    · simpa [show (l.length + 1) % 2 = 0 by omega, show (l.length + 1 + 1) % 2 = 1 by omega] using h2

theorem alt_getD : ∀ (l : List ℤ) (a b : ℤ), Alt a b l → ∀ k, k + 1 < l.length →
    (k % 2 = 0 → l.getD (k + 1) 0 = l.getD k 0 + a ∨ l.getD k 0 = l.getD (k + 1) 0 + a) ∧
      (k % 2 = 1 → l.getD (k + 1) 0 = l.getD k 0 + b ∨ l.getD k 0 = l.getD (k + 1) 0 + b)
  | [], _, _, _, k, hk => by simp at hk
  | [_], _, _, _, k, hk => by simp at hk
  | x :: y :: l, a, b, h, 0, _ => ⟨fun _ => by simpa using h.1, fun h1 => by omega⟩
  | x :: y :: l, a, b, h, k + 1, hk => by
    have h1 := alt_getD (y :: l) b a h.2 k (by simpa using hk)
    simp only [getD_cons_succ] at h1 ⊢
    exact ⟨fun h2 => h1.2 (by omega), fun h2 => h1.1 (by omega)⟩

/-- The blocks from the place `v` on, then the end `D`. -/
def tail (B D : List ℤ) (c : ℤ) : ℕ → ℤ → List ℤ
  | 0, v => sh v D
  | m + 1, v => sh v B ++ tail B D c m (v + c)

theorem length_tail (B D : List ℤ) (c : ℤ) : ∀ m v,
    (tail B D c m v).length = m * B.length + D.length
  | 0, v => by simp [tail, sh]
  | m + 1, v => by rw [tail, length_append, length_tail B D c m]; simp [sh]; ring

/-- The first element of a tail. -/
theorem tail_eq (b₀ d₀ : ℤ) (B D : List ℤ) (c v : ℤ) (m : ℕ) :
    ∃ t, tail (b₀ :: B) (d₀ :: D) c m v = ((if m = 0 then d₀ else b₀) + v) :: t := by
  cases m <;> simp [tail, sh]

theorem alt_tail {b₀ d₀ : ℤ} {B D : List ℤ} {c a b : ℤ} (hB : (b₀ :: B).length % 2 = 0)
    (h1 : Alt a b ((b₀ :: B) ++ [b₀ + c])) (h2 : Alt a b ((b₀ :: B) ++ [d₀ + c]))
    (h3 : Alt a b (d₀ :: D)) : ∀ m v, Alt a b (tail (b₀ :: B) (d₀ :: D) c m v)
  | 0, v => alt_sh v _ _ _ h3
  | m + 1, v => by
    have h4 := alt_tail hB h1 h2 h3 m (v + c)
    obtain ⟨t, ht⟩ := tail_eq b₀ d₀ B D c (v + c) m
    rw [tail]
    rw [ht] at h4 ⊢
    refine alt_append _ _ _ ?_ (by simpa only [sh, length_map, hB, ite_true] using h4)
    split_ifs
    · have := alt_sh v _ _ _ h2
      simpa only [sh, map_append, map_cons, map_nil, add_assoc, add_comm c v] using this
    · have := alt_sh v _ _ _ h1
      simpa only [sh, map_append, map_cons, map_nil, add_assoc, add_comm c v] using this

/-- The sum of `f` over a list. -/
def tot (f : ℤ → ℤ) (l : List ℤ) : ℤ := (l.map f).sum

theorem tot_append (f : ℤ → ℤ) (l l' : List ℤ) : tot f (l ++ l') = tot f l + tot f l' := by
  simp [tot]

theorem tot_perm (f : ℤ → ℤ) {l l' : List ℤ} (h : l.Perm l') : tot f l = tot f l' :=
  (h.map f).sum_eq

theorem tot_sh (f : ℤ → ℤ) (v : ℤ) (l : List ℤ) : tot f (sh v l) = tot (fun x => f (x + v)) l := by
  simp [tot, sh, Function.comp_def]

theorem tot_range (f : ℤ → ℤ) (g : ℕ → ℤ) (n : ℕ) :
    tot f ((range n).map g) = ∑ i ∈ Finset.range n, f (g i) := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [List.range_succ, map_append, tot_append, ih, Finset.sum_range_succ]
    simp [tot]

/-- The sum over the blocks telescopes. -/
theorem tot_tail (f : ℤ → ℤ) {B D U V : List ℤ} {e : ℤ} {P : ℕ}
    (h : (B ++ V ++ sh (e * P) U).Perm ((range P).map (fun i : ℕ => e * i) ++ sh (e * P) V ++ U)) :
    ∀ (m : ℕ) (v : ℤ), tot f (tail B D (e * P) m v) + tot f (sh v V) + tot f (sh (v + e * P * m) U) =
      tot f (sh (v + e * P * m) D) + ∑ i ∈ Finset.range (P * m), f (v + e * i) +
        tot f (sh (v + e * P * m) V) + tot f (sh v U)
  | 0, v => by simp [tail]
  | m + 1, v => by
    have h1 := tot_tail f (D := D) h m (v + e * P)
    have h2 := tot_perm (fun x => f (x + v)) h
    simp only [tot_append, tot_sh, tot_range] at h2
    rw [tail, tot_append, Nat.mul_succ, Nat.add_comm (P * m) P, Finset.sum_range_add]
    simp only [tot_sh] at h1 ⊢
    have h3 : v + e * P * ((m + 1 : ℕ) : ℤ) = v + e * P + e * P * m := by push_cast; ring
    rw [h3]
    have h4 : ∀ i : ℕ, v + e * ((P + i : ℕ) : ℤ) = v + e * P + e * i := fun i => by push_cast; ring
    have h5 : ∀ x : ℤ, x + (v + e * P) = x + e * P + v := fun x => by ring
    have h6 : ∀ x : ℤ, e * x + v = v + e * x := fun x => by ring
    simp only [h4]
    simp only [h5] at h1
    simp only [h6] at h2
    linarith

/-- **An order from a table.** For `p = P m + s`: the list `A`, the blocks `B`, `B + e P`, …,
`B + e P (m - 1)`, then `C + e p`. The hypotheses are about fixed lists of integers, and the
conclusion holds for every `m`. -/
theorem exists_order_of_table {κ : ℤ} {p P s m : ℕ} (hp : p = P * m + s) (hp0 : 0 < p) {e : ℤ}
    (he : e = 1 ∨ e = -1) (A : List ℤ) (b₀ : ℤ) (B : List ℤ) (d₀ : ℤ) (C U V : List ℤ)
    (hP : (b₀ :: B).length = P) (hP2 : P % 2 = 0) (hs : A.length + (d₀ :: C).length = s)
    (h1 : (b₀ :: B ++ V ++ sh (e * P) U).Perm
      ((range P).map (fun i : ℕ => e * i) ++ sh (e * P) V ++ U))
    (h2 : (A ++ (d₀ :: C) ++ U ++ sh (-(e * s)) V).Perm
      ((range s).map (fun i : ℕ => e * (i - s)) ++ V ++ sh (-(e * s)) U))
    {a b : ℤ} (ha : a = if A.length % 2 = 0 then 1 else κ)
    (hb : b = if A.length % 2 = 0 then κ else 1)
    (h3 : Alt 1 κ (A ++ [b₀])) (h4 : Alt 1 κ (A ++ [d₀ + e * s]))
    (h5 : Alt a b ((b₀ :: B) ++ [b₀ + e * P])) (h6 : Alt a b ((b₀ :: B) ++ [d₀ + e * s + e * P]))
    (h7 : Alt a b (d₀ :: C)) :
    ∃ x : ℕ → ℤ, (∀ k < p, ∀ l < p, (x k : ZMod p) = x l → k = l) ∧
      (∀ k, k + 1 < p → k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k + 1 < p → k % 2 = 1 → x (k + 1) = x k + κ ∨ x k = x (k + 1) + κ := by
  have : NeZero p := ⟨hp0.ne'⟩
  obtain ⟨L, hL⟩ : ∃ L, L = A ++ tail (b₀ :: B) (sh (e * s) (d₀ :: C)) (e * P) m 0 := ⟨_, rfl⟩
  have hlen : L.length = p := by
    rw [hL, length_append, length_tail, hP, hp, ← hs]; simp [sh]; ring
  have hsh : sh (e * s) (d₀ :: C) = (d₀ + e * s) :: sh (e * s) C := rfl
  have halt : Alt 1 κ L := by
    have h8 := alt_tail (by rw [hP]; exact hP2) h5 h6 (hsh ▸ alt_sh (e * s) _ _ _ h7) m 0
    rw [← hsh] at h8
    obtain ⟨t, ht⟩ := tail_eq b₀ (d₀ + e * s) B (sh (e * s) C) (e * P) 0 m
    rw [← hsh] at ht
    rw [hL]
    rw [ht] at h8 ⊢
    refine alt_append _ _ _ ?_ (by rw [← ha, ← hb]; exact h8)
    rw [add_zero]
    split_ifs <;> assumption
  -- every residue is met
  have hall : ∀ y : ZMod p, y ∈ L.map (fun z : ℤ => (z : ZMod p)) := by
    intro y
    obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ, ∀ z, f z = if (z : ZMod p) = y then 1 else 0 := ⟨_, fun _ => rfl⟩
    have hper : ∀ z z' : ℤ, (z : ZMod p) = z' → f z = f z' := fun z z' h => by rw [hf, hf, h]
    have hpe : ((e * P * m : ℤ) : ZMod p) = ((-(e * s) : ℤ) : ZMod p) := by
      have h8 : ((P * m + s : ℕ) : ZMod p) = 0 := by rw [← hp, ZMod.natCast_self]
      push_cast at h8 ⊢
      linear_combination (e : ZMod p) * h8
    have h8 := tot_tail f (D := sh (e * s) (d₀ :: C)) h1 m 0
    have h9 := tot_perm f h2
    simp only [tot_append, tot_sh, tot_range, zero_add, add_zero] at h8 h9
    have h10 : ∀ x : ℤ, f (x + e * P * m) = f (x + -(e * s)) := fun x => hper _ _ (by
      rw [Int.cast_add, hpe, Int.cast_add])
    have h11 : ∀ x : ℤ, f (x + e * P * m + e * s) = f x := fun x => hper _ _ (by
      rw [Int.cast_add, Int.cast_add, hpe]; push_cast; ring)
    have h11' : ∀ x : ℤ, f (x + e * s + e * P * m) = f x := fun x => by
      rw [show x + e * s + e * P * m = x + e * P * m + e * s by ring, h11]
    simp only [h11'] at h8
    simp only [h10] at h8
    have h12 : ∑ i ∈ Finset.range s, f (e * ((i : ℤ) - s)) =
        ∑ i ∈ Finset.range s, f (e * ((P * m + i : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [← h11 (e * ((i : ℤ) - s))]
        congr 1; push_cast; ring
    have h13 : tot f L = ∑ i ∈ Finset.range p, f (e * i) := by
      rw [hL, tot_append, show Finset.range p = Finset.range (P * m + s) by rw [hp],
        Finset.sum_range_add, ← h12]
      linarith
    have h14 : 0 < ∑ i ∈ Finset.range p, f (e * i) := by
      refine Finset.sum_pos' (fun i _ => by rw [hf]; split_ifs <;> simp)
        ⟨(e * y : ZMod p).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
      rw [hf, ite_eq_left]
      · exact one_pos
      · push_cast
        rw [ZMod.natCast_zmod_val, ← mul_assoc]
        rcases he with rfl | rfl <;> simp
    by_contra hy
    rw [← h13] at h14
    refine h14.ne' ?_
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
    rw [hf, ite_eq_right]
    rintro rfl
    exact hy (mem_map.2 ⟨w, hw, rfl⟩)
  have hnd : (L.map (fun z : ℤ => (z : ZMod p))).Nodup := by
    refine Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 ?_)
    rw [Finset.eq_univ_iff_forall.2 fun y => Multiset.mem_toFinset.2 (Multiset.mem_coe.2 (hall y))]
    simp [hlen]
  refine ⟨fun k => L.getD k 0, fun k hk l hl h => ?_, fun k hk => (alt_getD L _ _ halt k (by omega)).1,
    fun k hk => (alt_getD L _ _ halt k (by omega)).2⟩
  rw [← hlen] at hk hl
  refine (hnd.getElem_inj_iff (hi := by simpa using hk) (hj := by simpa using hl)).1 ?_
  simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hl] using h

/-- **`5` is a good ratio**: an order of `ℤ/p` whose steps are `± 1` and `± 5` in turn, for every `p`
prime to `10` but `1` and `3`. -/
theorem exists_order_five {p : ℕ} (hp : 5 < p) (h2 : p % 2 = 1) (h5 : p % 5 ≠ 0) :
    ∃ x : ℕ → ℤ, (∀ k < p, ∀ l < p, (x k : ZMod p) = x l → k = l) ∧
      (∀ k, k + 1 < p → k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k + 1 < p → k % 2 = 1 → x (k + 1) = x k + 5 ∨ x k = x (k + 1) + 5 := by
  rcases (by omega : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9) with h | h | h | h
  · exact exists_order_of_table (P := 10) (s := 1) (m := (p - 1) / 10) (e := 1)
      (by omega) (by omega) (by decide) [] (1)
      [2, 7, 8, 3, 4, 9, 10, 5, 6]
      (0) []
      [] [0]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)
  · exact exists_order_of_table (P := 10) (s := 3) (m := (p - 3) / 10) (e := -1)
      (by omega) (by omega) (by decide) [1] (2)
      [-3, -4, -9, -10, -5, -6, -1, -2, -7]
      (5) [0]
      [2] [0]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)
  · exact exists_order_of_table (P := 10) (s := 7) (m := (p - 7) / 10) (e := 1)
      (by omega) (by omega) (by decide) [] (3)
      [4, 9, 10, 15, 16, 11, 12, 7, 8]
      (-4) [-3, 2, 1, 6, 5, 0]
      [] [0, 5, 6, 1, 2]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)
  · exact exists_order_of_table (P := 10) (s := 9) (m := (p - 9) / 10) (e := -1)
      (by omega) (by omega) (by decide) [3] (4)
      [-1, -2, -7, -8, -3, -4, -9, -10, -5]
      (13) [8, 7, 2, 1, 6, 5, 0]
      [4] [0]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)

/-- **`7` is a good ratio**: an order of `ℤ/p` whose steps are `± 1` and `± 7` in turn, for every `p`
prime to `14` but `1`, `3` and `9`. -/
theorem exists_order_seven {p : ℕ} (hp : 3 < p) (hp9 : p ≠ 9) (h2 : p % 2 = 1) (h7 : p % 7 ≠ 0) :
    ∃ x : ℕ → ℤ, (∀ k < p, ∀ l < p, (x k : ZMod p) = x l → k = l) ∧
      (∀ k, k + 1 < p → k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k + 1 < p → k % 2 = 1 → x (k + 1) = x k + 7 ∨ x k = x (k + 1) + 7 := by
  rcases (by omega : p = 5 ∨ p = 11 ∨ p ≠ 5 ∧ p ≠ 11) with h | h | h'
  · subst h
    refine ⟨fun k => ([0, 1, 8, 9, 2] : List ℤ).getD k 0, by decide +kernel, fun k hk => ?_,
      fun k hk => ?_⟩ <;>
    · have : k < 4 := by omega
      interval_cases k <;> decide
  · subst h
    refine ⟨fun k => ([0, -1, 6, 7, 14, 13, 20, 19, 26, 27, 34] : List ℤ).getD k 0,
      by decide +kernel, fun k hk => ?_, fun k hk => ?_⟩ <;>
    · have : k < 10 := by omega
      interval_cases k <;> decide
  rcases (by omega : p % 14 = 1 ∨ p % 14 = 3 ∨ p % 14 = 5 ∨ p % 14 = 9 ∨ p % 14 = 11 ∨
    p % 14 = 13) with h | h | h | h | h | h
  · exact exists_order_of_table (P := 14) (s := 1) (m := (p - 1) / 14) (e := 1)
      (by omega) (by omega) (by decide) [] (1)
      [2, 9, 10, 3, 4, 11, 12, 5, 6, 13, 14, 7, 8]
      (0) []
      [] [0]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)
  · exact exists_order_of_table (P := 14) (s := 17) (m := (p - 17) / 14) (e := 1)
      (by omega) (by omega) (by decide) [] (3)
      [4, 11, 12, 19, 20, 27, 28, 21, 22, 15, 16, 9, 10]
      (-14) [-13, -6, -5, 2, 1, 8, 7, 14, 13, 6, 5, -2, -1, -8, -7, 0]
      [] [5, 6, 13, 0, 14, 7, 8, 1, 2]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)
  · exact exists_order_of_table (P := 14) (s := 19) (m := (p - 19) / 14) (e := -1)
      (by omega) (by omega) (by decide) [1, 2, 9, 10, 3] (4)
      [-3, -4, -11, -12, -5, -6, -13, -14, -21, -22, -15, -16, -9]
      (23) [16, 15, 8, 7, 14, 13, 6, 5, -2, -1, -8, -7, 0]
      [4] [0, -7, -8, -1, -2]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)
  · exact exists_order_of_table (P := 14) (s := 9) (m := (p - 9) / 14) (e := -1)
      (by omega) (by omega) (by decide) [3] (4)
      [-3, -4, -11, -12, -5, -6, -13, -14, -21, -22, -15, -16, -9]
      (13) [6, 5, -2, -1, -8, -7, 0]
      [4] [0, -7, -8, -1, -2]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)
  · exact exists_order_of_table (P := 14) (s := 25) (m := (p - 25) / 14) (e := 1)
      (by omega) (by omega) (by decide) [1, 2, -5, -6, -13, -14, -7, -8, -1] (-2)
      [5, 6, 13, 14, 21, 22, 29, 30, 23, 24, 17, 18, 11]
      (-27) [-20, -19, -12, -11, -4, -3, 4, 3, 10, 9, 16, 15, 8, 7, 0]
      [-2] [0, 7, 8, 1, 15, 2, 16, 9, 10, 3, 4]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)
  · exact exists_order_of_table (P := 14) (s := 13) (m := (p - 13) / 14) (e := -1)
      (by omega) (by omega) (by decide) [5] (6)
      [-1, -2, -9, -10, -3, -4, -11, -12, -5, -6, -13, -14, -7]
      (19) [12, 11, 4, 3, 10, 9, 2, 1, 8, 7, 0]
      [6] [0]
      rfl rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide) (by decide) (by
        decide)
      (by decide) (by decide)

end RatioOrder
