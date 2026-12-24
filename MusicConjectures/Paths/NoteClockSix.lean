module

public import MusicConjectures.Paths.SmallLayers

/-!
# Six neighbours on any note clock: what two published theorems leave

Take three steps `a`, `b`, `c` on a note clock of `n` notes, with six different neighbours `±a`,
`±b`, `±c`, that together reach every note. **`isHamiltonDecomposableInto_of_not_westlund`**: the
note graph splits into three Hamilton cycles, unless one of these holds.

* `h2` fails: one step reaches every second note (index 2) and the two others together reach every
  note. This is E. E. Westlund, Discrete Math. 312 (2012) 3228–3235, Main result p. 3229.
* `h4` fails: the notes that one step reaches have index `d ≥ 4` (they are one note in `d`), and
  twice each of the two others is not among them. This is E. E. Westlund, Discrete Math. 331 (2014)
  117–132, Theorem 3.4 (1) p. 119. The proofs there are for an even number of notes (Remark 5.14);
  for an odd number, see M. Dean, J. Combin. Des. 15 (2007) 91–97.

`IndexTwoNoteClock.lean` proves the first case, and `OddNoteClock.lean` the second for an odd number
of notes. These theorems are cited, not proved in this file. Together with them, this file gives
three Hamilton cycles for every connected circulant graph with six neighbours, a case of Alspach's
conjecture (Research problem 59, Discrete Math. 50 (1984) 115). D. Bryant and M. Dean, J. Combin.
Theory Ser. B 114 (2015) 237–246, p. 2, report a computation for graphs of up to 31 vertices. The
preprint of Q. Peng and P. Wu (December 2026) claims the wider statement, for every finite
commutative group; it is not refereed and we know of no confirmation. Nothing here uses it.

The proof counts common factors. Two of the steps have a common factor `x` with `n`, and the third
makes `d` closed tours alone. When neither case above applies, some choice of the two has `x ≥ 3`
and `d ≤ 4` (`exists_few_tours`): either `d ≤ x`, or there are 3 layers and 4 tours.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph

/-- **Three layers or more and four tours at most.** Steps `a` and `b` have the common factor
`x ≥ 3` with `n`, and `c` alone makes at most 4 tours: three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_few_tours {n a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hb : 2 * b < n) (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1)
    (hx : 3 ≤ Nat.gcd (Nat.gcd a b) n) (hd : Nat.gcd c n ≤ 4) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(c : ZMod n), (a : ZMod n), (b : ZMod n)}) 3 := by
  obtain ⟨x, hxe⟩ : ∃ x, x = Nat.gcd (Nat.gcd a b) n := ⟨_, rfl⟩
  have xa : x ∣ a := hxe ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have xb : x ∣ b := hxe ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have xn : x ∣ n := hxe ▸ Nat.gcd_dvd_right _ _
  rw [← hxe] at hx
  have hcx : Nat.gcd c x = 1 := by
    refine Nat.dvd_one.1 (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ ?_))
    exacts [(Nat.gcd_dvd_right _ _).trans xa, (Nat.gcd_dvd_right _ _).trans xb,
      Nat.gcd_dvd_left _ _, (Nat.gcd_dvd_right _ _).trans xn]
  obtain ⟨p, rfl⟩ := xa
  obtain ⟨q, rfl⟩ := xb
  obtain ⟨N, rfl⟩ := xn
  have x0 : 0 < x := by omega
  have hp : 0 < p := Nat.pos_of_mul_pos_left ha
  have hpq : p < q := Nat.lt_of_mul_lt_mul_left hab
  have hq : 2 * q < N := Nat.lt_of_mul_lt_mul_left (a := x) (by rwa [Nat.mul_left_comm])
  have hpqN : Nat.gcd (Nat.gcd p q) N = 1 := by
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at hxe
    exact Nat.eq_of_mul_eq_mul_left x0 (by omega)
  have hcN : Nat.gcd c (x * N) = Nat.gcd c N :=
    Nat.Coprime.gcd_mul_left_cancel_right N (Nat.Coprime.symm hcx)
  rw [hcN] at hd
  rcases Nat.lt_or_ge x (Nat.gcd c N) with h | h
  · -- three layers and four tours
    obtain rfl : x = 3 := by omega
    have h4 : Nat.gcd c N = 4 := by omega
    rcases Nat.lt_or_ge N 17 with h17 | h17
    · exact isHamiltonDecomposableInto_clock_small hx (by omega) hcx hp hpq hq hpqN (by omega)
        (by omega)
    · have h4N : 4 ∣ N := h4 ▸ Nat.gcd_dvd_right c N
      by_cases ho : Odd p ∧ Odd q
      · exact isHamiltonDecomposableInto_clock_wrap hx (by decide) h17 hcx hp hpq hq hpqN ho.1
          ho.2 (h4 ▸ by decide) (by omega)
      · refine isHamiltonDecomposableInto_clock_double hx hcx hp hpq hq hpqN (Or.inl h17)
          (by omega) (Or.inr ⟨h4 ▸ by decide, by omega, by omega, ?_⟩)
        simp only [← Nat.not_odd_iff_even]
        tauto
  · exact isHamiltonDecomposableInto_clock_le hx hcx hp hpq hq hpqN h

/-- The counting. `d₁`, `d₂`, `d₃` are the numbers of tours of the three steps, `x₁`, `x₂`, `x₃` the
common factors of the two others: if every `d` is small or divides twice an `x`, and no `d` is 2
with `x = 1`, then some `x` is 3 or more with `d` at most 4. -/
theorem exists_few_tours {d₁ d₂ d₃ x₁ x₂ x₃ : ℕ} (g₁ : Nat.gcd d₂ d₃ = x₁)
    (g₂ : Nat.gcd d₁ d₃ = x₂) (g₃ : Nat.gcd d₁ d₂ = x₃) (c₁ : Nat.Coprime x₂ x₃)
    (c₂ : Nat.Coprime x₁ x₃) (c₃ : Nat.Coprime x₁ x₂)
    (p₁ : 2 ≤ d₁) (p₂ : 2 ≤ d₂) (p₃ : 2 ≤ d₃)
    (h₁ : d₁ ≤ 3 ∨ d₁ ∣ 2 * x₂ ∨ d₁ ∣ 2 * x₃) (h₂ : d₂ ≤ 3 ∨ d₂ ∣ 2 * x₁ ∨ d₂ ∣ 2 * x₃)
    (h₃ : d₃ ≤ 3 ∨ d₃ ∣ 2 * x₁ ∨ d₃ ∣ 2 * x₂)
    (w₁ : ¬ (d₁ = 2 ∧ x₁ = 1)) (w₂ : ¬ (d₂ = 2 ∧ x₂ = 1)) (w₃ : ¬ (d₃ = 2 ∧ x₃ = 1)) :
    (3 ≤ x₁ ∧ d₁ ≤ 4) ∨ (3 ≤ x₂ ∧ d₂ ≤ 4) ∨ (3 ≤ x₃ ∧ d₃ ≤ 4) := by
  have x1 : 0 < x₁ := g₁ ▸ Nat.gcd_pos_of_pos_left _ (by omega)
  have x2 : 0 < x₂ := g₂ ▸ Nat.gcd_pos_of_pos_left _ (by omega)
  have x3 : 0 < x₃ := g₃ ▸ Nat.gcd_pos_of_pos_left _ (by omega)
  -- the two common factors divide each number of tours, and so does their product
  have e₁ : x₂ * x₃ ≤ d₁ := Nat.le_of_dvd (by omega)
    (c₁.mul_dvd_of_dvd_of_dvd (g₂ ▸ Nat.gcd_dvd_left _ _) (g₃ ▸ Nat.gcd_dvd_left _ _))
  have e₂ : x₁ * x₃ ≤ d₂ := Nat.le_of_dvd (by omega)
    (c₂.mul_dvd_of_dvd_of_dvd (g₁ ▸ Nat.gcd_dvd_left _ _) (g₃ ▸ Nat.gcd_dvd_right _ _))
  have e₃ : x₁ * x₂ ≤ d₃ := Nat.le_of_dvd (by omega)
    (c₃.mul_dvd_of_dvd_of_dvd (g₁ ▸ Nat.gcd_dvd_right _ _) (g₂ ▸ Nat.gcd_dvd_right _ _))
  have le : ∀ {d x y : ℕ}, 0 < x → 0 < y → d ≤ 3 ∨ d ∣ 2 * x ∨ d ∣ 2 * y →
      d ≤ 3 ∨ d ≤ 2 * x ∨ d ≤ 2 * y := fun hx hy h =>
    h.imp_right (Or.imp (Nat.le_of_dvd (by omega)) (Nat.le_of_dvd (by omega)))
  have h₁ := le x2 x3 h₁
  have h₂ := le x1 x3 h₂
  have h₃ := le x1 x2 h₃
  -- two of the common factors cannot both be 3 or more
  have two : ∀ {d x y : ℕ}, x * y ≤ d → d ≤ 3 ∨ d ≤ 2 * x ∨ d ≤ 2 * y → x ≤ 2 ∨ y ≤ 2 := by
    intro d x y h h'
    by_contra! hc
    obtain ⟨hx, hy⟩ := hc
    have k1 := Nat.mul_le_mul_left x hy
    have k2 := Nat.mul_le_mul_right y hx
    omega
  have t₁ := two e₁ h₁
  have t₂ := two e₂ h₂
  have t₃ := two e₃ h₃
  by_cases a₁ : 3 ≤ x₁
  · by_contra! hc
    have := hc.1 a₁
    omega
  by_cases a₂ : 3 ≤ x₂
  · by_contra! hc
    have := hc.2.1 a₂
    omega
  by_cases a₃ : 3 ≤ x₃
  · by_contra! hc
    have := hc.2.2 a₃
    omega
  -- all common factors are 1 or 2: a few numbers are left
  exfalso
  have b₁ : d₁ ≤ 4 := by omega
  have b₂ : d₂ ≤ 4 := by omega
  have b₃ : d₃ ≤ 4 := by omega
  clear le two e₁ e₂ e₃ h₁ h₂ h₃ t₁ t₂ t₃ x1 x2 x3
  subst g₁ g₂ g₃
  interval_cases d₁ <;> interval_cases d₂ <;> interval_cases d₃ <;>
    simp_all +decide

open ColourSwitch in
/-- One of the three steps goes all round: M. Dean's theorem (2006), with steps below half of
`n`. -/
theorem isHamiltonDecomposableInto_of_coprime {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ha' : 2 * a < n) (hb' : 2 * b < n) (hc' : 2 * c < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (h : Nat.gcd a n = 1 ∨ Nat.gcd b n = 1 ∨ Nat.gcd c n = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(a : ZMod n), (b : ZMod n), (c : ZMod n)}) 3 := by
  have : NeZero n := ⟨by omega⟩
  have st : ∀ {r t : ℕ}, 0 < r → 0 < t → 2 * r < n → 2 * t < n → r ≠ t →
      Steps (r : ZMod n) (t : ZMod n) := by
    intro r t h1 h2 h3 h4 h5
    rcases Nat.lt_or_gt_of_ne h5 with h | h
    exacts [steps_natCast h1 h h4, (steps_natCast h2 h h3).symm]
  have sa := st ha hb ha' hb' hab
  have sb := st ha hc ha' hc' hac
  have sc := st hb hc hb' hc' hbc
  rcases h with h | h | h
  · exact isHamiltonDecomposableInto_of_generator (zmultiples_natCast_eq_top h) sc sa.ne sb.ne
      sa.ne_neg sb.ne_neg
  · rw [Set.insert_comm]
    exact isHamiltonDecomposableInto_of_generator (zmultiples_natCast_eq_top h) sb sa.symm.ne
      sc.ne sa.symm.ne_neg sc.ne_neg
  · rw [Set.pair_comm (b : ZMod n), Set.insert_comm]
    exact isHamiltonDecomposableInto_of_generator (zmultiples_natCast_eq_top h) sa sb.symm.ne
      sc.symm.ne sb.symm.ne_neg sc.symm.ne_neg

/-- **Six neighbours on a note clock, but for two published theorems.** Three steps `a`, `b`, `c`
below half of `n`, all different, that together reach every note. The note graph splits into three
Hamilton cycles if no step makes 2 tours while the two others reach every note (`h2`; else see
Westlund 2012), and no step makes `d ≥ 4` tours with `d` dividing neither `2 r` nor `2 t`, for `r`
and `t` the two others (`h4`; else see Westlund 2014, Theorem 3.4). -/
theorem isHamiltonDecomposableInto_of_not_westlund {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ha' : 2 * a < n) (hb' : 2 * b < n) (hc' : 2 * c < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1)
    (h2 : ∀ s r t, (s, r, t) ∈ [(a, b, c), (b, a, c), (c, a, b)] →
      ¬ (Nat.gcd s n = 2 ∧ Nat.gcd (Nat.gcd r t) n = 1))
    (h4 : ∀ s r t, (s, r, t) ∈ [(a, b, c), (b, a, c), (c, a, b)] →
      ¬ (4 ≤ Nat.gcd s n ∧ ¬ Nat.gcd s n ∣ 2 * r ∧ ¬ Nat.gcd s n ∣ 2 * t)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(a : ZMod n), (b : ZMod n), (c : ZMod n)}) 3 := by
  have hn : 0 < n := by omega
  -- one choice of the step that goes from layer to layer
  have few : ∀ {r t s : ℕ}, 0 < r → 0 < t → r ≠ t → 2 * r < n → 2 * t < n →
      Nat.gcd (Nat.gcd r t) (Nat.gcd s n) = 1 → 3 ≤ Nat.gcd (Nat.gcd r t) n → Nat.gcd s n ≤ 4 →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
    intro r t s hr ht hrt hr' ht' h hx hd
    rcases Nat.lt_or_gt_of_ne hrt with h' | h'
    · exact isHamiltonDecomposableInto_of_few_tours hr h' ht' h hx hd
    · rw [Set.pair_comm (r : ZMod n)]
      rw [Nat.gcd_comm r t] at h hx
      exact isHamiltonDecomposableInto_of_few_tours ht h' hr' h hx hd
  have ga : Nat.gcd (Nat.gcd b c) (Nat.gcd a n) = 1 := by
    rw [← hg]; simp only [Nat.gcd_comm, Nat.gcd_left_comm]
  have gb : Nat.gcd (Nat.gcd a c) (Nat.gcd b n) = 1 := by
    rw [← hg]; simp only [Nat.gcd_comm, Nat.gcd_left_comm]
  by_cases one : Nat.gcd a n = 1 ∨ Nat.gcd b n = 1 ∨ Nat.gcd c n = 1
  · exact isHamiltonDecomposableInto_of_coprime ha hb hc ha' hb' hc' hab hac hbc one
  push Not at one
  have two : ∀ s, Nat.gcd s n ≠ 1 → 2 ≤ Nat.gcd s n := fun s h => by
    have := Nat.gcd_pos_of_pos_right s hn; omega
  have xg : ∀ r t, Nat.gcd (Nat.gcd r n) (Nat.gcd t n) = Nat.gcd (Nat.gcd r t) n := fun r t =>
    Nat.dvd_antisymm
      (Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
      (Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _)) (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans
          (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)))
  -- a common factor of two of the common factors divides all three steps and `n`
  have cop : ∀ {x y : ℕ}, Nat.gcd x y ∣ a → Nat.gcd x y ∣ b → Nat.gcd x y ∣ c →
      Nat.gcd x y ∣ n → Nat.Coprime x y := fun h1 h2 h3 h4 =>
    Nat.dvd_one.1 (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd h1 h2) (Nat.dvd_gcd h3 h4))
  have l1 : ∀ r t, Nat.gcd (Nat.gcd r t) n ∣ r := fun r t =>
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have l2 : ∀ r t, Nat.gcd (Nat.gcd r t) n ∣ t := fun r t =>
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have L : ∀ x y, Nat.gcd x y ∣ x := Nat.gcd_dvd_left
  have R : ∀ x y, Nat.gcd x y ∣ y := Nat.gcd_dvd_right
  -- `h4` in terms of the common factors
  have dv : ∀ {s r : ℕ}, Nat.gcd s n ∣ 2 * r → Nat.gcd s n ∣ 2 * Nat.gcd (Nat.gcd s r) n :=
    fun {s r} h => by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (Nat.dvd_gcd ((L _ _).mul_left 2) h) ((R _ _).mul_left 2)
  have k4 : ∀ s r t, (s, r, t) ∈ [(a, b, c), (b, a, c), (c, a, b)] →
      Nat.gcd s n ≤ 3 ∨ Nat.gcd s n ∣ 2 * Nat.gcd (Nat.gcd s t) n ∨
        Nat.gcd s n ∣ 2 * Nat.gcd (Nat.gcd s r) n := fun s r t h => by
    have := h4 s r t h
    by_cases h' : Nat.gcd s n ≤ 3
    · exact Or.inl h'
    by_cases h5 : Nat.gcd s n ∣ 2 * r
    · exact Or.inr (Or.inr (dv h5))
    · exact Or.inr (Or.inl (dv (by by_contra h6; exact this ⟨by omega, h5, h6⟩)))
  have ka := k4 a b c (by simp)
  have kb := k4 b a c (by simp)
  have kc := k4 c a b (by simp)
  rw [Nat.gcd_comm b a] at kb
  rw [Nat.gcd_comm c a, Nat.gcd_comm c b] at kc
  have key := exists_few_tours (xg b c) (xg a c) (xg a b)
    (cop ((L _ _).trans (l1 _ _)) ((R _ _).trans (l2 _ _)) ((L _ _).trans (l2 _ _))
      ((L _ _).trans (R _ _)))
    (cop ((R _ _).trans (l1 _ _)) ((L _ _).trans (l1 _ _)) ((L _ _).trans (l2 _ _))
      ((L _ _).trans (R _ _)))
    (cop ((R _ _).trans (l1 _ _)) ((L _ _).trans (l1 _ _)) ((L _ _).trans (l2 _ _))
      ((L _ _).trans (R _ _)))
    (two a one.1) (two b one.2.1) (two c one.2.2) ka kb kc
    (h2 a b c (by simp)) (h2 b a c (by simp)) (h2 c a b (by simp))
  rcases key with ⟨hx, hd⟩ | ⟨hx, hd⟩ | ⟨hx, hd⟩
  · exact few hb hc hbc hb' hc' ga hx hd
  · rw [Set.insert_comm]
    exact few ha hc hac ha' hc' gb hx hd
  · rw [Set.pair_comm (b : ZMod n), Set.insert_comm]
    exact few ha hb hab ha' hb' hg hx hd

end LayerStages
