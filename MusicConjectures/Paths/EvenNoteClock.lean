module

public import MusicConjectures.Paths.LiftedSameClass
public import MusicConjectures.Paths.NinetyLayouts
public import MusicConjectures.Paths.OddNoteClock

/-!
# Six neighbours on a note clock, for every number of notes

* **`LayerStages.isHamiltonDecomposableInto_of_six`**: three steps on a note clock of `n` notes, for
  any `n`, with six different neighbours, that together reach every note. The note graph splits into
  three Hamilton cycles.

`OddNoteClock.lean` leaves one case: `n` even, and a step `s` that makes `d ≥ 4` tours, `d` dividing
neither `2 r` nor `2 t`. Here the parities of the steps decide.

* `s` odd, so `d ≥ 5` is odd too: `LiftedEven.lean` if `r` and `t` are even, `LiftedParity.lean` if
  one is, or if none is and `d ≥ 7`. The rest is `d = 5` (`of_five_odd`).
* `s` even, so `d` is even: `LiftedSameClass.lean` or `LiftedEvenIndex.lean` for `d ≥ 8`, and for
  `d = 6` but for one shape (`of_six_even`). The rest is `d = 4` (`of_four_even`).

In these three shapes another step carries the exchanges, or `r` and `t` have a common factor
`x ≥ 3` with `n` and the note clock is `x` layers (`of_layers`); three layouts on 90 notes are left,
checked one by one (`NinetyLayouts.lean`).

The case of an even `n` with such a step is a theorem of E. E. Westlund, *Hamilton decompositions of
6-regular Cayley graphs on even Abelian groups with involution-free connections sets*, Discrete
Math. 331 (2014) 117–132, Theorem 3.4 (1) p. 119; the proof here is ours, for note clocks. An
unconfirmed preprint of Q. Peng and P. Wu (December 2026) claims the wider statement, for every
finite commutative group; D. Bryant and M. Dean (J. Combin. Theory Ser. B 114 (2015) 237–246, p. 2)
report a computation up to 31 vertices.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph WindowTours

/-- The note graph of three steps splits into three Hamilton cycles. -/
def Splits (n s r t : ℕ) : Prop := PaperLib.SimpleGraph.IsHamiltonDecomposableInto
  (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3

theorem Splits.swap {n s r t : ℕ} (h : Splits n s r t) : Splits n r s t := by
  rwa [Splits, Set.insert_comm]

theorem Splits.swap' {n s r t : ℕ} (h : Splits n s r t) : Splits n s t r := by
  rwa [Splits, Set.pair_comm (t : ZMod n)]

/-- Three different steps below half of `n`, that together reach every note. -/
structure Six (n s r t : ℕ) : Prop where
  s0 : 0 < s
  r0 : 0 < r
  t0 : 0 < t
  sn : 2 * s < n
  rn : 2 * r < n
  tn : 2 * t < n
  sr : s ≠ r
  st : s ≠ t
  rt : r ≠ t
  gen : Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1

theorem Six.swap {n s r t : ℕ} (h : Six n s r t) : Six n r s t :=
  ⟨h.r0, h.s0, h.t0, h.rn, h.sn, h.tn, h.sr.symm, h.rt, h.st, by rw [← h.gen]; ac_rfl⟩

theorem Six.swap' {n s r t : ℕ} (h : Six n s r t) : Six n s t r :=
  ⟨h.s0, h.t0, h.r0, h.sn, h.tn, h.rn, h.st, h.sr, h.rt.symm, by rw [← h.gen]; ac_rfl⟩

/-- **Layers.** The steps `r` and `t` have the common factor `x ≥ 3` with `n`, so `n` notes are `x`
layers, and `s` makes at most `x` tours, or four with three layers, or six with five. -/
theorem of_layers {n s r t x : ℕ} (H : Six n s r t) (hx : x = Nat.gcd (Nat.gcd r t) n)
    (h3 : 3 ≤ x) (h : Nat.gcd s n ≤ x ∨ (x = 3 ∧ Nat.gcd s n = 4 ∧ r % 2 = 1 ∧ t % 2 = 1) ∨
      (x = 5 ∧ Nat.gcd s n = 6 ∧ (r % 2 = 0 ∨ t % 2 = 0) ∧ (n < 85 ∨ 150 ≤ n))) : Splits n s r t :=
          by
  wlog hrt : r < t generalizing r t
  · refine (this H.swap' (by rw [hx, Nat.gcd_comm r t]) (h.imp_right (Or.imp ?_ ?_)) ?_).swap'
    · exact fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩
    · exact fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3.symm, h4⟩
    · have := H.rt; omega
  obtain ⟨s0, r0, t0, sn, rn, tn, -, -, -, gen⟩ := H
  have xr : x ∣ r := hx ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have xt : x ∣ t := hx ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have xn : x ∣ n := hx ▸ Nat.gcd_dvd_right _ _
  have hsx : Nat.gcd s x = 1 := by
    refine Nat.dvd_one.1 (gen ▸ Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ ?_))
    exacts [Nat.gcd_dvd_left _ _, (Nat.gcd_dvd_right _ _).trans xr,
      (Nat.gcd_dvd_right _ _).trans xt, (Nat.gcd_dvd_right _ _).trans xn]
  obtain ⟨p, rfl⟩ := xr
  obtain ⟨q, rfl⟩ := xt
  obtain ⟨N, rfl⟩ := xn
  have x0 : 0 < x := by omega
  have hp : 0 < p := Nat.pos_of_mul_pos_left r0
  have hpq : p < q := Nat.lt_of_mul_lt_mul_left hrt
  have hq : 2 * q < N := Nat.lt_of_mul_lt_mul_left (a := x) (by rwa [Nat.mul_left_comm])
  have hg : Nat.gcd (Nat.gcd p q) N = 1 := by
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at hx
    exact Nat.eq_of_mul_eq_mul_left x0 (by omega)
  have hsN : Nat.gcd s (x * N) = Nat.gcd s N :=
    Nat.Coprime.gcd_mul_left_cancel_right N (Nat.Coprime.symm hsx)
  rw [hsN] at h
  have dN := Nat.gcd_dvd_right s N
  rcases h with h | ⟨rfl, h, o1, o2⟩ | ⟨rfl, h, e, h90⟩
  · exact isHamiltonDecomposableInto_clock_le h3 hsx hp hpq hq hg h
  · rcases Nat.lt_or_ge N 17 with h17 | h17
    · exact isHamiltonDecomposableInto_clock_small h3 (by omega) hsx hp hpq hq hg (by omega)
        (by omega)
    · exact isHamiltonDecomposableInto_clock_wrap h3 (by decide) h17 hsx hp hpq hq hg
        (Nat.odd_iff.2 (by omega)) (Nat.odd_iff.2 (by omega)) (h ▸ by decide) (by omega)
  · rcases Nat.lt_or_ge N 17 with h17 | h17
    · exact isHamiltonDecomposableInto_clock_small h3 (by omega) hsx hp hpq hq hg (by omega)
        (by omega)
    · rw [h] at dN
      exact isHamiltonDecomposableInto_clock_double h3 hsx hp hpq hq hg (Or.inl h17) (by omega)
        (Or.inr ⟨h ▸ by decide, by omega, by omega, e.imp (fun h => Nat.even_iff.2 (by omega))
          fun h => Nat.even_iff.2 (by omega)⟩)

/-- The layouts on 90 notes that `of_layers` leaves are multiples of three. -/
theorem of_ninety {s r t : ℕ} (H : Six 90 s r t) (hs : Nat.gcd s 90 = 6) (hr : Nat.gcd r 90 = 5)
    (ht : 10 ∣ t) (ht3 : ¬ 3 ∣ t) : Splits 90 s r t := by
  have key : ((List.range 45).all fun s => Nat.gcd s 90 != 6 || (List.range 45).all fun r =>
      Nat.gcd r 90 != 5 || (List.range 45).all fun t => t % 10 != 0 || t % 3 == 0 ||
        (List.range 90).any fun u => Nat.gcd u 90 == 1 && (sameSteps 90 u [s, r, t] [5, 6, 10] ||
          (sameSteps 90 u [s, r, t] [5, 6, 20] || sameSteps 90 u [s, r, t] [5, 6, 40]))) = true :=
              by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    List.any_eq_true, Bool.and_eq_true] at key
  obtain ⟨s0, r0, t0, sn, rn, tn, -, -, -, -⟩ := H
  obtain ⟨u, -, hu, h | h | h⟩ := ((((key s (by omega)).resolve_left (not_not.2 hs) r
    (by omega)).resolve_left (not_not.2 hr) t (by omega)).resolve_left (by omega))
  · exact (layout_90_5_6_10.of_multiple hu h s0 r0 t0 (by omega) (by omega)
      (by omega)).2.2.2.2.2.2
  · exact (layout_90_5_6_20.of_multiple hu h s0 r0 t0 (by omega) (by omega)
      (by omega)).2.2.2.2.2.2
  · exact (layout_90_5_6_40.of_multiple hu h s0 r0 t0 (by omega) (by omega)
      (by omega)).2.2.2.2.2.2

theorem gcd_gcd_of_dvd {n r t : ℕ} (h : Nat.gcd r n ∣ t) :
    Nat.gcd r n = Nat.gcd (Nat.gcd r t) n :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _))

/-- The number of tours of an odd step is odd. -/
theorem gcd_mod_two {r n : ℕ} (h : r % 2 = 1) : Nat.gcd r n % 2 = 1 :=
  Nat.odd_iff.1 ((Nat.odd_iff.2 h).of_dvd_nat (Nat.gcd_dvd_left r n))

/-- A number of tours that divides `s` divides that of `s`. -/
theorem gcd_dvd_of_dvd {r s n : ℕ} (h : Nat.gcd r n ∣ s) : Nat.gcd r n ∣ Nat.gcd s n :=
  Nat.dvd_gcd h (Nat.gcd_dvd_right _ _)

theorem of_gcd_one {n s r t : ℕ} (H : Six n s r t) (h : Nat.gcd r n = 1 ∨ Nat.gcd t n = 1) :
    Splits n s r t :=
  isHamiltonDecomposableInto_of_coprime H.s0 H.r0 H.t0 H.sn H.rn H.tn H.sr H.st H.rt (Or.inr h)

/-- Four tours of an even step, the two others odd. -/
theorem of_four_even {n s r t : ℕ} (H : Six n s r t) (hn : n % 2 = 0) (h4 : Nat.gcd s n = 4)
    (or : r % 2 = 1) (ot : t % 2 = 1) : Splits n s r t := by
  have es : s % 2 = 0 := by have := h4 ▸ Nat.gcd_dvd_left s n; omega
  by_cases one : Nat.gcd r n = 1 ∨ Nat.gcd t n = 1
  · exact of_gcd_one H one
  push Not at one
  have aux : ∀ {r t : ℕ}, Six n s r t → r % 2 = 1 → t % 2 = 1 → 5 ≤ Nat.gcd r n →
      Splits n s r t := by
    intro r t H or ot h5
    have o := gcd_mod_two (n := n) or
    by_cases h : Nat.gcd r n ∣ t
    · exact of_layers H (gcd_gcd_of_dvd h) (by omega) (Or.inl (by omega))
    · refine Splits.swap (Splits.swap' ?_)
      refine isHamiltonDecomposableInto_of_one_even_clock hn or ot es H.s0 H.rn H.tn H.sn
        H.swap.swap'.gen h5 h fun h' => ?_
      have := Nat.le_of_dvd (by omega) (h4 ▸ gcd_dvd_of_dvd h')
      omega
  have p1 := Nat.gcd_pos_of_pos_left n H.r0
  have p2 := Nat.gcd_pos_of_pos_left n H.t0
  have o1 := gcd_mod_two (n := n) or
  have o2 := gcd_mod_two (n := n) ot
  by_cases h1 : 5 ≤ Nat.gcd r n
  · exact aux H or ot h1
  by_cases h2 : 5 ≤ Nat.gcd t n
  · exact (aux H.swap' ot or h2).swap'
  have e1 : Nat.gcd r n = 3 := by omega
  have e2 : Nat.gcd t n = 3 := by omega
  have e : Nat.gcd r n ∣ t := by rw [e1, ← e2]; exact Nat.gcd_dvd_left _ _
  exact of_layers H (gcd_gcd_of_dvd e) (by omega) (Or.inr (Or.inl ⟨e1, h4, or, ot⟩))

/-- Five tours, all steps odd. -/
theorem of_five_odd {n s r t : ℕ} (H : Six n s r t) (hn : n % 2 = 0) (h5 : Nat.gcd s n = 5)
    (os : s % 2 = 1) (or : r % 2 = 1) (ot : t % 2 = 1) (dr : ¬ 5 ∣ r) (dt : ¬ 5 ∣ t) :
    Splits n s r t := by
  by_cases one : Nat.gcd r n = 1 ∨ Nat.gcd t n = 1
  · exact of_gcd_one H one
  push Not at one
  have aux : ∀ {r t : ℕ}, Six n s r t → r % 2 = 1 → t % 2 = 1 → 7 ≤ Nat.gcd r n →
      Splits n s r t := by
    intro r t H or ot h7
    by_cases h : Nat.gcd r n ∣ t
    · exact of_layers H (gcd_gcd_of_dvd h) (by omega) (Or.inl (by omega))
    · refine Splits.swap ?_
      refine isHamiltonDecomposableInto_of_three_odd_clock hn or os ot H.rn H.sn H.tn H.st
        H.swap.gen h7 (fun h' => ?_) h
      have := Nat.le_of_dvd (by omega) (h5 ▸ gcd_dvd_of_dvd h')
      omega
  have three : ∀ {r : ℕ}, 0 < r → r % 2 = 1 → ¬ 5 ∣ r → Nat.gcd r n ≠ 1 → ¬ 7 ≤ Nat.gcd r n →
      Nat.gcd r n = 3 := by
    intro r h0 or dr h1 h7
    have p := Nat.gcd_pos_of_pos_left n h0
    have o := gcd_mod_two (n := n) or
    have : Nat.gcd r n ≠ 5 := fun h => dr (h ▸ Nat.gcd_dvd_left r n)
    omega
  by_cases h1 : 7 ≤ Nat.gcd r n
  · exact aux H or ot h1
  by_cases h2 : 7 ≤ Nat.gcd t n
  · exact (aux H.swap' ot or h2).swap'
  have e1 := three H.r0 or dr one.1 h1
  have e2 := three H.t0 ot dt one.2 h2
  have e : Nat.gcd r n ∣ t := by rw [e1, ← e2]; exact Nat.gcd_dvd_left _ _
  have hx := (gcd_gcd_of_dvd e).symm.trans e1
  rcases Nat.lt_or_gt_of_ne H.rt with h | h
  · refine isHamiltonDecomposableInto_of_five_tours H.r0 h H.tn ?_ (by omega) (by omega) h5
    rw [← H.gen]; ac_rfl
  · rw [Nat.gcd_comm r t] at hx
    refine Splits.swap' (isHamiltonDecomposableInto_of_five_tours H.t0 h H.rn ?_ (by omega)
      (by omega) h5)
    rw [← H.gen]; ac_rfl

/-- Six tours of an even step, with an odd number of notes in each, one of the two others odd. -/
theorem of_six_even {n s r t : ℕ} (H : Six n s r t) (hn : n % 12 = 6) (h6 : Nat.gcd s n = 6)
    (or : r % 2 = 1) (et : t % 2 = 0) (r3 : ¬ 3 ∣ r) (t3 : ¬ 3 ∣ t) : Splits n s r t := by
  have es : s % 2 = 0 := by have := h6 ▸ Nat.gcd_dvd_left s n; omega
  by_cases one : Nat.gcd r n = 1
  · exact of_gcd_one H (Or.inl one)
  have p := Nat.gcd_pos_of_pos_left n H.r0
  have o := gcd_mod_two (n := n) or
  have g3 : Nat.gcd r n ≠ 3 := fun h => r3 (h ▸ Nat.gcd_dvd_left r n)
  by_cases h : Nat.gcd r n ∣ t
  · by_cases h7 : 7 ≤ Nat.gcd r n
    · exact of_layers H (gcd_gcd_of_dvd h) (by omega) (Or.inl (by omega))
    have e : Nat.gcd r n = 5 := by omega
    have n5 : 5 ∣ n := e ▸ Nat.gcd_dvd_right r n
    by_cases h90 : n = 90
    · subst h90
      rw [e] at h
      exact of_ninety H h6 e (by omega) t3
    · exact of_layers H (gcd_gcd_of_dvd h) (by omega)
        (Or.inr (Or.inr ⟨e, h6, Or.inr et, by omega⟩))
  · refine Splits.swap ?_
    refine isHamiltonDecomposableInto_of_two_even_clock (by omega) or es et H.s0 H.t0 H.rn H.sn H.tn
      H.st H.swap.gen (by omega) (fun h' => ?_) h
    have h1 := h6 ▸ gcd_dvd_of_dvd h'
    have := Nat.le_of_dvd (by omega) h1
    have h2 : Nat.gcd r n = 5 := by omega
    rw [h2] at h1
    omega

/-- The case that `isHamiltonDecomposableInto_of_not_even` leaves. -/
theorem of_even {n s r t : ℕ} (H : Six n s r t) (hn : n % 2 = 0) (h4 : 4 ≤ Nat.gcd s n)
    (dr : ¬ Nat.gcd s n ∣ 2 * r) (dt : ¬ Nat.gcd s n ∣ 2 * t) : Splits n s r t := by
  have dr' : ¬ Nat.gcd s n ∣ r := fun h => dr (h.mul_left 2)
  have dt' : ¬ Nat.gcd s n ∣ t := fun h => dt (h.mul_left 2)
  rcases Nat.mod_two_eq_zero_or_one s with es | os
  swap
  · have o := gcd_mod_two (n := n) os
    rcases Nat.mod_two_eq_zero_or_one r with er | or <;>
      rcases Nat.mod_two_eq_zero_or_one t with et | ot
    · exact isHamiltonDecomposableInto_of_two_even_clock hn os er et H.r0 H.t0 H.sn H.rn H.tn H.rt
        H.gen (by omega) dr' dt'
    · exact Splits.swap' (isHamiltonDecomposableInto_of_one_even_clock hn os ot er H.r0 H.sn H.tn
        H.rn H.swap'.gen (by omega) dt' dr')
    · exact isHamiltonDecomposableInto_of_one_even_clock hn os or et H.t0 H.sn H.rn H.tn H.gen
        (by omega) dr' dt'
    · by_cases h7 : 7 ≤ Nat.gcd s n
      · exact isHamiltonDecomposableInto_of_three_odd_clock hn os or ot H.sn H.rn H.tn H.rt H.gen h7
          dr' dt'
      · have h5 : Nat.gcd s n = 5 := by omega
        rw [h5] at dr' dt'
        exact of_five_odd H hn h5 os or ot dr' dt'
  have e2 : 2 ∣ Nat.gcd s n := Nat.dvd_gcd (by omega) (by omega)
  have par : r % 2 = 1 ∨ t % 2 = 1 := by
    by_contra h
    have := H.gen ▸ Nat.dvd_gcd (Nat.dvd_gcd (show 2 ∣ s by omega) (show 2 ∣ r by omega))
      (Nat.dvd_gcd (show 2 ∣ t by omega) (show 2 ∣ n by omega))
    omega
  by_cases d4 : Nat.gcd s n = 4
  · rw [d4] at dr dt
    exact of_four_even H hn d4 (by omega) (by omega)
  by_cases same : (Nat.gcd s n : ℤ) ∣ r - t ∨ (Nat.gcd s n : ℤ) ∣ r + t
  · exact isHamiltonDecomposableInto_of_same_class_clock H.s0 H.r0 H.t0 H.sn H.rn H.tn H.rt H.gen
      (by omega) (by omega) same
  push Not at same
  have h1 : r % Nat.gcd s n ≠ t % Nat.gcd s n := fun h => same.1 ((Nat.modEq_iff_dvd).1 h.symm)
  have h2 : ¬ Nat.gcd s n ∣ r + t := fun h => same.2 (by exact_mod_cast h)
  by_cases big : 8 ≤ Nat.gcd s n ∨ n / Nat.gcd s n % 2 = 0 ∧ (r + t) % 2 = 1
  · exact isHamiltonDecomposableInto_of_even_index_clock H.s0 H.sn H.gen (by omega) (by omega) dr dt
      h1 h2 big
  have h6 : Nat.gcd s n = 6 := by omega
  have dn := h6 ▸ Nat.gcd_dvd_right s n
  rw [h6] at dr dt h1 h2 big
  have r6 : r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 4 ∨ r % 6 = 5 := by omega
  have t6 : t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  have odd : (r + t) % 2 = 1 := by
    rcases r6 with h | h | h | h <;> rcases t6 with h' | h' | h' | h' <;> omega
  have n12 : n % 12 = 6 := by
    have : n / 6 % 2 = 1 := by
      by_contra h
      exact big (Or.inr ⟨by omega, odd⟩)
    omega
  rcases par with h | h
  · exact of_six_even H n12 h6 h (by omega) (by omega) (by omega)
  · exact (of_six_even H.swap' n12 h6 h (by omega) (by omega) (by omega)).swap'

/-- **Six neighbours on a note clock.** Three steps `a`, `b`, `c` below half of `n`, all different,
that together reach every note of a note clock of `n` notes: the note graph splits into three
Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_six {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ha' : 2 * a < n) (hb' : 2 * b < n) (hc' : 2 * c < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(a : ZMod n), (b : ZMod n), (c : ZMod n)}) 3 := by
  have H : Six n a b c := ⟨ha, hb, hc, ha', hb', hc', hab, hac, hbc, hg⟩
  by_contra h0
  refine h0 (isHamiltonDecomposableInto_of_not_even ha hb hc ha' hb' hc' hab hac hbc hg ?_)
  intro hn s r t hm ⟨h1, h2, h3⟩
  have hn := Nat.even_iff.1 hn
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h0 (of_even H hn h1 h2 h3)
  · exact h0 (of_even H.swap hn h1 h2 h3).swap
  · exact h0 (of_even H.swap'.swap hn h1 h2 h3).swap.swap'

/-- **Every connected circulant graph with six neighbours** splits into three Hamilton cycles: three
elements `a`, `b`, `c` of `ZMod n` that generate it, with `±a`, `±b`, `±c` six different elements
(`WindowTours.SixSteps`). -/
theorem isHamiltonDecomposableInto_of_sixSteps {n : ℕ} [NeZero n] {a b c : ZMod n}
    (h : SixSteps a b c) (hg : AddSubgroup.closure {a, b, c} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 :=
  WindowTours.of_natCast (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    isHamiltonDecomposableInto_of_six h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) h hg

end LayerStages
