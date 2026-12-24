module

public import MusicConjectures.Paths.IndexTwoNoteClock
public import MusicConjectures.Paths.LiftedOdd

/-!
# Six neighbours on a note clock with an odd number of notes

* **`LayerStages.isHamiltonDecomposableInto_of_odd`**: three steps on a note clock of `n` notes, `n`
  odd, with six different neighbours, that together reach every note. The note graph splits into
  three Hamilton cycles.
* `LayerStages.isHamiltonDecomposableInto_of_not_even`: the same for any `n`, unless `n` is even and
  the notes that one step reaches have index `d ≥ 4` with twice each of the two others not among
  them.

The first is a theorem of M. Dean, *On Hamilton cycle decomposition of 6-regular circulant graphs*,
Graphs Combin. 22 (2006) 331–340, and *Hamilton cycle decomposition of 6-regular circulants of odd
order*, J. Combin. Des. 15 (2007) 91–97, p. 92; for every commutative group of odd order it is E. E.
Westlund, J. Liu and D. L. Kreher, Discrete Math. 309 (2009) 5106–5110. The proof here is ours, for
note clocks only: the step with the most tours, when it has 7 or more and neither of the two others
stays in one of them, is `LiftedOdd.lean`; the rest are the layers of `NoteClockSix.lean`. The case
that the second leaves out is E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 (1)
p. 119, cited and not proved here.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph

/-- Three steps with no common factor with `n` reach every note. -/
theorem closure_natCast_three {n a b c : ℕ} (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1) :
    AddSubgroup.closure {(a : ZMod n), (b : ZMod n), (c : ZMod n)} = ⊤ := by
  set H := AddSubgroup.closure {(a : ZMod n), (b : ZMod n), (c : ZMod n)}
  have gcd_mem : ∀ {x y : ℕ}, (x : ZMod n) ∈ H → (y : ZMod n) ∈ H → ((Nat.gcd x y : ℕ) : ZMod n) ∈ H
      := by
    intro x y hx hy
    have h := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab x y)
    push_cast at h
    rw [h, mul_comm (x : ZMod n), mul_comm (y : ZMod n), ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (AddSubgroup.zsmul_mem _ hx _) (AddSubgroup.zsmul_mem _ hy _)
  have one : ((1 : ℕ) : ZMod n) ∈ H := by
    rw [← hg]
    refine gcd_mem (gcd_mem ?_ ?_) (gcd_mem ?_ (by simp))
    all_goals exact AddSubgroup.subset_closure (by simp)
  refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have := AddSubgroup.zsmul_mem _ one z
  rwa [Nat.cast_one, zsmul_eq_mul, mul_one] at this

/-- A step whose notes have index 7 or more, on a note clock with an odd number of notes; neither of
the two others is among these notes. -/
theorem isHamiltonDecomposableInto_of_index_seven {n s r t : ℕ} (hn : n % 2 = 1) (hs : 0 < s)
    (hr : 0 < r) (ht : 0 < t) (hs' : 2 * s < n) (hr' : 2 * r < n) (ht' : 2 * t < n) (hrt : r ≠ t)
    (hg : Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1) (h7 : 7 ≤ Nat.gcd s n) (dr : ¬ Nat.gcd s n ∣ r)
    (dt : ¬ Nat.gcd s n ∣ t) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
  have : NeZero n := ⟨by omega⟩
  have odd : ∀ {k : ℕ}, k ∣ n → k % 2 = 1 := fun {k} h =>
    Nat.odd_iff.1 ((Nat.odd_iff.2 hn).of_dvd_nat h)
  have nz : ∀ k : ℕ, 0 < k → k < n → (k : ZMod n) ≠ 0 := fun k h1 h2 h =>
    absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff k n).1 h)) (by omega)
  have hidx := index_zmultiples_natCast (a := s) (N := n) (by omega)
  have out : ∀ {x : ℕ}, ¬ Nat.gcd s n ∣ x → (x : ZMod n) ∉ AddSubgroup.zmultiples (s : ZMod n) := by
    rintro x hx ⟨z, hz⟩
    apply hx
    have h1 := congrArg (ZMod.castHom (Nat.gcd_dvd_right s n) (ZMod (Nat.gcd s n))) hz
    simp only [zsmul_eq_mul, map_mul, map_intCast, map_natCast] at h1
    rw [(ZMod.natCast_eq_zero_iff s _).2 (Nat.gcd_dvd_left s n), mul_zero] at h1
    exact (ZMod.natCast_eq_zero_iff x _).1 h1.symm
  refine LiftedTours.isHamiltonDecomposableInto_of_odd_index (closure_natCast_three hg) ?_ ?_ ?_
    (nz s hs (by omega)) (out dr) (out dt) (fun h => hrt ?_) ?_
  · refine odd ?_
    have := addOrderOf_dvd_natCard (s : ZMod n)
    rwa [Nat.card_zmod] at this
  · rw [hidx]; exact odd (Nat.gcd_dvd_right s n)
  · rwa [hidx]
  · have := (ZMod.natCast_eq_natCast_iff' r t n).1 h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)

/-- Three layers or more and five tours, on a note clock with an odd number of notes. -/
theorem isHamiltonDecomposableInto_of_five_tours {n a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hb : 2 * b < n) (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1)
    (hx : 3 ≤ Nat.gcd (Nat.gcd a b) n) (hx4 : Nat.gcd (Nat.gcd a b) n ≠ 4) (hd : Nat.gcd c n = 5) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(c : ZMod n), (a : ZMod n), (b : ZMod n)}) 3 := by
  obtain ⟨x, hxe⟩ : ∃ x, x = Nat.gcd (Nat.gcd a b) n := ⟨_, rfl⟩
  have xa : x ∣ a := hxe ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have xb : x ∣ b := hxe ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have xn : x ∣ n := hxe ▸ Nat.gcd_dvd_right _ _
  rw [← hxe] at hx hx4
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
  rcases Nat.lt_or_ge x 5 with h | h
  · obtain rfl : x = 3 := by omega
    rcases Nat.lt_or_ge N 17 with h17 | h17
    · exact isHamiltonDecomposableInto_clock_small hx (by omega) hcx hp hpq hq hpqN (by omega)
        (by omega)
    · exact isHamiltonDecomposableInto_clock_double hx hcx hp hpq hq hpqN (Or.inl h17)
        (by omega) (Or.inl ⟨hd ▸ by decide, by omega, by omega⟩)
  · exact isHamiltonDecomposableInto_clock_le hx hcx hp hpq hq hpqN (by omega)

/-- The case that `isHamiltonDecomposableInto_of_not_index_four` leaves, for an odd number of
notes. -/
theorem isHamiltonDecomposableInto_of_odd_index_four {n s r t : ℕ} (hn : n % 2 = 1) (hs : 0 < s)
    (hr : 0 < r) (ht : 0 < t) (hs' : 2 * s < n) (hr' : 2 * r < n) (ht' : 2 * t < n) (hsr : s ≠ r)
    (hst : s ≠ t) (hrt : r ≠ t) (hg : Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1)
    (h4 : 4 ≤ Nat.gcd s n) (dr : ¬ Nat.gcd s n ∣ r) (dt : ¬ Nat.gcd s n ∣ t) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
  have odd : ∀ {k : ℕ}, k ∣ n → k % 2 = 1 := fun {k} h =>
    Nat.odd_iff.1 ((Nat.odd_iff.2 hn).of_dvd_nat h)
  rcases Nat.lt_or_ge (Nat.gcd s n) 7 with h7 | h7
  swap
  · exact isHamiltonDecomposableInto_of_index_seven hn hs hr ht hs' hr' ht' hrt hg h7 dr dt
  have o := odd (Nat.gcd_dvd_right s n)
  have h5 : Nat.gcd s n = 5 := by omega
  rw [h5] at dr dt
  by_cases one : Nat.gcd r n = 1 ∨ Nat.gcd t n = 1
  · exact isHamiltonDecomposableInto_of_coprime hs hr ht hs' hr' ht' hsr hst hrt (Or.inr one)
  push Not at one
  have five : ∀ {x : ℕ}, ¬ 5 ∣ x → Nat.gcd x n ≠ 1 → Nat.gcd x n = 3 ∨ 7 ≤ Nat.gcd x n := by
    intro x h1 h2
    have := odd (Nat.gcd_dvd_right x n)
    have h3 : Nat.gcd x n ≠ 5 := fun h => h1 (h ▸ Nat.gcd_dvd_left x n)
    have := Nat.gcd_pos_of_pos_right x (show 0 < n by omega)
    omega
  have far : ∀ {x : ℕ}, 7 ≤ Nat.gcd x n → ¬ Nat.gcd x n ∣ s := fun h h' => by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_gcd h' (Nat.gcd_dvd_right _ n))
    omega
  -- `r` and `t` have a common factor of 3 or more with `n`, or one of them has index 7 or more
  by_cases hx : 3 ≤ Nat.gcd (Nat.gcd r t) n
  · have ox := odd (Nat.gcd_dvd_right (Nat.gcd r t) n)
    have hg' : ∀ {r t : ℕ}, Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1 →
        Nat.gcd (Nat.gcd r t) (Nat.gcd s n) = 1 := by
      intro r t h
      rw [← h]; ac_rfl
    rcases Nat.lt_or_gt_of_ne hrt with h | h
    · exact isHamiltonDecomposableInto_of_five_tours hr h ht' (hg' hg) hx (by omega) h5
    · rw [Set.pair_comm (r : ZMod n)]
      refine isHamiltonDecomposableInto_of_five_tours ht h hr' ?_ ?_ ?_ h5 <;> rw [Nat.gcd_comm t r]
      exacts [hg' hg, hx, by omega]
  · have small : ∀ {k : ℕ}, 3 ≤ k → k ∣ n → k ∣ r → ¬ k ∣ t := fun h1 h2 h3 h4 => hx
      (h1.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
        (Nat.dvd_gcd (Nat.dvd_gcd h3 h4) h2)))
    rcases five dr one.1 with h1 | h1
    · rcases five dt one.2 with h2 | h2
      · exact absurd (h2 ▸ Nat.gcd_dvd_left t n) (small (h1 ▸ by omega) (h1 ▸ Nat.gcd_dvd_right r n)
          (h1 ▸ Nat.gcd_dvd_left r n))
      · rw [Set.pair_comm (r : ZMod n), Set.insert_comm]
        refine isHamiltonDecomposableInto_of_index_seven hn ht hs hr ht' hs' hr' hsr ?_ h2 (far h2)
          fun h => small (by omega) (Nat.gcd_dvd_right t n) h (Nat.gcd_dvd_left t n)
        rw [← hg]; ac_rfl
    · rw [Set.insert_comm]
      refine isHamiltonDecomposableInto_of_index_seven hn hr hs ht hr' hs' ht' hst ?_ h1 (far h1)
        (small (by omega) (Nat.gcd_dvd_right r n) (Nat.gcd_dvd_left r n))
      rw [← hg]; ac_rfl

/-- **Six neighbours on a note clock, but for one case with an even number of notes.** Three steps
`a`, `b`, `c` below half of `n`, all different, that together reach every note. The note graph
splits into three Hamilton cycles, unless `n` is even and some step makes `d ≥ 4` tours with `d`
dividing neither `2 r` nor `2 t`, for `r` and `t` the two others (`h4`; see Westlund 2014, Theorem
3.4). -/
theorem isHamiltonDecomposableInto_of_not_even {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ha' : 2 * a < n) (hb' : 2 * b < n) (hc' : 2 * c < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1)
    (h4 : Even n → ∀ s r t, (s, r, t) ∈ [(a, b, c), (b, a, c), (c, a, b)] →
      ¬ (4 ≤ Nat.gcd s n ∧ ¬ Nat.gcd s n ∣ 2 * r ∧ ¬ Nat.gcd s n ∣ 2 * t)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(a : ZMod n), (b : ZMod n), (c : ZMod n)}) 3 := by
  by_cases h : ∀ s r t, (s, r, t) ∈ [(a, b, c), (b, a, c), (c, a, b)] →
      ¬ (4 ≤ Nat.gcd s n ∧ ¬ Nat.gcd s n ∣ 2 * r ∧ ¬ Nat.gcd s n ∣ 2 * t)
  · exact isHamiltonDecomposableInto_of_not_index_four ha hb hc ha' hb' hc' hab hac hbc hg h
  have hn : n % 2 = 1 := by
    rcases Nat.even_or_odd n with h' | h'
    exacts [absurd (h4 h') h, Nat.odd_iff.1 h']
  push Not at h
  obtain ⟨s, r, t, hm, h1, h2, h3⟩ := h
  have h2 : ¬ Nat.gcd s n ∣ r := fun h => h2 (h.mul_left 2)
  have h3 : ¬ Nat.gcd s n ∣ t := fun h => h3 (h.mul_left 2)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact isHamiltonDecomposableInto_of_odd_index_four hn ha hb hc ha' hb' hc' hab hac hbc hg h1 h2
      h3
  · rw [Set.insert_comm]
    refine isHamiltonDecomposableInto_of_odd_index_four hn hb ha hc hb' ha' hc' hab.symm hbc hac ?_
      h1 h2 h3
    rw [← hg]; ac_rfl
  · rw [Set.pair_comm (t : ZMod n), Set.insert_comm]
    refine isHamiltonDecomposableInto_of_odd_index_four hn hc ha hb hc' ha' hb' hac.symm hbc.symm
        hab
      ?_ h1 h2 h3
    rw [← hg]; ac_rfl

/-- **Six neighbours, an odd number of notes** (Dean). Three steps `a`, `b`, `c` below half of `n`,
all different, that together reach every note of a note clock with an odd number `n` of notes: the
note graph splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_odd {n a b c : ℕ} (hn : Odd n) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ha' : 2 * a < n) (hb' : 2 * b < n) (hc' : 2 * c < n) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hg : Nat.gcd (Nat.gcd a b) (Nat.gcd c n) = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(a : ZMod n), (b : ZMod n), (c : ZMod n)}) 3 :=
  isHamiltonDecomposableInto_of_not_even ha hb hc ha' hb' hc' hab hac hbc hg fun h =>
    absurd hn (Nat.not_odd_iff_even.2 h)

end LayerStages
