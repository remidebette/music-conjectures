module

public import MusicConjectures.Paths.SmallLayers1
public import MusicConjectures.Paths.SmallLayers2
public import MusicConjectures.Paths.SmallLayers3
public import MusicConjectures.Paths.SmallLayers4

/-!
# Six neighbours on a note clock, in layers of any size

A note clock of `x N` notes with the steps `a`, `x p` and `x q` has `x` layers of `N` notes; `x p`
and `x q` stay in a layer, `a` goes to the next one. Alone, `a` makes `gcd a N` tours.

* **`isHamiltonDecomposableInto_clock_small`**: layers of 16 notes at most, `x ≥ 3`, and `a` makes
  at most `2 x - 1` tours: three Hamilton cycles.
* **`isHamiltonDecomposableInto_clock_le`**: layers of any size, `x ≥ 3`, and `a` makes at most `x`
  tours: three Hamilton cycles.

`NoteClockSix.lean` says which choices of three steps this leaves.

When `a` makes one tour this is M. Dean's theorem (Graphs Combin. 22 (2006) 331–340, Main Theorem
p. 331; `DeanSix.lean`). D. Bryant and M. Dean, J. Combin. Theory Ser. B 114 (2015) 237–246, p. 2,
report a computation for graphs of up to 31 vertices. The preprint of Q. Peng and P. Wu (December
2026) claims every case with six neighbours; it is not refereed and we know of no confirmation.
Nothing here uses it.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

theorem settles_le {N : ℕ} (h : 5 ≤ N) (h' : N ≤ 16) : Settles N := by
  interval_cases N
  exacts [settles_5, settles_6, settles_7, settles_8, settles_9, settles_10, settles_11, settles_12,
    settles_13, settles_14, settles_15, settles_16]

/-- **Six neighbours, small layers.** A note clock of `x N` notes, `x ≥ 3` and `N ≤ 16`, with the
steps `a`, `x p` and `x q`, where `a` and `x` have no common factor, nor have `p`, `q` and `N`. If
`a` alone makes from 2 to `2 x - 1` tours (`gcd a N`), there are three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_clock_small {a x N p q : ℕ} (hx : 3 ≤ x) (hN : N ≤ 16)
    (hax : Nat.gcd a x = 1) (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N)
    (hg : Nat.gcd (Nat.gcd p q) N = 1) (h2 : 2 ≤ Nat.gcd a N) (h : Nat.gcd a N ≤ 2 * x - 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {(a : ZMod (x * N)),
      ((x * p : ℕ) : ZMod (x * N)), ((x * q : ℕ) : ZMod (x * N))}) 3 := by
  obtain ⟨ψ⟩ := exists_iso_clock hx (by omega) hax hp hpq hq
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  refine settles_le (by omega) hN p q a x hx hp hpq hq hg h2 h fun ⟨_, _, _, ha, hx'⟩ => ?_
  have := Nat.dvd_gcd ha.two_dvd hx'.two_dvd
  rw [hax] at this
  omega

open ColourSwitch in
/-- **Six neighbours, as many layers as tours.** A note clock of `x N` notes, `x ≥ 3`, with the
steps `a`, `x p` and `x q`, where `a` and `x` have no common factor, nor have `p`, `q` and `N`. If
`a` alone makes at most `x` tours (`gcd a N ≤ x`), there are three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_clock_le {a x N p q : ℕ} (hx : 3 ≤ x)
    (hax : Nat.gcd a x = 1) (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N)
    (hg : Nat.gcd (Nat.gcd p q) N = 1) (h : Nat.gcd a N ≤ x) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {(a : ZMod (x * N)),
      ((x * p : ℕ) : ZMod (x * N)), ((x * q : ℕ) : ZMod (x * N))}) 3 := by
  have hN : 0 < N := by omega
  rcases Nat.lt_or_ge (Nat.gcd a N) 2 with h2 | h2
  · -- `a` goes all round: Dean's theorem
    have h1 : Nat.gcd a N = 1 := by have := Nat.gcd_pos_of_pos_right a hN; omega
    have hpos : 0 < x * N := Nat.mul_pos (by omega) hN
    have : NeZero (x * N) := ⟨hpos.ne'⟩
    have not_dvd : ¬ x ∣ a := fun h => by
      have := Nat.dvd_gcd h dvd_rfl
      rw [hax] at this
      have := Nat.le_of_dvd one_pos this
      omega
    have ne : ∀ k : ℕ, (a : ZMod (x * N)) ≠ ((x * k : ℕ) : ZMod (x * N)) ∧
        (a : ZMod (x * N)) + ((x * k : ℕ) : ZMod (x * N)) ≠ 0 := fun k => by
      constructor <;> intro h
      · have := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
        have := this.of_mul_right N
        exact not_dvd ((this.dvd_iff dvd_rfl).2 (dvd_mul_right x k))
      · rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
        exact not_dvd ((Nat.dvd_add_left (dvd_mul_right x k)).1 ((dvd_mul_right x N).trans h))
    refine isHamiltonDecomposableInto_of_generator (zmultiples_natCast_eq_top
      (Nat.Coprime.mul_right hax h1)) ?_ (ne p).1 (ne q).1 (ne p).2 (ne q).2
    exact steps_natCast (Nat.mul_pos (by omega) hp) (Nat.mul_lt_mul_of_pos_left hpq (by omega))
      (by rw [Nat.mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hq (by omega))
  · rcases Nat.lt_or_ge N 17 with h3 | h3
    · exact isHamiltonDecomposableInto_clock_small hx (by omega) hax hp hpq hq hg h2 (by omega)
    · exact isHamiltonDecomposableInto_clock_all hx h3 hax hp hpq hq hg h2 h

/-- For example steps 2, 5 and 15 on 40 notes: 5 layers of 8 notes, with steps 1 and 3 in each. -/
example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {(2 : ZMod 40), 5, 15}) 3 := by
  have := isHamiltonDecomposableInto_clock_le (a := 2) (x := 5) (N := 8) (p := 1) (q := 3)
    (by omega) (by decide) (by omega) (by omega) (by omega) (by decide) (by decide)
  exact_mod_cast this

end LayerStages
