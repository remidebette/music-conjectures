module

public import MusicConjectures.Paths.OddNoteClock
public import MusicConjectures.Paths.LiftedZigzag

/-!
# A step of odd index, the two others even

Three steps `s`, `r`, `t` generate a finite commutative group. The multiples of `s` have odd index
`d ≥ 3`, neither `r` nor `t` is one of them, and some map to the integers modulo 2 takes `r` and
`t` to 0 and `s` to 1 (on a note clock: `s` is odd, `r` and `t` are even). Then the graph of the
three steps splits into three Hamilton cycles.

* **`isHamiltonDecomposableInto_of_two_even`**: the statement for a group.
* **`isHamiltonDecomposableInto_of_two_even_clock`**: on a note clock.

For `d ≥ 5` this is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119;
for `d = 3` it is not in that theorem, which asks `r` and `t` to have even index when `d = 3`: here
they have, since both are even. The proof is ours but for the exchange of a whole gap
(`LiftedZigzag.lean`).
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

universe v

variable {A : Type v} [AddCommGroup A]

/-- The shift of a tour whose steps `r` and `t` are even. -/
theorem shift_even {s r t : A} {m d : ℕ} {p : ℤ → A} {c : ℤ} (T : Tour s m d p c) (hd : 3 ≤ d)
    (φ : A →+ ZMod 2) (hs : φ s = 1) (hr : φ r = 0) (ht : φ t = 0)
    (le : graph s p ≤ circulantGraph {r, t}) : c % 2 = 0 := by
  have step : ∀ i : ℤ, φ (p (i + 1)) = φ (p i) := by
    intro i
    have h := le ((graph_adj T hd (i := i) (y := 0)).2 (Or.inl rfl))
    simp only [pt, zero_smul, add_zero, circulantGraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    rcases h.2 with (h | h) | (h | h) <;> have := congrArg φ h <;>
      simp only [map_sub, hr, ht] at this
    exacts [(sub_eq_zero.1 this).symm, (sub_eq_zero.1 this).symm, sub_eq_zero.1 this,
      sub_eq_zero.1 this]
  have all : ∀ n : ℕ, φ (p n) = φ (p 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← step n]; norm_cast
  have h := T.shift 0
  rw [zero_add] at h
  have h1 := congrArg φ h
  rw [all d, map_add, map_zsmul, hs, left_eq_add, zsmul_eq_mul, mul_one,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  exact Int.emod_eq_zero_of_dvd h1

/-- **One step of odd index, the two others even.** -/
theorem isHamiltonDecomposableInto_of_two_even [Finite A] {s r t : A}
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (φ : A →+ ZMod 2) (hs : φ s = 1) (hr : φ r = 0)
    (ht : φ t = 0) (hd : (AddSubgroup.zmultiples s).index % 2 = 1)
    (h3 : 3 ≤ (AddSubgroup.zmultiples s).index) (s2 : s + s ≠ 0)
    (hr' : r ∉ AddSubgroup.zmultiples s) (ht' : t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3
    := by
  have hm : addOrderOf s % 2 = 0 := by
    have h := congrArg φ (addOrderOf_nsmul_eq_zero s)
    rw [map_nsmul, hs, map_zero, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
    exact Nat.mod_eq_zero_of_dvd h
  have h4 : 4 ≤ addOrderOf s := by
    have h5 : addOrderOf s ≠ 2 := fun h => s2 (by
      rw [← two_nsmul, ← h]; exact addOrderOf_nsmul_eq_zero s)
    have := addOrderOf_pos s
    omega
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen h3
    (fun h => hr' (add_self_mem hd h)) (fun h => ht' (add_self_mem hd h)) h1 h2
  exact isHamiltonDecomposableInto_of_even_shifts T T' hd h3 hm h4
    (shift_even T h3 φ hs hr ht (hG ▸ le_sup_left)) (shift_even T' h3 φ hs hr ht (hG ▸
        le_sup_right))
    D (by rw [hG, circulantGraph_split])

end LiftedTours

namespace LayerStages

open SimpleGraph

/-- The notes that a step reaches are those whose number `gcd(s, n)` divides. -/
theorem natCast_notMem_zmultiples {n s x : ℕ} (h : ¬ Nat.gcd s n ∣ x) :
    (x : ZMod n) ∉ AddSubgroup.zmultiples (s : ZMod n) := by
  rintro ⟨z, hz⟩
  apply h
  have h1 := congrArg (ZMod.castHom (Nat.gcd_dvd_right s n) (ZMod (Nat.gcd s n))) hz
  simp only [zsmul_eq_mul, map_mul, map_intCast, map_natCast] at h1
  rw [(ZMod.natCast_eq_zero_iff s _).2 (Nat.gcd_dvd_left s n), mul_zero] at h1
  exact (ZMod.natCast_eq_zero_iff x _).1 h1.symm

/-- **An odd step and two even ones**, on a note clock with an even number of notes. The odd step
`s` makes three tours or more, and neither of the two others stays in one of them. -/
theorem isHamiltonDecomposableInto_of_two_even_clock {n s r t : ℕ} (hn : n % 2 = 0)
    (os : s % 2 = 1) (er : r % 2 = 0) (et : t % 2 = 0) (hr : 0 < r) (ht : 0 < t) (hs' : 2 * s < n)
    (hr' : 2 * r < n) (ht' : 2 * t < n) (hrt : r ≠ t)
    (hg : Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1) (h3 : 3 ≤ Nat.gcd s n) (dr : ¬ Nat.gcd s n ∣ r)
    (dt : ¬ Nat.gcd s n ∣ t) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
  have : NeZero n := ⟨by omega⟩
  have nz : ∀ k : ℕ, 0 < k → k < n → (k : ZMod n) ≠ 0 := fun k h1 h2 h =>
    absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff k n).1 h)) (by omega)
  have hidx := index_zmultiples_natCast (a := s) (N := n) (by omega)
  let φ : ZMod n →+ ZMod 2 := (ZMod.castHom (Nat.dvd_of_mod_eq_zero hn) (ZMod 2)).toAddMonoidHom
  have φv : ∀ x : ℕ, φ (x : ZMod n) = (x : ZMod 2) := fun x =>
    map_natCast (ZMod.castHom (Nat.dvd_of_mod_eq_zero hn) (ZMod 2)) x
  refine LiftedTours.isHamiltonDecomposableInto_of_two_even (closure_natCast_three hg) φ ?_ ?_ ?_ ?_
    (by rw [hidx]; exact h3) ?_ (natCast_notMem_zmultiples dr) (natCast_notMem_zmultiples dt)
    (fun h => hrt ?_) ?_
  · rw [φv, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']; exact os
  · rw [φv, ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero er
  · rw [φv, ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero et
  · rw [hidx]
    exact Nat.odd_iff.1 ((Nat.odd_iff.2 os).of_dvd_nat (Nat.gcd_dvd_left s n))
  · have := nz (s + s) (by omega) (by omega)
    rwa [Nat.cast_add] at this
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · have := nz (r + t) (by omega) (by omega)
    rwa [Nat.cast_add] at this

end LayerStages
