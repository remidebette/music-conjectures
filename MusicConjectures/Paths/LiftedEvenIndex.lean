module

public import MusicConjectures.Paths.LiftedTwoOdd
public import MusicConjectures.Paths.OddSplit

/-!
# Six neighbours when a step makes an even number of tours

* **`LiftedTours.isHamiltonDecomposableInto_of_even_index`**: a step `s` whose multiples have an
  even index `d`, the four elements `r`, `-r`, `t`, `-t` different modulo `s`. Three Hamilton
  cycles, for `d ≥ 8`, and for `d = 6` when `s` has even order and `r`, `t` different parities.
* **`LayerStages.isHamiltonDecomposableInto_of_even_index_clock`**: the same on a note clock.

When `s` has odd order both bundles have an odd number of tours. When it has even order the parities
of the two shifts are known (`ShiftParity.lean`): different if `r` and `t` have different parities,
and both odd, by choice, if `r` and `t` are odd (`OddSplit.lean`). The bundles are then joined by
`LiftedLong.lean` or `LiftedTwoOdd.lean`.

These are cases of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119; the proofs
are ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph ColourSwitch

universe v

variable {A : Type v} [AddCommGroup A]

theorem gcd_odd {m : ℕ} {c : ℤ} (h : m % 2 = 1 ∨ c % 2 = 1) : Int.gcd c m % 2 = 1 := by
  by_contra h1
  have h2 : 2 ∣ Int.gcd c m := by omega
  rcases h with h | h
  · have h3 : (2 : ℤ) ∣ m := (Int.natCast_dvd_natCast.2 h2).trans (Int.gcd_dvd_right c m)
    omega
  · have h3 : (2 : ℤ) ∣ c := (Int.natCast_dvd_natCast.2 h2).trans (Int.gcd_dvd_left c m)
    omega

/-- **A step of even index.** -/
theorem isHamiltonDecomposableInto_of_even_index [Finite A] {s r t e : A} {c₀ : ℤ} {a b : ℕ}
    (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (E : Tour s (addOrderOf s) (AddSubgroup.zmultiples s).index (fun i => i • e) c₀)
    (hc₀ : addOrderOf s % 2 = 0 → c₀ % 2 = 1) (ha : r = a • e) (hb : t = b • e)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (d6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hm : 3 ≤ addOrderOf s) (hr : r + r ∉ AddSubgroup.zmultiples s)
    (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r - t ∉ AddSubgroup.zmultiples s)
    (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (big : 8 ≤ (AddSubgroup.zmultiples s).index ∨ addOrderOf s % 2 = 0 ∧ (a + b) % 2 = 1)
    (par : addOrderOf s % 2 = 0 → a % 2 = 1 ∨ b % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have z := zero_mem (AddSubgroup.zmultiples s)
  have r2 : r + r ≠ 0 := fun h => hr (h ▸ z)
  have t2 : t + t ≠ 0 := fun h => ht (h ▸ z)
  have n1 : r ≠ t := fun h => h1 (by rw [h, sub_self]; exact z)
  have n2 : r + t ≠ 0 := fun h => h2 (h ▸ z)
  rw [circulantGraph_split]
  obtain ⟨p, c, q, c', T, T', D, hG⟩ := exists_tours gen (by omega) hr ht n1 n2
  have hA := apart_of_steps D hG hr ht h1 h2
  rcases Nat.mod_two_eq_zero_or_one (addOrderOf s) with m2 | m2
  swap
  · exact isHamiltonDecomposableInto_of_two_odd T T' hd (by omega) hm (gcd_odd (Or.inl m2))
      (gcd_odd (Or.inl m2)) D hA (by rw [hG])
  rcases Nat.mod_two_eq_zero_or_one (a + b) with ab | ab
  swap
  · have h3 := shift_add_eq T T' (by omega) m2 E (hc₀ m2) ha hb r2 t2 n1 n2 D hG
    rcases Int.emod_two_eq_zero_or_one c with h | h
    · exact isHamiltonDecomposableInto_of_odd_even' T' T hd d6 m2 (by omega) (by omega) h D.symm
        hA.symm (by rw [sup_comm (graph s q), hG])
    · exact isHamiltonDecomposableInto_of_odd_even' T T' hd d6 m2 (by omega) h (by omega) D hA
        (by rw [hG])
  have c0 : ∀ {x : A}, cls s x = 0 → x ∈ AddSubgroup.zmultiples s := fun {x} =>
    (QuotientAddGroup.eq_zero_iff x).1
  have st : Steps (cls s r) (cls s t) := ⟨fun h => hr (c0 h), fun h => ht (c0 h),
    fun h => h1 (c0 (sub_eq_zero.2 h)), fun h => h2 (c0 h)⟩
  have par := par m2
  obtain ⟨p, c, q, c', T, T', D, hG, o, o'⟩ := exists_odd_tours
    (d := (AddSubgroup.zmultiples s).index) gen E.order (by omega) rfl st m2 E
    (hc₀ m2) ha hb (by omega) (by omega)
  exact isHamiltonDecomposableInto_of_two_odd T T' hd (by omega) hm (gcd_odd (Or.inr o))
    (gcd_odd (Or.inr o')) D (apart_of_steps D hG hr ht h1 h2) (by rw [hG])

end LiftedTours

namespace LayerStages

open SimpleGraph LiftedTours

/-- The notes `0, 1, 2, …`, modulo the step `s`. -/
theorem exists_unit_tour {n s : ℕ} (hs : 0 < s) (hn : 0 < n) : ∃ c₀ : ℤ,
    Tour (s : ZMod n) (addOrderOf (s : ZMod n)) (AddSubgroup.zmultiples (s : ZMod n)).index
      (fun i => i • (1 : ZMod n)) c₀ ∧ (addOrderOf (s : ZMod n) % 2 = 0 → c₀ % 2 = 1) := by
  have : NeZero n := ⟨by omega⟩
  have hidx := index_zmultiples_natCast (a := s) (N := n) hn
  have card : addOrderOf (s : ZMod n) * Nat.gcd s n = n := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (s : ZMod n))
    rwa [Nat.card_zmultiples, hidx, Nat.card_zmod] at this
  have hg : 0 < Nat.gcd s n := Nat.gcd_pos_of_pos_left _ hs
  have bez := Nat.gcd_eq_gcd_ab s n
  refine ⟨Nat.gcdA s n, ?_, fun h => ?_⟩
  · refine tour_step (fun y => addOrderOf_dvd_iff_zsmul_eq_zero.symm) ?_ (fun x => ?_) fun i h => ?_
    · rw [hidx]
      have := congrArg (Int.cast : ℤ → ZMod n) bez
      push_cast at this
      simp only [ZMod.natCast_self, zero_mul, add_zero] at this
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_natCast, this, mul_comm]
    · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨z, by simp⟩
    · obtain ⟨z, hz⟩ := h
      rw [hidx]
      have h1 := congrArg (ZMod.castHom (Nat.gcd_dvd_right s n) (ZMod (Nat.gcd s n))) hz
      simp only [zsmul_eq_mul, map_mul, map_intCast, map_natCast, mul_one] at h1
      rw [(ZMod.natCast_eq_zero_iff s _).2 (Nat.gcd_dvd_left s n), mul_zero] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1.symm
  · obtain ⟨s', hs'⟩ := Nat.gcd_dvd_left s n
    generalize Nat.gcdA s n = x at bez ⊢
    generalize Nat.gcdB s n = y at bez
    generalize Nat.gcd s n = g at *
    generalize addOrderOf (s : ZMod n) = m at *
    obtain ⟨m', rfl⟩ : 2 ∣ m := by omega
    have h1 : (g : ℤ) * (s' * x + 2 * m' * y) = g * 1 := by
      have e1 : (s : ℤ) = g * s' := by exact_mod_cast hs'
      have e2 : (n : ℤ) = 2 * m' * g := by exact_mod_cast card.symm
      rw [e1, e2] at bez
      linear_combination -bez
    have h2 := mul_left_cancel₀ (show (g : ℤ) ≠ 0 by omega) h1
    by_contra h3
    obtain ⟨x', rfl⟩ : (2 : ℤ) ∣ x := by omega
    have : 2 * ((s' : ℤ) * x' + m' * y) = 1 := by linear_combination h2
    omega

/-- **A step that makes an even number `d` of tours**, on a note clock: `r`, `-r`, `t`, `-t` are
different modulo `d`, and `d ≥ 8`, or `d = 6` with an even number of notes in each tour and `r`, `t`
of different parities. -/
theorem isHamiltonDecomposableInto_of_even_index_clock {n s r t : ℕ} (hs : 0 < s)
    (hs' : 2 * s < n) (hg : Nat.gcd (Nat.gcd s r) (Nat.gcd t n) = 1) (hd : Nat.gcd s n % 2 = 0)
    (d6 : 6 ≤ Nat.gcd s n) (hr : ¬ Nat.gcd s n ∣ 2 * r) (ht : ¬ Nat.gcd s n ∣ 2 * t)
    (h1 : r % Nat.gcd s n ≠ t % Nat.gcd s n) (h2 : ¬ Nat.gcd s n ∣ r + t)
    (big : 8 ≤ Nat.gcd s n ∨ n / Nat.gcd s n % 2 = 0 ∧ (r + t) % 2 = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (circulantGraph {(s : ZMod n), (r : ZMod n), (t : ZMod n)}) 3 := by
  have : NeZero n := ⟨by omega⟩
  have hidx := index_zmultiples_natCast (a := s) (N := n) (by omega)
  have card : addOrderOf (s : ZMod n) * Nat.gcd s n = n := by
    have := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (s : ZMod n))
    rwa [Nat.card_zmultiples, hidx, Nat.card_zmod] at this
  have quot : n / Nat.gcd s n = addOrderOf (s : ZMod n) :=
    Nat.div_eq_of_eq_mul_left (by omega) card.symm
  rw [quot] at big
  obtain ⟨c₀, E, hc₀⟩ := exists_unit_tour (n := n) hs (by omega)
  have out := fun {x : ℕ} (h : ¬ Nat.gcd s n ∣ x) => natCast_notMem_zmultiples h
  refine isHamiltonDecomposableInto_of_even_index (closure_natCast_three hg) E hc₀ (a := r) (b := t)
    (by simp) (by simp) (by rwa [hidx]) (by rwa [hidx]) ?_ ?_ ?_ ?_ ?_ (by rwa [hidx]) fun _ => ?_
  · have h3 : Nat.gcd s n ≤ s := Nat.gcd_le_left _ hs
    by_contra h4
    have : addOrderOf (s : ZMod n) * Nat.gcd s n ≤ 2 * Nat.gcd s n :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [← Nat.cast_add, ← two_mul]; exact out hr
  · rw [← Nat.cast_add, ← two_mul]; exact out ht
  · intro h
    apply h1
    obtain ⟨z, hz⟩ := h
    have h3 := congrArg (ZMod.castHom (Nat.gcd_dvd_right s n) (ZMod (Nat.gcd s n))) hz
    simp only [zsmul_eq_mul, map_mul, map_sub, map_intCast, map_natCast] at h3
    rw [(ZMod.natCast_eq_zero_iff s _).2 (Nat.gcd_dvd_left s n), mul_zero, eq_comm,
      sub_eq_zero] at h3
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h3
  · rw [← Nat.cast_add]; exact out h2
  · by_contra h
    have e1 : 2 ∣ Nat.gcd s n := by omega
    have : 2 ∣ Nat.gcd (Nat.gcd s r) (Nat.gcd t n) :=
      Nat.dvd_gcd (Nat.dvd_gcd (e1.trans (Nat.gcd_dvd_left _ _)) (by omega))
        (Nat.dvd_gcd (by omega) (e1.trans (Nat.gcd_dvd_right _ _)))
    omega

end LayerStages
