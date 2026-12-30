module

public import MusicConjectures.Paths.LiftedSwitchGroup

/-!
# Three steps that change side, lines of odd length

A finite commutative group with a homomorphism to `ZMod 2` that sends the three steps `s`, `r`, `t`
to 1. The classes modulo `s` are laid out in an even number of lines of the step `r`, of odd length
`L`, with one square switched between each line and the next and none between the last and the first
(`FourNeighbours.lean`).

* `isHamiltonDecomposableInto_of_odd_cuts`: once round a line, `L r` is an odd multiple of `s`, so
  the tour of the colour of `r` changes its way once on each line: at the switch above it on an
  even line, at the switch below it on an odd one (`cut`). The number `κ i` keeps account of the
  changes from line to line. If the ways agree at a square between the last line and the first, one
  square at a single height (`LiftedSwitchGroup.lean`) leaves three closed tours.
* **`isHamiltonDecomposableInto_of_odd_order`**: `r`, `-r`, `t`, `-t` are different modulo `s`,
  whose multiples have even index, 6 or more. The order of `r` modulo `s` is odd, and the subgroup
  of `s, t` has odd index, not larger than that of `s, r` and smaller than that order
  (or that order is 3 and the subgroup of `s, r` has index 6 or more). Then the graph of the three
  steps splits into three Hamilton cycles.

This is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119, when the
index is 8 or more; the proof is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph ColourSwitch SwitchedTorus

universe v

variable {A : Type v} [AddCommGroup A] {s r t : A}

/-- The place of a line where the tour changes its way. -/
def cut (w : ℕ → ℤ) (i : ℕ) : ℤ := if i % 2 = 0 then w i else w (i - 1)

/-- How many times the cut of the line `i` was passed at the place `j`. -/
def turns (L : ℤ) (w : ℕ → ℤ) (i : ℕ) (j : ℤ) : ℤ := (j - cut w i - 1) / L

theorem turns_add {L : ℤ} (hL : 0 < L) (w : ℕ → ℤ) (i : ℕ) (j n : ℤ) :
    turns L w i (j + n * L) = turns L w i j + n := by
  rw [turns, turns, show j + n * L - cut w i - 1 = j - cut w i - 1 + n * L by ring,
    Int.add_mul_ediv_right _ _ hL.ne']

theorem turns_succ {L : ℤ} (hL : 0 < L) (w : ℕ → ℤ) (i : ℕ) {j : ℤ} (h : ¬ L ∣ j - cut w i) :
    turns L w i (j + 1) = turns L w i j := by
  have e1 := Int.emod_nonneg (j - cut w i) hL.ne'
  have e2 := Int.emod_lt_of_pos (j - cut w i) hL
  have e3 : (j - cut w i) % L ≠ 0 := fun h' => h (Int.dvd_of_emod_eq_zero h')
  have e4 := Int.emod_add_mul_ediv (j - cut w i) L
  rw [turns, turns, show j + 1 - cut w i - 1 = j - cut w i by ring]
  symm
  exact ((Int.ediv_emod_unique hL (r := (j - cut w i) % L - 1)).2
    ⟨by linarith, by omega, by omega⟩).1

/-- **Lines of odd length, the squares between the last and the first not switched.** -/
theorem isHamiltonDecomposableInto_of_odd_cuts [Finite A]
    (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 1) (φt : φ t = 1) {L c : ℤ} {H : ℕ} {w : ℕ → ℤ}
    (G : Grid (cls s r) (cls s t) L H c) (good : Grid.GoodAt (cls s r) (cls s t) H w)
    (oL : L % 2 = 1) (oH : H % 2 = 1) (hw : ∀ i, i + 1 < H → ¬ L ∣ w (i + 1) - w i) {κ : ℕ → ℤ}
    (hκ : ∀ i < H, (turns L w (i + 1) (w i) + κ (i + 1) - turns L w i (w i) - κ i) % 2 = 0)
    {j : ℤ} (j1 : ¬ L ∣ j - w (H - 1)) (j2 : ¬ L ∣ j + c - w 0)
    (hj : ∀ l : ℤ, (H + 1 - c - l) % 2 = 0 →
      (l + turns L w 0 (j + c) + κ 0 - (H + turns L w H j + κ H)) % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have L3 := G.three_le
  have L0 : 0 < L := by omega
  have c0 : ∀ {x : A}, cls s x = 0 → x ∈ AddSubgroup.zmultiples s := fun {x} =>
    (QuotientAddGroup.eq_zero_iff x).1
  have φsm : ∀ y : ℤ, φ (y • s) = y := fun y => by rw [map_zsmul, φs, zsmul_one]
  have z2 : ∀ {y : ℤ}, (y : ZMod 2) = 0 ↔ y % 2 = 0 := fun {y} => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  have eqz : ∀ {y y' : ℤ}, (y - y') % 2 = 0 → (y : ZMod 2) = y' := fun h => by
    rw [← sub_eq_zero, ← Int.cast_sub]; exact z2.2 h
  have eqz1 : ∀ {y y' : ℤ}, (y - (y' + 1)) % 2 = 0 → (y : ZMod 2) = y' + 1 := fun h => by
    rw [eqz h]; push_cast; rfl
  -- the places of the lines
  let P : ℕ → ℤ → A := fun i j => i • t + j • r
  have cP : ∀ i j (y : ℤ), cls s (P i j + y • s) = place (cls s r) (cls s t) i j := fun i j y =>
    (cls_eq.2 ⟨-y, by module⟩ : cls s (P i j + y • s) = cls s (P i j)).trans rfl
  have Pr : ∀ i j, P i j + r = P i (j + 1) := fun i j => by simp only [P]; module
  have Pt : ∀ i j, P i j + t = P (i + 1) j := fun i j => by simp only [P]; module
  obtain ⟨la, hla⟩ : ∃ la : ℤ, L • r = la • s := by
    obtain ⟨y, hy⟩ := c0 (x := L • r) G.period
    exact ⟨y, hy.symm⟩
  obtain ⟨lb, hlb⟩ : ∃ lb : ℤ, (H + 1) • t = c • r + lb • s := by
    obtain ⟨y, hy⟩ := c0 (x := (H + 1) • t - c • r) (sub_eq_zero.2 G.wrap)
    exact ⟨y, by rw [show y • s = _ from hy]; abel⟩
  have ola : (la - 1) % 2 = 0 := by
    have : ((la - L : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [← φsm, ← hla, map_zsmul, φr, zsmul_one, sub_self]
    have := z2.1 this
    omega
  have elb : (H + 1 - c - lb) % 2 = 0 := z2.1 (by
    have := congrArg φ hlb
    rw [map_add, map_nsmul, map_zsmul, φr, φt, φsm, zsmul_one, nsmul_one] at this
    push_cast at this ⊢
    linear_combination this)
  have PL : ∀ i j (n : ℤ), P i (j + n * L) = P i j + (n * la) • s := fun i j n => by
    simp only [P, add_smul, mul_smul, hla]; abel
  have PH : ∀ j, P H j + t = P 0 (j + c) + lb • s := fun j => by
    rw [Pt]; simp only [P, hlb, add_smul]; rw [zero_smul]; abel
  -- the way of the tour
  have rep : ∀ x : A, ∃ i ≤ H, ∃ j y : ℤ, x = P i j + y • s := fun x => by
    obtain ⟨i, hi, j, h⟩ := G.surj (cls s x)
    obtain ⟨y, hy⟩ := cls_eq.1 (h.trans (show _ = cls s (P i j) from rfl)).symm
    exact ⟨i, hi, j, y, hy⟩
  choose I hI J Y hx using rep
  let E : ℕ → ℤ → ℤ := fun i j => i + turns L w i j + κ i
  let F : A → ZMod 2 := fun x => ((Y x + E (I x) (J x) : ℤ) : ZMod 2)
  have key : ∀ i ≤ H, ∀ j y : ℤ, F (P i j + y • s) = ((y + E i j : ℤ) : ZMod 2) := by
    intro i hi j y
    have h := hx (P i j + y • s)
    have h3 := congrArg (cls s) h
    rw [cP, cP] at h3
    obtain ⟨h5, n, hn⟩ := G.inj _ hi _ (hI _) _ _ h3
    simp only [F]
    generalize I (P i j + y • s) = i' at *
    generalize J (P i j + y • s) = j' at *
    generalize Y (P i j + y • s) = y' at *
    subst h5
    obtain rfl : j = j' + n * L := by linarith
    rw [PL, add_assoc, ← add_smul, add_right_inj, ← sub_eq_zero, ← sub_smul,
      ← addOrderOf_dvd_iff_zsmul_eq_zero] at h
    have h6 := (show (2 : ℤ) ∣ addOrderOf s by omega).trans h
    refine eqz ?_
    simp only [E, turns_add L0]
    obtain ⟨u, hu⟩ : ∃ u, la = 2 * u + 1 := ⟨(la - 1) / 2, by omega⟩
    rw [hu, show n * (2 * u + 1) + y - y' = 2 * (n * u) + (n + y - y') by ring] at h6
    generalize n * u = nu at h6
    omega
  have mem : ∀ {i j}, i ≤ H → (place (cls s r) (cls s t) i j ∈
      Grid.corners (cls s r) (cls s t) H w ↔ i < H ∧ L ∣ j - w i) :=
    fun hi => G.mem_corners (by omega) hi
  have up : ∀ i < H, ∀ j, L ∣ j - w i →
      (turns L w (i + 1) j + κ (i + 1) - turns L w i j - κ i) % 2 = 0 := by
    rintro i hi j ⟨n, hn⟩
    obtain rfl : j = w i + n * L := by linarith
    have := hκ i hi
    rw [turns_add L0, turns_add L0]
    omega
  refine isHamiltonDecomposableInto_of_run hm h4 hd hd6 hr ht h1 h2 φ φs φr φt G good (F := F)
    (fun x => ?_) (fun x a b => ?_) (fun x a => ?_) (fun x a => ?_) j1 j2 fun v hv => ?_
  · obtain ⟨i, hi, j, y, rfl⟩ : ∃ i ≤ H, ∃ j y : ℤ, x = P i j + y • s :=
      ⟨_, hI x, _, _, hx x⟩
    rw [show P i j + y • s + s = P i j + (y + 1) • s by module, key i hi, key i hi]
    push_cast; ring
  · obtain ⟨i, hi, j, y, rfl⟩ : ∃ i ≤ H, ∃ j y : ℤ, x = P i j + y • s :=
      ⟨_, hI x, _, _, hx x⟩
    rw [cP, mem hi] at a
    rw [add_right_comm, Pr, key i hi, key i hi]
    have : turns L w i (j + 1) = turns L w i j := by
      refine turns_succ L0 w i fun h => ?_
      rcases Nat.mod_two_eq_zero_or_one i with h' | h'
      · rw [cut, ite_eq_left h'] at h
        exact a ⟨by omega, h⟩
      · rw [cut, ite_eq_right (by omega)] at h
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        refine b ?_
        rw [← Pt, show P k j + t + y • s - t = P k j + y • s by abel, cP, mem (by omega)]
        exact ⟨by omega, h⟩
    simp only [E, this]
  · obtain ⟨i, hi, j, y, rfl⟩ : ∃ i ≤ H, ∃ j y : ℤ, x = P i j + y • s :=
      ⟨_, hI x, _, _, hx x⟩
    rw [cP, mem hi] at a
    have := up i a.1 j a.2
    rw [add_right_comm, Pt, key (i + 1) a.1, key i hi]
    refine eqz1 ?_
    simp only [E]
    push_cast; omega
  · obtain ⟨i, hi, j, y, rfl⟩ : ∃ i ≤ H, ∃ j y : ℤ, x = P i j + y • s :=
      ⟨_, hI x, _, _, hx x⟩
    rw [cP, mem hi] at a
    have := up i a.1 j a.2
    rw [add_right_comm (P i j), Pr, add_right_comm, Pt, key (i + 1) a.1, key i hi]
    refine eqz1 ?_
    simp only [E]
    rcases Nat.mod_two_eq_zero_or_one i with h' | h'
    · -- both lines have the same cut
      have e : ∀ j, turns L w (i + 1) j = turns L w i j := fun j => by
        simp only [turns, cut, h', show ¬ (i + 1) % 2 = 0 by omega, ite_true, ite_false,
          add_tsub_cancel_right]
      rw [e] at this ⊢
      push_cast; omega
    · have e1 := turns_succ L0 w i (j := j) (by
        rw [cut, ite_eq_right (by omega)]
        intro h
        refine hw (i - 1) (by omega) ?_
        rw [show i - 1 + 1 = i by omega]
        have := Int.dvd_sub h a.2
        rwa [show j - w (i - 1) - (j - w i) = w i - w (i - 1) by ring] at this)
      have e2 := turns_succ L0 w (i + 1) (j := j) (by
        rw [cut, ite_eq_left (by omega)]
        intro h
        refine hw i (by omega) ?_
        have := Int.dvd_sub a.2 h
        rwa [show j - w i - (j - w (i + 1)) = w (i + 1) - w i by ring] at this)
      rw [e1, e2]
      push_cast; omega
  · obtain ⟨y, rfl⟩ := cls_eq.1 (hv.trans (show _ = cls s (P H j) from rfl)).symm
    rw [add_right_comm, PH, add_assoc, ← add_smul, key 0 (by omega), key H le_rfl]
    refine eqz ?_
    have := hj lb elb
    simp only [E]
    push_cast; omega

/-- The numbers `κ` for a staircase after `2 r` gaps in zigzag. -/
theorem turns_word {L : ℤ} {r i : ℕ} (L3 : 3 ≤ L) :
    (turns L (word r) (i + 1) (word r i) + (((i + 1 - 2 * r) / 2 : ℕ) : ℤ)
      - turns L (word r) i (word r i) - (((i - 2 * r) / 2 : ℕ) : ℤ)) % 2 = 0 := by
  have f0 : ∀ {z : ℤ}, 0 ≤ z → z < L → z / L = 0 := fun h h' => Int.ediv_eq_zero_of_lt h h'
  have f1 : ∀ {z : ℤ}, -L ≤ z → z < 0 → z / L = -1 := fun {z} h h' =>
    ((Int.ediv_emod_unique (by omega) (r := z + L)).2 ⟨by ring, by omega, by omega⟩).1
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp only [turns, cut, h, show ¬ (i + 1) % 2 = 0 by omega, ite_true, ite_false,
      add_tsub_cancel_right]
    omega
  · simp only [turns, cut, show ¬ i % 2 = 0 by omega, show (i + 1) % 2 = 0 by omega, ite_true,
      ite_false]
    rcases Nat.lt_or_ge i (2 * r) with h' | h'
    · have e1 : word r i = 1 := by simp only [word]; split_ifs; omega
      have e2 : word r (i - 1) = 0 := by simp only [word]; split_ifs <;> omega
      have e3 : word r (i + 1) = 0 := by simp only [word]; split_ifs <;> omega
      rw [e1, e2, e3]
      omega
    · have e1 : word r i = (i - 2 * r : ℕ) := by simp only [word]; split_ifs <;> omega
      have e2 : word r (i - 1) = (i - 2 * r : ℕ) - 1 := by
        simp only [word]; split_ifs <;> omega
      have e3 : word r (i + 1) = (i - 2 * r : ℕ) + 1 := by
        simp only [word]; split_ifs <;> omega
      rw [e1, e2, e3, f1 (by omega) (by omega), f0 (by omega) (by omega)]
      omega

/-- A square between the last line and the first that the tour passes the same way. -/
theorem exists_square {L c : ℤ} {g H : ℕ} (og : g % 2 = 1) (oL : L % 2 = 1) (oH : H % 2 = 1)
    (L3 : 3 ≤ L) (gc : (g : ℤ) ≤ c % L) (gL : (g : ℤ) ≤ L - c % L)
    (h : (1 + (g - 1) / 2 + c % L) % 2 = 1 ∨ (g : ℤ) + c % L < L) :
    ∃ j : ℤ, ¬ L ∣ j - (g - 1) ∧ ¬ L ∣ j + c ∧ ∀ l : ℤ, (H + 1 - c - l) % 2 = 0 →
      (l + (j + c - 1) / L - (H + (j - (g - 1) - 1) / L + (g - 1) / 2)) % 2 = 0 := by
  have f0 : ∀ {z : ℤ}, 0 ≤ z → z < L → z / L = 0 := fun h h' => Int.ediv_eq_zero_of_lt h h'
  have f1 : ∀ {z : ℤ}, L ≤ z → z < 2 * L → z / L = 1 := fun {z} h h' =>
    ((Int.ediv_emod_unique (by omega) (r := z - L)).2 ⟨by ring, by omega, by omega⟩).1
  have hc := Int.emod_add_mul_ediv c L
  obtain ⟨k, hk⟩ : ∃ k, L = 2 * k + 1 := ⟨L / 2, by omega⟩
  have hp : c % L + 2 * (k * (c / L)) + c / L = c := by
    have : L * (c / L) = 2 * (k * (c / L)) + c / L := by
      conv_lhs => rw [show L * (c / L) = (2 * k + 1) * (c / L) by rw [← hk]]
      ring
    linarith
  have fl : ∀ j, (j + c - 1) / L = (j + c % L - 1) / L + c / L := fun j => by
    rw [← Int.add_mul_ediv_right _ _ (show L ≠ 0 by omega)]
    congr 1
    linarith
  have dv : ∀ j, L ∣ j + c ↔ L ∣ j + c % L := fun j => by
    rw [show j + c = j + c % L + L * (c / L) by linarith]
    exact (Int.dvd_add_left (Int.dvd_mul_right _ _))
  generalize k * (c / L) = u at hp
  generalize c / L = q at *
  generalize c % L = e at *
  have none : ∀ {z : ℤ}, 0 < z → z < L → ¬ L ∣ z := fun h h' h3 => by
    have := Int.le_of_dvd h h3; omega
  by_cases h3 : (1 + ((g : ℤ) - 1) / 2 + e) % 2 = 1
  · refine ⟨L - 1, none (by omega) (by omega), ?_, fun l hl => ?_⟩
    · rw [dv]
      intro h'
      have := Int.dvd_sub h' (dvd_refl L)
      exact none (by omega) (by omega) this
    · rw [fl, f1 (by omega) (by omega), f0 (by omega) (by omega)]
      omega
  · have h5 := h.resolve_left h3
    refine ⟨g, none (by omega) (by omega), ?_, fun l hl => ?_⟩
    · rw [dv]; exact none (by omega) (by omega)
    · rw [fl, f0 (by omega) (by omega), f0 (by omega) (by omega)]
      omega

/-- Lines of odd length, `t` not leading back to the same places. -/
theorem isHamiltonDecomposableInto_of_odd_grid [Finite A]
    (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 1) (φt : φ t = 1) {L c : ℤ} {H : ℕ}
    (st : Steps (cls s r) (cls s t)) (G : Grid (cls s r) (cls s t) L H c)
    (oL : L % 2 = 1) (oH : H % 2 = 1) (og : Int.gcd c L % 2 = 1) (gH : Int.gcd c L ≤ H)
    (gL : (Int.gcd c L : ℤ) < L) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have L3 := G.three_le
  -- the switches, for `t` or for `-t`
  have main : ∀ {t : A} {c : ℤ}, Grid (cls s r) (cls s t) L H c → φ t = 1 →
      t + t ∉ AddSubgroup.zmultiples s → r - t ∉ AddSubgroup.zmultiples s →
      r + t ∉ AddSubgroup.zmultiples s → Steps (cls s r) (cls s t) → Int.gcd c L % 2 = 1 →
      Int.gcd c L ≤ H → (Int.gcd c L : ℤ) ≤ c % L → (Int.gcd c L : ℤ) ≤ L - c % L →
      ((1 + ((Int.gcd c L : ℤ) - 1) / 2 + c % L) % 2 = 1 ∨ (Int.gcd c L : ℤ) + c % L < L) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
    intro t c G φt ht h1 h2 st og gH gc gL h
    have good := G.good_odd st rfl og oH gH
    generalize Int.gcd c L = g at *
    obtain ⟨j, j1, j2, hj⟩ := exists_square (H := H) og oL oH L3 gc gL h
    obtain ⟨n, hn⟩ : ∃ n, (H - g) / 2 = n := ⟨_, rfl⟩
    rw [hn] at good
    have w0 : word n 0 = 0 := by simp only [word]; split_ifs <;> omega
    have wH : word n (H - 1) = g - 1 := by simp only [word]; split_ifs <;> omega
    refine isHamiltonDecomposableInto_of_odd_cuts hm h4 hd hd6 hr ht h1 h2 φ φs φr φt G good oL oH
      (fun i _ => not_dvd_word_step L3 n i) (κ := fun i => (((i - 2 * n) / 2 : ℕ) : ℤ))
      (fun i _ => turns_word L3) (j := j) (by rwa [wH])
      (by rwa [w0, sub_zero]) fun l hl => ?_
    have := hj l hl
    simp only [turns, cut, show ¬ H % 2 = 0 by omega, ite_false, Nat.zero_mod, ite_true, w0, wH,
      sub_zero]
    omega
  have hgL : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
  have hgc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have e1 := Int.emod_nonneg c (show L ≠ 0 by omega)
  have e2 := Int.emod_lt_of_pos c (show 0 < L by omega)
  have e0 : c % L ≠ 0 := fun h => by
    have := (Int.gcd_eq_right_iff_dvd (a := c) (b := L) (by omega)).2 (Int.dvd_of_emod_eq_zero h)
    omega
  have hge : (Int.gcd c L : ℤ) ∣ c % L := by
    rw [Int.emod_def]; exact Int.dvd_sub hgc (hgL.mul_right _)
  have gc := Int.le_of_dvd (by omega) hge
  have gL' := Int.le_of_dvd (by omega) (Int.dvd_sub hgL hge)
  by_cases h : (1 + ((Int.gcd c L : ℤ) - 1) / 2 + c % L) % 2 = 1 ∨ (Int.gcd c L : ℤ) + c % L < L
  · exact main G φt ht h1 h2 st og gH gc gL' h
  · push Not at h
    have e3 : (-c) % L = L - c % L := by
      rw [Int.neg_emod, ite_eq_right (fun h' => e0 (Int.emod_eq_zero_of_dvd h'))]
      simp [Int.natAbs_of_nonneg (show 0 ≤ L by omega)]
    rw [circulantGraph_neg_right (t := t)]
    refine main (c := -c) G.neg (by rw [map_neg, φt]; decide)
      (fun h => ht (by have := neg_mem h; convert this using 1; abel)) (by rwa [sub_neg_eq_add])
      (by rwa [← sub_eq_add_neg]) st.neg ?_ ?_ ?_ ?_ ?_ <;> rw [Int.neg_gcd] <;> omega

/-- The switches 0, 1, 0, 1, ..., 0, 1, 2, 0, 1 between `H + 1` lines of length 3. -/
def threes (H i : ℕ) : ℤ :=
  if i + 3 = H then 2 else if i + 2 = H then 0 else if i + 1 = H then 1 else
    if i = H then 0 else (i : ℤ) % 2

/-- The numbers `κ` for these switches. -/
theorem turns_threes {H i : ℕ} (oH : H % 2 = 1) (H5 : 5 ≤ H) (hi : i < H) :
    (turns 3 (threes H) (i + 1) (threes H i) + (if i + 1 + 3 < H then 0 else 1 : ℤ)
      - turns 3 (threes H) i (threes H i) - (if i + 3 < H then 0 else 1 : ℤ)) % 2 = 0 := by
  have big : ∀ k, k + 3 < H → threes H k = (k : ℤ) % 2 := fun k h => by
    simp only [threes]; split_ifs <;> omega
  have a3 : ∀ k, k + 3 = H → threes H k = 2 := fun k h => by simp only [threes, h, ite_true]
  have a2 : ∀ k, k + 2 = H → threes H k = 0 := fun k h => by
    simp only [threes]; split_ifs <;> omega
  have a1 : ∀ k, k + 1 = H → threes H k = 1 := fun k h => by
    simp only [threes]; split_ifs <;> omega
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp only [turns, cut, h, show ¬ (i + 1) % 2 = 0 by omega, ite_true, ite_false,
      add_tsub_cancel_right]
    split_ifs <;> omega
  · simp only [turns, cut, show ¬ i % 2 = 0 by omega, show (i + 1) % 2 = 0 by omega, ite_true,
      ite_false]
    obtain h' | h' | h' : i + 2 = H ∨ i + 4 = H ∨ i + 5 < H := by omega
    · rw [a2 i h', a3 (i - 1) (by omega), a1 (i + 1) (by omega)]
      split_ifs <;> omega
    · rw [big i (by omega), big (i - 1) (by omega), a3 (i + 1) (by omega)]
      split_ifs <;> omega
    · rw [big i (by omega), big (i - 1) (by omega), big (i + 1) (by omega)]
      split_ifs <;> omega

/-- When the lines have length 3, each line between two different switches is one piece. -/
theorem closed_three {α : Type*} {f : ℕ → ℤ → α} {c : ℤ} {H : ℕ} {w : ℕ → ℤ}
    (hf : ∀ i j, f i (j + 3) = f i j) (S : Strip f 3 H w) (hc : (3 : ℤ) ∣ c)
    (wrap : ∀ x, f H x = f 0 (x + c)) (H2 : 2 ≤ H)
    (hw : ∀ i, i + 1 < H → ¬ (3 : ℤ) ∣ w (i + 1) - w i) (hw0 : ¬ (3 : ℤ) ∣ w (H - 1) - w 0) :
    ∀ i ≤ H, ∀ j, f i j = f 0 0 := by
  have pd : ∀ i {x y : ℤ}, (3 : ℤ) ∣ x - y → f i x = f i y := fun i _ _ h =>
    periodic_of_dvd (hf i) h
  -- three neighbouring places, two pairs of them joined
  have full : ∀ i {a b : ℤ}, f i a = f i (a + 1) → f i b = f i (b + 1) → ¬ (3 : ℤ) ∣ b - a →
      ∀ x y, f i x = f i y := by
    intro i a b ha hb hab
    have all : ∀ x, f i x = f i (a + 1) := fun x => by
      by_cases h : (3 : ℤ) ∣ b - (a + 1)
      · rw [pd i h, pd i (x := b + 1) (y := a + 2) (by omega)] at hb
        rcases (by omega : (3 : ℤ) ∣ x - a ∨ (3 : ℤ) ∣ x - (a + 1) ∨ (3 : ℤ) ∣ x - (a + 2))
          with h' | h' | h' <;> rw [pd i h']
        · exact ha
        · exact hb.symm
      · rw [pd i (x := b) (y := a + 2) (by omega), pd i (x := b + 1) (y := a) (by omega)] at hb
        rcases (by omega : (3 : ℤ) ∣ x - a ∨ (3 : ℤ) ∣ x - (a + 1) ∨ (3 : ℤ) ∣ x - (a + 2))
          with h' | h' | h' <;> rw [pd i h']
        · exact ha
        · exact hb.trans ha
    intro x y
    rw [all x, all y]
  have inner : ∀ i, i + 1 < H → ∀ x y, f (i + 1) x = f (i + 1) y := fun i hi =>
    full (i + 1) (S.right i (by omega)) (S.left (i + 1) hi) (hw i hi)
  have first : ∀ x y, f 0 x = f 0 y := by
    refine full 0 (S.left 0 (by omega)) (b := w (H - 1)) ?_ hw0
    have := S.right (H - 1) (by omega)
    rw [show H - 1 + 1 = H by omega, wrap, wrap, pd 0 (y := w (H - 1)) (by omega),
      pd 0 (x := w (H - 1) + 1 + c) (y := w (H - 1) + 1) (by omega)] at this
    exact this
  have link : ∀ i < H, f i (w i + 2) = f (i + 1) (w i + 2) := fun i hi =>
    S.row i hi _ (by omega) (by omega)
  have low : ∀ i < H, ∀ j, f i j = f 0 0 := by
    intro i
    induction i with
    | zero => exact fun _ j => first _ _
    | succ i ih =>
      intro hi j
      rw [inner i hi j (w i + 2), ← link i (by omega)]
      exact ih (by omega) _
  intro i hi j
  rcases Nat.lt_or_ge i H with h | h
  · exact low i h j
  · obtain rfl : i = H := by omega
    rw [wrap]; exact first _ _

/-- **Lines of length 3**, 6 of them or more, and `t` leads back to the same places. -/
theorem isHamiltonDecomposableInto_of_three [Finite A]
    (hm : addOrderOf s % 2 = 0) (h4 : 4 ≤ addOrderOf s)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s)
    (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 1) (φt : φ t = 1) {c : ℤ} {H : ℕ}
    (st : Steps (cls s r) (cls s t)) (G : Grid (cls s r) (cls s t) 3 H c)
    (oH : H % 2 = 1) (H5 : 5 ≤ H) (hc : (3 : ℤ) ∣ c) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have w0 : threes H 0 = 0 := by simp only [threes]; split_ifs <;> omega
  have w1 : threes H (H - 1) = 1 := by simp only [threes]; split_ifs <;> omega
  have hw : ∀ i < H, ¬ (3 : ℤ) ∣ threes H (i + 1) - threes H i := fun i hi => by
    simp only [threes]; split_ifs <;> omega
  have good : Grid.GoodAt (cls s r) (cls s t) H (threes H) :=
    G.good_open st _ hw fun f hf S wrap => closed_three hf S hc wrap (by omega)
      (fun i hi => hw i (by omega)) (by rw [w0, w1]; norm_num)
  refine isHamiltonDecomposableInto_of_odd_cuts hm h4 hd hd6 hr ht h1 h2 φ φs φr φt G good
    (by norm_num) oH (fun i hi => hw i (by omega)) (κ := fun i => if i + 3 < H then 0 else 1)
    (fun i hi => turns_threes oH H5 hi) (j := 2) (by rw [w1]; norm_num)
    (by rw [w0]; omega) fun l hl => ?_
  simp only [turns, cut, show ¬ H % 2 = 0 by omega, ite_false, Nat.zero_mod, ite_true, w0, w1,
    show ¬ H + 3 < H by omega, show 0 + 3 < H by omega]
  omega

/-- **Three steps that change side, lines of odd length.** -/
theorem isHamiltonDecomposableInto_of_odd_order [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (φ : A →+ ZMod 2) (φs : φ s = 1) (φr : φ r = 1)
    (φt : φ t = 1) (s2 : s + s ≠ 0) (hd : (AddSubgroup.zmultiples s).index % 2 = 0)
    (hd6 : 6 ≤ (AddSubgroup.zmultiples s).index) (hL : addOrderOf (cls s r) % 2 = 1)
    (ot : (AddSubgroup.closure {s, t}).index % 2 = 1)
    (le : (AddSubgroup.closure {s, t}).index ≤ (AddSubgroup.closure {s, r}).index)
    (lt : (AddSubgroup.closure {s, t}).index < addOrderOf (cls s r) ∨
      addOrderOf (cls s r) = 3 ∧ 6 ≤ (AddSubgroup.closure {s, r}).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s)
    (h1 : r - t ∉ AddSubgroup.zmultiples s) (h2 : r + t ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨hm, h4⟩ := order_of_side φ φs s2
  obtain ⟨st, gen'⟩ := steps_of_closure gen hr ht h1 h2
  obtain ⟨L, H, c, G, hH⟩ := exists_grid_index st gen'
  obtain ⟨L', H', c', G', hH'⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  have L3 := G.three_le
  have hLo : L = addOrderOf (cls s r) := by
    refine Int.dvd_antisymm (by omega) (by omega) ?_
      (addOrderOf_dvd_iff_zsmul_eq_zero.2 G.period)
    have := (G.inj 0 (by omega) 0 (by omega) (addOrderOf (cls s r)) 0 (by
      simp [place, addOrderOf_nsmul_eq_zero])).2
    simpa using this
  have oH : H % 2 = 1 := by
    have e1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (cls s r))
    rw [Nat.card_zmultiples, hH] at e1
    have e2 : (addOrderOf (cls s r) * (H + 1)) % 2 = 0 := by rw [e1]; exact hd
    rw [Nat.mul_mod, hL] at e2
    omega
  rw [index_zmultiples_cls] at hH hH'
  have g1 := G.gcd_dvd G'
  rw [← hH'] at g1
  have g2 := Nat.le_of_dvd (by omega) g1
  have og : Int.gcd c L % 2 = 1 := by
    obtain ⟨k, hk⟩ := g1
    rcases Nat.mod_two_eq_zero_or_one (Int.gcd c L) with h | h
    · rw [hk, Nat.mul_mod, h] at ot; omega
    · exact h
  have oL : L % 2 = 1 := by omega
  by_cases gL : (Int.gcd c L : ℤ) < L
  · exact isHamiltonDecomposableInto_of_odd_grid hm h4 hd hd6 hr ht h1 h2 φ φs φr φt st G oL oH og
      (by omega) gL
  · obtain ⟨h3, h6⟩ := lt.resolve_left (by omega)
    obtain rfl : L = 3 := by omega
    refine isHamiltonDecomposableInto_of_three hm h4 hd hd6 hr ht h1 h2 φ φs φr φt st G oH
      (by omega) ?_
    have hgL : (Int.gcd c 3 : ℤ) ∣ 3 := Int.gcd_dvd_right ..
    have hgc : (Int.gcd c 3 : ℤ) ∣ c := Int.gcd_dvd_left ..
    have := Int.le_of_dvd (by norm_num) hgL
    rwa [show (Int.gcd c 3 : ℤ) = 3 by omega] at hgc

end LiftedTours
