module

public import Mathlib.Data.ZMod.Units
public import MusicConjectures.Paths.BackbiteOneThreeData
public import MusicConjectures.Paths.BackbiteOre

/-!
# Steps 1 and 3, on any number of notes

**On a ring of `n` notes where a note moves by 1 or by 3, backbites link all rows, for every `n`**
(`backbiteLinked_one_three`); so do they for the steps `u` and `3 u` when the step `u` reaches every
note (`backbiteLinked_mul_three`). On 12 notes, `u = 5`: the rows by fourths and minor thirds
(`backbiteLinked_fourths_minorThirds`).

A backbite and the question come from A. Kazazi, *Connectivity of the reconfiguration graph of
Hamiltonian paths*, arXiv:2610.05068, p. 1; its Corollary 1.2 has the steps `1` and `2`. The proof
is ours.

* **Fewer joints.** The joints of a row are its steps of 3. From a row with a joint, backbites lead
  to one with fewer (`lower`): `BackbiteOneThreeCheck` has the argument, and the kernel checks its
  trees of cases here (`BackbiteOneThreeData`), one for 22 notes or more, the same read modulo `n`
  for 17 to 21, and one for each `n` from 9 to 16.
* **No joint left.** The row then goes round the ring of steps of 1, whose rows are linked
  (`IsLoop.linked_of_isHamPath`).
* **Up to 8 notes** each note is joined to at least half of the others, and Kazazi's Conjecture 7.8,
  proved in `BackbiteOre`, is enough.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

/-- If backbites always lead from a row with joints to one with fewer, they link all rows. -/
theorem IsLoop.backbiteLinked_of_lower {V : Type*} {G D : SimpleGraph V} (hD : IsLoop D)
    (hDG : D ≤ G) (h : ∀ l, IsHamPath G l → OneThree.Lower G D l) : BackbiteLinked G := by
  have key : ∀ l, IsHamPath G l → ∃ l', Linked G l l' ∧ IsHamPath D l' := by
    intro l hl
    induction hn : joints D l using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      subst hn
      rcases Nat.eq_zero_or_pos (joints D l) with h0 | h0
      · exact ⟨l, .refl, hl.1, hl.2.1, joints_eq_zero.mp h0⟩
      obtain ⟨l', h1, h2⟩ := h l hl h0
      obtain ⟨m, h3, h4⟩ := ih _ h2 l' (h1.isHamPath hl) rfl
      exact ⟨m, h1.trans h3, h4⟩
  intro l m hl hm
  obtain ⟨l', h1, h2⟩ := key l hl
  obtain ⟨m', h3, h4⟩ := key m hm
  exact (h1.trans (hD.linked_of_isHamPath hDG h2 h4)).trans (h3.symm hm)

namespace OneThree

/-- The two partial rows to start from: `0 1 ...` and `0 3 ...`. -/
def roots : List State := [[some 0, some 1, none], [some 0, some 3, none]]

theorem run_cert : run 0 (-8) 10 cert roots = true := by decide +kernel

theorem run_cert_mod : ∀ n ∈ [17, 18, 19, 20, 21], run n 0 (n - 1) cert roots = true := by
  decide +kernel

theorem run_cert9 : run 9 0 8 cert9 roots = true := by decide +kernel
theorem run_cert10 : run 10 0 9 cert10 roots = true := by decide +kernel
theorem run_cert11 : run 11 0 10 cert11 roots = true := by decide +kernel
theorem run_cert12 : run 12 0 11 cert12 roots = true := by decide +kernel
theorem run_cert13 : run 13 0 12 cert13 roots = true := by decide +kernel
theorem run_cert14 : run 14 0 13 cert14 roots = true := by decide +kernel
theorem run_cert15 : run 15 0 14 cert15 roots = true := by decide +kernel
theorem run_cert16 : run 16 0 15 cert16 roots = true := by decide +kernel

variable {n : ℕ}

/-- The notes seen from `s`, upwards (`u = 1`) or downwards (`u = -1`). -/
def see (s u : ZMod n) (a : ℤ) : ZMod n := s + u * a

theorem adj_ring (hn : 2 ≤ n) {v w : ZMod n} :
    (circulantGraph ({1} : Set (ZMod n))).Adj v w ↔ w = v + 1 ∨ w = v - 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  simp only [circulantGraph, fromRel_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · right; rw [← h]; abel
    · left; rw [← h]; abel
  · rintro (rfl | rfl) <;> simp [eq_sub_iff_add_eq]

theorem natCast_ne_zero (hn : 9 ≤ n) {k : ℕ} (h0 : 0 < k) (h9 : k < 9) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => by have := Nat.le_of_dvd h0 h; omega

theorem adj_oneThree (hn : 9 ≤ n) {v w : ZMod n} :
    (circulantGraph ({1, 3} : Set (ZMod n))).Adj v w ↔
      w = v + 1 ∨ w = v - 1 ∨ w = v + 3 ∨ w = v - 3 := by
  have h1 : (1 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero hn (k := 1) (by omega) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero hn (k := 3) (by omega) (by omega)
  simp only [circulantGraph, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  have e (k : ZMod n) : v - w = k ↔ w = v - k := by
    rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
  have e' (k : ZMod n) : w - v = k ↔ w = v + k := sub_eq_iff_eq_add'
  rw [e, e, e', e']
  constructor
  · tauto
  · intro h
    refine ⟨?_, by tauto⟩
    rintro rfl
    simp [h1, h3, eq_sub_iff_add_eq] at h

theorem see_inj {s u : ZMod n} (hu : u * u = 1) {a b : ℤ} (h : see s u a = see s u b) :
    (n : ℤ) ∣ a - b := by
  have h1 : u * a = u * b := add_left_cancel h
  have h2 : (a : ZMod n) = b := by
    have := congrArg (u * ·) h1
    simpa [← mul_assoc, hu] using this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h2, sub_self]

theorem line (hn : 9 ≤ n) (s : ZMod n) {u : ZMod n} (hu : u = 1 ∨ u = -1) :
    Line (circulantGraph ({1, 3} : Set (ZMod n))) (circulantGraph ({1} : Set (ZMod n)))
      (see s u) := by
  refine ⟨fun {a w} => ?_, fun {a w} => ?_, fun {a b} h h1 h2 => ?_⟩
  · rw [adj_oneThree hn]
    rcases hu with rfl | rfl <;> simp only [see] <;> push_cast <;> ring_nf
    tauto
  · rw [adj_ring (by omega)]
    rcases hu with rfl | rfl <;> simp only [see] <;> push_cast <;> ring_nf
    tauto
  · have h3 := see_inj (by rcases hu with rfl | rfl <;> simp) h
    have := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega)
    omega

theorem window_zero (hn : 22 ≤ n) (s : ZMod n) {u : ZMod n} (hu : u * u = 1) :
    Window 0 (-8) 10 (see s u) where
  mod a := by rw [Int.emod_zero]
  sep h1 h2 h3 h4 h5 h6 h := by
    have := Int.eq_zero_of_abs_lt_dvd (see_inj hu h) (by rw [abs_lt]; omega)
    rw [Int.emod_zero]; omega

theorem window_mod (s : ZMod n) {u : ZMod n} (hu : u * u = 1) :
    Window n 0 (n - 1) (see s u) where
  mod a := by simp [see, ZMod.intCast_mod]
  sep h1 h2 h3 h4 h5 h6 h := by
    have := Int.modEq_iff_dvd.mpr (see_inj hu h)
    rw [this, Int.emod_eq_of_lt h3 (by omega)]

/-- **Fewer joints**: backbites lead from a row with steps of 3 to one with fewer. -/
theorem lower (hn : 9 ≤ n) {l : List (ZMod n)}
    (hl : IsHamPath (circulantGraph ({1, 3} : Set (ZMod n))) l) :
    Lower (circulantGraph ({1, 3} : Set (ZMod n))) (circulantGraph ({1} : Set (ZMod n))) l := by
  rcases l with _ | ⟨s, _ | ⟨t, l⟩⟩
  · intro h; simp [joints] at h
  · intro h; simp [joints] at h
  obtain ⟨u, hu, r, hr, hf⟩ : ∃ u : ZMod n, (u = 1 ∨ u = -1) ∧ ∃ r ∈ roots,
      Fits (see s u) r (s :: t :: l) := by
    have fits : ∀ (u : ZMod n) (k : ℤ), t = s + u * k →
        Fits (see s u) [some 0, some k, none] (s :: t :: l) := fun u k h =>
      ⟨t :: l, by simp [see], l, by simp [see, h], l, [], by simp, rfl⟩
    rcases (adj_oneThree hn).mp (isChain_cons_cons.mp hl.2.2).1 with h | h | h | h
    · exact ⟨1, Or.inl rfl, _, by simp [roots], fits 1 1 (by simp [h])⟩
    · exact ⟨-1, Or.inr rfl, _, by simp [roots], fits (-1) 1 (by simp [h, sub_eq_add_neg])⟩
    · exact ⟨1, Or.inl rfl, _, by simp [roots], fits 1 3 (by simp [h])⟩
    · exact ⟨-1, Or.inr rfl, _, by simp [roots], fits (-1) 3 (by simp [h, sub_eq_add_neg])⟩
  have hu2 : u * u = 1 := by rcases hu with rfl | rfl <;> simp
  have hL := line hn s hu
  rcases Nat.lt_or_ge n 22 with h22 | h22
  swap
  · exact lower_of_run (window_zero h22 s hu2) hL run_cert (by simp [roots]) hr hl hf
  have key : ∀ ops, run n 0 (n - 1) ops roots = true →
      Lower (circulantGraph ({1, 3} : Set (ZMod n))) (circulantGraph ({1} : Set (ZMod n)))
        (s :: t :: l) := fun ops h =>
    lower_of_run (window_mod s hu2) hL h (by simp [roots]; omega) hr hl hf
  rcases Nat.lt_or_ge n 17 with h17 | h17
  swap
  · exact key cert (run_cert_mod n (by simp; omega))
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
    n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  · exact key _ run_cert9
  · exact key _ run_cert10
  · exact key _ run_cert11
  · exact key _ run_cert12
  · exact key _ run_cert13
  · exact key _ run_cert14
  · exact key _ run_cert15
  · exact key _ run_cert16

/-- The steps of 1 make one ring. -/
theorem isLoop_ring (hn : 3 ≤ n) : IsLoop (circulantGraph ({1} : Set (ZMod n))) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun v => ?_⟩, fun v => ?_⟩
  · rw [← ZMod.natCast_zmod_val v]
    induction v.val with
    | zero => simp
    | succ k ih =>
      exact ih.trans ((adj_ring (by omega)).mpr (Or.inl (by push_cast; rfl))).reachable
  · refine Set.ncard_eq_two.mpr ⟨v + 1, v - 1, fun h => ?_, by
      ext w; exact adj_ring (by omega)⟩
    have h1 : (2 : ZMod n) = 0 := by linear_combination h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h1
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    omega

end OneThree

/-- **Steps 1 and 3, on any number of notes**: backbites link all rows. (For `n = 0` the notes are
the integers, and there is no row.) -/
theorem backbiteLinked_one_three (n : ℕ) :
    BackbiteLinked (circulantGraph ({1, 3} : Set (ZMod n))) := by
  rcases Nat.lt_or_ge n 9 with h9 | h9
  · obtain rfl | h0 := Nat.eq_zero_or_pos n
    · intro l _ hl
      exact absurd (l.finite_toSet.subset fun v _ => hl.2.1 v) (Set.infinite_univ (α := ℤ))
    interval_cases n <;> exact backbiteLinked_of_ore _ (by decide)
  · refine (OneThree.isLoop_ring (by omega)).backbiteLinked_of_lower (fun v w h => ?_)
      fun l hl => OneThree.lower h9 hl
    rw [OneThree.adj_oneThree h9]
    exact ((OneThree.adj_ring (by omega)).mp h).elim Or.inl fun h => Or.inr (Or.inl h)

/-- **Steps `u` and `3 u`**, when `u` is coprime to the number of notes. -/
theorem backbiteLinked_mul_three {n : ℕ} (u : (ZMod n)ˣ) :
    BackbiteLinked (circulantGraph ({u.val, u.val * 3} : Set (ZMod n))) := by
  refine (backbiteLinked_one_three n).iso ⟨Units.mulLeft u, fun {v w} => ?_⟩
  have e (v w k : ZMod n) : u * v - u * w = u * k ↔ v - w = k := by
    rw [← mul_sub, Units.mul_right_inj]
  have e1 (v w : ZMod n) : u * v - u * w = u ↔ v - w = 1 := by simpa using e v w 1
  simp only [circulantGraph, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Units.mulLeft_apply, e, e1, ne_eq, Units.mul_right_inj]

/-- **Fourths and minor thirds**: on the 12 notes, backbites link all rows of steps 5 and 3. -/
theorem backbiteLinked_fourths_minorThirds :
    BackbiteLinked (circulantGraph ({5, 3} : Set (ZMod 12))) := by
  have h := backbiteLinked_mul_three (n := 12) (ZMod.unitOfCoprime 5 (by decide))
  have e : (5 : ZMod 12) * 3 = 3 := by decide
  simpa [e] using h

end Backbite
