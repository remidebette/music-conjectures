module

public import MusicConjectures.Chords.TetradPeriodic
public import MusicConjectures.Chords.TetradThirdPair

/-!
# Four-note chords with a third and two notes in line with it

The chord `{0, t, x, -2x}` on `n = 3t` degrees. Walks of one and two steps do not tell the third `t`
from the intervals `2x` and `2x + t`, so the theorem of `TetradThirdPair` does not apply as it is.

Say that two degrees are near when the numbers of walks of one and two steps between them are those
of a third. Two degrees a third apart have three common near degrees, and the other pairs of near
degrees have at most two. A relabelling that keeps the numbers of walks keeps these numbers of
common near degrees too, so it sends thirds to thirds (`settled_third_line`).

It is a step towards the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar
graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), by another
proof.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- The number of ways to write an interval as a sum of two intervals with the property `P`. -/
def twoSteps (P : ZMod n → Prop) [DecidablePred P] (v : ZMod n) : ℕ :=
  (univ.filter fun w => P w ∧ P (v - w)).card

theorem twoSteps_neg (P : ZMod n → Prop) [DecidablePred P] (hP : ∀ w, P (-w) ↔ P w) (v : ZMod n) :
    twoSteps P (-v) = twoSteps P v := by
  refine card_bij (fun w _ => -w) ?_ (fun _ _ _ _ h => neg_injective h) ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨(hP w).mpr hw.1, (hP _).mp (by rw [show -(v - -w) = -v - w by ring]; exact hw.2)⟩
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨-w, ?_, neg_neg w⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(hP w).mpr hw.1, (hP _).mp (by rw [show -(-v - -w) = v - w by ring]; exact hw.2)⟩

/-- A relabelling that turns the property `P` into the property `Q` keeps these numbers. -/
theorem twoSteps_map (P Q : ZMod n → Prop) [DecidablePred P] [DecidablePred Q]
    (f : Equiv.Perm (ZMod n)) (h : ∀ x y, Q (f y - f x) ↔ P (y - x)) (x y : ZMod n) :
    twoSteps Q (f y - f x) = twoSteps P (y - x) := by
  symm
  refine card_bij (fun w _ => f (x + w) - f x) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rw [h, show f y - f x - (f (x + w) - f x) = f y - f (x + w) by ring, h, add_sub_cancel_left,
      show y - (x + w) = y - x - w by ring]
    exact hw
  · intro w _ w' _ e
    exact add_left_cancel (f.injective (sub_left_injective e))
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨z, hz⟩ := f.surjective (v + f x)
    have hv' : v = f z - f x := by rw [hz]; ring
    refine ⟨z - x, ?_, by rw [add_sub_cancel, hv']⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← h, ← hv', show y - x - (z - x) = y - z by ring, ← h,
      show f y - f z = f y - f x - v by rw [hv']; ring]
    exact hv

/-- The numbers of walks of one and two steps are those of the interval `t`. -/
def Near (A : Finset (ZMod n)) (t d : ZMod n) : Prop :=
  walks A 1 0 d = walks A 1 0 t ∧ walks A 2 0 d = walks A 2 0 t

instance (A : Finset (ZMod n)) (t : ZMod n) : DecidablePred (Near A t) := fun _ => by
  unfold Near; infer_instance

variable {t : ℕ}

/-- The six near intervals, as combinations of `t` and `x`. -/
def nearCoeffs : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 2), (0, -2), (1, 2), (-1, -2)]

/-- A combination of `t` and `x` that is zero has the coefficients zero, the first one up to a
multiple of 3, unless `x` has a small order. -/
theorem combination_ne_zero (hn : n = 3 * t) {x : ZMod n} (h12 : 12 * x ≠ 0) (h18 : 18 * x ≠ 0)
    {a b : ℤ} (hab : ¬ (b = 0 ∧ 3 ∣ a)) (hb : b = 0 ∨ 3 * b ∣ 12 ∨ 3 * b ∣ 18) :
    (a : ZMod n) * t + b * x ≠ 0 := by
  intro h
  have t3 := three_mul_third hn
  have hx : ((3 * b : ℤ) : ZMod n) * x = 0 := by
    push_cast; linear_combination 3 * h - (a : ZMod n) * t3
  rcases hb with rfl | ⟨k, hk⟩ | ⟨k, hk⟩
  · have ha : ¬ (3 : ℤ) ∣ a := fun h => hab ⟨rfl, h⟩
    have h0 : (a : ZMod n) * t = 0 := by linear_combination h
    obtain ⟨u, v, huv⟩ : IsCoprime (3 : ℤ) a := (Int.prime_three.coprime_iff_not_dvd).mpr ha
    have huv' : (u : ZMod n) * 3 + v * a = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod n) huv
    exact third_ne_zero hn (by linear_combination -(t : ZMod n) * huv' + (u : ZMod n) * t3 + v * h0)
  · refine h12 ?_
    have : (12 : ZMod n) = ((3 * b : ℤ) : ZMod n) * k := by
      have := congrArg (Int.cast : ℤ → ZMod n) hk
      push_cast at this ⊢
      exact this
    rw [this]; linear_combination (k : ZMod n) * hx
  · refine h18 ?_
    have : (18 : ZMod n) = ((3 * b : ℤ) : ZMod n) * k := by
      have := congrArg (Int.cast : ℤ → ZMod n) hk
      push_cast at this ⊢
      exact this
    rw [this]; linear_combination (k : ZMod n) * hx

theorem neg_mem_nearCoeffs : ∀ p ∈ nearCoeffs, -p ∈ nearCoeffs := by decide

theorem near_pairs₁ : ∀ p ∈ nearCoeffs, ∀ q ∈ nearCoeffs, p = (-1, 0) ∨ p = (1, 2) ∨
    ¬ (2 - p.2 - q.2 = 0 ∧ 3 ∣ 0 - p.1 - q.1) ∧
      (2 - p.2 - q.2 = 0 ∨ 3 * (2 - p.2 - q.2) ∣ 12 ∨ 3 * (2 - p.2 - q.2) ∣ 18) := by
  decide +kernel

theorem near_pairs₂ : ∀ p ∈ nearCoeffs, ∀ q ∈ nearCoeffs, p = (1, 0) ∨ p = (0, 2) ∨
    ¬ (2 - p.2 - q.2 = 0 ∧ 3 ∣ 1 - p.1 - q.1) ∧
      (2 - p.2 - q.2 = 0 ∨ 3 * (2 - p.2 - q.2) ∣ 12 ∨ 3 * (2 - p.2 - q.2) ∣ 18) := by
  decide +kernel

/-- Among the six near intervals, only a third and its opposite are a sum of two near intervals in
three ways. -/
theorem third_of_twoSteps (hn : n = 3 * t) {x : ZMod n} (h12 : 12 * x ≠ 0) (h18 : 18 * x ≠ 0)
    (P : ZMod n → Prop) [DecidablePred P]
    (hP : ∀ d, P d ↔ ∃ p ∈ nearCoeffs, d = (p.1 : ZMod n) * t + p.2 * x) {d : ZMod n} (hd : P d)
    (h3 : twoSteps P d = twoSteps P t) : d = t ∨ d = -t := by
  have t3 := three_mul_third hn
  have hneg : ∀ w, P (-w) ↔ P w := by
    have : ∀ w, P w → P (-w) := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := (hP w).mp hw
      refine (hP _).mpr ⟨-p, neg_mem_nearCoeffs p hp, ?_⟩
      simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring
    exact fun w => ⟨fun h => neg_neg w ▸ this _ h, this w⟩
  have three : 3 ≤ twoSteps P (t : ZMod n) := by
    have hsub : ({-(t : ZMod n), -(2 * x), 2 * x + t} : Finset (ZMod n)) ⊆
        univ.filter fun w => P w ∧ P ((t : ZMod n) - w) := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rw [mem_filter, hP, hP]
      refine ⟨mem_univ _, ?_⟩
      rcases hw with rfl | rfl | rfl
      · exact ⟨⟨(-1, 0), by decide, by push_cast; ring⟩,
          ⟨(-1, 0), by decide, by push_cast; linear_combination t3⟩⟩
      · exact ⟨⟨(0, -2), by decide, by push_cast; ring⟩, ⟨(1, 2), by decide, by push_cast; ring⟩⟩
      · exact ⟨⟨(1, 2), by decide, by push_cast; ring⟩, ⟨(0, -2), by decide, by push_cast; ring⟩⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_insert_of_notMem, card_pair]
    · intro h; exact h12 (by linear_combination -3 * h - t3)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => h12 (by linear_combination 6 * h + 2 * t3),
        fun h => h12 (by linear_combination -6 * h - 4 * t3)⟩
  have two₁ : twoSteps P (2 * x) ≤ 2 := by
    refine (card_le_card (t := {-(t : ZMod n), 2 * x + t}) ?_).trans card_le_two
    intro w hw
    rw [mem_filter, hP, hP] at hw
    obtain ⟨-, ⟨p, hp, rfl⟩, q, hq, h⟩ := hw
    simp only [mem_insert, mem_singleton]
    rcases near_pairs₁ p hp q hq with rfl | rfl | ⟨h₁, h₂⟩
    · left; push_cast; ring
    · right; push_cast; ring
    · exact absurd (by push_cast; linear_combination h) (combination_ne_zero hn h12 h18 h₁ h₂)
  have two₂ : twoSteps P (2 * x + t) ≤ 2 := by
    refine (card_le_card (t := {(t : ZMod n), 2 * x}) ?_).trans card_le_two
    intro w hw
    rw [mem_filter, hP, hP] at hw
    obtain ⟨-, ⟨p, hp, rfl⟩, q, hq, h⟩ := hw
    simp only [mem_insert, mem_singleton]
    rcases near_pairs₂ p hp q hq with rfl | rfl | ⟨h₁, h₂⟩
    · left; push_cast; ring
    · right; push_cast; ring
    · exact absurd (by push_cast; linear_combination h) (combination_ne_zero hn h12 h18 h₁ h₂)
  obtain ⟨p, hp, rfl⟩ := (hP d).mp hd
  have no₁ : (p.1 : ZMod n) * t + p.2 * x ≠ 2 * x := fun h => by rw [h] at h3; omega
  have no₂ : (p.1 : ZMod n) * t + p.2 * x ≠ -(2 * x) := fun h => by
    rw [h, twoSteps_neg P hneg] at h3; omega
  have no₃ : (p.1 : ZMod n) * t + p.2 * x ≠ 2 * x + t := fun h => by rw [h] at h3; omega
  have no₄ : (p.1 : ZMod n) * t + p.2 * x ≠ -(2 * x + t) := fun h => by
    rw [h, twoSteps_neg P hneg] at h3; omega
  simp only [nearCoeffs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · left; push_cast; ring
  · right; push_cast; ring
  · exact absurd (by push_cast; ring) no₁
  · exact absurd (by push_cast; ring) no₂
  · exact absurd (by push_cast; ring) no₃
  · exact absurd (by push_cast; ring) no₄

/-- **The chord `{0, t, x, -2x}` with a third `t` of the note clock is determined by the nerve of
its cover up to an affine map**, when walks of one and two steps confuse the third with the
intervals `2x` and `2x + t` and their opposites only, and `x` has no small order. -/
theorem settled_third_line (hn : n = 3 * t) {x : ZMod n} (h12 : 12 * x ≠ 0) (h18 : 18 * x ≠ 0)
    (hA : ({0, (t : ZMod n), x, -(2 * x)} : Finset (ZMod n)).card = 4)
    (hs : share {0, (t : ZMod n), x, -(2 * x)} 0 t ≤ 2)
    (hP : ∀ d, Near {0, (t : ZMod n), x, -(2 * x)} t d ↔
      ∃ p ∈ nearCoeffs, d = (p.1 : ZMod n) * t + p.2 * x) :
    Settled ({0, (t : ZMod n), x, -(2 * x)} : Finset (ZMod n)) := by
  by_cases hper : Function.Injective fun y : ZMod n =>
      ({0, (t : ZMod n), x, -(2 * x)} : Finset (ZMod n)).image (y - ·)
  swap
  · exact settled_of_period hA hper
  intro B hB hN
  refine affineEquiv_of_nerveIso_thirdPair_of_map hn hA hper hs (fun f hf => ?_)
    (fun h => h12 (by linear_combination -2 * h)) (fun h => h18 (by linear_combination -2 * h))
    hB hN
  have t3 := three_mul_third hn
  set A : Finset (ZMod n) := {0, (t : ZMod n), x, -(2 * x)} with hAdef
  let Q : ZMod n → Prop := fun v => walks B 1 0 v = walks A 1 0 t ∧ walks B 2 0 v = walks A 2 0 t
  have hQ : ∀ y z, Q (f z - f y) ↔ Near A t (z - y) := fun y z => by
    simp only [Q, Near, hf]
  have hQneg : ∀ w, Q (-w) ↔ Q w := fun w => by simp only [Q, walks_neg]
  have hPneg : ∀ w, Near A t (-w) ↔ Near A t w := fun w => by simp only [Near, walks_neg]
  refine map_third_of_reflect hn f fun u d z hd hz => ?_
  have near_d : Near A t d ∧ twoSteps (Near A t) d = twoSteps (Near A t) t := by
    rcases hd with rfl | rfl
    · exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rw [show 2 * (t : ZMod n) = -t by linear_combination t3]
      exact ⟨(hPneg _).mpr ⟨rfl, rfl⟩, twoSteps_neg _ hPneg _⟩
  have e : u + d - u = d := add_sub_cancel_left u d
  have near_z : Near A t (z - u) := by
    rw [← hQ, hz, hQneg, hQ, e]; exact near_d.1
  have steps : twoSteps (Near A t) (z - u) = twoSteps (Near A t) t := by
    rw [← twoSteps_map (Near A t) Q f hQ, hz, twoSteps_neg Q hQneg, twoSteps_map _ Q f hQ, e,
      near_d.2]
  rcases third_of_twoSteps hn h12 h18 (Near A t) hP near_z steps with h | h
  · exact .inl h
  · exact .inr (by linear_combination h - t3)

end OrbitCover
