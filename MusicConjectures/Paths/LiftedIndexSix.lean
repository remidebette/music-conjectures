module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import MusicConjectures.Paths.LiftedOddLines
public import MusicConjectures.Paths.LiftedOddOrder
public import MusicConjectures.Paths.LiftedOneSide
public import MusicConjectures.Paths.LiftedOrderFour
public import MusicConjectures.Paths.LiftedSameClassAll
public import MusicConjectures.Paths.LiftedWhole

/-!
# A step of index 6

Three steps `s`, `r`, `t` generate a finite commutative group, the multiples of `s` have index 6,
and `r`, `-r`, `t`, `-t` are different modulo `s`. The classes modulo `s` are then `ZMod 6`, and
up to signs and order `r` is 1 and `t` is 2. So `6 r = a s` and `t = 2 r + b s`.

* The classes are split into the cycles `0 2 3 4 5 1` and `0 5 3 1 2 4` (`exists_six_tours`). The
  first climbs `a + 2 b` steps, the second comes back at the same height.
* `s` of even order, `a` odd: one shift is odd and the other even (`LiftedLong.lean`).
* `s` of even order, `a` even: a single square joins everything (`LiftedOneSide.lean` for `b` even,
  `LiftedOddLines.lean` for `b` odd).
* `s` of odd order: the layout of `LiftedJoin.lean`, with one gap left beside the block. The second
  tour passes through the columns 2, 5, 3 in two ways, with the heights `b` and `-b` between
  its ends. One of the two is even modulo the order of `s`, and it fits (`fits_six`).

Main results.

* **`isHamiltonDecomposableInto_of_index_six`**: three Hamilton cycles, for every such group.
* **`isHamiltonDecomposableInto_of_even_index_six_le`**: with the earlier files, for every even
  index 6 or more and every order of `s`, when neither `2 r` nor `2 t` is a multiple of `s`.

This is a case of E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 3.4 p. 119. The proof
is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

/-! ### The layout for an odd order -/

section fits

variable {A : Type v} [AddCommGroup A] {s : A}

/-- **Six classes.** The columns 2, 5, 3, the second bundle with one tour for each height. -/
theorem fits_six {m k j : ℕ} {c a b e : ℤ} (hm : 3 ≤ m) (hk : 1 ≤ k) (hk' : 2 * k < m)
    (hj : 2 * j + 1 = m) (hg : Int.gcd c m = 2 * k + 1) (e0 : 0 ≤ e) (em : e < m)
    (ev : e % 2 = 0) (he : (m : ℤ) ∣ b - a - e) : Fits s m 6 k j c 5 3 a b := by
  have r3 : rL (-(2 * k + 1 : ℕ)) k 0 1 5 3 3 = -1 := by
    rw [rL, ite_eq_left rfl]; push_cast; ring
  have P : Layout m 6 k c (-1) (-1) 5 3 3 4 6 (rL (-(2 * k + 1 : ℕ)) k 0 1 5 3) :=
    { lo3 := by omega
      loY := by omega
      Yhi := by omega
      hiu := by omega
      ud := by omega
      hid := by omega
      x3 := by omega
      xd := by omega
      xY := by omega
      cover := fun g hg => by omega
      free := by unfold Used; omega
      side := fun g h1 h2 => by unfold Used at h1 h2; omega
      wrap := fun h => by unfold Used at h; omega
      below := fun h => by omega
      above := fun _ => r3 }
  refine ⟨-a, -1, -1, 3, 4, 6, _, P, fun p T => connectedL (x := 5) T (by omega) (by omega)
    (by omega) (by omega) hm hk hg hk (Or.inl rfl) (Int.dvd_neg.2 (dvd_refl _)) (g₀ := 3) rfl
    (P.heights hk' hm), Or.inl ⟨?_, ?_⟩⟩
  · rintro y ⟨i, hi, h1⟩ ⟨i', hi', h2⟩
    have := small (Int.dvd_sub h1 h2) (by omega) (by omega)
    omega
  · rintro y ⟨i, hi, h1⟩
    suffices ¬ (m : ℤ) ∣ y - -1 from ⟨this, this⟩
    intro h2
    have h3 := Int.dvd_add (Int.dvd_sub h2 h1) (Int.dvd_neg.2 he)
    have h4 := small (z := 2 * i + 2 + e - m) (by
      convert Int.dvd_sub h3 (dvd_refl (m : ℤ)) using 1; ring) (by omega) (by omega)
    omega

end fits

/-! ### The two tours -/

variable {A : Type v} [AddCommGroup A] {s r t : A}

/-- The first places of the first tour, and the one where it comes back. -/
def placesP (r t : A) : ℕ → A
  | 0 => 0
  | 1 => t
  | 2 => t + r
  | 3 => t + 2 • r
  | 4 => t + 3 • r
  | 5 => 2 • t + 3 • r
  | _ => 2 • t + 2 • r

/-- The first places of the second tour, that comes back where it starts. -/
def placesQ (r t : A) : ℕ → A
  | 0 => 0
  | 1 => -r
  | 2 => -r - t
  | 3 => -r - 2 • t
  | 4 => -(2 • t)
  | 5 => -t
  | _ => 0

/-- The step of the first tour from each class. -/
def stepP (r t : A) : ZMod 6 → A := ![t, -r, r, r, r, t]

/-- The step of the second tour from each class. -/
def stepQ (r t : A) : ZMod 6 → A := ![-r, r, t, -t, t, -t]

/-- **The two tours**, `r` and `t` in the classes 1 and 2. -/
theorem exists_six_tours [Finite A] (e : A ⧸ AddSubgroup.zmultiples s ≃+ ZMod 6)
    (er : e (cls s r) = 1) (et : e (cls s t) = 2) {c : ℤ} (hc : 2 • t + 2 • r = c • s) :
    ∃ p q : ℤ → A, Tour s (addOrderOf s) 6 p c ∧ Tour s (addOrderOf s) 6 q 0 ∧
      (∀ n : ℕ, n < 6 → p n = placesP r t n) ∧ (∀ n : ℕ, n < 6 → q n = placesQ r t n) ∧
      Disjoint (graph s p) (graph s q) ∧ graph s p ⊔ graph s q = circulantGraph {r, t} := by
  let ψ : A →+ ZMod 6 := e.toAddMonoidHom.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))
  have hψ : ∀ x, e (cls s x) = ψ x := fun _ => rfl
  have ψr : ψ r = 1 := er
  have ψt : ψ t = 2 := et
  have eq : ∀ {x y}, cls s x = cls s y ↔ ψ x = ψ y := fun {x y} => e.injective.eq_iff.symm
  obtain ⟨p, T, hp, G⟩ := exists_tour_through (s := s) (σ := fun X => stepP r t (e X))
    (P := placesP r t) (d := 6) (c := c) (by omega) rfl
    (fun n hn => by
      rw [hψ]
      interval_cases n <;>
        simp only [placesP, map_add, map_nsmul, map_zero, ψr, ψt]
      · change t = 0 + t; abel
      · change t + r = t + r; rfl
      · change t + 2 • r = t + r + r; abel
      · change t + 3 • r = t + 2 • r + r; abel
      · change 2 • t + 3 • r = t + 3 • r + t; abel
      · change 2 • t + 2 • r = 2 • t + 3 • r + -r; abel) hc
    (fun x => by
      have : ∀ k : ZMod 6, k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 1 := by decide
      simp only [eq]
      rcases this (ψ x) with h | h | h | h | h | h
      exacts [⟨0, by omega, by rw [h]; simp [placesP]⟩,
        ⟨1, by omega, by rw [h]; simp [placesP, ψt]⟩,
        ⟨2, by omega, by rw [h]; simp only [placesP, map_add, ψt, ψr]; decide⟩,
        ⟨3, by omega, by rw [h]; simp only [placesP, map_add, map_nsmul, ψt, ψr]; decide⟩,
        ⟨4, by omega, by rw [h]; simp only [placesP, map_add, map_nsmul, ψt, ψr]; decide⟩,
        ⟨5, by omega, by rw [h]; simp only [placesP, map_add, map_nsmul, ψt, ψr]; decide⟩])
    (fun n hn n' hn' h => by
      rw [eq] at h
      interval_cases n <;> interval_cases n' <;>
        simp only [placesP, map_add, map_nsmul, map_zero, ψr, ψt] at h ⊢ <;> revert h <;> decide)
  obtain ⟨q, T', hq, G'⟩ := exists_tour_through (s := s) (σ := fun X => stepQ r t (e X))
    (P := placesQ r t) (d := 6) (c := 0) (by omega) rfl
    (fun n hn => by
      rw [hψ]
      interval_cases n <;>
        simp only [placesQ, map_sub, map_neg, map_nsmul, map_zero, ψr, ψt]
      · change -r = 0 + -r; abel
      · change -r - t = -r + -t; abel
      · change -r - 2 • t = -r - t + -t; abel
      · change -(2 • t) = -r - 2 • t + r; abel
      · change -t = -(2 • t) + t; abel
      · change 0 = -t + t; abel) (by simp [placesQ])
    (fun x => by
      have : ∀ k : ZMod 6, k = 0 ∨ k = 5 ∨ k = 3 ∨ k = 1 ∨ k = 2 ∨ k = 4 := by decide
      simp only [eq]
      rcases this (ψ x) with h | h | h | h | h | h
      exacts [⟨0, by omega, by rw [h]; simp [placesQ]⟩,
        ⟨1, by omega, by rw [h]; simp only [placesQ, map_neg, ψr]; decide⟩,
        ⟨2, by omega, by rw [h]; simp only [placesQ, map_sub, map_neg, ψt, ψr]; decide⟩,
        ⟨3, by omega, by rw [h]; simp only [placesQ, map_sub, map_neg, map_nsmul, ψt, ψr]; decide⟩,
        ⟨4, by omega, by rw [h]; simp only [placesQ, map_neg, map_nsmul, ψt]; decide⟩,
        ⟨5, by omega, by rw [h]; simp only [placesQ, map_neg, ψt]; decide⟩])
    (fun n hn n' hn' h => by
      rw [eq] at h
      interval_cases n <;> interval_cases n' <;>
        simp only [placesQ, map_sub, map_neg, map_nsmul, map_zero, ψr, ψt] at h ⊢ <;>
          revert h <;> decide)
  refine ⟨p, q, T, T', hp, hq, ?_, ?_⟩
  · rw [disjoint_left]
    intro x w h h'
    simp only [G, G', hψ] at h h'
    have two : ∀ k : ZMod 6, ψ (stepP r t k) ≠ ψ (stepQ r t k) := by
      intro k
      fin_cases k
      · change ψ t ≠ ψ (-r); rw [map_neg, ψr, ψt]; decide
      · change ψ (-r) ≠ ψ r; rw [map_neg, ψr]; decide
      · change ψ r ≠ ψ t; rw [ψr, ψt]; decide
      · change ψ r ≠ ψ (-t); rw [map_neg, ψr, ψt]; decide
      · change ψ r ≠ ψ t; rw [ψr, ψt]; decide
      · change ψ t ≠ ψ (-t); rw [map_neg, ψt]; decide
    have opp : ∀ k : ZMod 6, ψ (stepP r t k) + ψ (stepQ r t (k + ψ (stepP r t k))) ≠ 0 := by
      intro k
      fin_cases k
      · change ψ t + ψ (stepQ r t (0 + ψ t)) ≠ 0
        rw [ψt]; change 2 + ψ t ≠ 0; rw [ψt]; decide
      · change ψ (-r) + ψ (stepQ r t (1 + ψ (-r))) ≠ 0
        rw [map_neg, ψr]; change -1 + ψ (-r) ≠ 0; rw [map_neg, ψr]; decide
      · change ψ r + ψ (stepQ r t (2 + ψ r)) ≠ 0
        rw [ψr]; change 1 + ψ (-t) ≠ 0; rw [map_neg, ψt]; decide
      · change ψ r + ψ (stepQ r t (3 + ψ r)) ≠ 0
        rw [ψr]; change 1 + ψ t ≠ 0; rw [ψt]; decide
      · change ψ r + ψ (stepQ r t (4 + ψ r)) ≠ 0
        rw [ψr]; change 1 + ψ (-t) ≠ 0; rw [map_neg, ψt]; decide
      · change ψ t + ψ (stepQ r t (5 + ψ t)) ≠ 0
        rw [ψt]; change 2 + ψ r ≠ 0; rw [ψr]; decide
    have once : ∀ {x w}, w = x + stepP r t (ψ x) → w ≠ x + stepQ r t (ψ x) := fun h h' =>
      two _ (congrArg ψ (add_left_cancel (h.symm.trans h')))
    have back : ∀ {x w}, w = x + stepP r t (ψ x) → x ≠ w + stepQ r t (ψ w) := fun {x w} h h' => by
      have h1 : ψ w = ψ x + ψ (stepP r t (ψ x)) := by rw [h, map_add]
      refine opp (ψ x) ?_
      rw [← h1, ← map_add, ← map_zero ψ]
      refine congrArg ψ (add_left_cancel (a := x) ?_)
      rw [← add_assoc, ← h, ← h', add_zero]
    rcases h with h | h <;> rcases h' with h' | h'
    exacts [once h h', back h h', back h h', once h h']
  · ext x w
    rw [sup_adj, G, G', circulantGraph_adj]
    simp only [hψ, Set.mem_insert_iff, Set.mem_singleton_iff]
    have r0 : r ≠ 0 := by rintro rfl; rw [map_zero] at ψr; revert ψr; decide
    have t0 : t ≠ 0 := by rintro rfl; rw [map_zero] at ψt; revert ψt; decide
    have six : ∀ k : ZMod 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
    constructor
    · have ofP : ∀ k : ZMod 6, stepP r t k = r ∨ stepP r t k = -r ∨ stepP r t k = t ∨
          stepP r t k = -t := fun k => by
        rcases six k with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl), Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
      have ofQ : ∀ k : ZMod 6, stepQ r t k = r ∨ stepQ r t k = -r ∨ stepQ r t k = t ∨
          stepQ r t k = -t := fun k => by
        rcases six k with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)),
          Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
      have go : ∀ {x w u}, (u = r ∨ u = -r ∨ u = t ∨ u = -t) → w = x + u →
          x ≠ w ∧ ((x - w = r ∨ x - w = t) ∨ w - x = r ∨ w - x = t) := by
        rintro x w u hu rfl
        rcases hu with rfl | rfl | rfl | rfl <;> simp [r0, t0]
      have swap : ∀ {x w : A}, x ≠ w ∧ ((x - w = r ∨ x - w = t) ∨ w - x = r ∨ w - x = t) →
          w ≠ x ∧ ((w - x = r ∨ w - x = t) ∨ x - w = r ∨ x - w = t) := fun h => ⟨h.1.symm, h.2.symm⟩
      rintro ((h | h) | (h | h))
      exacts [go (ofP _) h, swap (go (ofP _) h), go (ofQ _) h, swap (go (ofQ _) h)]
    · have fr : ∀ x, (x + r = x + stepP r t (ψ x) ∨ x = x + r + stepP r t (ψ (x + r))) ∨
          x + r = x + stepQ r t (ψ x) ∨ x = x + r + stepQ r t (ψ (x + r)) := fun x => by
        rw [map_add, ψr]
        rcases six (ψ x) with h | h | h | h | h | h <;> rw [h]
        · exact Or.inl (Or.inr (by change x = x + r + -r; abel))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (by change x = x + r + -r; abel))
      have ft : ∀ x, (x + t = x + stepP r t (ψ x) ∨ x = x + t + stepP r t (ψ (x + t))) ∨
          x + t = x + stepQ r t (ψ x) ∨ x = x + t + stepQ r t (ψ (x + t)) := fun x => by
        rw [map_add, ψt]
        rcases six (ψ x) with h | h | h | h | h | h <;> rw [h]
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (by change x = x + t + -t; abel))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by change x = x + t + -t; abel))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl rfl)
      have swap : ∀ {a b c d : Prop}, (a ∨ b) ∨ c ∨ d → (b ∨ a) ∨ d ∨ c := by tauto
      rintro ⟨-, (h | h) | (h | h)⟩ <;> rw [sub_eq_iff_eq_add'] at h <;> subst h
      exacts [swap (fr w), swap (ft w), fr x, ft x]

/-! ### The three cases -/

/-- **`r` in the class 1 and `t` in the class 2.** -/
theorem isHamiltonDecomposableInto_of_one_two [Finite A] (gen : AddSubgroup.closure {s, r, t} = ⊤)
    (s2 : s + s ≠ 0) (hd : (AddSubgroup.zmultiples s).index = 6)
    (e : A ⧸ AddSubgroup.zmultiples s ≃+ ZMod 6) (er : e (cls s r) = 1) (et : e (cls s t) = 2) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  let ψ : A →+ ZMod 6 := e.toAddMonoidHom.comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples s))
  have ψr : ψ r = 1 := er
  have ψt : ψ t = 2 := et
  have eq : ∀ {x y}, ψ x = ψ y ↔ ∃ z : ℤ, y = x + z • s := fun {x y} =>
    (e.injective.eq_iff (a := cls s x) (b := cls s y)).trans cls_eq
  have ψs : ψ s = 0 := by rw [← map_zero ψ]; exact (eq.2 ⟨1, by simp⟩).symm
  have ker : ∀ {x}, x ∈ AddSubgroup.zmultiples s → ψ x = 0 := by
    rintro _ ⟨z, rfl⟩
    simp [ψs]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 6 • r = 0 + a • s := eq.1 (by rw [map_zero, map_nsmul, ψr]; decide)
  obtain ⟨b, rfl⟩ : ∃ b : ℤ, t = 2 • r + b • s := eq.1 (by rw [map_nsmul, ψr, ψt]; decide)
  rw [zero_add] at ha
  have hr : r + r ∉ AddSubgroup.zmultiples s := fun h => by
    have := ker h; rw [map_add, ψr] at this; revert this; decide
  have ht : 2 • r + b • s + (2 • r + b • s) ∉ AddSubgroup.zmultiples s := fun h => by
    have := ker h; rw [map_add, ψt] at this; revert this; decide
  have h1 : r - (2 • r + b • s) ∉ AddSubgroup.zmultiples s := fun h => by
    have := ker h; rw [map_sub, ψr, ψt] at this; revert this; decide
  have h2 : r + (2 • r + b • s) ∉ AddSubgroup.zmultiples s := fun h => by
    have := ker h; rw [map_add, ψr, ψt] at this; revert this; decide
  have m3 : 3 ≤ addOrderOf s := by
    have h0 := addOrderOf_pos s
    have h3 : ¬ addOrderOf s ∣ 2 := fun h => s2 (by
      rw [← two_nsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.1 h)
    by_contra h
    exact h3 (by interval_cases addOrderOf s <;> decide)
  have order : ∀ {y : ℤ}, y • s = 0 → (addOrderOf s : ℤ) ∣ y := fun h =>
    addOrderOf_dvd_iff_zsmul_eq_zero.2 h
  have hc : 2 • (2 • r + b • s) + 2 • r = (a + 2 * b) • s := by
    rw [add_smul, ← ha]; module
  obtain ⟨p, q, T, T', hp, hq, D, hG⟩ := exists_six_tours e er et hc
  have hG' : graph s p ⊔ graph s q ⊔ circulantGraph {s} =
      circulantGraph {s, r, 2 • r + b • s} := by rw [hG, circulantGraph_split]
  rcases Nat.mod_two_eq_zero_or_one (addOrderOf s) with hm | hm
  · have m2 : (2 : ℤ) ∣ addOrderOf s := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
    rcases Int.emod_two_eq_zero_or_one a with a0 | a1
    swap
    · exact isHamiltonDecomposableInto_of_odd_even' T T' (by omega) le_rfl hm (by omega)
        (by omega) (by omega) D (apart_of_steps D hG hr ht h1 h2) hG'
    -- a homomorphism that sends `s` to 1
    obtain ⟨φ, φs, φr⟩ : ∃ φ : A →+ ZMod 2, φ s = 1 ∧ φ r = b := by
      have all : ∀ x, ∃ i y : ℤ, x = i • r + y • s := fun x => by
        obtain ⟨y, hy⟩ : ∃ y : ℤ, x = (ψ x).val • r + y • s := eq.1 (by
          rw [map_nsmul, ψr, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
        exact ⟨(ψ x).val, y, by rw [natCast_zsmul]; exact hy⟩
      have uniq : ∀ i y i' y' : ℤ, i • r + y • s = i' • r + y' • s →
          ((y + b * i : ℤ) : ZMod 2) = (y' + b * i' : ℤ) := by
        intro i y i' y' h
        have h3 := congrArg ψ h
        simp only [map_add, map_zsmul, ψr, ψs, smul_zero, add_zero, zsmul_eq_mul, mul_one] at h3
        obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub i i' 6).1 h3
        obtain rfl : i' = i + 6 * w := by push_cast at hw; linarith
        have h4 := m2.trans (order (y := y' + w * a - y) (by
          have h5 : (w * a) • s = (6 * w) • r := by rw [mul_smul, ← ha]; module
          rw [sub_smul, add_smul, h5, sub_eq_zero, ← add_right_inj (i • r), h]; module))
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        have h5 : (2 : ℤ) ∣ w * a := Dvd.dvd.mul_left (by omega) w
        have h6 : (2 : ℤ) ∣ b * (6 * w) := ⟨b * (3 * w), by ring⟩
        push_cast
        rw [mul_add]; omega
      choose I Y hx using all
      refine ⟨AddMonoidHom.mk' (fun x => ((Y x + b * I x : ℤ) : ZMod 2)) fun x x' => ?_, ?_, ?_⟩
      · rw [← Int.cast_add, uniq _ _ (I x + I x') (Y x + Y x') (by
          rw [← hx]
          conv_lhs => rw [hx x, hx x']
          module)]
        congr 1; ring
      · change ((Y s + b * I s : ℤ) : ZMod 2) = 1
        rw [uniq _ _ 0 1 (by rw [← hx]; simp)]; simp
      · change ((Y r + b * I r : ℤ) : ZMod 2) = b
        rw [uniq _ _ 1 0 (by rw [← hx]; simp)]; simp
    have φt : φ (2 • r + b • s) = b := by
      rw [map_add, map_nsmul, map_zsmul, φs, zsmul_eq_mul, mul_one, two_nsmul,
        CharTwo.add_self_eq_zero, zero_add]
    -- `s` and `r` generate the group, `s` and `t` do not
    have ir : (AddSubgroup.closure {s, r}).index = 1 := by
      rw [AddSubgroup.index_eq_one, ← top_le_iff, ← gen, AddSubgroup.closure_le]
      have hs : s ∈ AddSubgroup.closure {s, r} := AddSubgroup.subset_closure (by simp)
      have hr : r ∈ AddSubgroup.closure {s, r} := AddSubgroup.subset_closure (by simp)
      rintro x (rfl | rfl | rfl)
      exacts [hs, hr, add_mem (nsmul_mem hr 2) (zsmul_mem hs b)]
    have it : 2 ≤ (AddSubgroup.closure {s, 2 • r + b • s}).index := by
      have h0 : (AddSubgroup.closure {s, 2 • r + b • s}).index ≠ 0 :=
        AddSubgroup.index_ne_zero_of_finite
      suffices (AddSubgroup.closure {s, 2 • r + b • s}).index ≠ 1 by omega
      rw [Ne, AddSubgroup.index_eq_one]
      intro h
      let χ := ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)
      have h3 : AddSubgroup.closure {s, 2 • r + b • s} ≤
          (χ.toAddMonoidHom.comp ψ).ker := by
        rw [AddSubgroup.closure_le]
        rintro x (rfl | rfl)
        · change χ (ψ x) = 0; rw [ψs, map_zero]
        · change χ (ψ _) = 0; rw [ψt]; decide
      have h4 : χ (ψ r) = 0 :=
        h3 (h ▸ AddSubgroup.mem_top r)
      rw [ψr] at h4; revert h4; decide
    rw [Set.pair_comm] at gen ⊢
    have h1' : 2 • r + b • s - r ∉ AddSubgroup.zmultiples s := fun h =>
      h1 (by have := neg_mem h; rwa [neg_sub] at this)
    have h2' : 2 • r + b • s + r ∉ AddSubgroup.zmultiples s := by rwa [add_comm]
    rcases Int.emod_two_eq_zero_or_one b with b0 | b1
    · have hb : ((b : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).2 (by omega)
      exact isHamiltonDecomposableInto_of_one_side gen φ φs (φt.trans hb) (φr.trans hb) s2
        (by omega) (by omega) (by omega) (by omega) it ht hr h1' h2'
    · have hb : ((b : ℤ) : ZMod 2) = 1 := by
        rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff_dvd_sub]; omega
      have o3 : addOrderOf (cls s (2 • r + b • s)) = 3 := by
        rw [← addOrderOf_injective e.toAddMonoidHom e.injective]
        change addOrderOf (e (cls s (2 • r + b • s))) = 3
        rw [et]
        exact addOrderOf_eq_prime (by decide) (by decide)
      exact isHamiltonDecomposableInto_of_odd_order gen φ φs (φt.trans hb) (φr.trans hb) s2
        (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) ht hr h1' h2'
  · -- an odd order
    by_cases g1 : Int.gcd (a + 2 * b) (addOrderOf s) = 1
    · exact of_whole T T' (by omega) m3 g1 D hG'
    set m := addOrderOf s
    obtain ⟨k, k1, k2, hk⟩ : ∃ k, 1 ≤ k ∧ 2 * k < m ∧ Int.gcd (a + 2 * b) m = 2 * k + 1 := by
      have h3 : Int.gcd (a + 2 * b) m ∣ m := by exact_mod_cast Int.gcd_dvd_right (a + 2 * b) (m : ℤ)
      have h4 := Nat.le_of_dvd (by omega) h3
      have h5 := gcd_odd (c := a + 2 * b) (Or.inl hm)
      exact ⟨Int.gcd (a + 2 * b) m / 2, by omega, by omega, by omega⟩
    have hj : 2 * (m / 2) + 1 = m := by omega
    have e0 := Int.emod_nonneg b (show (m : ℤ) ≠ 0 by omega)
    have e1 := Int.emod_lt_of_pos b (show (0 : ℤ) < m by omega)
    have e2 : (m : ℤ) ∣ b - b % m := Int.dvd_self_sub_emod
    -- the places of the two tours
    have P : ∀ n : ℕ, n < 6 → ∀ y : ℤ, pt s p n y = placesP r (2 • r + b • s) n + y • s :=
      fun n hn y => by rw [pt, hp n hn]
    have hc' : (a + 2 * b) • s = 6 • r + (2 * b) • s := by rw [add_smul, ha]
    rcases Int.emod_two_eq_zero_or_one (b % m) with ev | od
    · refine of_heights T T' (by omega) m3 k1 (j := m / 2) (by omega) k2 (by omega)
        (by rw [Int.gcd_zero_left, Int.natAbs_natCast]; omega) D hG' (i := (5 : ℕ)) (ε := 1)
        (ε' := 1) (x := 3) (y₀ := 1) (Or.inl rfl) (Or.inl rfl) (τ₀ := (3 : ℕ)) (τ₁ := (0 : ℕ))
        (τ₂ := (4 : ℕ)) (η₀ := -(a + 2 * b)) (η₁ := 0) (η₂ := -(a + b)) (n := -1) (n' := 0)
        ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [hq 5 (by omega), P 3 (by omega), neg_smul, hc']
        simp only [placesP, placesQ]; module
      · have := T'.shift ((0 : ℕ) : ℤ)
        rw [show ((5 : ℕ) : ℤ) + 1 = ((0 : ℕ) : ℤ) + (6 : ℕ) by norm_num, this, hq 0 (by omega),
          P 0 (by omega)]
        simp [placesP, placesQ]
      · have := T'.shift ((1 : ℕ) : ℤ)
        rw [show ((5 : ℕ) : ℤ) + 2 * 1 = ((1 : ℕ) : ℤ) + (6 : ℕ) by norm_num, this,
          hq 1 (by omega), P 4 (by omega), neg_smul, add_smul a b, ← ha]
        simp only [placesP, placesQ]; module
      · exact fits_six m3 k1 k2 hj (by rw [gcd_sign (Or.inl rfl)]; exact hk) e0 e1 ev
          (by convert e2 using 1; ring)
    · refine of_heights T T' (by omega) m3 k1 (j := m / 2) (by omega) k2 (by omega)
        (by rw [Int.gcd_zero_left, Int.natAbs_natCast]; omega) D hG' (i := (2 : ℕ)) (ε := -1)
        (ε' := 1) (x := 3) (y₀ := 1) (Or.inr rfl) (Or.inl rfl) (τ₀ := (2 : ℕ)) (τ₁ := (5 : ℕ))
        (τ₂ := (1 : ℕ)) (η₀ := -(a + 2 * b)) (η₁ := -(2 * (a + 2 * b))) (η₂ := -(a + 3 * b))
        (n := -1) (n' := 0) ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
      · rw [hq 2 (by omega), P 2 (by omega), neg_smul, hc']
        simp only [placesP, placesQ]; module
      · rw [show ((2 : ℕ) : ℤ) + 1 = ((3 : ℕ) : ℤ) by norm_num, hq 3 (by omega), P 5 (by omega),
          neg_smul, mul_smul, hc']
        simp only [placesP, placesQ]; module
      · rw [show ((2 : ℕ) : ℤ) + 2 * 1 = ((4 : ℕ) : ℤ) by norm_num, hq 4 (by omega),
          P 1 (by omega), neg_smul, add_smul a, ← ha]
        simp only [placesP, placesQ]; module
      · exact fits_six (e := m - b % m) m3 k1 k2 hj (by rw [gcd_sign (Or.inr rfl)]; exact hk)
          (by omega) (by omega) (by omega) (by
            convert Int.dvd_neg.2 (Int.dvd_add e2 (dvd_refl (m : ℤ))) using 1; ring)

/-- **A step of index 6**, in any finite commutative group. -/
theorem isHamiltonDecomposableInto_of_index_six [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (s2 : s + s ≠ 0)
    (hd : (AddSubgroup.zmultiples s).index = 6) (hr : r + r ∉ AddSubgroup.zmultiples s)
    (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r - t ∉ AddSubgroup.zmultiples s)
    (h2 : r + t ∉ AddSubgroup.zmultiples s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  -- the classes are a note clock of 6
  have card : Nat.card (A ⧸ AddSubgroup.zmultiples s) = 6 := hd
  obtain ⟨e⟩ : Nonempty (A ⧸ AddSubgroup.zmultiples s ≃+ ZMod 6) := by
    obtain ⟨u, hu⟩ := exists_prime_addOrderOf_dvd_card' (G := A ⧸ AddSubgroup.zmultiples s) 2
      (by rw [card]; decide)
    obtain ⟨v, hv⟩ := exists_prime_addOrderOf_dvd_card' (G := A ⧸ AddSubgroup.zmultiples s) 3
      (by rw [card]; decide)
    have o : addOrderOf (u + v) = 6 := by
      rw [(AddCommute.all u v).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rw [hu, hv]; decide),
        hu, hv]
    have cyc : IsAddCyclic (A ⧸ AddSubgroup.zmultiples s) :=
      isAddCyclic_of_addOrderOf_eq_card (u + v) (o.trans card.symm)
    exact ⟨((ZMod.ringEquivCongr card).symm.toAddEquiv.trans (zmodAddCyclicAddEquiv cyc)).symm⟩
  have zero : ∀ x : A, e (cls s x) = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun x => by
    rw [map_eq_zero_iff e e.injective]; exact QuotientAddGroup.eq_zero_iff x
  have neg : ∀ x : A, e (cls s (-x)) = -e (cls s x) := fun x => map_neg e (cls s x)
  have values : ∀ u v : ZMod 6, u + u ≠ 0 → v + v ≠ 0 → u - v ≠ 0 → u + v ≠ 0 →
      (u = 1 ∨ -u = 1) ∧ (v = 2 ∨ -v = 2) ∨ (v = 1 ∨ -v = 1) ∧ (u = 2 ∨ -u = 2) := by decide
  -- signs change nothing
  have signs : ∀ {r t : A}, AddSubgroup.closure {s, r, t} = ⊤ →
      (e (cls s r) = 1 ∨ -e (cls s r) = 1) → (e (cls s t) = 2 ∨ -e (cls s t) = 2) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
    have flip : ∀ {r t : A}, AddSubgroup.closure {s, r, t} = ⊤ →
        AddSubgroup.closure {s, r, -t} = ⊤ := fun {r t} h => by
      rw [← top_le_iff, ← h, AddSubgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      · exact AddSubgroup.subset_closure (by simp)
      · exact AddSubgroup.subset_closure (by simp)
      · exact neg_mem_iff.1 (AddSubgroup.subset_closure (by simp))
    have right : ∀ {r t : A}, AddSubgroup.closure {s, r, t} = ⊤ → e (cls s r) = 1 →
        (e (cls s t) = 2 ∨ -e (cls s t) = 2) →
        PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
      rintro r t g hr (ht | ht)
      · exact isHamiltonDecomposableInto_of_one_two g s2 hd e hr ht
      · rw [circulantGraph_neg_right]
        exact isHamiltonDecomposableInto_of_one_two (flip g) s2 hd e hr ((neg t).trans ht)
    rintro r t g (hr | hr) ht
    · exact right g hr ht
    · rw [Set.pair_comm, circulantGraph_neg_right, Set.pair_comm]
      refine right ?_ ((neg r).trans hr) ht
      rw [Set.pair_comm] at g ⊢
      exact flip g
  rcases values (e (cls s r)) (e (cls s t)) (fun h => hr ((zero _).1 ((map_add e _ _).trans h)))
    (fun h => ht ((zero _).1 ((map_add e _ _).trans h)))
    (fun h => h1 ((zero _).1 ((map_sub e _ _).trans h)))
    (fun h => h2 ((zero _).1 ((map_add e _ _).trans h))) with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact signs gen hu hv
  · rw [Set.pair_comm] at gen ⊢
    exact signs gen hv hu

/-- **A step of even index 6 or more**, of any order. The two others may be equal or opposite
modulo it; what is asked is that neither has order 2 there. -/
theorem isHamiltonDecomposableInto_of_even_index_six_le [Finite A]
    (gen : AddSubgroup.closure {s, r, t} = ⊤) (s2 : s + s ≠ 0)
    (hd : (AddSubgroup.zmultiples s).index % 2 = 0) (h6 : 6 ≤ (AddSubgroup.zmultiples s).index)
    (hr : r + r ∉ AddSubgroup.zmultiples s) (ht : t + t ∉ AddSubgroup.zmultiples s) (h1 : r ≠ t)
    (h2 : r + t ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  have z := zero_mem (AddSubgroup.zmultiples s)
  have s0 : s ≠ 0 := fun h => s2 (by rw [h, add_zero])
  have o0 := addOrderOf_pos s
  have o1 : addOrderOf s ≠ 1 := fun h => s0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
  have o2 : addOrderOf s ≠ 2 := fun h => s2 (by rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero])
  by_cases e1 : r - t ∈ AddSubgroup.zmultiples s
  · exact isHamiltonDecomposableInto_of_same_class_modulo gen hd h6 (by omega)
      (fun h => hr (h ▸ z)) (fun h => ht (h ▸ z)) h1 h2 e1
  by_cases e2 : r + t ∈ AddSubgroup.zmultiples s
  · exact isHamiltonDecomposableInto_of_opposite_class_modulo gen hd h6 (by omega)
      (fun h => hr (h ▸ z)) (fun h => ht (h ▸ z)) h1 h2 e2
  by_cases d6 : (AddSubgroup.zmultiples s).index = 6
  · exact isHamiltonDecomposableInto_of_index_six gen s2 d6 hr ht e1 e2
  rcases Nat.mod_two_eq_zero_or_one (addOrderOf s) with hm | hm
  · exact isHamiltonDecomposableInto_of_even_order_even_index gen hm (by omega) hd (by omega) hr ht
      e1 e2
  · exact isHamiltonDecomposableInto_of_step_odd_order gen hm s0 (by omega) hr ht e1 e2

end LiftedTours
