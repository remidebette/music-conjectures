module

public import MusicConjectures.Paths.BackbiteLadder
public import MusicConjectures.Paths.FairClock
public import Mathlib.Tactic.LinearCombination

/-!
# Triads under three equally spaced moves: backbites link all Hamiltonian paths

In the triad graph of `FairClock`, on the note clock `ZMod n`, the move `i` joins the major triad on
`r` to the minor triad on `r + c i`. When the three moves are equally spaced, that is
`c i + c j = 2 c k`, the graph is a closed ladder (`Backbite.IsLadder`): the middle move `k` gives
the rungs, the outer moves `i` and `j` the rails. So backbites link all the Hamiltonian paths of the
triads, for every `n` (`FairClock.backbiteLinked_triad`).

With 12 notes, the moves from C major to A minor, E minor and B minor are an example
(`FairClock.backbiteLinked_triad_twelve`). P, L and R are not equally spaced.

That these graphs are prisms for `n` even and Möbius ladders for `n` odd is known: M. Hladnik,
D. Marušič and T. Pisanski, *Cyclic Haar graphs*, Discrete Mathematics 244 (2002) 137–152,
pp. 139–140. Ours (no source): the backbites.
-/

@[expose] public section

namespace FairClock

open SimpleGraph Backbite

variable {n : ℕ}

/-- **Three equally spaced moves.** Backbites link all Hamiltonian paths of the triads. -/
theorem backbiteLinked_triad {c : Fin 3 → ZMod n} {i j k : Fin 3}
    (hijk : ∀ l, l = i ∨ l = j ∨ l = k) (h : c i + c j = c k + c k) (hij : c i ≠ c j) :
    BackbiteLinked (triad c) := by
  let R : SimpleGraph (ZMod n × Bool) := fromRel fun x y =>
    x.2 = false ∧ y.2 = true ∧ (y.1 = x.1 + c i ∨ y.1 = x.1 + c j)
  let ρ : ZMod n × Bool → ZMod n × Bool := fun x =>
    if x.2 then (x.1 - c k, false) else (x.1 + c k, true)
  have up : ∀ a w, R.Adj (a, false) w ↔ w = (a + c i, true) ∨ w = (a + c j, true) := by
    rintro a ⟨b, _ | _⟩ <;> simp [R, fromRel_adj]
  have down : ∀ a w, R.Adj (a, true) w ↔ w = (a - c i, false) ∨ w = (a - c j, false) := by
    rintro a ⟨b, _ | _⟩ <;> simp [R, fromRel_adj, eq_sub_iff_add_eq, eq_comm (a := a)]
  have hk : ∀ l, l = i ∨ l = j → c l ≠ c k := by
    rintro l (rfl | rfl) e <;> rw [e] at h hij
    · exact hij (add_left_cancel h).symm
    · exact hij (add_right_cancel h)
  have h1 : c i - c k = c k - c j := by linear_combination h
  refine IsLadder.backbiteLinked (R := R) (ρ := ρ) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, _ | _⟩
    · refine Set.ncard_eq_two.mpr ⟨_, _, ?_, Set.ext (up a)⟩
      simpa using hij
    · refine Set.ncard_eq_two.mpr ⟨_, _, ?_, Set.ext (down a)⟩
      simpa using hij
  · rintro ⟨a, _ | _⟩ <;> simp [ρ]
  · rintro ⟨a, _ | _⟩ w hw
    · rcases (up _ _).mp hw with rfl | rfl <;>
        simp only [ρ, Bool.false_eq_true, ite_true, ite_false]
      · exact (down _ _).mpr (Or.inr (Prod.ext (by linear_combination h) rfl))
      · exact (down _ _).mpr (Or.inl (Prod.ext (by linear_combination h) rfl))
    · rcases (down _ _).mp hw with rfl | rfl <;>
        simp only [ρ, Bool.false_eq_true, ite_true, ite_false]
      · exact (up _ _).mpr (Or.inr (Prod.ext (by linear_combination -h) rfl))
      · exact (up _ _).mpr (Or.inl (Prod.ext (by linear_combination -h) rfl))
  · rintro ⟨a, _ | _⟩ hw
    · rw [up] at hw
      simp only [ρ, Bool.false_eq_true, ite_false, Prod.mk.injEq, add_right_inj, and_true] at hw
      exact hw.elim (fun e => hk i (Or.inl rfl) e.symm) fun e => hk j (Or.inr rfl) e.symm
    · rw [down] at hw
      simp only [ρ, ite_true, Prod.mk.injEq, sub_right_inj, and_true] at hw
      exact hw.elim (fun e => hk i (Or.inl rfl) e.symm) fun e => hk j (Or.inr rfl) e.symm
  · rintro ⟨a, _ | _⟩ <;> simp [ρ]
  · have ex : ∀ P : Fin 3 → Prop, (∃ l, P l) ↔ (P i ∨ P j) ∨ P k := fun P =>
      ⟨fun ⟨l, hl⟩ => by rcases hijk l with rfl | rfl | rfl <;> tauto, by
        rintro ((hl | hl) | hl) <;> exact ⟨_, hl⟩⟩
    rintro ⟨a, _ | _⟩ w
    · rw [up]
      obtain ⟨b, _ | _⟩ := w <;> simp [triad, rel, fromRel_adj, ex, ρ]
    · rw [down]
      obtain ⟨b, _ | _⟩ := w <;>
        simp [triad, rel, fromRel_adj, ex, ρ, eq_sub_iff_add_eq, eq_comm (a := a)]

/-- On 12 notes: a major triad moves to the minor triads `9`, `4` or `11` steps above, as C major to
A minor, E minor or B minor. -/
theorem backbiteLinked_triad_twelve : BackbiteLinked (triad (![9, 4, 11] : Fin 3 → ZMod 12)) :=
  backbiteLinked_triad (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)

end FairClock
