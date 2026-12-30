module

public import MusicConjectures.Paths.QuotientPattern

/-!
# Patterns on a finite quotient whose walks close at different heights

In `QuotientPattern.lean` the three walks of a sheet close with the same sum of steps. Nothing
asks for that: each sum must generate the multiples of `g`, and the three can differ. Small
quotients, of 16 classes for example, then serve many more groups.

* `Sheet.Each T V`: what the kernel checks. The walk `i` takes the step `j` forwards `V i j`
  times more than backwards. The field `v` of the sheet is not used.
* **`Sheet.Each.isHamiltonDecomposableInto`**: a homomorphism onto the product of three note
  clocks, with the multiples of `g` as kernel. If each of the three sums generates the multiples
  of `g`, there are three Hamilton cycles.

The sheets are in `WalkSheets1.lean` and `WalkSheets2.lean`. The method is our own.
-/

@[expose] public section

namespace LiftedTours.Sheet

open SimpleGraph

universe v

variable (T : Sheet)

/-- What the kernel checks. -/
def Each (V : Fin 3 → Fin 3 → ℤ) : Prop :=
  3 ≤ T.size ∧
    (∀ i, T.pattern.follow (fun i X => (T.pos i).getD (T.index X) 0) (V i) i T.size 0 0 0 0 0) ∧
    (∀ i j, i ≠ j → ∀ X, T.pattern.next i X ≠ T.pattern.next j X ∧
      T.pattern.next j (X + (T.pattern.next i X).val T.step) ≠
        ((T.pattern.next i X).1, !(T.pattern.next i X).2)) ∧
    ∀ X k, ∃ i, T.pattern.next i X = (k, true) ∨ T.pattern.next i (X + T.step k) = (k, false)

instance (V : Fin 3 → Fin 3 → ℤ) : Decidable (T.Each V) := by unfold Each; infer_instance

variable {T} {V : Fin 3 → Fin 3 → ℤ}

theorem Each.ok (h : T.Each V) :
    T.pattern.Ok T.size ∧ ∀ i j, T.pattern.count T.size i j = V i j := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have key := fun i => Pattern.of_follow (K := T.pattern) (n := 0) (i := i) (h1 i)
  simp only [zero_add] at key
  refine ⟨⟨by simp [size, ZMod.card], fun i => (key i).1, fun i n hn n' hn' h => ?_, h2, h3⟩,
    fun i => (key i).2.1⟩
  rw [← (key i).2.2 n (Nat.zero_le _) hn, ← (key i).2.2 n' (Nat.zero_le _) hn', h]

/-- **A sheet with walks that close at different heights serves every group above it.** `φ` sends
`s`, `r`, `t` to the steps of the sheet, and the multiples of `g` are its kernel. If each sum
`V i 0 s + V i 1 r + V i 2 t` generates them, and `±s`, `±r`, `±t` are six different elements, the
graph splits into three Hamilton cycles. -/
theorem Each.isHamiltonDecomposableInto {A : Type v} [AddCommGroup A] [Finite A] {g s r t : A}
    (h : T.Each V) (φ : A →+ T.Q) (ker : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples g)
    (hs : φ s = T.step 0) (hr : φ r = T.step 1) (ht : φ t = T.step 2) (s2 : s + s ≠ 0)
    (r2 : r + r ≠ 0) (t2 : t + t ≠ 0) (sr : s ≠ r) (st : s ≠ t) (rt : r ≠ t) (sr' : s + r ≠ 0)
    (st' : s + t ≠ 0) (rt' : r + t ≠ 0)
    (hg : ∀ i, g ∈ AddSubgroup.zmultiples (V i 0 • s + V i 1 • r + V i 2 • t)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  obtain ⟨ok, cnt⟩ := h.ok
  refine Pattern.isHamiltonDecomposableInto_of_mem ok h.1 φ ker (fun i => ?_) s2 r2 t2 sr st rt sr'
    st' rt' fun i => ?_
  · fin_cases i
    exacts [hs, hr, ht]
  · simp only [cnt, Fin.sum_univ_three]
    exact hg i

end LiftedTours.Sheet
