module

public import MusicConjectures.Paths.SquareSwitches
public import KnownResultsPaperLib.Combinatorics.Graph.DeanSix
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Three steps of index 3

`s`, `r`, `t` are three elements of a finite commutative group `A`. The multiples of each have
index 3, and none is a multiple of another; so any two of them generate `A`.

**`SquareSwitches.isHamiltonDecomposableInto_of_three_index_three`**: the graph of the six
neighbours `±s`, `±r`, `±t` splits into three Hamilton cycles.

Modulo two of the steps, `A` is a square of 3 × 3 places. Three exchanges are enough, one for each
pair of steps, each joining two of the three closed walks of both. Their places in the square of
3 × 3 are those of Theorem 8, p. 9, of the preprint of Q. Peng and P. Wu (December 2026,
zenodo.25071137), not refereed, of which we know no confirmation; the formal proof is our own. For
a group of odd order the result is a case of E. E. Westlund, J. Liu and D. L. Kreher, Discrete
Math. 309 (2009) 5106–5110.
-/

@[expose] public section

namespace SquareSwitches

open SimpleGraph StepBlocks

universe v

variable {A : Type v} [AddCommGroup A] {a b c : A}

/-- The classes modulo a step of index 3, numbered so that a given element has the number 1. -/
theorem exists_label {s r : A} (h : (AddSubgroup.zmultiples s).index = 3)
    (hr : r ∉ AddSubgroup.zmultiples s) :
    ∃ φ : A →+ ZMod 3, φ r = 1 ∧ ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples s := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : A ⧸ AddSubgroup.zmultiples s ≃+ ZMod 3 := addEquivOfPrimeCardEq (p := 3) h (by simp)
  have e0 : ∀ x : A, e x = 0 ↔ x ∈ AddSubgroup.zmultiples s := fun x => by
    rw [map_eq_zero_iff e e.injective, QuotientAddGroup.eq_zero_iff]
  have two : ∀ k : ZMod 3, k ≠ 0 → k * k = 1 := by decide
  have zero : ∀ k : ZMod 3, k ≠ 0 → ∀ x, k * x = 0 ↔ x = 0 := by decide
  have k0 : e r ≠ 0 := fun h => hr ((e0 r).1 h)
  refine ⟨(AddMonoidHom.mulLeft (e r)).comp
    (e.toAddMonoidHom.comp (QuotientAddGroup.mk' _)), two _ k0, fun x => ?_⟩
  exact (zero _ k0 _).trans (e0 x)

/-- The first corners of the three squares. -/
def corners (a b : A) : Fin 3 → Set A := ![{2 • a + b}, {2 • b}, {0}]

/-- The case of well-chosen signs: `φ` counts along `b` and `ψ` along `a`, and `c` is `1` for
both. -/
theorem isHamiltonDecomposableInto_of_labels [Finite A] {φ ψ χ : A →+ ZMod 3}
    (hφ : ∀ x, φ x = 0 ↔ x ∈ AddSubgroup.zmultiples a)
    (hψ : ∀ x, ψ x = 0 ↔ x ∈ AddSubgroup.zmultiples b)
    (hχ : ∀ x, χ x = 0 ↔ x ∈ AddSubgroup.zmultiples c)
    (φb : φ b = 1) (φc : φ c = 1) (ψa : ψ a = 1) (ψc : ψ c = 1) (χa : χ a = 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c}) 3 := by
  have φa : φ a = 0 := (hφ a).2 (AddSubgroup.mem_zmultiples a)
  have ψb : ψ b = 0 := (hψ b).2 (AddSubgroup.mem_zmultiples b)
  have χc : χ c = 0 := (hχ c).2 (AddSubgroup.mem_zmultiples c)
  -- the number of `b` modulo `c`
  have χb : χ b = 2 := by
    have hc : ∀ x, χ x = 0 → φ x = ψ x := fun x h => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hχ x).1 h)
      simp [φc, ψc]
    have h0 : χ b ≠ 0 := fun h => by simpa [φb, ψb] using hc b h
    have h1 : χ b ≠ 1 := fun h => by
      have := hc (a - b) (by simp [χa, h])
      simp only [map_sub, φa, φb, ψa, ψb] at this
      exact absurd this (by decide)
    exact (by decide : ∀ k : ZMod 3, k ≠ 0 → k ≠ 1 → k = 2) _ h0 h1
  let u : Fin 3 → A := ![a, b, c]
  have ne : ∀ {x y : A}, (φ x, ψ x, χ x) ≠ (φ y, ψ y, χ y) → x ≠ y := fun h e => h (by rw [e])
  have six : Function.Injective (val u) := by
    have : Function.Injective fun m => (φ (val u m), ψ (val u m)) := by
      have e : (fun m => (φ (val u m), ψ (val u m))) = fun m : Fin 3 × Bool =>
          ((bif m.2 then ![0, 1, 1] m.1 else -![0, 1, 1] m.1 : ZMod 3),
            (bif m.2 then ![1, 0, 1] m.1 else -![1, 0, 1] m.1 : ZMod 3)) := by
        funext ⟨i, d⟩
        fin_cases i <;> cases d <;> simp [val, u, φa, φb, φc, ψa, ψb, ψc]
      rw [e]
      decide
    exact fun m m' h => this (by simp only [h])
  let S := corners a b
  have mem : ∀ {x y z : A}, x - y = z ↔ x = z + y := sub_eq_iff_eq_add
  -- the cut edges of each colour
  have a1 : ∀ x, Cut u S 1 2 x ↔ x = 0 ∨ x = 0 + b := fun x => or_congr_right mem
  have a2 : ∀ x, Cut u S 2 1 x ↔ x = 2 • b ∨ x = 2 • b + c := fun x => or_congr_right mem
  have b1 : ∀ x, Cut u S 2 0 x ↔ x = 2 • a + b ∨ x = 2 • a + b + c := fun x => or_congr_right mem
  have b2 : ∀ x, Cut u S 0 2 x ↔ x = 0 ∨ x = 0 + a := fun x => or_congr_right mem
  have c1 : ∀ x, Cut u S 0 1 x ↔ x = 2 • b ∨ x = 2 • b + a := fun x => or_congr_right mem
  have c2 : ∀ x, Cut u S 1 0 x ↔ x = 2 • a + b ∨ x = 2 • a + b + b := fun x => or_congr_right mem
  have dif : ∀ {x y : A}, (φ x, ψ x, χ x) ≠ (φ y, ψ y, χ y) → x = y → False := fun h => ne h
  have H : Apart u S := by
    refine ⟨fun j k x _ ⟨h1, h2⟩ => ?_, fun i x => ?_⟩
    · have h3 : x - u j = x := by
        fin_cases k <;> exact (Set.mem_singleton_iff.1 h2).trans (Set.mem_singleton_iff.1 h1).symm
      exact val_ne_zero six (j, true) (by simpa [val] using h3)
    · fin_cases i
      · rintro ⟨h, h'⟩
        rcases (a1 x).1 h with rfl | rfl <;> rcases (a2 _).1 h' with h' | h' <;>
          revert h' <;> apply dif <;> simp [φb, φc, ψb, ψc, χb, χc] <;> decide
      · rintro ⟨h, h'⟩
        rcases (b1 x).1 h with rfl | rfl <;> rcases (b2 _).1 h' with h' | h' <;>
          revert h' <;> apply dif <;> simp [φa, φb, φc, ψa, ψb, ψc, χa, χb, χc] <;> decide
      · rintro ⟨h, h'⟩
        rcases (c1 x).1 h with rfl | rfl <;> rcases (c2 _).1 h' with h' | h' <;>
          revert h' <;> apply dif <;> simp [φa, φb, ψa, ψb, χa, χb] <;> decide
  have range : ({a, b, c} : Set A) = Set.range u := by
    ext x; simp [u, eq_comm]; tauto
  rw [range]
  refine isHamiltonDecomposableInto_of_squares six H fun k F h => ?_
  fin_cases k
  · refine const_of_three (a := a) (z := 0) (w := b) (z' := 2 • b + c) (w' := 2 • b)
      (fun y h1 h2 h3 h4 => h 0 y (col_free ?_ ?_)) (.symm ?_) ?_ ?_ ?_ ?_ ?_ ?_ fun y => ?_
    · exact fun h' => ((a1 y).1 h').elim h1 (by simpa using h2)
    · exact fun h' => ((a2 y).1 h').elim h4 h3
    · simpa [u] using h 1 0 (col_second H ((b2 _).2 (.inl rfl)))
    · exact h 2 _ (col_first ((c1 _).2 (.inl rfl)))
    · rw [add_right_comm]
      exact h 2 _ (col_first ((c1 _).2 (.inr rfl)))
    all_goals simp only [← hφ, map_sub, map_add, map_nsmul, map_zero, φb, φc]
    · decide
    · decide
    · decide
    · decide
    · generalize φ y = k; revert k; decide
  · refine const_of_three (a := b) (z := 0) (w := a) (z' := 2 • a + b + c) (w' := 2 • a + b)
      (fun y h1 h2 h3 h4 => h 1 y (col_free ?_ ?_)) (.symm ?_) ?_ ?_ ?_ ?_ ?_ ?_ fun y => ?_
    · exact fun h' => ((b1 y).1 h').elim h4 h3
    · exact fun h' => ((b2 y).1 h').elim h1 (by simpa using h2)
    · simpa [u] using h 0 0 (col_first ((a1 _).2 (.inl rfl)))
    · exact h 2 _ (col_second H ((c2 _).2 (.inl rfl)))
    · rw [add_right_comm]
      exact h 2 _ (col_second H ((c2 _).2 (.inr rfl)))
    all_goals simp only [← hψ, map_sub, map_add, map_nsmul, map_zero, ψa, ψb, ψc]
    · decide
    · decide
    · decide
    · decide
    · generalize ψ y = k; revert k; decide
  · refine const_of_three (a := c) (z := 2 • b) (w := 2 • b + a) (z' := 2 • a + b)
      (w' := 2 • a + b + b) (fun y h1 h2 h3 h4 => h 2 y (col_free ?_ ?_)) (.symm ?_) (.symm ?_)
      (.symm ?_) ?_ ?_ ?_ ?_ fun y => ?_
    · exact fun h' => ((c1 y).1 h').elim h1 h2
    · exact fun h' => ((c2 y).1 h').elim h3 h4
    · exact h 0 _ (col_second H ((a2 _).2 (.inl rfl)))
    · exact h 1 _ (col_first ((b1 _).2 (.inl rfl)))
    · rw [add_right_comm]
      exact h 1 _ (col_first ((b1 _).2 (.inr rfl)))
    all_goals simp only [← hχ, map_sub, map_add, map_nsmul, χa, χb]
    · decide
    · decide
    · decide
    · decide
    · generalize χ y = k; revert k; decide

/-- **Three steps of index 3, none a multiple of another**: three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_three_index_three [Finite A] {s r t : A}
    (hs : (AddSubgroup.zmultiples s).index = 3) (hr : (AddSubgroup.zmultiples r).index = 3)
    (ht : (AddSubgroup.zmultiples t).index = 3) (rs : r ∉ AddSubgroup.zmultiples s)
    (ts : t ∉ AddSubgroup.zmultiples s) (tr : t ∉ AddSubgroup.zmultiples r) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, t}) 3 := by
  -- two subgroups of the same index, one in the other, are equal
  have back : ∀ {x y : A}, (AddSubgroup.zmultiples x).index = 3 →
      (AddSubgroup.zmultiples y).index = 3 → y ∉ AddSubgroup.zmultiples x →
      x ∉ AddSubgroup.zmultiples y := by
    intro x y hx hy h h'
    refine h ?_
    have le : AddSubgroup.zmultiples x ≤ AddSubgroup.zmultiples y := by simpa using h'
    have := AddSubgroup.relIndex_mul_index le
    rw [hx, hy] at this
    exact AddSubgroup.relIndex_eq_one.1 (by omega) (AddSubgroup.mem_zmultiples y)
  obtain ⟨φ, φt, hφ⟩ := exists_label hs ts
  obtain ⟨ψ, ψt, hψ⟩ := exists_label hr tr
  have sr := back hs hr rs
  -- the signs
  have sign : ∀ k : ZMod 3, k ≠ 0 → k = 1 ∨ -k = 1 := by decide
  have turn : ∀ {x : A} (θ : A →+ ZMod 3), θ x ≠ 0 → ∃ y, (y = x ∨ y = -x) ∧ θ y = 1 :=
    fun {x} θ h => (sign _ h).elim (fun h => ⟨x, .inl rfl, h⟩)
      fun h => ⟨-x, .inr rfl, by rw [map_neg, h]⟩
  have same : ∀ {x y : A}, y = x ∨ y = -x →
      AddSubgroup.zmultiples y = AddSubgroup.zmultiples x ∧
        ∀ T : Set A, circulantGraph (insert y T) = circulantGraph (insert x T) := by
    rintro x y (rfl | rfl)
    exacts [⟨rfl, fun _ => rfl⟩,
      ⟨AddSubgroup.zmultiples_neg, ColourSwitch.circulantGraph_insert_neg _⟩]
  obtain ⟨b, hb, φb⟩ := turn φ fun h => rs ((hφ r).1 h)
  obtain ⟨a, ha, ψa⟩ := turn ψ fun h => sr ((hψ s).1 h)
  have sa := same ha
  have sb := same hb
  have at' : a ∉ AddSubgroup.zmultiples t := fun h => back hs ht ts (by
    have : AddSubgroup.zmultiples a ≤ AddSubgroup.zmultiples t := by simpa using h
    rw [sa.1] at this
    simpa using this)
  obtain ⟨χ, χa, hχ⟩ := exists_label ht at'
  have key := isHamiltonDecomposableInto_of_labels (a := a) (b := b) (c := t)
    (by rwa [sa.1]) (by rwa [sb.1]) hχ φb φt ψa ψt χa
  rwa [sa.2, Set.insert_comm, sb.2, Set.insert_comm] at key

end SquareSwitches
