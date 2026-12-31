module

public import MusicConjectures.Chords.SidonClassCount
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

/-!
# No Sidon set of 23 elements in `(ℤ / 8) ^ 3`

A Sidon set in the sense of Babai and Sós (`Finset.IsBabaiSosSidon`: `a + b = c + d` only in the
trivial ways, or with `a = b` and `c = d`) in `G = (ℤ / 8) ^ 3` has at most 22 elements
(`Finset.IsBabaiSosSidon.card_le_twenty_two`). The count of all differences allows 23, since
`23 · 22 = 506 ≤ 8 ^ 3 + 2 ^ 3 - 2`: an element of order 2 may be a difference twice, every
other non-zero element once.

**Two halves.** Let `ℓ : G → ℤ / 8` be additive and cut a Sidon set `S` into the `A` elements
where `ℓ` is odd and the `B` elements where it is even. An element `d` with `2 d = 0` has `ℓ d`
even. So the `2 A B` ordered pairs with one element on each side have different differences,
all of them elements where `ℓ` is odd (`Finset.IsBabaiSosSidon.two_mul_card_mul_card_le`), and
the `A (A - 1) + B (B - 1)` ordered pairs of two different elements on one side have their
differences among the non-zero elements where `ℓ` is even, each taken at most once, or twice
when it has order 2 (`Finset.IsBabaiSosSidon.card_offDiag_add_card_offDiag_le`).

**In `(ℤ / 8) ^ 3`.** For `ℓ = u₁ x₁ + u₂ x₂ + u₃ x₃` with `u ∈ {0, 1} ^ 3` not zero, `ℓ` is odd
on 256 elements and even on 255 non-zero ones, 7 of them of order 2. With `A + B = 23` this
reads `2 A B ≤ 256` and `A (A - 1) + B (B - 1) ≤ 262`, which leaves `A = 9` or `A = 14`
(`Finset.IsBabaiSosSidon.card_filter_odd_eq_nine_or_fourteen`).

**No class sizes fit.** Let `m_x` be the number of elements of `S` whose coordinates have the
parities `x ∈ {0, 1} ^ 3`: the eight classes of `G` modulo `2 G`. For each of the seven `u`,
`A` is the sum of four of the `m_x`. The seven values `A ∈ {9, 14}` and `∑ m_x = 23` determine
the `m_x`: `8 m_x = 23 + 5 t_x`, where `t_x` is a sum of seven signs. Whole numbers `m_x` need
`t_x ∈ {5, -3}` for every `x`; as `∑ t_x = 0`, three of them would be `5` and five `-3`, so
`∑ t_x ^ 2 = 120`, while `∑ t_x ^ 2 = 8 · 7 = 56` for any signs. In Lean the 128 choices are
closed one by one by `omega`. The facts about the group itself (the counts 256 and 262, and
which classes make `ℓ` odd) are checked by the kernel on the 512 elements, on the product
`ℤ / 8 × ℤ / 8 × ℤ / 8`; the statement for `Fin 3 → ℤ / 8` follows by the coordinates.

The same count does not exclude 22: `(3, 3, 3, 3, 3, 3, 3, 1)` passes it.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Def. 1.1 p. 102 (the notion).
* H. Haanpää, P. R. J. Östergård, *Sets in abelian groups with distinct sums of pairs*, J. Number
  Theory 123 (2007), 144–153, Theorem 2 pp. 146–147: the count of ordered pairs by their
  difference, the elements of order 2 apart, for sets in which the sums of two different
  elements are distinct. The count of this file is the same one, taken half by half.
* B. Bajnok, *Additive combinatorics: a menu of research problems*, arXiv:1705.07444,
  Proposition C.7, p. 152 (the count of all differences) and Problem C.22, p. 155 (the powers
  of a cyclic group that reach it, for the strict notion).

The exclusion of 23 was not found in the sources checked;
`notes/problems/green31-above-cube-root.md` says where it stands.
-/

@[expose] public section

open Finset

namespace Finset

/-- The elements of `S` whose class `c a` lies in a list `L` without repetition are counted
class by class. -/
theorem card_filter_mem_list {α ι : Type*} [DecidableEq ι] (S : Finset α) (c : α → ι)
    (L : List ι) (hL : L.Nodup) :
    #(S.filter fun a => c a ∈ L) = (L.map fun j => #(S.filter fun a => c a = j)).sum := by
  classical
  induction L with
  | nil => simp
  | cons j L ih =>
    obtain ⟨hj, hL'⟩ := List.nodup_cons.1 hL
    have hsplit : (S.filter fun a => c a ∈ j :: L) =
        (S.filter fun a => c a = j) ∪ S.filter fun a => c a ∈ L := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ⟨h, h1 | h1⟩
        · exact .inl ⟨h, h1⟩
        · exact .inr ⟨h, h1⟩
      · rintro (⟨h, h1⟩ | ⟨h, h1⟩)
        · exact ⟨h, .inl h1⟩
        · exact ⟨h, .inr h1⟩
    rw [hsplit, Finset.card_union_of_disjoint, ih hL', List.map_cons, List.sum_cons]
    exact Finset.disjoint_left.2 fun a h1 h2 => hj (by
      rw [← (Finset.mem_filter.1 h1).2]
      exact (Finset.mem_filter.1 h2).2)

/-- If every element of `S` has its class in a list `L` without repetition, then `S` is counted
class by class. -/
theorem card_eq_sum_card_filter_of_forall_mem_list {α ι : Type*} [DecidableEq ι] (S : Finset α)
    (c : α → ι) (L : List ι) (hL : L.Nodup) (h : ∀ a ∈ S, c a ∈ L) :
    #S = (L.map fun j => #(S.filter fun a => c a = j)).sum := by
  rw [← card_filter_mem_list S c L hL, Finset.filter_true_of_mem h]

/-- Two numbers `A` and `23 - A` with `2 A (23 - A) ≤ 256` and
`A (A - 1) + (23 - A) (22 - A) ≤ 262` are 9 and 14. -/
private theorem nine_or_fourteen : ∀ A : ℕ, A < 24 → 2 * (A * (23 - A)) ≤ 256 →
    A * A - A + ((23 - A) * (23 - A) - (23 - A)) ≤ 262 → A = 9 ∨ A = 14 := by
  decide

variable {G : Type*} [AddCommGroup G] {S : Finset G}

/-- An additive map to `ℤ / 8` is even on the elements `d` with `2 d = 0`. -/
private theorem val_mod_two_ne_one_of_add_self_eq_zero (ℓ : G → ZMod 8)
    (hℓ : ∀ a b, ℓ (a - b) = ℓ a - ℓ b) {d : G} (hd : d + d = 0) : ¬ (ℓ d).val % 2 = 1 := by
  have key : ∀ z : ZMod 8, z = 0 - z → ¬ z.val % 2 = 1 := by decide
  have h0 : ℓ 0 = 0 := by simpa using hℓ 0 0
  have hd' : 0 - d = d := by
    rw [zero_sub]
    exact (eq_neg_of_add_eq_zero_left hd).symm
  have h := hℓ 0 d
  rw [hd', h0] at h
  exact key _ h

/-- **Pairs across two parts.** Let `A` and `B` be parts of a Sidon set in the sense of Babai and
Sós such that the differences between an element of `A` and an element of `B`, in both orders,
lie in `D`, where no element `d` of `D` has `2 d = 0`. Then `2 #A #B ≤ #D`. -/
theorem IsBabaiSosSidon.two_mul_card_mul_card_le [DecidableEq G] (hS : S.IsBabaiSosSidon)
    {A B D : Finset G} (hA : A ⊆ S) (hB : B ⊆ S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a - b ∈ D ∧ b - a ∈ D) (hD : ∀ d ∈ D, ¬ (d + d = 0)) :
    2 * (#A * #B) ≤ #D := by
  have hne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb e =>
    hD _ (hAB a ha b hb).1 (by rw [e, sub_self, add_zero])
  have hP := hS.card_pairs_le (D := D) (P := (A ×ˢ B) ∪ (B ×ˢ A)) (fun p hp => by
    rcases Finset.mem_union.1 hp with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
      exact ⟨hA h1, hB h2, hne _ h1 _ h2, (hAB _ h1 _ h2).1⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
      exact ⟨hB h1, hA h2, fun e => hne _ h2 _ h1 e.symm, (hAB _ h2 _ h1).2⟩)
  have hcard : #((A ×ˢ B) ∪ (B ×ˢ A)) = #A * #B + #B * #A := by
    rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
    exact Finset.disjoint_left.2 fun p h1 h2 =>
      hne _ (Finset.mem_product.1 h1).1 _ (Finset.mem_product.1 h2).1 rfl
  have h0 : #(D.filter fun d => d + d = 0) = 0 := by
    rw [Finset.filter_false_of_mem hD, Finset.card_empty]
  calc 2 * (#A * #B) = #A * #B + #B * #A := by rw [Nat.mul_comm (#B) (#A), Nat.two_mul]
    _ = #((A ×ˢ B) ∪ (B ×ˢ A)) := hcard.symm
    _ ≤ #(D.filter fun d => ¬ (d + d = 0)) + 2 * #(D.filter fun d => d + d = 0) := hP
    _ = #(D.filter fun d => ¬ (d + d = 0)) := by rw [h0, Nat.mul_zero, Nat.add_zero]
    _ ≤ #D := Finset.card_filter_le _ _

/-- **Pairs inside two parts.** Let `A` and `B` be disjoint parts of a Sidon set in the sense of
Babai and Sós such that two different elements of one part differ by an element of `D`. Then
`#A (#A - 1) + #B (#B - 1) ≤ #{d ∈ D | 2 d ≠ 0} + 2 #{d ∈ D | 2 d = 0}`. -/
theorem IsBabaiSosSidon.card_offDiag_add_card_offDiag_le [DecidableEq G]
    (hS : S.IsBabaiSosSidon) {A B D : Finset G} (hA : A ⊆ S) (hB : B ⊆ S) (hdisj : Disjoint A B)
    (hAA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → a - a' ∈ D)
    (hBB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → b - b' ∈ D) :
    (#A * #A - #A) + (#B * #B - #B) ≤
      #(D.filter fun d => ¬ (d + d = 0)) + 2 * #(D.filter fun d => d + d = 0) := by
  have hP := hS.card_pairs_le (D := D) (P := A.offDiag ∪ B.offDiag) (fun p hp => by
    rcases Finset.mem_union.1 hp with h | h
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 h
      exact ⟨hA h1, hA h2, h3, hAA _ h1 _ h2 h3⟩
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 h
      exact ⟨hB h1, hB h2, h3, hBB _ h1 _ h2 h3⟩)
  have hcard : #(A.offDiag ∪ B.offDiag) = (#A * #A - #A) + (#B * #B - #B) := by
    rw [Finset.card_union_of_disjoint, Finset.offDiag_card, Finset.offDiag_card]
    exact Finset.disjoint_left.2 fun p h1 h2 =>
      Finset.disjoint_left.1 hdisj (Finset.mem_offDiag.1 h1).1 (Finset.mem_offDiag.1 h2).1
  rw [hcard] at hP
  exact hP

/-- **The two halves of a set of 23 elements.** Let `ℓ` be an additive map from a finite group
`G` to `ℤ / 8` that is odd on at most 256 elements, and such that the non-zero elements where
it is even number at most 262 when those of order 2 are counted twice. Then `ℓ` is odd on 9 or
on 14 elements of a Sidon set in the sense of Babai and Sós with 23 elements. -/
theorem IsBabaiSosSidon.card_filter_odd_eq_nine_or_fourteen [Fintype G] [DecidableEq G]
    (hS : S.IsBabaiSosSidon) (h23 : #S = 23) (ℓ : G → ZMod 8)
    (hℓ : ∀ a b, ℓ (a - b) = ℓ a - ℓ b)
    (h1 : #(univ.filter fun d : G => (ℓ d).val % 2 = 1) ≤ 256)
    (h2 : #((univ.filter fun d : G => d ≠ 0 ∧ ¬ (ℓ d).val % 2 = 1).filter
        fun d => ¬ (d + d = 0)) +
      2 * #((univ.filter fun d : G => d ≠ 0 ∧ ¬ (ℓ d).val % 2 = 1).filter
        fun d => d + d = 0) ≤ 262) :
    #(S.filter fun a => (ℓ a).val % 2 = 1) = 9 ∨
      #(S.filter fun a => (ℓ a).val % 2 = 1) = 14 := by
  have key : ∀ z w : ZMod 8, z.val % 2 = 1 → ¬ w.val % 2 = 1 →
      (z - w).val % 2 = 1 ∧ (w - z).val % 2 = 1 := by decide
  have key' : ∀ z w : ZMod 8, (z.val % 2 = 1 ↔ w.val % 2 = 1) → ¬ (z - w).val % 2 = 1 := by
    decide
  have hx := hS.two_mul_card_mul_card_le (A := S.filter fun a => (ℓ a).val % 2 = 1)
    (B := S.filter fun a => ¬ (ℓ a).val % 2 = 1)
    (D := univ.filter fun d : G => (ℓ d).val % 2 = 1)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun a ha b hb => by
      have h := key (ℓ a) (ℓ b) (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      rw [← hℓ a b, ← hℓ b a] at h
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩⟩)
    (fun d hd hdd =>
      val_mod_two_ne_one_of_add_self_eq_zero ℓ hℓ hdd (Finset.mem_filter.1 hd).2)
  have hs := hS.card_offDiag_add_card_offDiag_le (A := S.filter fun a => (ℓ a).val % 2 = 1)
    (B := S.filter fun a => ¬ (ℓ a).val % 2 = 1)
    (D := univ.filter fun d : G => d ≠ 0 ∧ ¬ (ℓ d).val % 2 = 1)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.disjoint_filter.2 fun a _ h3 h4 => h4 h3)
    (fun a ha a' ha' hne => by
      have h := key' (ℓ a) (ℓ a')
        (iff_of_true (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 ha').2)
      rw [← hℓ a a'] at h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_ne_zero.2 hne, h⟩)
    (fun b hb b' hb' hne => by
      have h := key' (ℓ b) (ℓ b')
        (iff_of_false (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hb').2)
      rw [← hℓ b b'] at h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_ne_zero.2 hne, h⟩)
  have hU : (S.filter fun a => (ℓ a).val % 2 = 1) ∪
      (S.filter fun a => ¬ (ℓ a).val % 2 = 1) = S := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      by_cases hp : (ℓ a).val % 2 = 1
      · exact .inl ⟨h, hp⟩
      · exact .inr ⟨h, hp⟩
  have hAB : #(S.filter fun a => (ℓ a).val % 2 = 1) +
      #(S.filter fun a => ¬ (ℓ a).val % 2 = 1) = 23 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun a _ h3 h4 => h4 h3), hU,
      h23]
  have hB : #(S.filter fun a => ¬ (ℓ a).val % 2 = 1) =
      23 - #(S.filter fun a => (ℓ a).val % 2 = 1) := by
    omega
  rw [hB] at hx hs
  exact nine_or_fourteen _ (by omega) (hx.trans h1) (hs.trans h2)

/-- The statement of `Finset.IsBabaiSosSidon.card_filter_odd_eq_nine_or_fourteen` when the
elements where `ℓ` is odd are those of the classes (for a map `c`) in a list `L`: the numbers of
elements of the set in these classes add up to 9 or to 14. -/
theorem IsBabaiSosSidon.sum_card_classes_eq_nine_or_fourteen [Fintype G] [DecidableEq G]
    {ι : Type*} [DecidableEq ι] (hS : S.IsBabaiSosSidon) (h23 : #S = 23) (ℓ : G → ZMod 8)
    (hℓ : ∀ a b, ℓ (a - b) = ℓ a - ℓ b)
    (h1 : #(univ.filter fun d : G => (ℓ d).val % 2 = 1) ≤ 256)
    (h2 : #((univ.filter fun d : G => d ≠ 0 ∧ ¬ (ℓ d).val % 2 = 1).filter
        fun d => ¬ (d + d = 0)) +
      2 * #((univ.filter fun d : G => d ≠ 0 ∧ ¬ (ℓ d).val % 2 = 1).filter
        fun d => d + d = 0) ≤ 262)
    (c : G → ι) (L : List ι) (hL : L.Nodup) (hc : ∀ a, (ℓ a).val % 2 = 1 ↔ c a ∈ L) :
    (L.map fun j => #(S.filter fun a => c a = j)).sum = 9 ∨
      (L.map fun j => #(S.filter fun a => c a = j)).sum = 14 := by
  have hfc : (S.filter fun a => (ℓ a).val % 2 = 1) = S.filter fun a => c a ∈ L :=
    Finset.filter_congr fun a _ => hc a
  rw [← card_filter_mem_list S c L hL, ← hfc]
  exact hS.card_filter_odd_eq_nine_or_fourteen h23 ℓ hℓ h1 h2

end Finset

namespace Chords

/-- The class of an element of `ℤ / 8 × ℤ / 8 × ℤ / 8` modulo the doubles, as a number below 8:
its binary digits are the parities of the three coordinates. -/
private def sidonCubeClass (a : ZMod 8 × ZMod 8 × ZMod 8) : ℕ :=
  a.1.val % 2 + 2 * (a.2.1.val % 2) + 4 * (a.2.2.val % 2)

/-- The facts about the group `ℤ / 8 × ℤ / 8 × ℤ / 8` that the count uses for the map
`ℓ = u₁ x₁ + u₂ x₂ + u₃ x₃`: it is odd on at most 256 elements, the non-zero elements where it
is even number at most 262 when those of order 2 are counted twice, and it is odd on the classes
of the list `L`. -/
private def SidonCubeFacts (u₁ u₂ u₃ : ZMod 8) (L : List ℕ) : Prop :=
  #(univ.filter fun d : ZMod 8 × ZMod 8 × ZMod 8 =>
      (u₁ * d.1 + u₂ * d.2.1 + u₃ * d.2.2).val % 2 = 1) ≤ 256 ∧
    #((univ.filter fun d : ZMod 8 × ZMod 8 × ZMod 8 =>
        d ≠ 0 ∧ ¬ (u₁ * d.1 + u₂ * d.2.1 + u₃ * d.2.2).val % 2 = 1).filter
          fun d => ¬ (d + d = 0)) +
      2 * #((univ.filter fun d : ZMod 8 × ZMod 8 × ZMod 8 =>
        d ≠ 0 ∧ ¬ (u₁ * d.1 + u₂ * d.2.1 + u₃ * d.2.2).val % 2 = 1).filter
          fun d => d + d = 0) ≤ 262 ∧
    ∀ a : ZMod 8 × ZMod 8 × ZMod 8,
      (u₁ * a.1 + u₂ * a.2.1 + u₃ * a.2.2).val % 2 = 1 ↔ sidonCubeClass a ∈ L

private theorem sidonCubeFacts_100 : SidonCubeFacts 1 0 0 [1, 3, 5, 7] := by
  unfold SidonCubeFacts
  decide +kernel

private theorem sidonCubeFacts_010 : SidonCubeFacts 0 1 0 [2, 3, 6, 7] := by
  unfold SidonCubeFacts
  decide +kernel

private theorem sidonCubeFacts_001 : SidonCubeFacts 0 0 1 [4, 5, 6, 7] := by
  unfold SidonCubeFacts
  decide +kernel

private theorem sidonCubeFacts_110 : SidonCubeFacts 1 1 0 [1, 2, 5, 6] := by
  unfold SidonCubeFacts
  decide +kernel

private theorem sidonCubeFacts_101 : SidonCubeFacts 1 0 1 [1, 3, 4, 6] := by
  unfold SidonCubeFacts
  decide +kernel

private theorem sidonCubeFacts_011 : SidonCubeFacts 0 1 1 [2, 3, 4, 5] := by
  unfold SidonCubeFacts
  decide +kernel

private theorem sidonCubeFacts_111 : SidonCubeFacts 1 1 1 [1, 2, 4, 7] := by
  unfold SidonCubeFacts
  decide +kernel

private theorem sidonCubeClass_mem : ∀ a : ZMod 8 × ZMod 8 × ZMod 8,
    sidonCubeClass a ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ) := by
  decide +kernel

/-- For each of the seven maps, the classes where it is odd hold 9 or 14 elements of a Sidon
set of 23 elements. -/
private theorem sum_sidonCubeClass_eq_nine_or_fourteen {S : Finset (ZMod 8 × ZMod 8 × ZMod 8)}
    (hS : S.IsBabaiSosSidon) (h23 : #S = 23) {u₁ u₂ u₃ : ZMod 8} {L : List ℕ} (hL : L.Nodup)
    (hf : SidonCubeFacts u₁ u₂ u₃ L) :
    (L.map fun j => #(S.filter fun a => sidonCubeClass a = j)).sum = 9 ∨
      (L.map fun j => #(S.filter fun a => sidonCubeClass a = j)).sum = 14 := by
  unfold SidonCubeFacts at hf
  obtain ⟨h1, h2, hc⟩ := hf
  exact hS.sum_card_classes_eq_nine_or_fourteen h23
    (fun d => u₁ * d.1 + u₂ * d.2.1 + u₃ * d.2.2)
    (fun a b => by
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring)
    h1 h2 sidonCubeClass L hL hc

end Chords

namespace Finset

/-- **No Sidon set of 23 elements**, on the product `ℤ / 8 × ℤ / 8 × ℤ / 8`. -/
theorem IsBabaiSosSidon.card_ne_twenty_three_prod {S : Finset (ZMod 8 × ZMod 8 × ZMod 8)}
    (hS : S.IsBabaiSosSidon) : #S ≠ 23 := by
  intro h23
  have e1 := Chords.sum_sidonCubeClass_eq_nine_or_fourteen hS h23 (by decide)
    Chords.sidonCubeFacts_100
  have e2 := Chords.sum_sidonCubeClass_eq_nine_or_fourteen hS h23 (by decide)
    Chords.sidonCubeFacts_010
  have e3 := Chords.sum_sidonCubeClass_eq_nine_or_fourteen hS h23 (by decide)
    Chords.sidonCubeFacts_001
  have e4 := Chords.sum_sidonCubeClass_eq_nine_or_fourteen hS h23 (by decide)
    Chords.sidonCubeFacts_110
  have e5 := Chords.sum_sidonCubeClass_eq_nine_or_fourteen hS h23 (by decide)
    Chords.sidonCubeFacts_101
  have e6 := Chords.sum_sidonCubeClass_eq_nine_or_fourteen hS h23 (by decide)
    Chords.sidonCubeFacts_011
  have e7 := Chords.sum_sidonCubeClass_eq_nine_or_fourteen hS h23 (by decide)
    Chords.sidonCubeFacts_111
  have et := card_eq_sum_card_filter_of_forall_mem_list S Chords.sidonCubeClass
    [0, 1, 2, 3, 4, 5, 6, 7] (by decide) fun a _ => Chords.sidonCubeClass_mem a
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2 e3 e4 e5 e6 e7 et
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
    rcases e4 with e4 | e4 <;> rcases e5 with e5 | e5 <;> rcases e6 with e6 | e6 <;>
    rcases e7 with e7 | e7 <;> omega

/-- **No Sidon set of 23 elements in `(ℤ / 8) ^ 3`**, in the sense of Babai and Sós. -/
theorem IsBabaiSosSidon.card_ne_twenty_three {S : Finset (Fin 3 → ZMod 8)}
    (hS : S.IsBabaiSosSidon) : #S ≠ 23 := by
  have hinj : Function.Injective fun a : Fin 3 → ZMod 8 => (a 0, a 1, a 2) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hS' : (S.image fun a : Fin 3 → ZMod 8 => (a 0, a 1, a 2)).IsBabaiSosSidon :=
    hS.image fun a _ b _ c _ d _ h => by
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
      funext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  have hcard : #(S.image fun a : Fin 3 → ZMod 8 => (a 0, a 1, a 2)) = #S :=
    Finset.card_image_of_injective S hinj
  intro h23
  exact hS'.card_ne_twenty_three_prod (hcard.trans h23)

/-- **At most 22.** A Sidon set in the sense of Babai and Sós in `(ℤ / 8) ^ 3` has at most 22
elements; the count of all differences allows 23. -/
theorem IsBabaiSosSidon.card_le_twenty_two {S : Finset (Fin 3 → ZMod 8)}
    (hS : S.IsBabaiSosSidon) : #S ≤ 22 := by
  by_contra h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (show 23 ≤ #S by omega)
  exact (hS.mono hT).card_ne_twenty_three hcard

end Finset
