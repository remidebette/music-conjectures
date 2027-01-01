module

public import MusicConjectures.Paths.GroupLists.Cases

/-!
# Eight neighbours in every commutative group of at most 64 elements

A finite commutative group is a product of note clocks whose sizes are powers of primes
(`GroupProducts.lean`). With at most 64 elements there are at most six factors, and each product
is either cyclic, where the finite check of the note clocks applies, or one of the groups of the
folder `GroupLists`, where the kernel has checked a list for every choice of steps
(`GroupSquares.lean`).

* `GroupSquares.settlesEight_of_card_le`: the group is settled.
* **`EightSteps.isHamiltonDecomposableInto_of_card_le`**: eight neighbours, none its own opposite,
  that generate a commutative group of at most 64 elements: the graph splits into four Hamilton
  cycles.

The statement is the case of degree 8 of Alspach's conjecture for these groups (B. Alspach,
*Research problem 59*, Discrete Mathematics 50 (1984), p. 115).
-/

public section

namespace GroupSquares

/-- **Every commutative group of at most 64 elements is settled for eight neighbours.** -/
theorem settlesEight_of_card_le {T : Type*} [AddCommGroup T] [Finite T] (h : Nat.card T ≤ 64) :
    SettlesEight T := by
  obtain ⟨k, m, mono, hm, ⟨f⟩⟩ := exists_addEquiv_pi_zmod T
  have pos : ∀ j, NeZero (m j) := fun j => ⟨by have := (hm j).1; omega⟩
  have eq : Nat.card T = ∏ j, m j := by
    rw [Nat.card_congr f.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
  have k6 : k ≤ 6 := by
    have h1 : 2 ^ k ≤ ∏ j, m j := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin k => 2) (g := m)
        fun j _ => (hm j).1
    by_contra lt
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 7 ≤ k by omega)
    omega
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  · have : Subsingleton T := f.toEquiv.subsingleton
    exact settlesEight_of_isAddCyclic (by omega)
  · have : IsAddCyclic T := isAddCyclic_of_surjective (f.trans (piOne m)).symm
      (f.trans (piOne m)).symm.surjective
    exact settlesEight_of_isAddCyclic (by omega)
  · simp only [Fin.prod_univ_two] at eq
    exact (settlesEight_prod2 (a := m 0) (b := m 1) (hm 0).1 (mono (by decide)) (hm 0).2
      (hm 1).2 (by omega)).of_addEquiv (f.trans ((piSucc m).trans
        (AddEquiv.prodCongr (AddEquiv.refl _) (piOne _))))
  · simp only [Fin.prod_univ_three, mul_assoc] at eq
    exact (settlesEight_prod3 (a := m 0) (b := m 1) (c := m 2) (hm 0).1 (mono (by decide))
      (mono (by decide)) (hm 0).2 (hm 1).2 (hm 2).2 (by omega)).of_addEquiv
      (f.trans ((piSucc m).trans (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
        (AddEquiv.prodCongr (AddEquiv.refl _) (piOne _))))))
  · simp only [Fin.prod_univ_four, mul_assoc] at eq
    exact (settlesEight_prod4 (a := m 0) (b := m 1) (c := m 2) (d := m 3) (hm 0).1
      (mono (by decide)) (mono (by decide)) (mono (by decide)) (hm 0).2 (hm 1).2 (hm 2).2
      (hm 3).2 (by omega)).of_addEquiv
      (f.trans ((piSucc m).trans (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
        (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
          (AddEquiv.prodCongr (AddEquiv.refl _) (piOne _))))))))
  · simp only [Fin.prod_univ_five, mul_assoc] at eq
    exact (settlesEight_prod5 (a := m 0) (b := m 1) (c := m 2) (d := m 3) (e := m 4) (hm 0).1
      (mono (by decide)) (mono (by decide)) (mono (by decide)) (mono (by decide)) (hm 0).2
      (hm 1).2 (hm 2).2 (hm 3).2 (hm 4).2 (by omega)).of_addEquiv
      (f.trans ((piSucc m).trans (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
        (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
          (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
            (AddEquiv.prodCongr (AddEquiv.refl _) (piOne _))))))))))
  · simp only [Fin.prod_univ_six, mul_assoc] at eq
    exact (settlesEight_prod6 (a := m 0) (b := m 1) (c := m 2) (d := m 3) (e := m 4) (f := m 5)
      (hm 0).1 (mono (by decide)) (mono (by decide)) (mono (by decide)) (mono (by decide))
      (mono (by decide)) (hm 0).2 (hm 1).2 (hm 2).2 (hm 3).2 (hm 4).2 (hm 5).2
      (by omega)).of_addEquiv
      (f.trans ((piSucc m).trans (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
        (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
          (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
            (AddEquiv.prodCongr (AddEquiv.refl _) ((piSucc _).trans
              (AddEquiv.prodCongr (AddEquiv.refl _) (piOne _))))))))))))

end GroupSquares

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph

/-- **Eight neighbours in a commutative group of at most 64 elements.** Eight steps, none its own
opposite, that reach every element: the graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_card_le {A : Type*} [AddCommGroup A] [Finite A]
    (small : Nat.card A ≤ 64) {S : Finset A} (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S)
    (own : ∀ x ∈ S, x + x ≠ 0) (gen : AddSubgroup.closure (S : Set A) = ⊤) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 :=
  GroupSquares.settlesEight_of_card_le small S eight neg own gen

end EightSteps
