module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Large Sidon sets by the greedy argument

A Sidon set to which no note can be added is not small. In a finite abelian group where every
element has at most one half, a Sidon set `S` that cannot be extended satisfies `|G| ≤ |S| ^ 3`:
a note `x` outside `S` is refused only because `x + a = b + c` or `x + x = b + c` with `a`, `b`,
`c` in `S`, so every element of the group is `b + c - a` or half of `b + c`. The triples
`(b, b, c)` with `b ≠ c` give only `c` by the first formula, so they are free to stand for the
half of `b + c`: `|S| ^ 3` triples reach the whole group.

* `Finset.IsSidon.natCard_le_card_pow_three`: the bound for a Sidon set that cannot be extended;
* `Finset.exists_isSidon_natCard_le_card_pow_three`: such a set exists when doubling is injective;
* `Finset.exists_isBabaiSosSidon_natCard_le_card_pow_three`: the same for the notion of Babai and
  Sós in a group of odd order, where it agrees with the strict one.

Groups of even order are not treated here.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Definition 1.1 p. 102 for the notion. The count by triples is written here.

## Lean: what exists

* Tau Ceti has `Finset.IsSidon` and the upper bound `|S| (|S| - 1) ≤ |G| - 1`
  (`Finset.IsSidon.card_mul_card_sub_one_le`). PaperLib (AI-written and agent-reviewed) has greedy
  Sidon sequences of natural numbers (`PaperLib/Combinatorics/Additive/GreedySidon.lean`). The
  bound for finite groups was not found in either.
-/

@[expose] public section

namespace Finset

variable {G : Type*} [AddCommGroup G]

/-- If adding `x` to a Sidon set `S` breaks the Sidon property, then `x + a = b + c` or
`x + x = b + c` for some `a`, `b`, `c` in `S`. -/
theorem IsSidon.exists_of_not_isSidon_insert [DecidableEq G] {S : Finset G} (hS : S.IsSidon)
    {x : G} (hx : ¬ (insert x S).IsSidon) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x + a = b + c) ∨ ∃ b ∈ S, ∃ c ∈ S, x + x = b + c := by
  by_contra! hne
  obtain ⟨h1, h2⟩ := hne
  refine hx (isSidon_iff.2 fun a ha b hb c hc d hd h => ?_)
  rw [mem_insert] at ha hb hc hd
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with rfl | hc <;>
    rcases hd with rfl | hd
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, add_left_cancel h⟩
  · exact .inr ⟨rfl, add_right_cancel h⟩
  · exact absurd h (h2 c hc d hd)
  · exact .inl ⟨rfl, add_left_cancel h⟩
  · exact .inl ⟨rfl, add_left_cancel h⟩
  · exact .inr ⟨rfl, add_left_cancel (h.trans (add_comm _ _))⟩
  · exact absurd h (h1 b hb c hc d hd)
  · exact .inl ⟨add_right_cancel h, rfl⟩
  · exact .inr ⟨add_right_cancel (h.trans (add_comm _ _)), rfl⟩
  · exact .inl ⟨add_right_cancel h, rfl⟩
  · exact absurd ((add_comm _ _).trans h) (h1 a ha c hc d hd)
  · exact absurd h.symm (h2 a ha b hb)
  · exact absurd h.symm (h1 d hd a ha b hb)
  · exact absurd ((add_comm _ _).trans h.symm) (h1 c hc a ha b hb)
  · exact hS.eq_and_eq_or_eq_and_eq ha hb hc hd h

/-- **The greedy bound.** In a finite abelian group where doubling is injective, a Sidon set `S`
to which no element can be added satisfies `|G| ≤ |S| ^ 3`. -/
theorem IsSidon.natCard_le_card_pow_three [Finite G] [DecidableEq G]
    (h2 : Function.Injective fun x : G => x + x) {S : Finset G} (hS : S.IsSidon)
    (hmax : ∀ x ∉ S, ¬ (insert x S).IsSidon) : Nat.card G ≤ #S ^ 3 := by
  obtain ⟨half, hhalf⟩ := (Finite.surjective_of_injective h2).hasRightInverse
  let f : S × S × S → G := fun t =>
    if t.1 = t.2.1 ∧ t.2.1 ≠ t.2.2 then half (t.2.1 + t.2.2) else t.2.1 + t.2.2 - t.1
  have hdiag : ∀ x ∈ S, ∃ t, f t = x := fun x hx => ⟨(⟨x, hx⟩, ⟨x, hx⟩, ⟨x, hx⟩), by simp [f]⟩
  have hf : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ S
    · exact hdiag x hx
    rcases hS.exists_of_not_isSidon_insert (hmax x hx) with
      ⟨a, ha, b, hb, c, hc, h⟩ | ⟨b, hb, c, hc, h⟩
    · have hab : a ≠ b := by
        rintro rfl
        exact hx (add_right_cancel (h.trans (add_comm _ _)) ▸ hc)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), by simp [f, hab, ← h]⟩
    · have hbc : b ≠ c := by
        rintro rfl
        exact hx (h2 h ▸ hb)
      refine ⟨(⟨b, hb⟩, ⟨b, hb⟩, ⟨c, hc⟩), ?_⟩
      have : f (⟨b, hb⟩, ⟨b, hb⟩, ⟨c, hc⟩) = half (b + c) := by simp [f, hbc]
      rw [this]
      exact h2 ((hhalf (b + c)).trans h.symm)
  calc Nat.card G ≤ Nat.card (S × S × S) := Nat.card_le_card_of_surjective f hf
    _ = #S ^ 3 := by simp; ring

/-- A finite abelian group where doubling is injective has a Sidon set `S` with
`|G| ≤ |S| ^ 3`. -/
theorem exists_isSidon_natCard_le_card_pow_three [Finite G]
    (h2 : Function.Injective fun x : G => x + x) :
    ∃ S : Finset G, S.IsSidon ∧ Nat.card G ≤ #S ^ 3 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.filter fun S : Finset G => S.IsSidon) card
    ⟨∅, by simp⟩
  rw [mem_filter_univ] at hS
  refine ⟨S, hS, hS.natCard_le_card_pow_three h2 fun x hx h => ?_⟩
  have := hmax (insert x S) (by simpa using h)
  rw [card_insert_of_notMem hx] at this
  omega

/-- **Babai–Sós Sidon sets in groups of odd order.** A finite abelian group of odd order `n` has a
Sidon set `S` in the sense of Babai and Sós with `n ≤ |S| ^ 3`. -/
theorem exists_isBabaiSosSidon_natCard_le_card_pow_three (hG : Odd (Nat.card G)) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ Nat.card G ≤ #S ^ 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero hG.pos.ne'
  have h2 : Function.Injective fun x : G => x + x := by
    intro x y h
    exact (nsmulCoprime hG.coprime_two_right).injective (by simpa [two_nsmul] using h)
  obtain ⟨S, hS, hcard⟩ := exists_isSidon_natCard_le_card_pow_three h2
  exact ⟨S, hS.isBabaiSosSidon, hcard⟩

end Finset
