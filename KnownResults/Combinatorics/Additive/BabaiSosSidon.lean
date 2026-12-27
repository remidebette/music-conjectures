module

public import Mathlib.Combinatorics.Additive.FreimanHom
public import TauCeti.Combinatorics.Additive.Sidon.Basic

/-!
# Sidon sets in the sense of Babai and Sós

A chord in which no interval occurs twice is a *Sidon set*: `a + b = c + d` inside the chord only
when the two sums use the same notes. Tau Ceti's `Finset.IsSidon` is the strict form, which also
forbids `a + a = c + c` for two different notes `a`, `c`. In a group with elements of order two
(every note clock with an even number of notes, where `c` can be the tritone of `a`) Babai and
Sós allow that coincidence. This file defines their notion, `Finset.IsBabaiSosSidon`, compares it
with the strict one and transfers it along maps:

* `Finset.IsSidon.isBabaiSosSidon`: a strict Sidon set is one;
* `Finset.isBabaiSosSidon_iff_isSidon`: the two notions agree when `x ↦ x + x` is injective;
* `Finset.IsBabaiSosSidon.mono`, `Finset.isBabaiSosSidon_vadd_finset`: subsets and translates;
* `Finset.IsBabaiSosSidon.image_of_injective`: the image under an injective homomorphism, so a
  set found in a subgroup is one in the whole group;
* `Finset.IsBabaiSosSidon.image_of_leftInvOn`: a lift through a homomorphism, so a set found in a
  quotient gives one of the same size in the group (`Finset.IsBabaiSosSidon.exists_lift`);
* `Finset.IsBabaiSosSidon.of_isAddFreimanHom`: the general form, for a Freiman homomorphism of
  order 2 that is injective on the set.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Definition 1.1 p. 102. Here the group is commutative and written additively.

## Lean: what exists

* Tau Ceti has the strict notion, `Finset.IsSidon`
  (`TauCeti/Combinatorics/Additive/Sidon/Basic.lean`), with `Finset.IsSidon.image` for maps that
  reflect equal sums. Mathlib has Freiman homomorphisms (`IsAddFreimanHom`) and no Sidon sets.
* PaperLib (AI-written and agent-reviewed) has the strict notion on sets, `Set.IsAddSidon`
  (`PaperLib/Combinatorics/Additive/Sidon.lean`).
* cslib-frontier has the notion of this file for sets of bit strings only, `Cslib.IsBinarySidon`
  (`CslibFrontier/Foundations/Combinatorics/Additive/BinarySidon.lean`), where `a + a = 0` always.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

variable {G H : Type*}

section Add

variable [Add G] [Add H] {A B : Finset G}

/-- A finite set `A` is a **Sidon set in the sense of Babai and Sós** when `a + b = c + d` with
`a, b, c, d ∈ A` forces `(a, b) = (c, d)`, or `(a, b) = (d, c)`, or `a = b` and `c = d`. The last
case is what the strict notion `Finset.IsSidon` forbids. -/
def IsBabaiSosSidon (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    a = c ∧ b = d ∨ a = d ∧ b = c ∨ a = b ∧ c = d

/-- Being a Sidon set in the sense of Babai and Sós is decidable: small chords are checked by
`decide`. -/
instance [DecidableEq G] : DecidablePred (IsBabaiSosSidon : Finset G → Prop) :=
  fun A => inferInstanceAs (Decidable (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    a = c ∧ b = d ∨ a = d ∧ b = c ∨ a = b ∧ c = d))

/-- A strict Sidon set is a Sidon set in the sense of Babai and Sós. -/
theorem IsSidon.isBabaiSosSidon (hA : IsSidon A) : IsBabaiSosSidon A :=
  fun _ ha _ hb _ hc _ hd h =>
    (hA.eq_and_eq_or_eq_and_eq ha hb hc hd h).imp_right Or.inl

/-- The two notions of Sidon set agree when doubling is injective (no two notes a tritone
apart). -/
theorem isBabaiSosSidon_iff_isSidon (h2 : Function.Injective fun x : G => x + x) :
    IsBabaiSosSidon A ↔ IsSidon A := by
  refine ⟨fun hA => isSidon_iff.2 fun a ha b hb c hc d hd h => ?_, IsSidon.isBabaiSosSidon⟩
  rcases hA a ha b hb c hc d hd h with h' | h' | ⟨rfl, rfl⟩
  · exact .inl h'
  · exact .inr h'
  · exact .inl ⟨h2 h, h2 h⟩

/-- A subset of a Sidon set in the sense of Babai and Sós is one. -/
theorem IsBabaiSosSidon.mono (hBA : B ⊆ A) (hA : IsBabaiSosSidon A) : IsBabaiSosSidon B :=
  fun _ ha _ hb _ hc _ hd => hA _ (hBA ha) _ (hBA hb) _ (hBA hc) _ (hBA hd)

/-- The image of a Sidon set in the sense of Babai and Sós under a map that reflects equal sums
on it is one. -/
theorem IsBabaiSosSidon.image [DecidableEq H] {f : G → H} (hA : IsBabaiSosSidon A)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, f a + f b = f c + f d → a + b = c + d) :
    IsBabaiSosSidon (A.image f) := by
  simp only [IsBabaiSosSidon, forall_mem_image]
  intro a ha b hb c hc d hd h
  rcases hA a ha b hb c hc d hd (hsum a ha b hb c hc d hd h) with h' | h' | h'
  · exact .inl ⟨congrArg f h'.1, congrArg f h'.2⟩
  · exact .inr (.inl ⟨congrArg f h'.1, congrArg f h'.2⟩)
  · exact .inr (.inr ⟨congrArg f h'.1, congrArg f h'.2⟩)

/-- **From a subgroup to the group.** The image of a Sidon set in the sense of Babai and Sós
under an injective additive homomorphism is one. -/
theorem IsBabaiSosSidon.image_of_injective {F : Type*} [FunLike F G H] [AddHomClass F G H]
    [DecidableEq H] (hA : IsBabaiSosSidon A) (f : F) (hf : Function.Injective f) :
    IsBabaiSosSidon (A.image f) :=
  hA.image fun a _ b _ c _ d _ h => hf (by simpa only [map_add] using h)

/-- **From a quotient to the group.** If `s` picks, for each element of `A`, a preimage under the
additive homomorphism `f`, then the lifted set `A.image s` is a Sidon set in the sense of Babai
and Sós as soon as `A` is. -/
theorem IsBabaiSosSidon.image_of_leftInvOn {F : Type*} [FunLike F H G] [AddHomClass F H G]
    [DecidableEq H] (hA : IsBabaiSosSidon A) (f : F) {s : G → H} (hs : Set.LeftInvOn f s A) :
    IsBabaiSosSidon (A.image s) :=
  hA.image fun a ha b hb c hc d hd h => by
    simpa only [map_add, hs ha, hs hb, hs hc, hs hd] using congrArg f h

/-- Along a surjective additive homomorphism, a Sidon set in the sense of Babai and Sós lifts to
one with the same number of elements that maps onto it. -/
theorem IsBabaiSosSidon.exists_lift {F : Type*} [FunLike F H G] [AddHomClass F H G]
    [DecidableEq G] (hA : IsBabaiSosSidon A) (f : F) (hf : Function.Surjective f) :
    ∃ W : Finset H, IsBabaiSosSidon W ∧ #W = #A ∧ W.image f = A := by
  classical
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  refine ⟨A.image s, hA.image_of_leftInvOn f fun x _ => hs x,
    card_image_of_injective _ hs.injective, ?_⟩
  rw [image_image, show (f ∘ s : G → G) = id from funext hs, image_id]

end Add

/-- **Transfer along a Freiman homomorphism.** If a map `f` is injective on `W`, sends `W` into a
Sidon set `A` in the sense of Babai and Sós, and sends equal sums of two elements of `W` to equal
sums, then `W` is one too. -/
theorem IsBabaiSosSidon.of_isAddFreimanHom [AddCommMonoid G] [AddCommMonoid H] {A : Finset G}
    {W : Finset H} {f : H → G} (hA : IsBabaiSosSidon A)
    (hf : IsAddFreimanHom 2 (W : Set H) (A : Set G) f) (hinj : Set.InjOn f W) :
    IsBabaiSosSidon W := by
  intro a ha b hb c hc d hd h
  rcases hA _ (hf.mapsTo ha) _ (hf.mapsTo hb) _ (hf.mapsTo hc) _ (hf.mapsTo hd)
    (hf.add_eq_add ha hb hc hd h) with h' | h' | h'
  · exact .inl ⟨hinj ha hc h'.1, hinj hb hd h'.2⟩
  · exact .inr (.inl ⟨hinj ha hd h'.1, hinj hb hc h'.2⟩)
  · exact .inr (.inr ⟨hinj ha hb h'.1, hinj hc hd h'.2⟩)

/-- A translate (a transposition) of `A` is a Sidon set in the sense of Babai and Sós if and only
if `A` is. -/
@[simp]
theorem isBabaiSosSidon_vadd_finset [AddCancelCommMonoid G] [DecidableEq G] {A : Finset G}
    (x : G) : IsBabaiSosSidon (x +ᵥ A) ↔ IsBabaiSosSidon A := by
  have hcancel {a b c d : G} : x + a + (x + b) = x + c + (x + d) ↔ a + b = c + d := by
    rw [add_add_add_comm, add_add_add_comm x c, add_right_inj]
  refine ⟨fun hA a ha b hb c hc d hd h => ?_, fun hA => ?_⟩
  · simpa only [vadd_eq_add, add_right_inj] using
      hA _ (vadd_mem_vadd_finset ha) _ (vadd_mem_vadd_finset hb) _ (vadd_mem_vadd_finset hc) _
        (vadd_mem_vadd_finset hd) (hcancel.2 h)
  · rw [← image_vadd]
    exact hA.image fun _ _ _ _ _ _ _ _ h => hcancel.1 h

/-! ### Examples -/

/-- Two notes a tritone apart on the note clock of 12 notes: a Sidon set for Babai and Sós, not a
strict one, since `0 + 0 = 6 + 6`. -/
example : IsBabaiSosSidon ({0, 6} : Finset (Fin 12)) ∧ ¬ IsSidon ({0, 6} : Finset (Fin 12)) := by
  decide

end Finset
