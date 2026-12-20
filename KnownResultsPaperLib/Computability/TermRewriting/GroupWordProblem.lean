module

public import KnownResultsPaperLib.Computability.TermRewriting.GroupRules
public import Mathlib.Algebra.Group.ULift

/-!
# The word problem for groups, by rewriting

`group_identity_iff_joinable`: two group terms take the same value, under every valuation, in
every group (of any one universe), exactly when they have a common reduct under the ten rules of
Knuth and Bendix (`groupRules`). Since the rules terminate and are confluent
(`GroupRules.lean`), this decides whether an equation holds in all groups: reduce both sides to
their normal forms and compare them.

Musically: two sequences of chord moves of the Tonnetz that act alike in every group of moves are
recognised by reducing both to normal form.

The direction from a common reduct to the identity holds because every rule holds in every group.
For the other direction, the identity holds in particular in the free group on the variables
(lifted to the universe asked for), where the value of a normal form is its reduced word, so the
two normal forms are equal.

**Sources.** J. W. Klop, *Term rewriting systems: from Church–Rosser to Knuth–Bendix and beyond*,
CWI report CS-R9013 (1990), Theorem 2.1.1, p. 7, and §2.1.2, Table 5, p. 8. J. W. Klop, *Term
rewriting systems: a tutorial*, CWI note CS-N8701 (1987), §4, p. 23, and Theorems 4.1 and 4.2,
p. 26. The Lean rests on `GroupRules.lean` and, through it, on PaperLib (release v4.36.0,
AI-written and agent-reviewed) and Tau Ceti's language of groups.
-/

@[expose] public section

universe w

namespace Computability.RewritingLambda

open FirstOrder FirstOrder.Language Relation TauCeti

attribute [local instance] Group.structureOfGroup

/-- Group homomorphisms commute with the values of group terms. -/
theorem realize_comp_monoidHom {G H : Type*} [_root_.Group G] [_root_.Group H] (φ : G →* H)
    (v : ℕ → G) (t : Language.group.Term ℕ) : t.realize (φ ∘ v) = φ (t.realize v) := by
  induction t using group_term_induction with
  | hvar x => rfl
  | hone => simp
  | hinv t ih => simp [ih]
  | hmul t s iht ihs => simp [iht, ihs]

/-- **The word problem for groups by rewriting**: two group terms have the same value under every
valuation in every group of a given universe exactly when they have a common reduct under the ten
rules. -/
theorem group_identity_iff_joinable (s t : Language.group.Term ℕ) :
    (∀ (G : Type w) [_root_.Group G] (v : ℕ → G), s.realize v = t.realize v) ↔
      Joinable GroupStep s t := by
  constructor
  · intro h
    have hfree : s.realize FreeGroup.of = t.realize FreeGroup.of := by
      have := h (ULift.{w} (FreeGroup ℕ)) (MulEquiv.ulift.symm.toMonoidHom ∘ FreeGroup.of)
      rw [realize_comp_monoidHom, realize_comp_monoidHom] at this
      exact MulEquiv.ulift.symm.injective this
    obtain ⟨s', hsn⟩ := exists_hasNormalForm_of_isStrongNormalizing
      isStrongNormalizing_groupRules s
    obtain ⟨t', htn⟩ := exists_hasNormalForm_of_isStrongNormalizing
      isStrongNormalizing_groupRules t
    obtain ⟨hss', hs'⟩ := hasNormalForm_iff.mp hsn
    obtain ⟨htt', ht'⟩ := hasNormalForm_iff.mp htn
    have := eq_of_isNormalForm_of_realize_eq (isNormalForm_iff.mpr hs') (isNormalForm_iff.mpr ht')
      ((GroupStep.realize_eq_of_reflTransGen hss' _).symm.trans
        (hfree.trans (GroupStep.realize_eq_of_reflTransGen htt' _)))
    exact joinable_iff.mpr ⟨s', hss', this ▸ htt'⟩
  · intro h G _ v
    obtain ⟨d, hs, ht⟩ := joinable_iff.mp h
    exact (GroupStep.realize_eq_of_reflTransGen hs v).trans
      (GroupStep.realize_eq_of_reflTransGen ht v).symm

end Computability.RewritingLambda
