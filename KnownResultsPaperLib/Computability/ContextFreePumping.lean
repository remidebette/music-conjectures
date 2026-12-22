module

public import PaperLib.Computability.ContextFree.Basic

/-!
# Pumping lemma for context-free languages

`Language.IsContextFree.pumping`: a context-free language has a constant `p` such that every word
longer than `p` splits as `x u w v y`, with `u v` nonempty and `u w v` of length at most `p`, and
every `x uⁱ w vⁱ y` stays in the language. It restates PaperLib's grammar-level lemma for
languages, with one constant for both bounds. It is used for `aⁿ bⁿ cⁿ`
(`NotContextFreeABC.lean`).

**Sources.** J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and
Computation* (Addison-Wesley, 1979), Lemma 6.1, p. 127. The Lean rests on PaperLib's
`ContextFreeGrammar.pumping_lemma` (`PaperLib/Computability/ContextFree/Basic.lean`, release
v4.36.0; PaperLib is AI-written and agent-reviewed).

cslib-frontier proves the same lemma (`Cslib.ForMathlib.Language.IsContextFree.pumping_lemma`,
`CslibFrontier/Computability/Languages/ContextFreePumping.lean`) and that `aⁿ⁺¹bⁿ⁺¹cⁿ⁺¹` is not
context-free over any alphabet. They are not used here: that module imports
`CslibFrontier/Computability/Languages/LanguageHom.lean`, whose `Language.subst` and
`Language.mem_subst` clash with ours in `ContextFreeSubstitution.lean`, so the two cannot be
imported together (as `scripts/CheckAxioms.lean` does); and `ContextFreeNotClosed.lean`, on
PaperLib, uses `NotContextFreeABC.lean`, which a cslib-based library could not offer it.
-/

@[expose] public section

namespace Language

variable {T : Type*}

/-- **Pumping lemma for context-free languages**, at the level of languages: a context-free
language has a constant `p` such that every word longer than `p` splits as `x ++ u ++ w ++ v ++ y`
with `u ++ v` nonempty, `u ++ w ++ v` of length at most `p`, and every `x uⁱ w vⁱ y` in the
language. -/
theorem IsContextFree.pumping {L : Language T} (h : L.IsContextFree) :
    ∃ p : ℕ, ∀ z ∈ L, p < z.length → ∃ x u w v y : List T,
      z = x ++ u ++ w ++ v ++ y ∧ u ++ v ≠ [] ∧ (u ++ w ++ v).length ≤ p ∧
      ∀ i : ℕ, x ++ (List.replicate i u).flatten ++ w ++ (List.replicate i v).flatten ++ y ∈ L := by
  classical
  obtain ⟨g, rfl⟩ := h
  set b := max 2 (g.rules.sup (·.output.length))
  set N := (g.rules.image ContextFreeRule.input).card
  refine ⟨b ^ (N + 1), fun z hz hlen => ?_⟩
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  have hle : b ^ N ≤ b ^ (N + 1) := Nat.pow_le_pow_right hb (Nat.le_succ N)
  exact g.pumping_lemma hz (lt_of_le_of_lt hle hlen)


end Language
