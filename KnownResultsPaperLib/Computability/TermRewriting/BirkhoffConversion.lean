module

public import PaperLib.Computability.TermRewriting.ConfluenceCriticalPairs.NewmanKnuthBendixRpo
public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra

/-!
# Birkhoff's theorem in rewriting form

A set of equations `E` between first-order terms (`E l r` for the equation `l = r`) gives a
one-step rewrite relation: an instance of `l` by a substitution, anywhere inside a term, is
replaced by the same instance of `r` (PaperLib's `TermRewriteStep E`). Using the equations in both
directions means taking the equivalence relation it generates, **conversion**.

`eqvGen_termRewriteStep_iff`: two terms are convertible exactly when they take the same value,
under every valuation, in every structure in which the equations of `E` hold under every valuation.
So rewriting with `E` both ways proves exactly the identities true in all models of `E`.

`TermRewriteStep.realize_eq`, `EqvGen.realize_eq`: the easy half, soundness, in any universe.

Musically: if `E` lists equivalences between chord progressions read as terms (one progression
may stand for another), the progressions that can be turned into each other by the equivalences
are exactly those that no model of the equivalences tells apart.

The completeness half takes the quotient of the terms by conversion. Conversion is an
`L`-congruence (`conversionCongruence`): it respects every function symbol, by changing one
argument at a time. PaperLib's quotient structure of a congruence then satisfies the equations,
and a term takes its own class as value under the valuation sending each variable to its class.

**Sources.** J. W. Klop, *Term rewriting systems: from Church–Rosser to Knuth–Bendix and beyond*,
CWI report CS-R9013 (1990), Theorem 2.1.1 (Birkhoff), p. 7, with Table 4, p. 8 (the inference
system of equational logic). The Lean rests on PaperLib, release v4.36.0 (AI-written and
agent-reviewed): `TermRewriteStep` (`Computability/TermRewriting/ConfluenceCriticalPairs/
NewmanKnuthBendixRpo.lean`), `FirstOrder.Language.Congruence` with its quotient structure,
`Congruence.quotMk_eq_iff` and `Congruence.realize_term_quotMk`
(`ModelTheory/UniversalAlgebra/Congruence.lean`), and the term structure with
`Term.realize_term_eq_subst` (`ModelTheory/UniversalAlgebra/TermAlgebra.lean`). PaperLib proves
Birkhoff's theorem for its own derivation calculus (`derives_iff_forall_modelsFinEquations`); this
file gives the form with the conversion of a rewrite relation.
-/

@[expose] public section

universe u v w z

namespace Computability.RewritingLambda

open FirstOrder FirstOrder.Language Relation

variable {L : Language.{u, v}} {α : Type w}

/-- Realizing a function symbol on arguments of which one is changed for a term of the same value
gives the same value. -/
theorem realize_func_update_eq {M : Type z} [L.Structure M] (v : α → M) {n : ℕ}
    (f : L.Functions n) (args : Fin n → L.Term α) (i : Fin n) {t : L.Term α}
    (h : (args i).realize v = t.realize v) :
    (Term.func f (Function.update args i t)).realize v = (Term.func f args).realize v := by
  simp only [Term.realize_func]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]

/-- **Soundness of one rewrite step**: in a structure where every equation of `E` holds under
every valuation, one step of `E` does not change the value of a term. -/
theorem TermRewriteStep.realize_eq {E : L.Term α → L.Term α → Prop} {M : Type z}
    [L.Structure M] (hM : ∀ l r, E l r → ∀ v : α → M, l.realize v = r.realize v)
    {s t : L.Term α} (h : TermRewriteStep E s t) (v : α → M) : s.realize v = t.realize v := by
  induction h with
  | root σ hlr => simp only [Term.realize_subst]; exact hM _ _ hlr _
  | func f i args _ ih => exact (realize_func_update_eq v f args i ih).symm

/-- **Soundness of conversion.** -/
theorem EqvGen.realize_eq {E : L.Term α → L.Term α → Prop} {M : Type z} [L.Structure M]
    (hM : ∀ l r, E l r → ∀ v : α → M, l.realize v = r.realize v) {s t : L.Term α}
    (h : EqvGen (TermRewriteStep E) s t) (v : α → M) : s.realize v = t.realize v := by
  induction h with
  | rel _ _ h => exact TermRewriteStep.realize_eq hM h v
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Conversion respects changing one argument. -/
theorem eqvGen_func_update {E : L.Term α → L.Term α → Prop} {n : ℕ} (f : L.Functions n)
    (args : Fin n → L.Term α) (i : Fin n) {a b : L.Term α}
    (h : EqvGen (TermRewriteStep E) a b) :
    EqvGen (TermRewriteStep E) (Term.func f (Function.update args i a))
      (Term.func f (Function.update args i b)) := by
  induction h with
  | rel a b h =>
    refine EqvGen.rel _ _ ?_
    have := TermRewriteStep.func f i (Function.update args i a) (by simpa using h)
    simpa using this
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂

/-- Conversion respects every function symbol: arguments convertible one by one give
convertible terms. -/
theorem eqvGen_func {E : L.Term α → L.Term α → Prop} {n : ℕ} (f : L.Functions n)
    {x y : Fin n → L.Term α} (h : ∀ i, EqvGen (TermRewriteStep E) (x i) (y i)) :
    EqvGen (TermRewriteStep E) (Term.func f x) (Term.func f y) := by
  -- change the arguments below `k` to those of `y`, one at a time
  let z : ℕ → Fin n → L.Term α := fun k i => if i.val < k then y i else x i
  have hz : ∀ k ≤ n, EqvGen (TermRewriteStep E) (Term.func f x) (Term.func f (z k)) := by
    intro k
    induction k with
    | zero => intro _; simpa [z] using EqvGen.refl (Term.func f x)
    | succ k ih =>
      intro hk
      have hzk : z (k + 1) = Function.update (z k) ⟨k, hk⟩ (y ⟨k, hk⟩) := by
        funext i
        by_cases hi : i = ⟨k, hk⟩
        · subst hi; simp [z]
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          simp only [z, Function.update_of_ne hi]
          by_cases hlt : i.val < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ i.val < k + 1 by omega]
      have hxk : z k = Function.update (z k) ⟨k, hk⟩ (x ⟨k, hk⟩) := by
        funext i
        by_cases hi : i = ⟨k, hk⟩
        · subst hi; simp [z]
        · simp [Function.update_of_ne hi]
      refine EqvGen.trans _ _ _ (ih (Nat.le_of_succ_le hk)) ?_
      rw [hzk]
      conv_lhs => rw [hxk]
      exact eqvGen_func_update f (z k) ⟨k, hk⟩ (h _)
  have := hz n le_rfl
  have hzn : z n = y := funext fun i => by simp [z, i.isLt]
  rwa [hzn] at this

/-- Conversion by `E`, as an `L`-congruence on the term structure. -/
def conversionCongruence (E : L.Term α → L.Term α → Prop) : L.Congruence (L.Term α) where
  toSetoid := EqvGen.setoid (TermRewriteStep E)
  fun_equiv' f _ _ h := eqvGen_func f h

/-- **Birkhoff's theorem in rewriting form**: two terms are convertible by the equations `E`,
used in both directions, exactly when they have the same value under every valuation in every
structure in which every equation of `E` holds under every valuation. -/
theorem eqvGen_termRewriteStep_iff (E : L.Term α → L.Term α → Prop) (s t : L.Term α) :
    EqvGen (TermRewriteStep E) s t ↔
      ∀ (M : Type (max u w)) [L.Structure M],
        (∀ l r, E l r → ∀ v : α → M, l.realize v = r.realize v) →
          ∀ v : α → M, s.realize v = t.realize v := by
  refine ⟨fun h M _ hM v => EqvGen.realize_eq hM h v, fun hsem => ?_⟩
  let c := conversionCongruence E
  have hc : ∀ l r, E l r → ∀ v : α → c.Quotient, l.realize v = r.realize v := by
    intro l r hlr u
    choose σ hσ using fun i => c.quotMk_surjective (u i)
    have hu : c.quotMk ∘ σ = u := funext hσ
    rw [← hu, c.realize_term_quotMk, c.realize_term_quotMk, Term.realize_term_eq_subst,
      Term.realize_term_eq_subst, Congruence.quotMk_eq_iff]
    exact EqvGen.rel _ _ (TermRewriteStep.root σ hlr)
  have := hsem c.Quotient hc (c.quotMk ∘ Term.var)
  rw [c.realize_term_quotMk, c.realize_term_quotMk, Term.realize_var_id, Term.realize_var_id,
    Congruence.quotMk_eq_iff] at this
  exact this

end Computability.RewritingLambda
