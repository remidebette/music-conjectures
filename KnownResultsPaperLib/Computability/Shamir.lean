module

public import PaperLib.Computability.ContextFree.Closure
public import PaperLib.Computability.ContextFree.Dyck
public import PaperLib.Computability.ContextFree.GreibachNormalForm

import Mathlib.Algebra.Group.Action.End

/-!
# Shamir's representation theorem

A *Dyck word* over a bracket alphabet `κ` is a well-nested word of opening brackets `.inl c` and
closing brackets `.inr c` (PaperLib's `RestrictedDyckMonoid.dyckLanguage κ`). Shamir's theorem
says that a context-free language is read off the Dyck words by a finite substitution: there
are a finite bracket alphabet `V`, a start bracket `X : V` and, for each letter `a`, a finite set
`φ a` of bracket words, each beginning with a closing bracket, such that a nonempty word
`a₁ ⋯ aₙ` lies in the language exactly when one can pick `vᵢ ∈ φ aᵢ` for each `i` so that
`.inl X` followed by `v₁ ⋯ vₙ` is a Dyck word (`Language.IsContextFree.exists_shamir`). The
empty word is left out: a word `.inl X ⋯` is never the empty Dyck word.

**Construction.** Remove the empty word and put the grammar in Greibach normal form (every rule
is `A → a B₁ ⋯ Bₖ`); the brackets are the nonterminals and the start bracket is the start
symbol. The rule `A → a B₁ ⋯ Bₖ` gives `a` the word `]_A [_Bₖ ⋯ [_B₁` (`Shamir.code`): it closes
`A` and opens `B₁, …, Bₖ` with `B₁` innermost, so that `B₁` is the next to be closed. Reading a
bracket word left to right with a stack (`Shamir.run`: an opening bracket pushes, a closing
bracket pops its own partner and fails on any other), the stack after each letter is exactly the
list of nonterminals still to be expanded in a leftmost derivation. Induction on the word gives
both directions (`Shamir.exists_of_derives`, `Shamir.derives_of_run`); the stack machine is a
monoid homomorphism out of the bracket monoid (`Shamir.run_eq_of_evalWord_eq_one`), which is
how a Dyck word is seen to empty the stack.

**Musical reading.** Read a progression chord by chord: each chord closes the harmonic function
it fulfils and opens the functions it calls for (a dominant fulfils its slot and calls for a
tonic, say). The stack holds the pending harmonic goals, and the progression is grammatical
exactly when every expectation opened is closed in order, ending with the opening goal of the
whole piece.

**Sources.** E. Shamir, *A representation theorem for algebraic and context-free power series
in noncommuting variables*, Information and Control 11 (1967) 239–254,
doi:10.1016/S0019-9958(67)90529-3, Thm 3.2, p. 248 (with Cor. 3.3, p. 249).

The Lean rests on PaperLib (release v4.36.0; PaperLib is AI-written and agent-reviewed):
`RestrictedDyckMonoid.dyckLanguage`, `mem_dyckLanguage_iff`, `evalWord`, `evalWord_cons`,
`evalWord_append`, `openGen_def`, `closeGen_def`, `openGen_mul_closeGen`, `lift` and `lift_of`
(`PaperLib/Computability/ContextFree/Dyck.lean`);
`ContextFreeGrammar.IsGreibachNormalForm`, `isGreibachNormalForm_iff`,
`IsGreibachNormalForm.nil_notMem_languageAt` and
`Language.IsContextFree.exists_greibachNormalForm_fintype`
(`PaperLib/Computability/ContextFree/GreibachNormalForm.lean`);
`ContextFreeGrammar.languageAt`, `mem_languageAt_iff`, `language_eq_languageAt_initial`,
`derives_append_iff`, `derives_nil_iff` and `derives_terminal_iff` (`PaperLib/Computability/ContextFree/Basic.lean`);
`Language.IsContextFree.inf_isRegular` (`PaperLib/Computability/ContextFree/Closure.lean`).
The regularity of the nonempty words, `Language.isRegular_ne_nil`, is proved here (found neither in
Mathlib nor in PaperLib).
-/

@[expose] public section

universe u

open RestrictedDyckMonoid ContextFreeGrammar

namespace Language

/-- The nonempty words form a regular language. -/
theorem isRegular_ne_nil (β : Type*) : IsRegular ({w | w ≠ []} : Language β) := by
  refine ⟨Bool, inferInstance, ⟨fun _ _ ↦ true, false, {true}⟩, ?_⟩
  have key : ∀ l : List β, List.foldl (fun (_ : Bool) (_ : β) ↦ true) true l = true := by
    intro l; induction l <;> simp_all
  ext w
  cases w with
  | nil => exact ⟨fun h ↦ (by cases h), fun h ↦ absurd rfl h⟩
  | cons x l =>
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom, List.foldl_cons, key]
    exact ⟨fun _ ↦ List.cons_ne_nil x l, fun _ ↦ rfl⟩

end Language

namespace Shamir

section Stack

variable {N : Type*} [DecidableEq N]

/-- One bracket acting on a stack of pending brackets, `none` once a bracket was closed out of
order: an opening bracket pushes, a closing bracket pops its own partner. -/
def step : N ⊕ N → Option (List N) → Option (List N)
  | .inl X, s => s.map (X :: ·)
  | .inr X, some (Y :: t) => if Y = X then some t else none
  | .inr _, _ => none

/-- A bracket word read left to right on a stack. -/
def run : List (N ⊕ N) → Option (List N) → Option (List N)
  | [], s => s
  | x :: w, s => run w (step x s)

theorem run_none (w : List (N ⊕ N)) : run w none = none := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> exact ih

theorem run_append (w₁ w₂ : List (N ⊕ N)) (s : Option (List N)) :
    run (w₁ ++ w₂) s = run w₂ (run w₁ s) := by
  induction w₁ generalizing s with
  | nil => rfl
  | cons x w ih => exact ih _

/-- Opening the brackets of `l`, last one first, puts `l` on top of the stack. -/
theorem run_opens (l σ : List N) : run (l.map .inl).reverse (some σ) = some (l ++ σ) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.reverse_cons, run_append, ih]; rfl

/-- The stack machine as a map to the opposite of the monoid of self-maps of stacks (so that
products are read left to right). -/
def act (x : N ⊕ N) : (Function.End (Option (List N)))ᵐᵒᵖ :=
  MulOpposite.op (step x)

theorem act_inl_mul_act_inr (a : N) : act (.inl a) * act (.inr a) = 1 := by
  apply MulOpposite.unop_injective
  funext s
  change step (.inr a) (step (.inl a) s) = s
  cases s <;> simp [step]

/-- The stack machine factors through the bracket monoid. -/
theorem unop_lift_evalWord (w : List (N ⊕ N)) (s : Option (List N)) :
    (lift act act_inl_mul_act_inr (evalWord w)).unop s = run w s := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [evalWord_cons, map_mul, MulOpposite.unop_mul]
    exact ih _

/-- A Dyck word leaves every stack as it was. -/
theorem run_eq_of_evalWord_eq_one {w : List (N ⊕ N)} (h : evalWord w = 1)
    (s : Option (List N)) : run w s = s := by
  rw [← unop_lift_evalWord, h, map_one]
  rfl

end Stack

variable {α : Type u} {g : ContextFreeGrammar α}

/-- A derivation from a concatenation splits into derivations from the two parts. PaperLib had
it as `ContextFreeGrammar.derives_append_iff` up to release v4.36.0; from v4.37.0 it is private
there (`Computability/ContextFree/GreibachNormalForm.lean`), so it is proved again here, from
PaperLib's `produces_append_iff`. -/
private theorem derives_append_iff {s₁ s₂ t : List (Symbol α g.NT)} :
    g.Derives (s₁ ++ s₂) t ↔ ∃ t₁ t₂, t = t₁ ++ t₂ ∧ g.Derives s₁ t₁ ∧ g.Derives s₂ t₂ := by
  constructor
  · intro h
    suffices ∀ v, g.Derives v t → ∀ a b, v = a ++ b →
        ∃ t₁ t₂, t = t₁ ++ t₂ ∧ g.Derives a t₁ ∧ g.Derives b t₂ from this _ h _ _ rfl
    intro v hv
    induction hv using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun a b hab => ⟨a, b, hab, .refl _, .refl _⟩
    | head hprod _ ih =>
      rintro a b rfl
      rcases produces_append_iff.mp hprod with ⟨a', rfl, ha⟩ | ⟨b', rfl, hb⟩
      · obtain ⟨t₁, t₂, ht, h₁, h₂⟩ := ih a' b rfl
        exact ⟨t₁, t₂, ht, Relation.ReflTransGen.head ha h₁, h₂⟩
      · obtain ⟨t₁, t₂, ht, h₁, h₂⟩ := ih a b' rfl
        exact ⟨t₁, t₂, ht, h₁, Relation.ReflTransGen.head hb h₂⟩
  · rintro ⟨t₁, t₂, rfl, h₁, h₂⟩
    exact (h₁.append_right s₂).trans (h₂.append_left t₁)

/-- The bracket word of a rule `A → a B₁ ⋯ Bₖ`: close `A`, then open `Bₖ`, …, `B₁`. -/
def code {N : Type*} (A : N) (Bs : List N) : List (N ⊕ N) :=
  .inr A :: (Bs.map .inl).reverse

/-- The nonterminal of a symbol, if it is one. -/
def ntOf {N : Type*} : Symbol α N → Option N
  | .nonterminal B => some B
  | .terminal _ => none

/-- The bracket word of a rule, read off its input and the nonterminals after its first
symbol. -/
def ruleCode (r : ContextFreeRule α g.NT) : List (g.NT ⊕ g.NT) :=
  code r.input (r.output.tail.filterMap ntOf)

open Classical in
/-- The finite set of bracket words of the letter `a`: one for each rule whose output begins
with `a`. -/
noncomputable def brackets (g : ContextFreeGrammar α) (a : α) : Finset (List (g.NT ⊕ g.NT)) :=
  (g.rules.filter fun r ↦ r.output.head? = some (.terminal a)).image ruleCode

theorem mem_brackets (hg : g.IsGreibachNormalForm) {a : α} {v : List (g.NT ⊕ g.NT)} :
    v ∈ brackets g a ↔ ∃ (A : g.NT) (Bs : List g.NT),
      (⟨A, .terminal a :: Bs.map .nonterminal⟩ : ContextFreeRule α g.NT) ∈ g.rules ∧
        v = code A Bs := by
  classical
  simp only [brackets, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨A, out⟩, ⟨hr, hhead⟩, rfl⟩
    obtain ⟨b, Bs, hout⟩ := (isGreibachNormalForm_iff g).mp hg _ hr
    simp only at hout hhead
    subst hout
    simp only [List.head?_cons, Option.some.injEq, Symbol.terminal.injEq] at hhead
    subst hhead
    refine ⟨A, Bs, hr, ?_⟩
    simp [ruleCode, List.filterMap_map, ntOf, Function.comp_def]
  · rintro ⟨A, Bs, hr, rfl⟩
    exact ⟨_, ⟨hr, rfl⟩, by simp [ruleCode, List.filterMap_map, ntOf, Function.comp_def]⟩

/-- Closing a bracket just opened cancels both. -/
theorem evalWord_open_close {N : Type*} (x y : List (N ⊕ N)) (A : N) :
    evalWord (x ++ .inl A :: .inr A :: y) = evalWord (x ++ y) := by
  rw [evalWord_append, evalWord_append, evalWord_cons, evalWord_cons, ← mul_assoc (of _),
    ← openGen_def, ← closeGen_def, openGen_mul_closeGen, one_mul]

/-- **Completeness.** If the sentential form `σ` (nonterminals only) derives `u`, then one
bracket word per letter of `u` empties the stack `σ`: after the opening brackets of `σ` (first
nonterminal innermost) they form a Dyck word. -/
theorem exists_of_derives (hg : g.IsGreibachNormalForm) :
    ∀ (u : List α) (σ : List g.NT), g.Derives (σ.map .nonterminal) (u.map .terminal) →
      ∃ ws : List (List (g.NT ⊕ g.NT)), List.Forall₂ (fun a v ↦ v ∈ brackets g a) u ws ∧
        evalWord ((σ.map .inl).reverse ++ ws.flatten) = 1
  | [], σ, h => by
    cases σ with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons A σ' =>
      exfalso
      rw [List.map_cons, ← List.singleton_append, derives_append_iff] at h
      obtain ⟨t₁, t₂, ht, h₁, -⟩ := h
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp ht.symm
      exact hg.nil_notMem_languageAt A h₁
  | a :: u, σ, h => by
    cases σ with
    | nil => rw [List.map_nil, derives_nil_iff] at h; simp at h
    | cons A σ' =>
      rw [List.map_cons, ← List.singleton_append, derives_append_iff] at h
      obtain ⟨t₁, t₂, ht, h₁, h₂⟩ := h
      obtain ⟨u₁, u₂, hu, rfl, rfl⟩ := List.map_eq_append_iff.mp ht
      rcases h₁.eq_or_head with h₁ | ⟨y, ⟨r, hr, hrw⟩, h₁⟩
      · cases u₁ with
        | nil => simp at h₁
        | cons x u₁ => simp at h₁
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      have hlen := congrArg List.length hpq
      simp only [List.length_singleton, List.length_append] at hlen
      obtain ⟨rfl, rfl⟩ : p = [] ∧ q = [] :=
        ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
      simp only [List.nil_append, List.append_nil, List.cons.injEq, Symbol.nonterminal.injEq,
        and_true] at hpq
      obtain ⟨b, Bs, hout⟩ := (isGreibachNormalForm_iff g).mp hg r hr
      rw [List.nil_append, List.append_nil, hout, ← List.singleton_append,
        derives_append_iff] at h₁
      obtain ⟨s₁, s₂, hs, hb, hBs⟩ := h₁
      rw [derives_terminal_iff] at hb
      subst hb
      obtain ⟨v₁, v₂, rfl, hv₁, rfl⟩ := List.map_eq_append_iff.mp hs
      obtain ⟨c, rfl, hc⟩ := List.map_eq_singleton_iff.mp hv₁
      cases hc
      simp only [List.cons_append, List.cons.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨ws, hws, hev⟩ := exists_of_derives hg (v₂ ++ u₂) (Bs ++ σ') (by
        rw [List.map_append, List.map_append]
        exact derives_append_iff.mpr ⟨_, _, rfl, hBs, h₂⟩)
      refine ⟨code A Bs :: ws, .cons ((mem_brackets hg).mpr ⟨A, Bs, ?_, rfl⟩) hws, ?_⟩
      · rw [hpq, ← hout]
        exact hr
      · rw [← hev]
        simp only [code, List.map_cons, List.reverse_cons, List.flatten_cons, List.map_append,
          List.reverse_append, List.append_assoc, List.cons_append]
        exact evalWord_open_close _ _ A

/-- **Soundness.** If one bracket word per letter of `u` takes the stack `σ` to the empty stack,
then `σ` derives `u`. -/
theorem derives_of_run [DecidableEq g.NT] (hg : g.IsGreibachNormalForm) {u : List α}
    {ws : List (List (g.NT ⊕ g.NT))} (h : List.Forall₂ (fun a v ↦ v ∈ brackets g a) u ws) :
    ∀ σ : List g.NT, run ws.flatten (some σ) = some [] →
      g.Derives (σ.map .nonterminal) (u.map .terminal) := by
  induction h with
  | nil =>
    intro σ hσ
    simp only [List.flatten_nil, run, Option.some.injEq] at hσ
    subst hσ
    exact Derives.refl _
  | @cons a v u ws hv _ ih =>
    intro σ hσ
    obtain ⟨A, Bs, hr, rfl⟩ := (mem_brackets hg).mp hv
    rw [List.flatten_cons, run_append, code, run] at hσ
    cases σ with
    | nil => simp [step, run_none] at hσ
    | cons Y σ' =>
      by_cases hY : Y = A
      · subst hY
        simp only [step, ite_true, run_opens] at hσ
        have ih' := ih _ hσ
        rw [List.map_append] at ih'
        rw [List.map_cons, List.map_cons, ← List.singleton_append]
        refine Produces.trans_derives ⟨_, hr, ContextFreeRule.Rewrites.input_output.append_right _⟩ ?_
        simpa using ih'.append_left [.terminal a]
      · simp [step, hY, run_none] at hσ

end Shamir

namespace Language

open Shamir

/-- **Shamir's theorem.** For a context-free language `L` there are a finite bracket alphabet
`V`, a start bracket `X` and a finite set `φ a` of bracket words for each letter `a`, each word
beginning with a closing bracket, such that a nonempty word `u` lies in `L` exactly when some
choice of one word of `φ a` for each letter `a` of `u`, concatenated after the opening bracket
of `X`, is a Dyck word. -/
theorem IsContextFree.exists_shamir {α : Type u} {L : Language α} (hL : L.IsContextFree) :
    ∃ (V : Type) (_ : Fintype V) (X : V) (φ : α → Finset (List (V ⊕ V))),
      (∀ a, ∀ v ∈ φ a, ∃ (Y : V) (m : List (V ⊕ V)), v = .inr Y :: m) ∧
      ∀ u : List α, u ∈ L ∧ u ≠ [] ↔ ∃ ws : List (List (V ⊕ V)),
        List.Forall₂ (fun a v ↦ v ∈ φ a) u ws ∧ .inl X :: ws.flatten ∈ dyckLanguage V := by
  classical
  have hL' : (L ⊓ {w | w ≠ []}).IsContextFree := hL.inf_isRegular (isRegular_ne_nil α)
  obtain ⟨g, ⟨hfin⟩, hg, hgL⟩ := hL'.exists_greibachNormalForm_fintype fun h ↦ h.2 rfl
  refine ⟨g.NT, hfin, g.initial, brackets g, fun a v hv ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨A, Bs, -, rfl⟩ := (mem_brackets hg).mp hv
    exact ⟨A, _, rfl⟩
  have hmem : u ∈ L ∧ u ≠ [] ↔
      g.Derives ([g.initial].map .nonterminal) (u.map .terminal) := by
    rw [List.map_singleton, ← mem_languageAt_iff, ← language_eq_languageAt_initial, hgL]
    rfl
  rw [hmem]
  constructor
  · intro h
    obtain ⟨ws, hws, hev⟩ := exists_of_derives hg u [g.initial] h
    exact ⟨ws, hws, by simpa using hev⟩
  · rintro ⟨ws, hws, hD⟩
    apply derives_of_run hg hws
    have := run_eq_of_evalWord_eq_one ((mem_dyckLanguage_iff _).mp hD) (some [])
    simpa [run, step] using this

end Language
