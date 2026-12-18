module

public import PaperLib.Computability.ContextFree.Closure
public import PaperLib.Computability.ContextFree.Dyck
public import PaperLib.Computability.ContextFree.GreibachNormalForm
public import Mathlib.Data.Fintype.Option

/-!
# The Chomsky–Schützenberger representation theorem

A *Dyck word* over a bracket alphabet `κ` is a well-nested word of opening brackets `.inl c` and
closing brackets `.inr c` (PaperLib's `RestrictedDyckMonoid.dyckLanguage κ`). The theorem says
that the context-free languages are exactly the languages `h (D ∩ R)`: take the Dyck words `D`
over a finite bracket alphabet, keep those in a regular language `R`, and apply a homomorphism `h`
that replaces each bracket by a word (`List.flatMap h`). The hard direction is
`Language.IsContextFree.exists_dyckLanguage_inf_isRegular`; both together are
`Language.isContextFree_iff_exists_dyckLanguage_inf`.

**Construction.** Remove the empty word, put the grammar in Chomsky normal form (every rule is
`A → B C` or `A → a`), and take one pair of brackets for each rule and position: a derivation by
`A → B C` is written `[¹ (B's word) ]¹ [² (C's word) ]²`, a derivation by `A → a` as `[¹ ]¹`.
The regular language checks only local facts: which bracket may come first, which may follow
which, and which may come last (`ChomskySchutzenberger.Local`, recognised by the automaton
`ChomskySchutzenberger.dfa` that remembers the last letter). The homomorphism reads the first
opening bracket of `A → a` as `a` and erases the others. Induction on derivations shows every
word of the language is read off such a Dyck word (`exists_mem_dyckLanguage_local`); induction on
Dyck words, splitting a word at the bracket that closes its first one, shows the converse
(`flatMap_mem_languageAt`). The empty word is put back by letting the automaton accept it.

**Musical reading.** Every harmony grammar of the context-free kind (prolongation, tension and
release) is a well-nested bracketing, filtered by a constraint that only looks at neighbouring
brackets, and then read off: the nesting carries all the hierarchy, and what remains is local.

**Sources.** N. Chomsky and M.-P. Schützenberger, *The algebraic theory of context-free
languages*, in *Computer Programming and Formal Systems*, North-Holland (1963), pp. 118–161,
doi:10.1016/S0049-237X(08)72023-8: the Dyck language, p. 145, and Proposition 2, p. 146. Also
J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979; electronic edition 2007),
Thm II.3.10, p. 35, and J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory,
Languages, and Computation* (Addison-Wesley, 1979), Exercise 6.7, p. 142.

The Lean rests on PaperLib (release v4.36.0; PaperLib is AI-written and agent-reviewed):
`RestrictedDyckMonoid.dyckLanguage`, `mem_dyckLanguage_iff`, `nil_mem_dyckLanguage`,
`append_mem_dyckLanguage`, `wrap_mem_dyckLanguage`, `exists_split_of_evalWord_cons_eq_one`,
`revWord_def`, `rev_evalWord`, `rev_one` and `isContextFree_dyckLanguage`
(`PaperLib/Computability/ContextFree/Dyck.lean`); `Language.IsContextFree.inf_isRegular` and
`Language.IsContextFree.image_flatMap` (`PaperLib/Computability/ContextFree/Closure.lean`);
`Language.IsContextFree.exists_CNF` (`PaperLib/Computability/ContextFree/GreibachNormalForm.lean`);
`ContextFreeGrammar.IsCNF`, `IsCNF.isWeakCNF`, `IsCNF.nil_notMem_languageAt`, `languageAt`,
`language_eq_languageAt_initial`, `mem_languageAt_weakCNF_iff`,
`mem_languageAt_of_terminal_rule` and `mem_languageAt_of_binary_rule`
(`PaperLib/Computability/ContextFree/Basic.lean`).
-/

@[expose] public section

universe u

open RestrictedDyckMonoid ContextFreeGrammar

namespace Language

/-- **Converse direction.** The image of a Dyck language cut by a regular language under a
homomorphism is context-free. -/
theorem isContextFree_image_flatMap_dyckLanguage_inf {α κ : Type*} [Finite κ]
    {R : Language (κ ⊕ κ)} (hR : R.IsRegular) (h : κ ⊕ κ → List α) :
    IsContextFree (List.flatMap h '' (dyckLanguage κ ⊓ R)) :=
  ((isContextFree_dyckLanguage κ).inf_isRegular hR).image_flatMap h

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

namespace ChomskySchutzenberger

variable {α : Type u}

section Helpers

variable {β : Type*}

/-- A chain through `x`, then `t₁`, then `z`, then `t₂`, cut into its pieces. -/
theorem isChain_wrap_iff {R : β → β → Prop} {x z : β} {t₁ t₂ : List β} :
    (x :: (t₁ ++ [z] ++ t₂)).IsChain R ↔
      (∀ y ∈ (t₁ ++ [z]).head?, R x y) ∧ t₁.IsChain R ∧ (∀ y ∈ t₁.getLast?, R y z) ∧
        (z :: t₂).IsChain R := by
  rw [List.isChain_cons, List.append_assoc, List.isChain_append]
  cases t₁ <;> simp [List.isChain_cons]; tauto

/-- A Dyck word that does not start with an opening bracket is empty. -/
theorem dyck_eq_nil {κ : Type*} {l : List (κ ⊕ κ)} (hl : l ∈ dyckLanguage κ)
    (h : ∀ y ∈ l.head?, ∃ c, y = .inr c) : l = [] := by
  cases l with
  | nil => rfl
  | cons x t =>
    obtain ⟨c, _, _, rfl, -⟩ := exists_split_of_evalWord_cons_eq_one hl
    obtain ⟨d, hd⟩ := h _ rfl
    cases hd

/-- A nonempty Dyck word ends with a closing bracket. -/
theorem dyck_getLast {κ : Type*} {l : List (κ ⊕ κ)} (hl : l ∈ dyckLanguage κ) :
    ∀ y ∈ l.getLast?, ∃ c, y = .inr c := by
  intro y hy
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hy
  have hrev : evalWord (revWord (l' ++ [y])) = 1 := by
    rw [← rev_evalWord, (mem_dyckLanguage_iff _).mp hl, rev_one]
  rw [revWord_def] at hrev
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons] at hrev
  obtain ⟨c, _, _, hc, -⟩ := exists_split_of_evalWord_cons_eq_one hrev
  cases y with
  | inl a => simp at hc
  | inr a => exact ⟨a, rfl⟩

end Helpers

variable (g : ContextFreeGrammar α)

/-- The bracket alphabet: a rule of `g` and a position, `false` for the first child, `true` for
the second. -/
abbrev Bracket : Type u := {r // r ∈ g.rules} × Bool

/-- The terminal word of a rule output `[a]`, and `[]` for any other output. -/
def termOf {N : Type} : List (Symbol α N) → List α
  | [.terminal a] => [a]
  | _ => []

/-- The homomorphism: the first opening bracket of a terminal rule `A → a` is read as `a`,
every other bracket is erased. -/
def image : Bracket g ⊕ Bracket g → List α
  | .inl (r, false) => termOf r.1.output
  | _ => []

/-- The brackets that may open an encoding of a derivation from `A`. -/
def StartOK (A : g.NT) : Bracket g ⊕ Bracket g → Prop
  | .inl (r, false) => r.1.input = A
  | _ => False

/-- Which bracket may follow which. -/
def NextOK : Bracket g ⊕ Bracket g → Bracket g ⊕ Bracket g → Prop
  | .inl (r, false), x =>
      ((∃ a, r.1.output = [.terminal a]) ∧ x = .inr (r, false)) ∨
        ∃ B C, r.1.output = [.nonterminal B, .nonterminal C] ∧ StartOK g B x
  | .inr (r, false), x =>
      ((∃ B C, r.1.output = [.nonterminal B, .nonterminal C]) ∧ x = .inl (r, true)) ∨
        ((∃ a, r.1.output = [.terminal a]) ∧ ∃ c, x = .inr c)
  | .inl (r, true), x => ∃ B C, r.1.output = [.nonterminal B, .nonterminal C] ∧ StartOK g C x
  | .inr (_, true), x => ∃ c, x = .inr c

/-- The brackets that may end an encoding: those after which a closing bracket may come. -/
def EndOK (y : Bracket g ⊕ Bracket g) : Prop := ∀ c, NextOK g y (.inr c)

/-- The local constraint: a permitted first letter, permitted neighbours, a permitted last
letter. -/
def Local (A : g.NT) : Language (Bracket g ⊕ Bracket g) :=
  {e | (∃ y ∈ e.head?, StartOK g A y) ∧ e.IsChain (NextOK g) ∧ ∀ y ∈ e.getLast?, EndOK g y}

open Classical in
/-- Membership in `Local g A`, unfolded. -/
theorem mem_Local {A : g.NT} {e : List (Bracket g ⊕ Bracket g)} :
    e ∈ Local g A ↔
      (∃ y ∈ e.head?, StartOK g A y) ∧ e.IsChain (NextOK g) ∧ ∀ y ∈ e.getLast?, EndOK g y :=
  Iff.rfl

/-- The automaton checking `Local g A`, accepting the empty word as well when `eps` holds. Its
state is the last letter read (`some (some y)`), the start (`some none`) or failure (`none`). -/
noncomputable def dfa (A : g.NT) (eps : Prop) :
    DFA (Bracket g ⊕ Bracket g) (Option (Option (Bracket g ⊕ Bracket g))) where
  step
    | none, _ => none
    | some none, x => @ite _ (StartOK g A x) (Classical.dec _) (some (some x)) none
    | some (some y), x => @ite _ (NextOK g y x) (Classical.dec _) (some (some x)) none
  start := some none
  accept := {s | (∃ y, s = some (some y) ∧ EndOK g y) ∨ (s = some none ∧ eps)}

variable {g}

/-- The failure state of `dfa` is a trap. -/
theorem dfa_evalFrom_none (A : g.NT) (eps : Prop) (l : List (Bracket g ⊕ Bracket g)) :
    (dfa g A eps).evalFrom none l = none := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

/-- From the state "last letter `y`", `dfa` accepts the rest `l` exactly when `y :: l` has
permitted neighbours and a permitted last letter. -/
theorem dfa_evalFrom_some (A : g.NT) (eps : Prop) (l : List (Bracket g ⊕ Bracket g)) :
    ∀ y, (dfa g A eps).evalFrom (some (some y)) l ∈ (dfa g A eps).accept ↔
      (y :: l).IsChain (NextOK g) ∧ ∀ z ∈ (y :: l).getLast?, EndOK g z := by
  induction l with
  | nil =>
    intro y
    change (∃ y', some (some y) = some (some y') ∧ EndOK g y') ∨ (some (some y) = some none ∧ eps)
      ↔ _
    simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, or_false,
      List.isChain_singleton, true_and, List.getLast?_singleton, Option.mem_def, forall_eq']
  | cons x l ih =>
    intro y
    rw [DFA.evalFrom_cons]
    by_cases hN : NextOK g y x
    · have : (dfa g A eps).step (some (some y)) x = some (some x) := by simp [dfa, hN]
      rw [this, ih, List.isChain_cons_cons, List.getLast?_cons_cons]
      simp only [hN, true_and]
    · have : (dfa g A eps).step (some (some y)) x = none := by simp [dfa, hN]
      rw [this, dfa_evalFrom_none, List.isChain_cons_cons]
      change (∃ y', none = some (some y') ∧ _) ∨ (none = some none ∧ eps) ↔ _
      simp only [reduceCtorEq, false_and, exists_false, or_self, hN, false_and]

/-- The language of `dfa g A eps` is `Local g A`, with the empty word when `eps` holds. -/
theorem mem_dfa_accepts (A : g.NT) (eps : Prop) (e : List (Bracket g ⊕ Bracket g)) :
    e ∈ (dfa g A eps).accepts ↔ e ∈ Local g A ∨ (e = [] ∧ eps) := by
  rw [DFA.mem_accepts, DFA.eval, mem_Local]
  cases e with
  | nil =>
    change (∃ y', some none = some (some y') ∧ EndOK g y') ∨ (some none = some none ∧ eps) ↔ _
    simp only [Option.some.injEq, reduceCtorEq, false_and, exists_false, true_and, false_or,
      List.head?_nil, Option.mem_def]
  | cons x l =>
    rw [DFA.evalFrom_cons]
    by_cases hS : StartOK g A x
    · have : (dfa g A eps).step (dfa g A eps).start x = some (some x) := by simp [dfa, hS]
      rw [this, dfa_evalFrom_some]
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left', hS,
        true_and, reduceCtorEq, false_and, or_false]
    · have : (dfa g A eps).step (dfa g A eps).start x = none := by simp [dfa, hS]
      rw [this, dfa_evalFrom_none]
      change (∃ y', none = some (some y') ∧ _) ∨ (none = some none ∧ eps) ↔ _
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left', hS,
        false_and, reduceCtorEq, exists_false, or_self]

/-- After a closing bracket, whether a closing bracket may follow does not depend on which. -/
theorem endOK_of_nextOK_inr {c d : Bracket g} (h : NextOK g (.inr c) (.inr d)) :
    EndOK g (.inr c) := by
  obtain ⟨r, b⟩ := c
  cases b with
  | false =>
    intro d'
    rcases h with ⟨-, h⟩ | ⟨ha, -⟩
    · cases h
    · exact Or.inr ⟨ha, d', rfl⟩
  | true => intro d'; exact ⟨d', rfl⟩

/-- A rule output is not both a terminal and a pair of nonterminals. -/
theorem output_ne {r : ContextFreeRule α g.NT} {a : α} {B C : g.NT}
    (ha : r.output = [.terminal a]) (hBC : r.output = [.nonterminal B, .nonterminal C]) : False := by
  rw [ha] at hBC; simp at hBC

/-- **Soundness**: a Dyck word that meets the local constraint from `A` encodes a derivation from
`A`, and the homomorphism reads off the derived word. -/
theorem flatMap_mem_languageAt :
    ∀ n (e : List (Bracket g ⊕ Bracket g)), e.length < n → ∀ A,
      e ∈ dyckLanguage (Bracket g) → e ∈ Local g A → e.flatMap (image g) ∈ g.languageAt A := by
  intro n
  induction n with
  | zero => intro e he; simp at he
  | succ n ih =>
  intro e hlen A hD ⟨⟨x, hx, hS⟩, hch, hend⟩
  cases e with
  | nil => simp at hx
  | cons x' t =>
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
  subst hx
  obtain ⟨c, t₁, t₂, rfl, rfl, h₁, h₂⟩ := exists_split_of_evalWord_cons_eq_one hD
  obtain ⟨r, b⟩ := c
  cases b with
  | true => exact hS.elim
  | false =>
  change r.1.input = A at hS
  rw [isChain_wrap_iff] at hch
  obtain ⟨hhead, hc₁, hlast₁, hc₂⟩ := hch
  rw [List.isChain_cons] at hc₂
  obtain ⟨hhead₂, hc₂⟩ := hc₂
  have hlen' : t₁.length + t₂.length < n := by simp at hlen; omega
  cases t₁ with
  | nil =>
    rcases hhead (.inr (r, false)) (by simp) with ⟨⟨a, ha⟩, -⟩ | ⟨B, C, -, hSB⟩
    · have ht₂ : t₂ = [] := dyck_eq_nil h₂ fun y hy ↦ by
        rcases hhead₂ y hy with ⟨⟨B, C, hBC⟩, -⟩ | ⟨-, h⟩
        · exact (output_ne ha hBC).elim
        · exact h
      subst ht₂
      have hw : List.flatMap (image g) [.inl (r, false), .inr (r, false)] = [a] := by
        simp [image, ha, termOf]
      simp only [List.nil_append, List.append_nil]
      rw [hw]
      apply mem_languageAt_of_terminal_rule
      rw [← hS, ← ha]
      exact r.2
    · exact hSB.elim
  | cons x₁ t₁' =>
    rcases hhead x₁ (by simp) with ⟨-, hx₁⟩ | ⟨B, C, hBC, hSB⟩
    · obtain ⟨c, _, _, hc, -⟩ := exists_split_of_evalWord_cons_eq_one h₁
      rw [hx₁] at hc
      cases hc
    have ih₁ := ih _ (by simp at hlen' ⊢; omega) B h₁ ⟨⟨x₁, rfl, hSB⟩, hc₁, fun y hy ↦ by
      obtain ⟨c', rfl⟩ := dyck_getLast h₁ y hy
      exact endOK_of_nextOK_inr (hlast₁ _ hy)⟩
    cases t₂ with
    | nil =>
      have := hend (.inr (r, false))
        (List.getLast?_eq_some_iff.mpr ⟨.inl (r, false) :: x₁ :: t₁', by simp⟩) (r, false)
      rcases this with ⟨-, h⟩ | ⟨⟨a, ha⟩, -⟩
      · cases h
      · exact (output_ne ha hBC).elim
    | cons x₂ t₂' =>
      rcases hhead₂ x₂ (by simp) with ⟨-, rfl⟩ | ⟨⟨a, ha⟩, -⟩
      swap
      · exact (output_ne ha hBC).elim
      obtain ⟨c', t₃, t₄, hc', rfl, h₃, h₄⟩ := exists_split_of_evalWord_cons_eq_one h₂
      cases hc'
      rw [isChain_wrap_iff] at hc₂
      obtain ⟨hhead₃, hc₃, hlast₃, hc₄⟩ := hc₂
      rw [List.isChain_cons] at hc₄
      have ht₄ : t₄ = [] := dyck_eq_nil h₄ fun y hy ↦ hc₄.1 y hy
      subst ht₄
      cases t₃ with
      | nil =>
        obtain ⟨B', C', -, hSC⟩ := hhead₃ (.inr (r, true)) (by simp)
        exact hSC.elim
      | cons x₃ t₃' =>
        obtain ⟨B', C', hBC', hSC⟩ := hhead₃ x₃ (by simp)
        rw [hBC] at hBC'
        simp only [List.cons.injEq, Symbol.nonterminal.injEq, and_true] at hBC'
        obtain ⟨rfl, rfl⟩ := hBC'
        have ih₃ := ih _ (by simp at hlen' ⊢; omega) C h₃ ⟨⟨x₃, rfl, hSC⟩, hc₃, fun y hy ↦ by
          obtain ⟨c', rfl⟩ := dyck_getLast h₃ y hy
          exact endOK_of_nextOK_inr (hlast₃ _ hy)⟩
        have hw : List.flatMap (image g) (.inl (r, false) :: (x₁ :: t₁' ++ [.inr (r, false)] ++
            .inl (r, true) :: (x₃ :: t₃' ++ [.inr (r, true)] ++ []))) =
            List.flatMap (image g) (x₁ :: t₁') ++ List.flatMap (image g) (x₃ :: t₃') := by
          simp [List.flatMap_append, image, hBC, termOf]
        rw [hw]
        apply mem_languageAt_of_binary_rule _ ih₁ ih₃
        rw [← hS, ← hBC]
        exact r.2

/-- **Completeness**: every word derived from `A` is read off a Dyck word that meets the local
constraint from `A`. -/
theorem exists_mem_dyckLanguage_local (hg : g.IsCNF) :
    ∀ n (w : List α), w.length < n → ∀ A, w ∈ g.languageAt A →
      ∃ e ∈ dyckLanguage (Bracket g), e ∈ Local g A ∧ e.flatMap (image g) = w := by
  intro n
  induction n with
  | zero => intro w hw; simp at hw
  | succ n ih =>
  intro w hlen A hw
  rw [mem_languageAt_weakCNF_iff hg.isWeakCNF] at hw
  rcases hw with ⟨hr, rfl⟩ | ⟨a, hr, rfl⟩ | ⟨B, C, u, v, hr, hu, hv, rfl⟩
  · rcases hg _ hr with ⟨a, h⟩ | ⟨B, C, h⟩ <;> simp at h
  · let r : {r // r ∈ g.rules} := ⟨_, hr⟩
    refine ⟨[.inl (r, false), .inr (r, false)], ?_, ⟨⟨_, rfl, rfl⟩, ?_, ?_⟩, ?_⟩
    · simpa using wrap_mem_dyckLanguage (r, false) (nil_mem_dyckLanguage (α := Bracket g))
    · exact List.isChain_pair.mpr (Or.inl ⟨⟨a, rfl⟩, rfl⟩)
    · intro y hy c
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hy
      subst hy
      exact Or.inr ⟨⟨a, rfl⟩, c, rfl⟩
    · simp [image, r, termOf]
  · have hu0 : u ≠ [] := fun h ↦ hg.nil_notMem_languageAt B (h ▸ hu)
    have hv0 : v ≠ [] := fun h ↦ hg.nil_notMem_languageAt C (h ▸ hv)
    have hlu : u.length < n := by
      have := List.length_pos_iff.mpr hv0; simp at hlen; omega
    have hlv : v.length < n := by
      have := List.length_pos_iff.mpr hu0; simp at hlen; omega
    obtain ⟨e₁, hD₁, ⟨⟨x₁, hx₁, hS₁⟩, hc₁, hend₁⟩, rfl⟩ := ih u hlu B hu
    obtain ⟨e₂, hD₂, ⟨⟨x₂, hx₂, hS₂⟩, hc₂, hend₂⟩, rfl⟩ := ih v hlv C hv
    let r : {r // r ∈ g.rules} := ⟨_, hr⟩
    have hBC : r.1.output = [.nonterminal B, .nonterminal C] := rfl
    refine ⟨.inl (r, false) :: (e₁ ++ [.inr (r, false)] ++
      .inl (r, true) :: (e₂ ++ [.inr (r, true)] ++ [])), ?_, ⟨⟨_, rfl, rfl⟩, ?_, ?_⟩, ?_⟩
    · have := append_mem_dyckLanguage (wrap_mem_dyckLanguage (r, false) hD₁)
        (wrap_mem_dyckLanguage (r, true) hD₂)
      simpa using this
    · rw [isChain_wrap_iff]
      refine ⟨fun y hy ↦ ?_, hc₁, fun y hy ↦ hend₁ y hy _, ?_⟩
      · cases e₁ with
        | nil => simp at hx₁
        | cons z e₁' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx₁
          simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx₁ hy
          exact Or.inr ⟨B, C, hBC, hS₁⟩
      · rw [List.isChain_cons_cons, isChain_wrap_iff]
        refine ⟨Or.inl ⟨⟨B, C, hBC⟩, rfl⟩, fun y hy ↦ ?_, hc₂, fun y hy ↦ hend₂ y hy _,
          List.isChain_singleton _⟩
        cases e₂ with
        | nil => simp at hx₂
        | cons z e₂' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx₂
          simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx₂ hy
          exact ⟨B, C, hBC, hS₂⟩
    · intro y hy c
      have : y = .inr (r, true) := by
        have hl : (.inl (r, false) :: (e₁ ++ [.inr (r, false)] ++
            .inl (r, true) :: (e₂ ++ [.inr (r, true)] ++ [])) : List (Bracket g ⊕ Bracket g)) =
            (.inl (r, false) :: (e₁ ++ [.inr (r, false)] ++ .inl (r, true) :: e₂)) ++
              [.inr (r, true)] := by simp
        rw [hl, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hy
        exact hy.symm
      subst this
      exact ⟨c, rfl⟩
    · simp [List.flatMap_append, image, hBC, termOf]

end ChomskySchutzenberger

namespace Language

open ChomskySchutzenberger

/-- **The Chomsky–Schützenberger theorem.** Every context-free language over `α` is the image,
under a homomorphism sending each bracket to a word, of the Dyck words over a finite bracket
alphabet `κ` that lie in a regular language. -/
theorem IsContextFree.exists_dyckLanguage_inf_isRegular {α : Type u} {L : Language α}
    (hL : L.IsContextFree) :
    ∃ (κ : Type u) (_ : Fintype κ) (R : Language (κ ⊕ κ)) (h : κ ⊕ κ → List α),
      R.IsRegular ∧ L = List.flatMap h '' (dyckLanguage κ ⊓ R) := by
  have hL' : (L ⊓ {w | w ≠ []}).IsContextFree := hL.inf_isRegular (isRegular_ne_nil α)
  obtain ⟨g, hg, hgL⟩ := hL'.exists_CNF fun h ↦ h.2 rfl
  refine ⟨Bracket g, inferInstance, (dfa g g.initial ([] ∈ L)).accepts, image g,
    isRegular_iff.{u, u}.mpr ⟨_, inferInstance, _, rfl⟩, ?_⟩
  ext w
  constructor
  · intro hw
    by_cases hw0 : w = []
    · subst hw0
      exact ⟨[], ⟨nil_mem_dyckLanguage, (mem_dfa_accepts _ _ _).mpr (Or.inr ⟨rfl, hw⟩)⟩, rfl⟩
    · have hw' : w ∈ g.languageAt g.initial := by
        rw [← language_eq_languageAt_initial, hgL]; exact ⟨hw, hw0⟩
      obtain ⟨e, hD, hloc, rfl⟩ :=
        exists_mem_dyckLanguage_local hg (w.length + 1) w (Nat.lt_succ_self _) _ hw'
      exact ⟨e, ⟨hD, (mem_dfa_accepts _ _ _).mpr (Or.inl hloc)⟩, rfl⟩
  · rintro ⟨e, ⟨hD, hR⟩, rfl⟩
    rcases (mem_dfa_accepts _ _ _).mp hR with hloc | ⟨rfl, h0⟩
    · have := flatMap_mem_languageAt (e.length + 1) e (Nat.lt_succ_self _) _ hD hloc
      rw [← language_eq_languageAt_initial, hgL] at this
      exact this.1
    · exact h0

/-- **The Chomsky–Schützenberger theorem, both directions.** A language is context-free exactly
when it is a homomorphic image of a Dyck language over a finite bracket alphabet cut by a regular
language. -/
theorem isContextFree_iff_exists_dyckLanguage_inf {α : Type u} {L : Language α} :
    L.IsContextFree ↔
      ∃ (κ : Type u) (_ : Finite κ) (R : Language (κ ⊕ κ)) (h : κ ⊕ κ → List α),
        R.IsRegular ∧ L = List.flatMap h '' (dyckLanguage κ ⊓ R) := by
  constructor
  · intro hL
    obtain ⟨κ, _, R, h, hR, rfl⟩ := hL.exists_dyckLanguage_inf_isRegular
    exact ⟨κ, inferInstance, R, h, hR, rfl⟩
  · rintro ⟨κ, _, R, h, hR, rfl⟩
    exact isContextFree_image_flatMap_dyckLanguage_inf hR h

end Language
