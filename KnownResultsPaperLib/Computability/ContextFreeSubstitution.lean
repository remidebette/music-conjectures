module

public import PaperLib.Computability.ContextFree.Closure
import all PaperLib.Computability.ContextFree.Closure

/-!
# Context-free languages are closed under context-free substitution

A **substitution** `σ : α → Language β` sends each letter `a` of an alphabet `α` to a language
`σ a` over an alphabet `β`; it sends a language `L` over `α` to `L.subst σ`, the words obtained by
taking a word `a₁ ⋯ aₙ` of `L` and replacing each letter `aᵢ` by some word of `σ aᵢ`
(independently for each position). Equivalently, `L.subst σ` is the union over `u ∈ L` of the
products `σ a₁ * ⋯ * σ aₙ` in the semiring of languages (`Language.mem_subst_iff_prod`).

`Language.IsContextFree.subst`: if `L` and every `σ a` are context-free, so is `L.subst σ`.
A homomorphism (each `σ a` a single word) is the special case
`Language.subst_singleton_eq_image_flatMap`.

Musically: if the letters are the chord symbols of a context-free harmony grammar and each chord
symbol is replaced by a context-free language of its elaborations (prolongations, voicings), the
elaborated language is still context-free.

The proof takes a grammar `g` for `L` and grammars `G a` for the `σ a`, puts their nonterminals
side by side (`g.NT ⊕ Σ a, (G a).NT`), and replaces each terminal `a` in the rules of `g` by the
start symbol of `G a`. The alphabet `α` lives in `Type` so that this sum is a type of nonterminals
(Mathlib's grammars have nonterminals in `Type`); only the grammars `G a` of letters that occur in
the rules of `g` are kept, so `α` need not be finite.

**Sources.** J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and
Computation* (Addison-Wesley, 1979), Theorem 6.2, p. 131. The Lean rests on PaperLib's
derivation-splitting machinery in `PaperLib/Computability/ContextFree/Closure.lean` (release
v4.36.0; PaperLib is AI-written and agent-reviewed): the public
`ContextFreeGrammar.derives_append_iff_map_terminal` and
`ContextFreeGrammar.derives_cons_iff_map_terminal`, and the private helpers reached with
`import all` (`derives_nt_ind`, induction on derivations from one nonterminal; `derives_mapRuleNT`
and `derives_f2_mapSymNT`, transport along a renaming of nonterminals; `ruleFinset`, `SymMatch`,
`f2_app`, `f2_one`, `produces_rule`).
-/

@[expose] public section

namespace Language

variable {α β : Type*}

/-- The **substitution** of `σ` in `L`: the words `w₁ ++ ⋯ ++ wₙ` with `a₁ ⋯ aₙ ∈ L` and each
`wᵢ ∈ σ aᵢ`. -/
def subst (L : Language α) (σ : α → Language β) : Language β :=
  {w | ∃ u ∈ L, ∃ ws : List (List β), List.Forall₂ (fun a x ↦ x ∈ σ a) u ws ∧ ws.flatten = w}

theorem mem_subst {L : Language α} {σ : α → Language β} {w : List β} :
    w ∈ L.subst σ ↔
      ∃ u ∈ L, ∃ ws : List (List β), List.Forall₂ (fun a x ↦ x ∈ σ a) u ws ∧ ws.flatten = w :=
  Iff.rfl

/-- A word is in the product `σ a₁ * ⋯ * σ aₙ` iff it splits into words of the factors. -/
theorem mem_prod_map_iff {σ : α → Language β} (u : List α) {w : List β} :
    w ∈ (u.map σ).prod ↔
      ∃ ws : List (List β), List.Forall₂ (fun a x ↦ x ∈ σ a) u ws ∧ ws.flatten = w := by
  induction u generalizing w with
  | nil => simp [mem_one, eq_comm]
  | cons a u ih =>
    simp only [List.map_cons, List.prod_cons, mem_mul, ih, List.forall₂_cons_left_iff]
    constructor
    · rintro ⟨x, hx, _, ⟨ws, hws, rfl⟩, rfl⟩; exact ⟨x :: ws, ⟨x, ws, hx, hws, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, ws, hx, hws, rfl⟩, rfl⟩; exact ⟨x, hx, _, ⟨ws, hws, rfl⟩, rfl⟩

/-- The substitution is the union, over the words `a₁ ⋯ aₙ` of `L`, of `σ a₁ * ⋯ * σ aₙ`. -/
theorem mem_subst_iff_prod {L : Language α} {σ : α → Language β} {w : List β} :
    w ∈ L.subst σ ↔ ∃ u ∈ L, w ∈ (u.map σ).prod := by
  simp only [mem_subst, mem_prod_map_iff]

/-- Substituting one word `f a` for each letter `a` is the homomorphic image `List.flatMap f`. -/
theorem subst_singleton_eq_image_flatMap (L : Language α) (f : α → List β) :
    L.subst (fun a ↦ {f a}) = (List.flatMap f '' L : Set (List β)) := by
  have key : ∀ (u : List α) (ws : List (List β)),
      List.Forall₂ (fun a x ↦ x ∈ ({f a} : Language β)) u ws ↔ ws = u.map f := by
    intro u; induction u with
    | nil => simp
    | cons a u ih =>
      intro ws; rw [List.forall₂_cons_left_iff]
      constructor
      · rintro ⟨x, ws, hx, hws, rfl⟩
        exact (congrArg₂ List.cons (Set.mem_singleton_iff.mp hx) ((ih ws).mp hws))
      · rintro rfl; exact ⟨f a, u.map f, Set.mem_singleton _, (ih _).mpr rfl, rfl⟩
  ext w
  have hfl : ∀ u : List α, (u.map f).flatten = u.flatMap f := fun u ↦ by
    induction u <;> simp_all
  simp only [mem_subst, key, exists_eq_left, hfl]; rfl

end Language

namespace ContextFreeGrammar

section Substitution

variable {α : Type} {β : Type*} (g : ContextFreeGrammar α) (G : α → ContextFreeGrammar β)

/-- A terminal `a` becomes the start symbol of `G a`; a nonterminal of `g` is kept. -/
private def substSym : Symbol α g.NT → Symbol β (g.NT ⊕ Σ a, (G a).NT)
  | .terminal a => .nonterminal (.inr ⟨a, (G a).initial⟩)
  | .nonterminal A => .nonterminal (.inl A)

/-- The terminals that occur in the rules of `g`. -/
private noncomputable def usedTerminals : List α :=
  g.rules.toList.flatMap fun r ↦ r.output.filterMap fun
    | .terminal a => some a
    | .nonterminal _ => none

private lemma mem_usedTerminals {r : ContextFreeRule α g.NT} (hr : r ∈ g.rules) {a : α}
    (ha : Symbol.terminal a ∈ r.output) : a ∈ usedTerminals g :=
  List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr hr, List.mem_filterMap.mpr ⟨_, ha, rfl⟩⟩

/-- The substituted grammar: the rules of `g` with terminals replaced by `substSym`, and the
rules of each `G a` for a letter `a` used by `g`. -/
private noncomputable def substGrammar : ContextFreeGrammar β where
  NT := g.NT ⊕ Σ a, (G a).NT
  initial := .inl g.initial
  rules := ruleFinset
    (g.rules.toList.map (fun r ↦ ⟨.inl r.input, r.output.map (substSym g G)⟩) ++
      (usedTerminals g).flatMap fun a ↦
        (G a).rules.toList.map (mapRuleNT fun B ↦ (.inr ⟨a, B⟩ : g.NT ⊕ Σ a, (G a).NT)))

private lemma mem_substGrammar_rules {r' : ContextFreeRule β (g.NT ⊕ Σ a, (G a).NT)} :
    r' ∈ (substGrammar g G).rules ↔
      (∃ r ∈ g.rules, ⟨.inl r.input, r.output.map (substSym g G)⟩ = r') ∨
        ∃ a ∈ usedTerminals g, ∃ r ∈ (G a).rules,
          mapRuleNT (fun B ↦ (.inr ⟨a, B⟩ : g.NT ⊕ Σ a, (G a).NT)) r = r' := by
  change r' ∈ ruleFinset _ ↔ _
  rw [mem_ruleFinset]; simp

/-- What a nonterminal of the substituted grammar derives, read back in `g` and the `G a`. -/
private def BackInv : (g.NT ⊕ Σ a, (G a).NT) → List β → Prop
  | .inl A, w => ∃ u : List α, g.Derives [.nonterminal A] (u.map .terminal) ∧
      ∃ ws : List (List β), List.Forall₂ (fun a x ↦ x ∈ (G a).language) u ws ∧ ws.flatten = w
  | .inr ⟨a, B⟩, w => (G a).Derives [.nonterminal B] (w.map .terminal)

private lemma back_aux (out : List (Symbol α g.NT)) (ps : List (List β))
    (hps : List.Forall₂ (SymMatch (BackInv g G)) (out.map (substSym g G)) ps) :
    ∃ u : List α, g.Derives out (u.map .terminal) ∧
      ∃ ws : List (List β), List.Forall₂ (fun a x ↦ x ∈ (G a).language) u ws ∧
        ws.flatten = ps.flatten := by
  induction out generalizing ps with
  | nil => cases hps; exact ⟨[], .refl _, [], .nil, rfl⟩
  | cons s out ih =>
    cases hps with
    | @cons _ p _ ps hp hps =>
    obtain ⟨u₂, hu₂, ws₂, hws₂, hfl₂⟩ := ih ps hps
    cases s with
    | terminal a =>
      exact ⟨a :: u₂, derives_cons_iff_map_terminal.mpr ⟨[a], u₂, rfl, .refl _, hu₂⟩,
        p :: ws₂, .cons hp hws₂, by simp [hfl₂]⟩
    | nonterminal A =>
      obtain ⟨u₁, hu₁, ws₁, hws₁, hfl₁⟩ := hp
      exact ⟨u₁ ++ u₂, derives_cons_iff_map_terminal.mpr ⟨u₁, u₂, by simp, hu₁, hu₂⟩,
        ws₁ ++ ws₂, List.rel_append hws₁ hws₂, by simp [hfl₁, hfl₂]⟩

/-- Every word of the substituted grammar is in the substitution. -/
private lemma substGrammar_back {w : List β} (h : w ∈ (substGrammar g G).language) :
    ∃ u ∈ g.language, ∃ ws : List (List β),
      List.Forall₂ (fun a x ↦ x ∈ (G a).language) u ws ∧ ws.flatten = w := by
  refine derives_nt_ind (g := substGrammar g G) (P := BackInv g G)
    (fun r' hr' ps hps ↦ ?_) ((mem_language_iff _ _).mp h)
  rcases (mem_substGrammar_rules g G).mp hr' with ⟨r, hr, rfl⟩ | ⟨a, -, r, hr, rfl⟩
  · obtain ⟨u, hu, ws, hws, hfl⟩ := back_aux g G r.output ps hps
    exact ⟨u, (g.produces_rule hr).trans_derives hu, ws, hws, hfl⟩
  · exact derives_f2_mapSymNT (fun B ↦ (.inr ⟨a, B⟩ : g.NT ⊕ Σ a, (G a).NT))
      (P := BackInv g G) (fun _ _ ↦ id) hr hps

/-- What a nonterminal of `g` derives, carried to the substituted grammar. -/
private def FwdInv (A : g.NT) (u : List α) : Prop :=
  ∀ ws : List (List β), List.Forall₂ (fun a x ↦ x ∈ (G a).language) u ws →
    (substGrammar g G).Derives [.nonterminal (.inl A)] (ws.flatten.map .terminal)

private lemma fwd_aux {out : List (Symbol α g.NT)}
    (hout : ∀ a, .terminal a ∈ out → a ∈ usedTerminals g)
    {ps : List (List α)} (hps : List.Forall₂ (SymMatch (FwdInv g G)) out ps)
    (ws : List (List β)) (hws : List.Forall₂ (fun a x ↦ x ∈ (G a).language) ps.flatten ws) :
    (substGrammar g G).Derives (out.map (substSym g G)) (ws.flatten.map .terminal) := by
  induction hps generalizing ws with
  | nil => cases hws; exact .refl _
  | @cons s p out ps hs _ ih =>
    rw [List.flatten_cons] at hws
    obtain ⟨ws₁, ws₂, rfl, h₁, h₂⟩ := f2_app.mp hws
    refine derives_cons_iff_map_terminal.mpr ⟨ws₁.flatten, ws₂.flatten, by simp, ?_,
      ih (fun a ha ↦ hout a (List.mem_cons_of_mem _ ha)) ws₂ h₂⟩
    cases s with
    | terminal a =>
      subst hs
      obtain ⟨x, rfl, hx⟩ := f2_one h₁
      have hsub : ∀ r ∈ (G a).rules, mapRuleNT
          (fun B ↦ (.inr ⟨a, B⟩ : g.NT ⊕ Σ a, (G a).NT)) r ∈ (substGrammar g G).rules :=
        fun r hr ↦ (mem_substGrammar_rules g G).mpr
          (.inr ⟨a, hout a List.mem_cons_self, r, hr, rfl⟩)
      rw [List.flatten_singleton]
      exact derives_mapRuleNT (g₂ := substGrammar g G) _ hsub hx
    | nonterminal A => exact hs ws₁ h₁

/-- Every word of the substitution is a word of the substituted grammar. -/
private lemma substGrammar_fwd {u : List α} (hu : u ∈ g.language) (ws : List (List β))
    (hws : List.Forall₂ (fun a x ↦ x ∈ (G a).language) u ws) :
    ws.flatten ∈ (substGrammar g G).language := by
  refine derives_nt_ind (g := g) (P := FwdInv g G) (fun r hr ps hps ws hws ↦ ?_)
    ((mem_language_iff _ _).mp hu) ws hws
  exact (produces_rule (substGrammar g G) ((mem_substGrammar_rules g G).mpr
    (.inl ⟨r, hr, rfl⟩))).trans_derives
    (fwd_aux g G (fun a ha ↦ mem_usedTerminals g hr ha) hps ws hws)

end Substitution

end ContextFreeGrammar

namespace Language

/-- **Context-free languages are closed under substitution by context-free languages**
(Hopcroft and Ullman 1979, Theorem 6.2, p. 131). -/
theorem IsContextFree.subst {α : Type} {β : Type*} {L : Language α} {σ : α → Language β}
    (hL : L.IsContextFree) (hσ : ∀ a, (σ a).IsContextFree) : (L.subst σ).IsContextFree := by
  obtain ⟨g, rfl⟩ := hL
  choose G hG using hσ
  obtain rfl : σ = fun a ↦ (G a).language := funext fun a ↦ (hG a).symm
  refine ⟨ContextFreeGrammar.substGrammar g G, ext fun w ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact ContextFreeGrammar.substGrammar_back g G h
  · rintro ⟨u, hu, ws, hws, rfl⟩
    exact ContextFreeGrammar.substGrammar_fwd g G hu ws hws

end Language
