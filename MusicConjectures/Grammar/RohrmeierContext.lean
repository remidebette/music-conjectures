module

public import MusicConjectures.Grammar.GrammarContext
public import MusicConjectures.Grammar.GrammarOptimal
public import MusicConjectures.Grammar.RohrmeierWeight
public import MusicConjectures.Grammar.RohrmeierExtension

/-!
# Rohrmeier's 2020 grammar with costs that depend on the rule above

A cost per rule cannot say that a repeated chord groups to one side rather than the other, or that
a preparation is more likely on the head of a prolongation than under another preparation: both
trees use the same rules the same number of times. Here the cost of a step also depends on the
**context** of the symbol expanded (`Ctx`): the top of the tree, or the place of the symbol in the
rule above it (left part, right part, or the only symbol of a substitution) together with whether
that rule is a prolongation (Rohrmeier's rule (1), `X → X X`).

This is our choice of context, made by measuring several against the Jazz Harmony Treebank
(`notes/problems/harmony-syntax.md`); the frame is `GrammarContext.lean`.

* `cheapestContext`: for any such costs, the tree `bestCertified` returns for the grammar with
  contexts, its contexts erased, is a tree of the grammar (2020 or extended) for the chords, and no
  tree of the grammar for those chords has a smaller context-dependent cost.
-/

@[expose] public section

namespace RohrmeierContext

open GrammarTree RohrmeierGrammar RohrmeierWeight RohrmeierExtension RohrmeierParse
open ProgressionClock (Chord)

variable {n : ℕ} (g : ZMod n)

/-- Where a symbol sits: the top of the tree, or the `pos`-th part of the rule above it (`0` left,
`1` right, `2` the only symbol of a one-symbol right side), which is a prolongation or not. -/
inductive Ctx
  | root
  | child (pos : Fin 3) (prolong : Bool)
  deriving DecidableEq, Repr

/-- A number for each context, below 7. -/
def ctxIdx : Ctx → ℕ
  | .root => 0
  | .child p b => 1 + p.val * 2 + (if b then 1 else 0)

/-- All the contexts. -/
def allCtx : List Ctx :=
  .root :: (List.finRange 3).flatMap fun p => [Ctx.child p false, Ctx.child p true]

theorem mem_allCtx (c : Ctx) : c ∈ allCtx := by
  cases c with
  | root => simp [allCtx]
  | child p b => cases b <;> simp [allCtx]

/-- The context a rule `X → o` gives to its `i`-th symbol. -/
def childCtx (X : Sym n) (o : List (GSym n)) (i : ℕ) : Ctx :=
  .child (if o.length = 1 then 2 else if i = 0 then 0 else 1) (schemaOf g X o = .prolong)

/-- The grammar with contexts of an extension of the 2020 grammar. -/
def rhsCtx (e : Ext) : Sym n × Ctx → List (List (Symbol (Chord n) (Sym n × Ctx))) :=
  rhsC (childCtx g) (rhsExt g e)

/-- All the symbols with a context. -/
def symsCtx (n : ℕ) : List (Sym n × Ctx) := (syms2020 n).flatMap fun X => allCtx.map (X, ·)

theorem mem_symsCtx [NeZero n] (p : Sym n × Ctx) : p ∈ symsCtx n := by
  obtain ⟨X, c⟩ := p
  simp only [symsCtx, List.mem_flatMap, List.mem_map]
  exact ⟨X, mem_syms2020 X, c, mem_allCtx c, rfl⟩

/-- A number for each symbol with a context, below `7 · 19 n`. -/
def codeCtx (p : Sym n × Ctx) : ℕ := code2020 p.1 * 7 + ctxIdx p.2

/-- The parser's tables for the grammar with contexts. -/
def indexCtx (e : Ext) : Index (Chord n) (Sym n × Ctx) :=
  .build (rhsCtx g e) (symsCtx n) codeCtx (7 * (19 * n))

/-- **The cheapest reading under costs that depend on the rule above, certified**: a tree that
`bestCertified` returns for the grammar with contexts, for a chord sequence in the key `k`, is,
its contexts erased, a tree of the grammar for it, of the context-dependent cost given, and no
tree of the grammar for that sequence has a smaller context-dependent cost. -/
theorem cheapestContext [NeZero n] (e : Ext) (cc : Ctx → Sym n → List (GSym n) → ℕ) (k : Key n)
    (w : List (Chord n)) {c : ℕ} {t : GrammarTree.PTree (Chord n) (Sym n × Ctx)}
    (h : bestCertified (rhsCtx g e) (indexCtx g e) (symsCtx n) (costC cc)
      (.deg 0 k, .root) w = some (c, t)) :
    (t.erase.valid (rhsExt g e) = true ∧ t.erase.sym = .nonterminal (.deg 0 k) ∧
        t.erase.yield = w ∧ t.erase.ccost (childCtx g) cc .root = c) ∧
      ∀ u : PTree n, u.valid (rhsExt g e) = true → u.sym = .nonterminal (.deg 0 k) →
        u.yield = w → t.erase.ccost (childCtx g) cc .root ≤ u.ccost (childCtx g) cc .root := by
  obtain ⟨⟨hs, hy, hv, hc⟩, hmin⟩ := bestCertified_optimal mem_symsCtx h
  have := PTree.ccost_erase_le (childCtx g) (rhsExt g e) cc hv hs
    (fun u hu hus huy => hmin u hu hus (huy.trans hy))
  rw [hy, hc] at this
  exact this

end RohrmeierContext
