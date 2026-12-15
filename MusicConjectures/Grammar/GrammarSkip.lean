module

public import MusicConjectures.Grammar.GrammarWeight
public import MusicConjectures.Grammar.GrammarParse

/-!
# A grammar that may leave chords out

**In music.** A grammar of harmony reads some chord sequences and not others, and a real tune
often has a chord or two that the grammar has no rule for. HarmTrace's parser gets through them
by error correction: it may delete a chord, at a price (de Haas, Magalhães, Wiering, Veltkamp,
tech report UU-CS-2011-023, p. 10). Here that is a grammar again: beside the symbols of a grammar
there is one more, **skip**, which writes any one chord, and any symbol `X` may take a skip on its
left or on its right (`X → skip X`, `X → X skip`). A tree of the new grammar is a tree of the old
one with the chords it could not read hung on it.

* `rhsSkip terms rhs`: the grammar with skips, on the symbols `Option S` (`none` is the skip),
  for the chords `terms` that may be skipped.
* `costSkip cost del`: the costs of the old grammar, `del` for each chord skipped.
* `PTree.keep` writes a tree of the old grammar as a tree of the new one, with the same chords and
  the same cost (`yield_keep`, `cost_keep`, `valid_keep`): the new grammar reads everything the old
  one reads, at no higher cost.
* `skipSyms`, `skipCode`, `skipIndex`: the parser's tables.

Since the grammar with skips is a grammar in the frame of `GrammarTree`, the chart of
`GrammarViterbi.lean` and the certificate of `GrammarOptimal.lean` apply unchanged: the cheapest
tree deletes as little as the price `del` asks.

## Left out

* HarmTrace's error correction also inserts chords; only deletion is here.
* The other direction: that a tree of the grammar with skips, its skips taken out, is a tree of
  the old grammar for the chords kept.

The grammar with skips and the proofs are ours.
-/

@[expose] public section

namespace GrammarTree

variable {T S : Type}

/-- A symbol of the grammar as a symbol of the grammar with skips. -/
def keepSym : Symbol T S → Symbol T (Option S)
  | .terminal a => .terminal a
  | .nonterminal X => .nonterminal (some X)

/-- A symbol of the grammar with skips as a symbol of the grammar, unless it is the skip. -/
def dropSym : Symbol T (Option S) → Option (Symbol T S)
  | .terminal a => some (.terminal a)
  | .nonterminal (some X) => some (.nonterminal X)
  | .nonterminal none => none

/-- Is the symbol the skip? -/
def isSkip : Symbol T (Option S) → Bool
  | .nonterminal none => true
  | _ => false

/-- **The grammar with skips**: the skip writes any one chord of `terms`; a symbol has its own
right sides, and may take a skip on either side. -/
def rhsSkip (terms : List T) (rhs : S → List (List (Symbol T S))) :
    Option S → List (List (Symbol T (Option S)))
  | none => terms.map fun a => [.terminal a]
  | some X => (rhs X).map (·.map keepSym) ++
      [[.nonterminal none, .nonterminal (some X)], [.nonterminal (some X), .nonterminal none]]

/-- **Costs with skips**: `del` for a chord skipped, nothing for hanging a skip on a symbol, the
old cost for an old rule. -/
def costSkip (cost : S → List (Symbol T S) → ℕ) (del : ℕ) :
    Option S → List (Symbol T (Option S)) → ℕ
  | none, _ => del
  | some X, o => if o.any isSkip then 0 else cost X (o.filterMap dropSym)

theorem filterMap_dropSym_map_keepSym (l : List (Symbol T S)) :
    (l.map keepSym).filterMap dropSym = l := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [keepSym, dropSym, ih]

theorem any_isSkip_map_keepSym (l : List (Symbol T S)) : (l.map keepSym).any isSkip = false := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp_all [keepSym, isSkip]

/-- All the symbols of the grammar with skips. -/
def skipSyms (syms : List S) : List (Option S) := none :: syms.map some

theorem mem_skipSyms {syms : List S} (h : ∀ X, X ∈ syms) (X : Option S) : X ∈ skipSyms syms := by
  cases X with
  | none => simp [skipSyms]
  | some X => simp [skipSyms, h X]

/-- A number for each symbol of the grammar with skips: the skip takes `size`. -/
def skipCode (code : S → ℕ) (size : ℕ) : Option S → ℕ
  | none => size
  | some X => code X

/-- The parser's tables for the grammar with skips. -/
def skipIndex (terms : List T) (rhs : S → List (List (Symbol T S))) (syms : List S)
    (code : S → ℕ) (size : ℕ) : Index T (Option S) :=
  .build (rhsSkip terms rhs) (skipSyms syms) (skipCode code size) (size + 1)

namespace PTree

mutual
/-- A tree of the grammar as a tree of the grammar with skips. -/
def keep : PTree T S → PTree T (Option S)
  | term a => term a
  | node X ts => node (some X) (keepAll ts)
/-- A list of trees of the grammar as trees of the grammar with skips. -/
def keepAll : List (PTree T S) → List (PTree T (Option S))
  | [] => []
  | t :: ts => keep t :: keepAll ts
end

theorem sym_keep (t : PTree T S) : (keep t).sym = keepSym t.sym := by
  cases t <;> simp [keep, sym, keepSym]

theorem map_sym_keepAll : ∀ ts : List (PTree T S), (keepAll ts).map sym = (ts.map sym).map keepSym
  | [] => rfl
  | t :: ts => by simp [keepAll, sym_keep, map_sym_keepAll ts]

mutual
theorem yield_keep : ∀ t : PTree T S, (keep t).yield = t.yield
  | term _ => rfl
  | node _ ts => by simp [keep, yield, yieldAll_keepAll ts]
theorem yieldAll_keepAll : ∀ ts : List (PTree T S), yieldAll (keepAll ts) = yieldAll ts
  | [] => rfl
  | t :: ts => by simp [keepAll, yieldAll, yield_keep t, yieldAll_keepAll ts]
end

mutual
/-- A tree of the grammar costs the same in the grammar with skips. -/
theorem cost_keep (cost : S → List (Symbol T S) → ℕ) (del : ℕ) :
    ∀ t : PTree T S, (keep t).cost (costSkip cost del) = t.cost cost
  | term _ => rfl
  | node X ts => by
    simp only [keep, PTree.cost, costSkip, map_sym_keepAll, any_isSkip_map_keepSym,
      filterMap_dropSym_map_keepSym, costAll_keepAll cost del ts]
    simp
theorem costAll_keepAll (cost : S → List (Symbol T S) → ℕ) (del : ℕ) :
    ∀ ts : List (PTree T S), costAll (costSkip cost del) (keepAll ts) = costAll cost ts
  | [] => rfl
  | t :: ts => by
    simp only [keepAll, costAll, cost_keep cost del t, costAll_keepAll cost del ts]
end

variable [DecidableEq T] [DecidableEq S]
variable (terms : List T) (rhs : S → List (List (Symbol T S)))

mutual
/-- **A tree of the grammar is a tree of the grammar with skips.** -/
theorem valid_keep : ∀ t : PTree T S, t.valid rhs = true →
    (keep t).valid (rhsSkip terms rhs) = true
  | term _, _ => rfl
  | node X ts, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [keep, valid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, validAll_keepAll ts h.2⟩
    rw [map_sym_keepAll]
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, h.1, rfl⟩)
theorem validAll_keepAll : ∀ ts : List (PTree T S), validAll rhs ts = true →
    validAll (rhsSkip terms rhs) (keepAll ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [validAll, Bool.and_eq_true] at h
    simp only [keepAll, validAll, Bool.and_eq_true]
    exact ⟨valid_keep t h.1, validAll_keepAll ts h.2⟩
end

end PTree

end GrammarTree
