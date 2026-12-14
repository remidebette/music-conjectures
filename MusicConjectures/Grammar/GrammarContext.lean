module

public import MusicConjectures.Grammar.GrammarWeight

/-!
# Costs that depend on where a symbol sits in the tree

In `GrammarWeight.lean` a rule has one cost. Here the cost of a step `X → o` may also depend on a
**context** of `X`, and each rule says which context it gives to each of its children
(`ch X o i`, for the `i`-th symbol of `o`): for instance whether `X` is the left or the right part
of the rule above it, and what kind of rule that is. This is the "parent annotation" of M.
Johnson, "PCFG models of linguistic tree representations", *Computational Linguistics* 24(4),
1998, pp. 613–632, written for costs.

Such costs are still the costs of a context-free grammar: the grammar on pairs (symbol, context),
`rhsC`, whose trees are the trees of `rhs` with the contexts written in.

* `PTree.ccost`: the cost of a tree of `rhs` under context-dependent costs, its top in context `c`.
* `lift c t` writes the contexts into a tree, `erase` takes them out; `erase_lift`,
  `lift_erase` (on valid trees), `valid_lift`, `valid_erase`, `cost_lift`.
* `ccost_erase_le`: **a cheapest tree of the grammar with contexts, contexts erased, is a cheapest
  tree of the grammar under the context-dependent costs.** So the chart and the certificate of
  `GrammarViterbi.lean` and `GrammarOptimal.lean` apply unchanged.
-/

@[expose] public section

namespace GrammarTree

variable {T S C : Type}

section
variable (ch : S → List (Symbol T S) → ℕ → C)

/-- A symbol of a right side with its context: the `i`-th symbol of `o` in the rule `X → o`. -/
def annSym (X : S) (o : List (Symbol T S)) (i : ℕ) : Symbol T S → Symbol T (S × C)
  | .terminal a => .terminal a
  | .nonterminal Y => .nonterminal (Y, ch X o i)

/-- The symbols `l`, the first at place `i` of `o`, with their contexts. -/
def annFrom (X : S) (o : List (Symbol T S)) : ℕ → List (Symbol T S) → List (Symbol T (S × C))
  | _, [] => []
  | i, s :: l => annSym ch X o i s :: annFrom X o (i + 1) l

/-- **The grammar with contexts**: the right sides of a symbol in a context are those of the
symbol, each child in the context the rule gives it. -/
def rhsC (rhs : S → List (List (Symbol T S))) (p : S × C) : List (List (Symbol T (S × C))) :=
  (rhs p.1).map fun o => annFrom ch p.1 o 0 o

/-- A symbol with its context taken out. -/
def eraseSym : Symbol T (S × C) → Symbol T S
  | .terminal a => .terminal a
  | .nonterminal p => .nonterminal p.1

/-- Context-dependent costs as costs of the grammar with contexts. -/
def costC (cc : C → S → List (Symbol T S) → ℕ) (p : S × C) (o : List (Symbol T (S × C))) : ℕ :=
  cc p.2 p.1 (o.map eraseSym)

theorem map_eraseSym_annFrom (X : S) (o : List (Symbol T S)) :
    ∀ (i : ℕ) (l : List (Symbol T S)), (annFrom ch X o i l).map eraseSym = l
  | _, [] => rfl
  | i, s :: l => by
    cases s <;> simp [annFrom, annSym, eraseSym, map_eraseSym_annFrom X o (i + 1) l]

namespace PTree

mutual
/-- The cost of a tree under context-dependent costs, its top symbol in context `c`. -/
def ccost (cc : C → S → List (Symbol T S) → ℕ) (c : C) : PTree T S → ℕ
  | term _ => 0
  | node X ts => cc c X (ts.map sym) + ccostAll cc X (ts.map sym) 0 ts
/-- The cost of the children of a rule `X → o`, the first at place `i`. -/
def ccostAll (cc : C → S → List (Symbol T S) → ℕ) (X : S) (o : List (Symbol T S)) :
    ℕ → List (PTree T S) → ℕ
  | _, [] => 0
  | i, t :: ts => ccost cc (ch X o i) t + ccostAll cc X o (i + 1) ts
end

mutual
/-- A tree with the contexts written in, its top symbol in context `c`. -/
def lift (c : C) : PTree T S → PTree T (S × C)
  | term a => term a
  | node X ts => node (X, c) (liftAll X (ts.map sym) 0 ts)
/-- The children of a rule `X → o` with their contexts, the first at place `i`. -/
def liftAll (X : S) (o : List (Symbol T S)) : ℕ → List (PTree T S) → List (PTree T (S × C))
  | _, [] => []
  | i, t :: ts => lift (ch X o i) t :: liftAll X o (i + 1) ts
end

mutual
/-- A tree with the contexts taken out. -/
def erase : PTree T (S × C) → PTree T S
  | term a => term a
  | node p ts => node p.1 (eraseAll ts)
/-- A list of trees with the contexts taken out. -/
def eraseAll : List (PTree T (S × C)) → List (PTree T S)
  | [] => []
  | t :: ts => erase t :: eraseAll ts
end

theorem sym_lift (X : S) (o : List (Symbol T S)) (i : ℕ) (t : PTree T S) :
    (lift ch (ch X o i) t).sym = annSym ch X o i t.sym := by
  cases t <;> simp [lift, sym, annSym]

theorem map_sym_liftAll (X : S) (o : List (Symbol T S)) :
    ∀ (i : ℕ) (ts : List (PTree T S)),
      (liftAll ch X o i ts).map sym = annFrom ch X o i (ts.map sym)
  | _, [] => rfl
  | i, t :: ts => by
    simp [liftAll, annFrom, sym_lift, map_sym_liftAll X o (i + 1) ts]

theorem sym_erase (t : PTree T (S × C)) : (erase t).sym = eraseSym t.sym := by
  cases t <;> simp [erase, sym, eraseSym]

theorem map_sym_eraseAll :
    ∀ ts : List (PTree T (S × C)), (eraseAll ts).map sym = (ts.map sym).map eraseSym
  | [] => rfl
  | t :: ts => by simp [eraseAll, sym_erase, map_sym_eraseAll ts]

mutual
theorem yield_lift : ∀ (c : C) (t : PTree T S), (lift ch c t).yield = t.yield
  | _, term _ => rfl
  | c, node X ts => by simp [lift, yield, yieldAll_liftAll X (ts.map sym) 0 ts]
theorem yieldAll_liftAll (X : S) (o : List (Symbol T S)) :
    ∀ (i : ℕ) (ts : List (PTree T S)), yieldAll (liftAll ch X o i ts) = yieldAll ts
  | _, [] => rfl
  | i, t :: ts => by
    simp [liftAll, yieldAll, yield_lift (ch X o i) t, yieldAll_liftAll X o (i + 1) ts]
end

mutual
theorem erase_lift : ∀ (c : C) (t : PTree T S), erase (lift ch c t) = t
  | _, term _ => rfl
  | c, node X ts => by simp [lift, erase, eraseAll_liftAll X (ts.map sym) 0 ts]
theorem eraseAll_liftAll (X : S) (o : List (Symbol T S)) :
    ∀ (i : ℕ) (ts : List (PTree T S)), eraseAll (liftAll ch X o i ts) = ts
  | _, [] => rfl
  | i, t :: ts => by
    simp [liftAll, eraseAll, erase_lift (ch X o i) t, eraseAll_liftAll X o (i + 1) ts]
end

mutual
/-- The cost of a tree with contexts written in is its context-dependent cost. -/
theorem cost_lift (cc : C → S → List (Symbol T S) → ℕ) :
    ∀ (c : C) (t : PTree T S), (lift ch c t).cost (costC cc) = t.ccost ch cc c
  | _, term _ => rfl
  | c, node X ts => by
    simp only [lift, cost, ccost, costC, map_sym_liftAll, map_eraseSym_annFrom,
      costAll_liftAll cc X (ts.map sym) 0 ts]
theorem costAll_liftAll (cc : C → S → List (Symbol T S) → ℕ) (X : S) (o : List (Symbol T S)) :
    ∀ (i : ℕ) (ts : List (PTree T S)),
      costAll (costC cc) (liftAll ch X o i ts) = ccostAll ch cc X o i ts
  | _, [] => rfl
  | i, t :: ts => by
    simp only [liftAll, costAll, ccostAll, cost_lift cc (ch X o i) t,
      costAll_liftAll cc X o (i + 1) ts]
end

variable [DecidableEq T] [DecidableEq S] [DecidableEq C]
variable (rhs : S → List (List (Symbol T S)))

mutual
/-- A tree of the grammar, contexts written in, is a tree of the grammar with contexts. -/
theorem valid_lift : ∀ (c : C) (t : PTree T S), t.valid rhs = true →
    (lift ch c t).valid (rhsC ch rhs) = true
  | _, term _, _ => rfl
  | c, node X ts, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [lift, valid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, validAll_liftAll X (ts.map sym) 0 ts h.2⟩
    rw [map_sym_liftAll]
    exact List.mem_map.2 ⟨_, h.1, rfl⟩
theorem validAll_liftAll (X : S) (o : List (Symbol T S)) :
    ∀ (i : ℕ) (ts : List (PTree T S)), validAll rhs ts = true →
      validAll (rhsC ch rhs) (liftAll ch X o i ts) = true
  | _, [], _ => rfl
  | i, t :: ts, h => by
    simp only [validAll, Bool.and_eq_true] at h
    simp only [liftAll, validAll, Bool.and_eq_true]
    exact ⟨valid_lift (ch X o i) t h.1, validAll_liftAll X o (i + 1) ts h.2⟩
end

mutual
/-- A tree of the grammar with contexts is its own erasure with the contexts written back. -/
theorem lift_erase : ∀ (t : PTree T (S × C)), t.valid (rhsC ch rhs) = true →
    ∀ c : C, (∀ p, t.sym = .nonterminal p → p.2 = c) → lift ch c (erase t) = t
  | term _, _, _, _ => rfl
  | node p ts, h, c, hc => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨o, -, ho⟩ := List.mem_map.1 h.1
    have hp : p.2 = c := hc p rfl
    have he : (eraseAll ts).map sym = o := by
      rw [map_sym_eraseAll, ← ho, map_eraseSym_annFrom]
    obtain ⟨X, c'⟩ := p
    subst hp
    simp only [erase, lift, he]
    rw [liftAll_eraseAll X o 0 ts o h.2 ho.symm]
theorem liftAll_eraseAll (X : S) (o : List (Symbol T S)) :
    ∀ (i : ℕ) (ts : List (PTree T (S × C))) (l : List (Symbol T S)),
      validAll (rhsC ch rhs) ts = true → ts.map sym = annFrom ch X o i l →
      liftAll ch X o i (eraseAll ts) = ts
  | _, [], _, _, _ => rfl
  | i, t :: ts, l, h, hl => by
    simp only [validAll, Bool.and_eq_true] at h
    cases l with
    | nil => simp [annFrom] at hl
    | cons s l =>
      simp only [List.map_cons, annFrom, List.cons.injEq] at hl
      simp only [eraseAll, liftAll]
      rw [lift_erase t h.1 (ch X o i) (by
          intro p hp
          rw [hp] at hl
          cases s <;> simp [annSym] at hl
          rw [hl.1]),
        liftAll_eraseAll X o (i + 1) ts l h.2 hl.2]
end

mutual
/-- A tree of the grammar with contexts, contexts taken out, is a tree of the grammar. -/
theorem valid_erase : ∀ t : PTree T (S × C), t.valid (rhsC ch rhs) = true →
    (erase t).valid rhs = true
  | term _, _ => rfl
  | node p ts, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨o, ho, hts⟩ := List.mem_map.1 h.1
    simp only [erase, valid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, validAll_eraseAll ts h.2⟩
    rw [map_sym_eraseAll, ← hts, map_eraseSym_annFrom]
    exact ho
theorem validAll_eraseAll : ∀ ts : List (PTree T (S × C)), validAll (rhsC ch rhs) ts = true →
    validAll rhs (eraseAll ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [validAll, Bool.and_eq_true] at h
    simp only [eraseAll, validAll, Bool.and_eq_true]
    exact ⟨valid_erase t h.1, validAll_eraseAll ts h.2⟩
end

/-- **A cheapest tree of the grammar with contexts, contexts erased, is a cheapest tree of the
grammar under the context-dependent costs**: if `t` is a tree of the grammar with contexts for the
symbol `X` in context `c`, and no such tree with the same leaves costs less, then `erase t` is a
tree of the grammar for `X` with those leaves, its context-dependent cost is the cost of `t`, and
no tree of the grammar for `X` with those leaves has a smaller context-dependent cost. -/
theorem ccost_erase_le (cc : C → S → List (Symbol T S) → ℕ) {X : S} {c : C}
    {t : PTree T (S × C)} (hv : t.valid (rhsC ch rhs) = true) (hs : t.sym = .nonterminal (X, c))
    (hmin : ∀ u : PTree T (S × C), u.valid (rhsC ch rhs) = true → u.sym = .nonterminal (X, c) →
      u.yield = t.yield → t.cost (costC cc) ≤ u.cost (costC cc)) :
    ((erase t).valid rhs = true ∧ (erase t).sym = .nonterminal X ∧ (erase t).yield = t.yield ∧
        (erase t).ccost ch cc c = t.cost (costC cc)) ∧
      ∀ u : PTree T S, u.valid rhs = true → u.sym = .nonterminal X → u.yield = t.yield →
        (erase t).ccost ch cc c ≤ u.ccost ch cc c := by
  have hl : lift ch c (erase t) = t :=
    lift_erase ch rhs t hv c (by intro p hp; rw [hs] at hp; cases hp; rfl)
  have hc : (erase t).ccost ch cc c = t.cost (costC cc) := by rw [← cost_lift, hl]
  refine ⟨⟨valid_erase ch rhs t hv, by rw [sym_erase, hs]; rfl, ?_, hc⟩, ?_⟩
  · rw [← yield_lift ch c (erase t), hl]
  · intro u huv hus huy
    rw [hc, ← cost_lift]
    refine hmin _ (valid_lift ch rhs c u huv) ?_ (by rw [yield_lift, huy])
    cases u with
    | term a => cases hus
    | node Y us => cases hus; rfl

end PTree
end
end GrammarTree
