module

public import MusicConjectures.Grammar.GrammarWeight

/-!
# The cheapest tree: a Viterbi chart

The chart parser of `GrammarParse.lean` keeps several trees per symbol and span, in lists, and
recomputes their ranking key on every insertion. For a cost that adds up over the rules of a tree
(`PTree.cost`), the cheapest tree of a symbol over a span is built from cheapest trees over the
parts, so one tree per symbol and span is enough: the Viterbi algorithm for weighted grammars
(Goodman, "Semiring parsing", Computational Linguistics 25(4), 1999, §2; here the min-plus
semiring of `GrammarWeight.lean`). Each cell is an array indexed by the code of a symbol, holding
the cheapest tree found with its cost.

The chart reads the rules whose right side is one surface symbol, one to three symbols, or a
surface symbol followed by a symbol (`X → a B`, as in a run of chords of one degree). Other right
sides that mix surface symbols and symbols are not read; where one of them would give a cheaper
tree, the certificate of `GrammarOptimal.lean` refuses the chart's tree.

`best` returns the tree it finds for the start symbol, checked against the grammar, so it is sound
(`mem_language_of_best`); that it is the cheapest is not proved here.
-/

@[expose] public section

namespace GrammarTree

variable {T S : Type} [DecidableEq T] [DecidableEq S]

/-- A cell of the Viterbi chart: at the code of a symbol, its cheapest tree found and its cost. -/
abbrev VCell (T S : Type) := Array (Option (S × ℕ × PTree T S))

/-- Keep `t`, of cost `k`, for `X` if it is cheaper than what the cell holds. -/
def VCell.relax (code : S → ℕ) (c : VCell T S) (X : S) (k : ℕ) (t : PTree T S) :
    VCell T S :=
  match c.getD (code X) none with
  | some (_, k', _) => if k' ≤ k then c else c.set! (code X) (some (X, k, t))
  | none => c.set! (code X) (some (X, k, t))

/-- The entries of a cell. -/
def VCell.entries (c : VCell T S) : List (S × ℕ × PTree T S) := c.toList.filterMap id

/-- Close a cell under the one-for-one rules, at most `fuel` rounds. -/
def VCell.closeUnary (idx : Index T S) (cost : S → List (Symbol T S) → ℕ) :
    ℕ → VCell T S → VCell T S
  | 0, c => c
  | fuel + 1, c =>
    let c' := c.entries.foldl (init := c) fun acc (A, k, t) =>
      (idx.un.getD (idx.code A) []).foldl (init := acc) fun acc X =>
        acc.relax idx.code X (k + cost X [.nonterminal A]) (.unary X t)
    let changed := (List.range c.size).any fun i =>
      (c.getD i none).map (·.2.1) != (c'.getD i none).map (·.2.1)
    if changed then VCell.closeUnary idx cost fuel c' else c

/-- **The Viterbi chart**: `cells[i][j]` holds, for each symbol, the cheapest tree found over the
symbols `i, …, j - 1`. Only the spans `(i, j)` of length two or more with `allowed i j` are
filled: by default all of them; given the spans of a bracketing, the chart finds trees with those
brackets only. A rule laid over `(i, j)` also pays `pen i j k` at each place `k` where it cuts the
span (nothing by default; `GrammarCut.lean`). -/
def viterbi (rhs : S → List (List (Symbol T S))) (idx : Index T S)
    (cost : S → List (Symbol T S) → ℕ) (w : List T) (allowed : ℕ → ℕ → Bool := fun _ _ => true)
    (pen : ℕ → ℕ → ℕ → ℕ := fun _ _ _ => 0) : Array (Array (VCell T S)) := Id.run do
  let L := w.length
  let n := idx.un.size
  let empty : VCell T S := Array.replicate n none
  let mut cells : Array (Array (VCell T S)) :=
    Array.replicate (L + 1) (Array.replicate (L + 1) empty)
  for i in [0:L] do
    let some a := w[i]? | continue
    let base := idx.syms.foldl (init := empty) fun acc X =>
      if [.terminal a] ∈ rhs X then acc.relax idx.code X (cost X [.terminal a]) (.leaf X a)
      else acc
    cells := cells.modify i (·.set! (i + 1) (VCell.closeUnary idx cost idx.syms.length base))
  for len in [2:L + 1] do
    for i in [0:L + 1 - len] do
      let j := i + len
      if !allowed i j then continue
      let mut c := empty
      for k in [i + 1:j] do
        let left := (cells.getD i #[]).getD k empty
        let right := (cells.getD k #[]).getD j empty
        let pk := pen i j k
        for (B, kb, tb) in right.entries do
          for (A, X) in idx.bin.getD (idx.code B) [] do
            match left.getD (idx.code A) none with
            | some (_, ka, ta) =>
              c := c.relax idx.code X (ka + kb + pk + cost X [.nonterminal A, .nonterminal B])
                (.binary X ta tb)
            | none => pure ()
      -- a surface symbol then a symbol: `X → a B`
      if let some a := w[i]? then
        for (B, kb, tb) in ((cells.getD (i + 1) #[]).getD j empty).entries do
          for (a', X) in idx.tbin.getD (idx.code B) [] do
            if a' = a then
              c := c.relax idx.code X
                (kb + pen i j (i + 1) + cost X [.terminal a, .nonterminal B])
                (.node X [.term a, tb])
      for k1 in [i + 1:j] do
        for k2 in [k1 + 1:j] do
          let ca := (cells.getD i #[]).getD k1 empty
          let cb := (cells.getD k1 #[]).getD k2 empty
          let cc := (cells.getD k2 #[]).getD j empty
          for (C, kc, tc) in cc.entries do
            for (A, B, X) in idx.tern.getD (idx.code C) [] do
              match ca.getD (idx.code A) none, cb.getD (idx.code B) none with
              | some (_, ka, ta), some (_, kb, tb) =>
                c := c.relax idx.code X
                  (ka + kb + kc + pen i j k1 + pen i j k2 +
                    cost X [.nonterminal A, .nonterminal B, .nonterminal C])
                  (.ternary X ta tb tc)
              | _, _ => pure ()
      cells := cells.modify i (·.set! j (VCell.closeUnary idx cost idx.syms.length c))
  return cells

/-- **The cheapest tree** of `w` with top `s₀` that the Viterbi chart finds, with its cost,
checked against the grammar. -/
def best (rhs : S → List (List (Symbol T S))) (idx : Index T S)
    (cost : S → List (Symbol T S) → ℕ) (s₀ : S) (w : List T)
    (allowed : ℕ → ℕ → Bool := fun _ _ => true) : Option (ℕ × PTree T S) :=
  let cells := viterbi rhs idx cost w allowed
  match ((cells.getD 0 #[]).getD w.length #[]).getD (idx.code s₀) none with
  | some (X, k, t) =>
    if X = s₀ ∧ t.sym = .nonterminal s₀ ∧ t.yield = w ∧ t.valid rhs = true then some (k, t)
    else none
  | none => none

/-- **The Viterbi parser is sound**: a tree it returns shows the sequence is in the language. -/
theorem mem_language_of_best [Fintype S] (rhs : S → List (List (Symbol T S)))
    (idx : Index T S) (cost : S → List (Symbol T S) → ℕ) (s₀ : S) (w : List T)
    (allowed : ℕ → ℕ → Bool) {k : ℕ} {t : PTree T S}
    (ht : best rhs idx cost s₀ w allowed = some (k, t)) :
    w ∈ (grammarOf rhs s₀).language := by
  unfold best at ht
  simp only at ht
  generalize Array.getD _ _ _ = e at ht
  rcases e with _ | ⟨X, k', t'⟩
  · cases ht
  · simp only at ht
    split_ifs at ht with h
    cases ht
    obtain ⟨_, htop, hy, hv⟩ := h
    rw [← hy]
    exact PTree.mem_language rhs s₀ t htop hv

end GrammarTree
