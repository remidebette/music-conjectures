module

public import MusicConjectures.Grammar.GrammarTree

/-!
# A chart parser for grammars given by their right sides

Given a chord sequence, `parse` finds derivation trees for it, bottom up (a chart parser in the
manner of Cocke, Younger and Kasami, with the one-for-one rules closed in each cell). Each cell
keeps, for every symbol it can derive, its `width` smallest trees. Every tree the parser returns is checked
against the grammar before it is returned, so the parser is **sound**: a returned tree is a
derivation, and the sequence is in the language (`mem_language_of_mem_parse`). It is not
complete, by design: a cell keeps a bounded number of trees, the one-for-one rules are followed
from the smallest tree of each symbol only, and only rules whose right side is one, two or three
symbols (no surface symbol among several) are read. Every reading does exist as a tree
(`GrammarTree.mem_language_iff`); the parser looks for the smallest ones. Whether a sequence
is in the language at all is decided, completely, by `GrammarTree.recognise` (`GrammarCNF.lean`). Trees are ranked by size (`PTree.size`), so the
first trees returned are the most economical readings.

The parser reads the grammar through an `Index` built once from a list of all the symbols
(`Index.build`): for each symbol, the symbols that can be rewritten as it alone, and the binary and
ternary rules whose right side ends in it.
-/

@[expose] public section

namespace GrammarTree

variable {T S : Type} [DecidableEq T] [DecidableEq S]

/-- Lookup tables of a grammar, by the code of a symbol (`code` is meant to be injective on the
symbols, with values below `size`). -/
structure Index (T S : Type) where
  syms : List S
  code : S → ℕ
  /-- `un[code A]`: the symbols `X` with `[A] ∈ rhs X`. -/
  un : Array (List S)
  /-- `bin[code B]`: the pairs `(A, X)` with `[A, B] ∈ rhs X`. -/
  bin : Array (List (S × S))
  /-- `tern[code C]`: the triples `(A, B, X)` with `[A, B, C] ∈ rhs X`. -/
  tern : Array (List (S × S × S))
  /-- `tbin[code B]`: the pairs `(a, X)` with `[a, B] ∈ rhs X`, `a` a surface symbol. Read by the
  Viterbi chart of `GrammarViterbi.lean` only. -/
  tbin : Array (List (T × S))

/-- Build the tables from the list of all symbols. -/
def Index.build (rhs : S → List (List (Symbol T S))) (syms : List S) (code : S → ℕ)
    (size : ℕ) : Index T S :=
  let empty1 : Array (List S) := Array.replicate size []
  let empty2 : Array (List (S × S)) := Array.replicate size []
  let empty3 : Array (List (S × S × S)) := Array.replicate size []
  let empty4 : Array (List (T × S)) := Array.replicate size []
  syms.foldl (init := ⟨syms, code, empty1, empty2, empty3, empty4⟩) fun idx X =>
    (rhs X).foldl (init := idx) fun idx o =>
      match o with
      | [.nonterminal A] => { idx with un := idx.un.modify (code A) (X :: ·) }
      | [.nonterminal A, .nonterminal B] => { idx with bin := idx.bin.modify (code B) ((A, X) :: ·) }
      | [.terminal a, .nonterminal B] => { idx with tbin := idx.tbin.modify (code B) ((a, X) :: ·) }
      | [.nonterminal A, .nonterminal B, .nonterminal C] =>
          { idx with tern := idx.tern.modify (code C) ((A, B, X) :: ·) }
      | _ => idx

/-- A cell of the chart: the symbols derived on a span, each with some of its trees. -/
abbrev Cell (T S : Type) := List (S × List (PTree T S))

/-- Insert a tree into a list sorted by `key` (by default the size), keeping the `width` lowest,
without repeats. -/
def insertTree (width : ℕ) (ts : List (PTree T S)) (t : PTree T S)
    (key : PTree T S → ℕ := PTree.size) : List (PTree T S) :=
  if t ∈ ts then ts else
    ((ts.filter (key · ≤ key t)) ++ [t] ++ (ts.filter (key · > key t))).take width

/-- Add a tree for `X` to a cell, keeping the `width` lowest trees of each symbol by `key`. -/
def Cell.add (width : ℕ) (c : Cell T S) (X : S) (t : PTree T S)
    (key : PTree T S → ℕ := PTree.size) : Cell T S :=
  if c.any (·.1 = X) then c.map fun p => if p.1 = X then (X, insertTree width p.2 t key) else p
  else c ++ [(X, [t])]

/-- Close a cell under the one-for-one rules, from the smallest tree of each symbol, until
nothing changes or `fuel` rounds have passed. -/
def Cell.closeUnary (idx : Index T S) (width : ℕ) (key : PTree T S → ℕ := PTree.size) :
    ℕ → Cell T S → Cell T S
  | 0, c => c
  | fuel + 1, c =>
    let c' := c.foldl (init := c) fun acc (A, ts) =>
      match ts with
      | [] => acc
      | t :: _ => (idx.un.getD (idx.code A) []).foldl (init := acc) fun acc X =>
          acc.add width X (.unary X t) key
    if c' = c then c else Cell.closeUnary idx width key fuel c'

/-- The chart parser: `cells` maps a span `(i, j)` (positions `i ≤ j`) to its cell; filled by
increasing length. -/
def chart (rhs : S → List (List (Symbol T S))) (idx : Index T S) (width : ℕ) (w : List T)
    (key : PTree T S → ℕ := PTree.size) : Array (Array (Cell T S)) := Id.run do
  let L := w.length
  let mut cells : Array (Array (Cell T S)) := Array.replicate (L + 1) (Array.replicate (L + 1) [])
  -- spans of length one: the surface rules
  for i in [0:L] do
    let some c := w[i]? | continue
    let base : Cell T S := idx.syms.foldl (init := []) fun acc X =>
      if [.terminal c] ∈ rhs X then acc.add width X (.leaf X c) key else acc
    cells := cells.modify i (·.set! (i + 1) (Cell.closeUnary idx width key (idx.syms.length) base))
  for len in [2:L + 1] do
    for i in [0:L + 1 - len] do
      let j := i + len
      let mut c : Cell T S := []
      for k in [i + 1:j] do
        let left := (cells.getD i #[]).getD k []
        let right := (cells.getD k #[]).getD j []
        for (B, tbs) in right do
          for (A, X) in idx.bin.getD (idx.code B) [] do
            match left.find? (·.1 = A) with
            | none => pure ()
            | some (_, tas) =>
              for ta in tas do
                for tb in tbs do
                  c := c.add width X (.binary X ta tb) key
      for k1 in [i + 1:j] do
        for k2 in [k1 + 1:j] do
          let ca := (cells.getD i #[]).getD k1 []
          let cb := (cells.getD k1 #[]).getD k2 []
          let cc := (cells.getD k2 #[]).getD j []
          for (C, tcs) in cc do
            for (A, B, X) in idx.tern.getD (idx.code C) [] do
              match ca.find? (·.1 = A), cb.find? (·.1 = B) with
              | some (_, ta :: _), some (_, tb :: _) =>
                match tcs with
                | tc :: _ => c := c.add width X (.ternary X ta tb tc) key
                | [] => pure ()
              | _, _ => pure ()
      cells := cells.modify i (·.set! j (Cell.closeUnary idx width key (idx.syms.length) c))
  return cells

/-- **The trees** of `w` with top `s₀` that the chart finds, each checked against the grammar. -/
def parse (rhs : S → List (List (Symbol T S))) (idx : Index T S) (width : ℕ) (s₀ : S)
    (w : List T) (key : PTree T S → ℕ := PTree.size) : List (PTree T S) :=
  let cells := chart rhs idx width w key
  let top := ((cells.getD 0 #[]).getD w.length []).find? (·.1 = s₀)
  (top.map (·.2)).getD [] |>.filter fun t => t.sym = .nonterminal s₀ ∧ t.yield = w ∧ t.valid rhs

/-- **The parser is sound**: a tree it returns shows the sequence is in the language. -/
theorem mem_language_of_mem_parse [Fintype S] (rhs : S → List (List (Symbol T S)))
    (idx : Index T S) (width : ℕ) (s₀ : S) (w : List T) (key : PTree T S → ℕ) {t : PTree T S}
    (ht : t ∈ parse rhs idx width s₀ w key) : w ∈ (grammarOf rhs s₀).language := by
  simp only [parse, List.mem_filter, decide_eq_true_eq] at ht
  obtain ⟨_, htop, hy, hv⟩ := ht
  rw [← hy]
  exact PTree.mem_language rhs s₀ t htop hv

end GrammarTree
