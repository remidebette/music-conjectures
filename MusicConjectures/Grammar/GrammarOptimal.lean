module

public import MusicConjectures.Grammar.GrammarViterbi

/-!
# The cheapest tree, certified

The Viterbi chart of `GrammarViterbi.lean` is a loop over arrays; rather than verify the loop, we
check its answer. A **bound table** `d` gives, for each symbol `X` and span `(i, j)` of the word, a
number `d X i j` (or `⊤`). It is *feasible* when no rule can beat it: for every rule `X → o`,
`d X i j ≤ c X o +` the cheapest way to lay `o` over the span according to `d` (`seqBound`). A
feasible table bounds every tree from below (`bound_le_cost`): a valid tree for `X` over the span
costs at least `d X i j`. This is the usual argument that a potential satisfying the triangle
inequalities bounds shortest paths (Bellman's equations as inequalities; for parsing, the min-plus
case of Goodman, "Semiring parsing", Computational Linguistics 25(4), 1999, §2).

Feasibility is a finite check (`feasible`). So `bestCertified` runs the Viterbi chart, reads its
costs as a table, checks it, and returns the tree only if the check passes and the tree's cost is
the table's entry for the start symbol over the whole word. Then the tree is **the cheapest**
(`bestCertified_optimal`): no valid tree of the word costs less. Nothing is assumed about the loop.
-/

@[expose] public section

namespace GrammarTree

variable {T S : Type} [DecidableEq T] [DecidableEq S]

/-- The words of a span: the `l` symbols of `w` from position `i`. -/
abbrev sub (w : List T) (i l : ℕ) : List T := (w.drop i).take l

omit [DecidableEq T] in
theorem length_sub {w : List T} {i l : ℕ} (h : i + l ≤ w.length) : (sub w i l).length = l := by
  simp [sub]; omega

omit [DecidableEq T] in
theorem sub_one {w : List T} {i : ℕ} (h : i < w.length) : sub w i 1 = [w[i]] := by
  simp only [sub]; rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]

omit [DecidableEq T] in
theorem sub_split {w : List T} {i k l : ℕ} (hk : k ≤ l) :
    sub w i l = sub w i k ++ sub w (i + k) (l - k) := by
  simp only [sub]
  conv_lhs => rw [show l = k + (l - k) by omega, List.take_add, List.drop_drop]

/-- A bound table: for a symbol and a span, a cost or `⊤`. -/
abbrev Bound (S : Type) := S → ℕ → ℕ → ℕ∞

section Bounds

variable (w : List T) (d : Bound S)

/-- The bound of a symbol of a right side over a span: a surface symbol costs nothing on its own
place and is impossible elsewhere. -/
def symBound : Symbol T S → ℕ → ℕ → ℕ∞
  | .terminal a, i, j => if j = i + 1 ∧ w[i]? = some a then 0 else ⊤
  | .nonterminal X, i, j => d X i j

/-- The bound of a right side over a span: the cheapest way to cut the span among its symbols. -/
def seqBound : List (Symbol T S) → ℕ → ℕ → ℕ∞
  | [], i, j => if i = j then 0 else ⊤
  | [x], i, j => symBound w d x i j
  | x :: y :: ys, i, j =>
    (List.range (j + 1 - i)).foldr
      (fun m acc => min (symBound w d x i (i + m) + seqBound (y :: ys) (i + m) j) acc) ⊤

end Bounds

/-- A table is **feasible** when no rule beats it. -/
def Feasible (rhs : S → List (List (Symbol T S))) (c : S → List (Symbol T S) → ℕ) (w : List T)
    (d : Bound S) : Prop :=
  ∀ X o, o ∈ rhs X → ∀ i j, i ≤ j → j ≤ w.length → d X i j ≤ c X o + seqBound w d o i j

theorem foldr_min_le {f : ℕ → ℕ∞} {l : List ℕ} {m : ℕ} (hm : m ∈ l) :
    l.foldr (fun m acc => min (f m) acc) ⊤ ≤ f m := by
  induction l with
  | nil => cases hm
  | cons a l ih =>
    rcases List.mem_cons.1 hm with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

section Lower

variable {rhs : S → List (List (Symbol T S))} {c : S → List (Symbol T S) → ℕ} {w : List T}
  {d : Bound S}

omit [DecidableEq T] [DecidableEq S] in
/-- Cutting `ts`'s leaves off the front of a span. -/
theorem split_yield {t : PTree T S} {ts : List (PTree T S)} {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ w.length) (hy : t.yield ++ PTree.yieldAll ts = sub w i (j - i)) :
    i + t.yield.length ≤ j ∧ t.yield = sub w i (i + t.yield.length - i) ∧
      PTree.yieldAll ts = sub w (i + t.yield.length) (j - (i + t.yield.length)) := by
  have hlen : t.yield.length + (PTree.yieldAll ts).length = j - i := by
    rw [← List.length_append, hy, length_sub (by omega)]
  have hm : t.yield.length ≤ j - i := by omega
  rw [sub_split hm] at hy
  have h1 : t.yield.length = (sub w i t.yield.length).length := by
    rw [length_sub (by omega)]
  obtain ⟨ha, hb⟩ := List.append_inj hy h1
  refine ⟨by omega, ?_, ?_⟩
  · rw [show i + t.yield.length - i = t.yield.length by omega]; exact ha
  · rw [show j - (i + t.yield.length) = j - i - t.yield.length by omega]; exact hb

mutual
/-- **A feasible table bounds every tree**: a valid tree for a symbol over a span costs at least the
table's entry. -/
theorem bound_le_cost (hd : Feasible rhs c w d) :
    (t : PTree T S) → t.valid rhs → ∀ i j, i ≤ j → j ≤ w.length → t.yield = sub w i (j - i) →
      symBound w d t.sym i j ≤ ((t.cost c : ℕ) : ℕ∞)
  | .term a, _, i, j, hij, hj, hy => by
    have hl : j - i = 1 := by
      have := congrArg List.length hy
      rw [length_sub (by omega)] at this
      simpa [PTree.yield] using this.symm
    have hi : i < w.length := by omega
    rw [hl, sub_one hi] at hy
    have ha : w[i]? = some a := by
      rw [List.getElem?_eq_getElem hi]
      simp only [PTree.yield, List.cons.injEq, and_true] at hy
      rw [hy]
    simp [PTree.sym, symBound, show j = i + 1 by omega, ha]
  | .node X ts, hv, i, j, hij, hj, hy => by
    simp only [PTree.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have h1 := hd X _ hv.1 i j hij hj
    have h2 := seqBound_le_costAll hd ts hv.2 i j hij hj hy
    simp only [PTree.sym, symBound, PTree.cost, Nat.cast_add]
    exact h1.trans (add_le_add le_rfl h2)
/-- A feasible table bounds every list of trees laid over a span. -/
theorem seqBound_le_costAll (hd : Feasible rhs c w d) :
    (ts : List (PTree T S)) → PTree.validAll rhs ts → ∀ i j, i ≤ j → j ≤ w.length →
      PTree.yieldAll ts = sub w i (j - i) →
      seqBound w d (ts.map PTree.sym) i j ≤ ((PTree.costAll c ts : ℕ) : ℕ∞)
  | [], _, i, j, hij, hj, hy => by
    have : j - i = 0 := by
      have := congrArg List.length hy
      rw [length_sub (by omega)] at this
      simpa [PTree.yieldAll] using this.symm
    simp [seqBound, show i = j by omega]
  | [t], hv, i, j, hij, hj, hy => by
    simp only [PTree.validAll, Bool.and_true] at hv
    simp only [PTree.yieldAll, List.append_nil] at hy
    have := bound_le_cost hd t hv i j hij hj hy
    simpa [seqBound, PTree.costAll] using this
  | t :: t' :: ts, hv, i, j, hij, hj, hy => by
    simp only [PTree.validAll, Bool.and_eq_true] at hv
    obtain ⟨hk, hy1, hy2⟩ := split_yield (ts := t' :: ts) hij hj hy
    have h1 := bound_le_cost hd t hv.1 i (i + t.yield.length) (by omega) (by omega) hy1
    have h2 := seqBound_le_costAll hd (t' :: ts)
      (by simpa [PTree.validAll] using hv.2) (i + t.yield.length) j hk hj hy2
    have hmem : t.yield.length ∈ List.range (j + 1 - i) := List.mem_range.2 (by omega)
    have h3 := foldr_min_le (f := fun m => symBound w d t.sym i (i + m) +
      seqBound w d ((t' :: ts).map PTree.sym) (i + m) j) hmem
    simp only [List.map_cons, seqBound, PTree.costAll, Nat.cast_add] at h3 h2 ⊢
    exact h3.trans (add_le_add h1 h2)
end

/-- **No tree is cheaper than a feasible table says**: a tree of the whole word whose cost is the
table's entry for the start symbol is a cheapest tree. -/
theorem cost_le_of_feasible (hd : Feasible rhs c w d) {s₀ : S} {k : ℕ}
    (hk : d s₀ 0 w.length = k) {t' : PTree T S} (hv : t'.valid rhs)
    (hs : t'.sym = .nonterminal s₀) (hy : t'.yield = w) : k ≤ t'.cost c := by
  have h := bound_le_cost hd t' hv 0 w.length (Nat.zero_le _) le_rfl (by simp [sub, hy])
  rw [hs] at h
  simp only [symBound, hk] at h
  exact_mod_cast h

end Lower

/-- The feasibility check, over the symbols `syms`. -/
def feasible (rhs : S → List (List (Symbol T S))) (syms : List S)
    (c : S → List (Symbol T S) → ℕ) (w : List T) (d : Bound S) : Bool :=
  syms.all fun X => (rhs X).all fun o => (List.range (w.length + 1)).all fun j =>
    (List.range (j + 1)).all fun i => decide (d X i j ≤ c X o + seqBound w d o i j)

omit [DecidableEq S] in
theorem feasible_sound {rhs : S → List (List (Symbol T S))} {syms : List S}
    (hsyms : ∀ X, X ∈ syms) {c : S → List (Symbol T S) → ℕ} {w : List T} {d : Bound S}
    (h : feasible rhs syms c w d = true) : Feasible rhs c w d := by
  intro X o ho i j hij hj
  simp only [feasible, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h X (hsyms X) o ho j (by omega) i (by omega)

/-- The costs of a Viterbi chart, read as a bound table. -/
def tableOf (idx : Index T S) (cells : Array (Array (VCell T S))) : Bound S := fun X i j =>
  match ((cells.getD i #[]).getD j #[]).getD (idx.code X) none with
  | some (_, k, _) => (k : ℕ∞)
  | none => ⊤

/-- **The cheapest tree, certified**: the Viterbi chart's tree for `s₀` over `w`, returned only if
it is a valid tree of `w`, its cost is the chart's, and the chart's costs pass the feasibility
check. -/
def bestCertified (rhs : S → List (List (Symbol T S))) (idx : Index T S) (syms : List S)
    (cost : S → List (Symbol T S) → ℕ) (s₀ : S) (w : List T) : Option (ℕ × PTree T S) :=
  let cells := viterbi rhs idx cost w
  let d := tableOf idx cells
  match ((cells.getD 0 #[]).getD w.length #[]).getD (idx.code s₀) none with
  | some (_, k, t) =>
    if t.sym = .nonterminal s₀ ∧ t.yield = w ∧ t.valid rhs = true ∧ t.cost cost = k ∧
        d s₀ 0 w.length = (k : ℕ∞) ∧ feasible rhs syms cost w d = true then some (k, t)
    else none
  | none => none

/-- **`bestCertified` returns a cheapest tree**: a valid tree of `w` from `s₀`, of the cost given,
and no valid tree of `w` from `s₀` costs less. -/
theorem bestCertified_optimal {rhs : S → List (List (Symbol T S))} {idx : Index T S}
    {syms : List S} (hsyms : ∀ X, X ∈ syms) {cost : S → List (Symbol T S) → ℕ} {s₀ : S}
    {w : List T} {k : ℕ} {t : PTree T S}
    (h : bestCertified rhs idx syms cost s₀ w = some (k, t)) :
    (t.sym = .nonterminal s₀ ∧ t.yield = w ∧ t.valid rhs = true ∧ t.cost cost = k) ∧
      ∀ t' : PTree T S, t'.valid rhs = true → t'.sym = .nonterminal s₀ → t'.yield = w →
        t.cost cost ≤ t'.cost cost := by
  unfold bestCertified at h
  simp only at h
  generalize Array.getD _ (idx.code s₀) none = e at h
  rcases e with _ | ⟨X, k', t₀⟩
  · cases h
  · simp only at h
    split_ifs at h with hc
    cases h
    obtain ⟨hs, hy, hv, hk, hd, hf⟩ := hc
    refine ⟨⟨hs, hy, hv, hk⟩, fun t' hv' hs' hy' => ?_⟩
    rw [hk]
    exact cost_le_of_feasible (feasible_sound hsyms hf) hd hv' hs' hy'

end GrammarTree
