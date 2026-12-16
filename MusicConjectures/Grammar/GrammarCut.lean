module

public import MusicConjectures.Grammar.GrammarContext
public import MusicConjectures.Grammar.GrammarOptimal

/-!
# Costs that depend on where a span is cut, certified

The cost of a step in `GrammarWeight.lean` depends on its rule and not on where in the sequence it
falls. Here a step that lays `X → o` over the span `(i, j)` also pays `pen i j k` at each place `k`
where it cuts the span between two symbols of `o`. The numbers `pen i j k` are free, so they can
carry what the grammar does not see: for a chord sequence, how strong the beat is on which the
chord number `k` starts, against the other places where the span could be cut.

* `PTree.cutCost pen i t`: what a tree whose first leaf is at place `i` pays for its cuts.
* `bestCut`: the Viterbi chart with cuts, its answer returned only if it passes a check, as
  `bestCertified` in `GrammarOptimal.lean` (bound tables, with the cuts added: `seqBoundCut`,
  `FeasibleCut`).
* `bestCut_optimal`: **the tree returned is a cheapest one**: no valid tree of the word has a
  smaller cost, rules and cuts together.
* `ccost_add_erase_le`: the cuts go together with costs that depend on the rule above
  (`GrammarContext.lean`), since taking the contexts out of a tree does not move its cuts
  (`cutCost_erase`).
-/

@[expose] public section

namespace GrammarTree

variable {T S C : Type}

namespace PTree

variable (pen : ℕ → ℕ → ℕ → ℕ)

mutual
/-- What a tree pays for its cuts, its first leaf at place `i`. -/
def cutCost : ℕ → PTree T S → ℕ
  | _, term _ => 0
  | i, node _ ts => cutCostAll i (i + (yieldAll ts).length) i ts
/-- What a list of trees laid from place `p` pays, as part of a step over the span `(i, j)`: the
cuts inside each tree, and one cut of the span between each tree and the next. -/
def cutCostAll (i j : ℕ) : ℕ → List (PTree T S) → ℕ
  | _, [] => 0
  | p, t :: ts => cutCost p t + (if ts.isEmpty then 0 else pen i j (p + t.yield.length)) +
      cutCostAll i j (p + t.yield.length) ts
end

mutual
theorem yield_erase : ∀ t : PTree T (S × C), (erase t).yield = t.yield
  | term _ => rfl
  | node p ts => by simp [erase, yield, yieldAll_eraseAll ts]
theorem yieldAll_eraseAll : ∀ ts : List (PTree T (S × C)), yieldAll (eraseAll ts) = yieldAll ts
  | [] => rfl
  | t :: ts => by simp [eraseAll, yieldAll, yield_erase t, yieldAll_eraseAll ts]
end

mutual
/-- Taking the contexts out of a tree does not change what it pays for its cuts. -/
theorem cutCost_erase : ∀ (i : ℕ) (t : PTree T (S × C)),
    cutCost pen i (erase t) = cutCost pen i t
  | _, term _ => rfl
  | i, node p ts => by
    simp only [erase, cutCost, yieldAll_eraseAll, cutCostAll_eraseAll i _ i ts]
theorem cutCostAll_eraseAll (i j : ℕ) : ∀ (p : ℕ) (ts : List (PTree T (S × C))),
    cutCostAll pen i j p (eraseAll ts) = cutCostAll pen i j p ts
  | _, [] => rfl
  | p, t :: ts => by
    have h : (eraseAll ts).isEmpty = ts.isEmpty := by cases ts <;> rfl
    simp only [eraseAll, cutCostAll, yield_erase, cutCost_erase p t, h,
      cutCostAll_eraseAll i j _ ts]
end

end PTree

variable [DecidableEq T] [DecidableEq S]

/-- The bound of a right side laid over `(i, j)` as part of a step over `(a, b)`: the cheapest way
to cut the span among its symbols, each cut paid. Where the first symbol is impossible the rest is
not looked at: most places are so, and the check below is run on real tunes. -/
def seqBoundCut (pen : ℕ → ℕ → ℕ → ℕ) (w : List T) (d : Bound S) (a b : ℕ) :
    List (Symbol T S) → ℕ → ℕ → ℕ∞
  | [], i, j => if i = j then 0 else ⊤
  | [x], i, j => symBound w d x i j
  | x :: y :: ys, i, j =>
    (List.range (j + 1 - i)).foldr (fun m acc =>
      min (if symBound w d x i (i + m) = ⊤ then ⊤ else symBound w d x i (i + m) +
        (pen a b (i + m) : ℕ∞) + seqBoundCut pen w d a b (y :: ys) (i + m) j) acc) ⊤

/-- A table is **feasible** for costs with cuts when no rule beats it. -/
def FeasibleCut (pen : ℕ → ℕ → ℕ → ℕ) (rhs : S → List (List (Symbol T S)))
    (c : S → List (Symbol T S) → ℕ) (w : List T) (d : Bound S) : Prop :=
  ∀ X o, o ∈ rhs X → ∀ i j, i ≤ j → j ≤ w.length →
    d X i j ≤ c X o + seqBoundCut pen w d i j o i j

section Lower

variable {pen : ℕ → ℕ → ℕ → ℕ} {rhs : S → List (List (Symbol T S))}
  {c : S → List (Symbol T S) → ℕ} {w : List T} {d : Bound S}

mutual
/-- **A feasible table bounds every tree**, rules and cuts together. -/
theorem bound_le_cost_cut (hd : FeasibleCut pen rhs c w d) :
    (t : PTree T S) → t.valid rhs → ∀ i j, i ≤ j → j ≤ w.length → t.yield = sub w i (j - i) →
      symBound w d t.sym i j ≤ ((t.cost c + t.cutCost pen i : ℕ) : ℕ∞)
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
    have hlen : i + (PTree.yieldAll ts).length = j := by
      have := congrArg List.length hy
      rw [length_sub (by omega)] at this
      simp only [PTree.yield] at this
      omega
    have h1 := hd X _ hv.1 i j hij hj
    have h2 := seqBoundCut_le_costAll hd i j ts hv.2 i j hij hj hy
    simp only [PTree.sym, symBound, PTree.cost, PTree.cutCost, hlen]
    rw [Nat.add_assoc, Nat.cast_add]
    exact h1.trans (add_le_add le_rfl h2)
/-- A feasible table bounds every list of trees laid over a span, as part of a step over
`(a, b)`. -/
theorem seqBoundCut_le_costAll (hd : FeasibleCut pen rhs c w d) (a b : ℕ) :
    (ts : List (PTree T S)) → PTree.validAll rhs ts → ∀ i j, i ≤ j → j ≤ w.length →
      PTree.yieldAll ts = sub w i (j - i) →
      seqBoundCut pen w d a b (ts.map PTree.sym) i j ≤
        ((PTree.costAll c ts + PTree.cutCostAll pen a b i ts : ℕ) : ℕ∞)
  | [], _, i, j, hij, hj, hy => by
    have : j - i = 0 := by
      have := congrArg List.length hy
      rw [length_sub (by omega)] at this
      simpa [PTree.yieldAll] using this.symm
    simp [seqBoundCut, show i = j by omega]
  | [t], hv, i, j, hij, hj, hy => by
    simp only [PTree.validAll, Bool.and_true] at hv
    simp only [PTree.yieldAll, List.append_nil] at hy
    have := bound_le_cost_cut hd t hv i j hij hj hy
    simpa [seqBoundCut, PTree.costAll, PTree.cutCostAll] using this
  | t :: t' :: ts, hv, i, j, hij, hj, hy => by
    simp only [PTree.validAll, Bool.and_eq_true] at hv
    obtain ⟨hk, hy1, hy2⟩ := split_yield (ts := t' :: ts) hij hj hy
    have h1 := bound_le_cost_cut hd t hv.1 i (i + t.yield.length) (by omega) (by omega) hy1
    have h2 := seqBoundCut_le_costAll hd a b (t' :: ts)
      (by simpa [PTree.validAll] using hv.2) (i + t.yield.length) j hk hj hy2
    have hmem : t.yield.length ∈ List.range (j + 1 - i) := List.mem_range.2 (by omega)
    have h3 := foldr_min_le (f := fun m => if symBound w d t.sym i (i + m) = ⊤ then ⊤ else
      symBound w d t.sym i (i + m) + (pen a b (i + m) : ℕ∞) +
        seqBoundCut pen w d a b ((t' :: ts).map PTree.sym) (i + m) j) hmem
    rw [ite_eq_right (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)] at h3
    refine h3.trans ((add_le_add (add_le_add h1 le_rfl) h2).trans (le_of_eq ?_))
    have e1 : PTree.costAll c (t :: t' :: ts) = t.cost c + PTree.costAll c (t' :: ts) := rfl
    have e2 : PTree.cutCostAll pen a b i (t :: t' :: ts) = t.cutCost pen i +
        pen a b (i + t.yield.length) +
        PTree.cutCostAll pen a b (i + t.yield.length) (t' :: ts) := rfl
    rw [e1, e2, ← Nat.cast_add, ← Nat.cast_add]
    congr 1
    omega
end

end Lower

/-- A list of symbols with the right sides they all have: `groups` **covers** `rhs` when each symbol
is in a group that holds its right sides. In a grammar with contexts a symbol has the same right
sides in every context, and the check below then does their common part once. -/
def Covers (rhs : S → List (List (Symbol T S))) (groups : List (List S × List (List (Symbol T S)))) :
    Prop :=
  ∀ X, ∃ p ∈ groups, X ∈ p.1 ∧ ∀ o ∈ rhs X, o ∈ p.2

omit [DecidableEq T] [DecidableEq S] in
/-- One group per symbol. -/
theorem covers_map {rhs : S → List (List (Symbol T S))} {syms : List S} (h : ∀ X, X ∈ syms) :
    Covers rhs (syms.map fun X => ([X], rhs X)) := fun X =>
  ⟨_, List.mem_map.2 ⟨X, h X, rfl⟩, List.mem_singleton.2 rfl, fun _ ho => ho⟩

/-- The feasibility check for costs with cuts, group by group. The cost of a rule is computed once,
before the loop over the spans, and a right side that cannot be laid over a span asks nothing. -/
def feasibleCut (pen : ℕ → ℕ → ℕ → ℕ) (groups : List (List S × List (List (Symbol T S))))
    (c : S → List (Symbol T S) → ℕ) (w : List T) (d : Bound S) : Bool :=
  groups.all fun p => p.2.all fun o =>
    let ks := p.1.map fun X => (X, c X o)
    (List.range (w.length + 1)).all fun j => (List.range (j + 1)).all fun i =>
      let b := seqBoundCut pen w d i j o i j
      if b = ⊤ then true else ks.all fun q => decide (d q.1 i j ≤ q.2 + b)

omit [DecidableEq S] in
theorem feasibleCut_sound {pen : ℕ → ℕ → ℕ → ℕ} {rhs : S → List (List (Symbol T S))}
    {groups : List (List S × List (List (Symbol T S)))} (hg : Covers rhs groups)
    {c : S → List (Symbol T S) → ℕ} {w : List T} {d : Bound S}
    (h : feasibleCut pen groups c w d = true) : FeasibleCut pen rhs c w d := by
  intro X o ho i j hij hj
  obtain ⟨p, hp, hX, hos⟩ := hg X
  simp only [feasibleCut, List.all_eq_true, List.mem_range] at h
  have h1 := h p hp o (hos o ho) j (by omega) i (by omega)
  by_cases hb : seqBoundCut pen w d i j o i j = ⊤
  · rw [hb, add_top]; exact le_top
  · simp only [hb, reduceIte, List.all_eq_true, decide_eq_true_eq] at h1
    exact h1 (X, c X o) (List.mem_map.2 ⟨X, hX, rfl⟩)

/-- **The cheapest tree under costs with cuts, certified**: the Viterbi chart's tree for `s₀` over
`w`, returned only if it is a valid tree of `w`, its cost is the chart's, and the chart's costs
pass the feasibility check. -/
def bestCut (pen : ℕ → ℕ → ℕ → ℕ) (rhs : S → List (List (Symbol T S))) (idx : Index T S)
    (groups : List (List S × List (List (Symbol T S)))) (cost : S → List (Symbol T S) → ℕ)
    (s₀ : S) (w : List T) :
    Option (ℕ × PTree T S) :=
  let cells := viterbi rhs idx cost w (pen := pen)
  let d := tableOf idx cells
  match ((cells.getD 0 #[]).getD w.length #[]).getD (idx.code s₀) none with
  | some (_, k, t) =>
    if t.sym = .nonterminal s₀ ∧ t.yield = w ∧ t.valid rhs = true ∧
        t.cost cost + t.cutCost pen 0 = k ∧ d s₀ 0 w.length = (k : ℕ∞) ∧
        feasibleCut pen groups cost w d = true then some (k, t)
    else none
  | none => none

/-- **`bestCut` returns a cheapest tree**: a valid tree of `w` from `s₀`, of the cost given, rules
and cuts together, and no valid tree of `w` from `s₀` costs less. -/
theorem bestCut_optimal {pen : ℕ → ℕ → ℕ → ℕ} {rhs : S → List (List (Symbol T S))}
    {idx : Index T S} {groups : List (List S × List (List (Symbol T S)))} (hg : Covers rhs groups)
    {cost : S → List (Symbol T S) → ℕ} {s₀ : S} {w : List T} {k : ℕ} {t : PTree T S}
    (h : bestCut pen rhs idx groups cost s₀ w = some (k, t)) :
    (t.sym = .nonterminal s₀ ∧ t.yield = w ∧ t.valid rhs = true ∧
        t.cost cost + t.cutCost pen 0 = k) ∧
      ∀ t' : PTree T S, t'.valid rhs = true → t'.sym = .nonterminal s₀ → t'.yield = w →
        t.cost cost + t.cutCost pen 0 ≤ t'.cost cost + t'.cutCost pen 0 := by
  unfold bestCut at h
  simp only at h
  generalize Array.getD _ (idx.code s₀) none = e at h
  rcases e with _ | ⟨X, k', t₀⟩
  · cases h
  · simp only at h
    split_ifs at h with hc
    cases h
    obtain ⟨hs, hy, hv, hk, hd, hf⟩ := hc
    refine ⟨⟨hs, hy, hv, hk⟩, fun t' hv' hs' hy' => ?_⟩
    have hb := bound_le_cost_cut (feasibleCut_sound hg hf) t' hv' 0 w.length (Nat.zero_le _)
      le_rfl (by simp [sub, hy'])
    rw [hs'] at hb
    simp only [symBound, hd] at hb
    rw [hk]
    exact_mod_cast hb

/-- **Costs that depend on the rule above, with a further cost `F` of the tree**: as
`PTree.ccost_erase_le`, for any cost `F` that does not look at the contexts. If `t` is cheapest
among the trees of the grammar with contexts for `X` in context `c` and its leaves, then `t` with
its contexts taken out is cheapest among the trees of the grammar for `X` and those leaves. -/
theorem PTree.ccost_add_erase_le [DecidableEq C] (ch : S → List (Symbol T S) → ℕ → C)
    (rhs : S → List (List (Symbol T S))) (cc : C → S → List (Symbol T S) → ℕ)
    (F : PTree T S → ℕ) {X : S} {c : C} {t : PTree T (S × C)}
    (hv : t.valid (rhsC ch rhs) = true) (hs : t.sym = .nonterminal (X, c))
    (hmin : ∀ u : PTree T (S × C), u.valid (rhsC ch rhs) = true → u.sym = .nonterminal (X, c) →
      u.yield = t.yield → t.cost (costC cc) + F t.erase ≤ u.cost (costC cc) + F u.erase) :
    (t.erase.valid rhs = true ∧ t.erase.sym = .nonterminal X ∧ t.erase.yield = t.yield ∧
        t.erase.ccost ch cc c = t.cost (costC cc)) ∧
      ∀ u : PTree T S, u.valid rhs = true → u.sym = .nonterminal X → u.yield = t.yield →
        t.erase.ccost ch cc c + F t.erase ≤ u.ccost ch cc c + F u := by
  have hl : lift ch c t.erase = t :=
    lift_erase ch rhs t hv c (by intro p hp; rw [hs] at hp; cases hp; rfl)
  have hc : t.erase.ccost ch cc c = t.cost (costC cc) := by rw [← cost_lift, hl]
  refine ⟨⟨valid_erase ch rhs t hv, by rw [sym_erase, hs]; rfl, yield_erase t, hc⟩, ?_⟩
  intro u huv hus huy
  have := hmin _ (valid_lift ch rhs c u huv)
    (by cases u with
      | term a => cases hus
      | node Y us => cases hus; rfl) (by rw [yield_lift, huy])
  rwa [erase_lift, cost_lift, ← hc] at this

end GrammarTree
