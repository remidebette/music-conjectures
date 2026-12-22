module

public import MusicConjectures.Grammar.GrammarTree

/-!
# A complete recogniser: Chomsky normal form and the CYK algorithm

The parser of `GrammarParse.lean` looks for the smallest trees and is not complete. This file
gives a recogniser that is: for any chord sequence it says whether the grammar derives it, and it is
proved right both ways (`recognise_iff`).

It puts a grammar given by its right sides (`GrammarTree.grammarOf`) into Chomsky normal form (every
rule `A → a` or `A → B C`) and runs the Cocke–Younger–Kasami algorithm on it (Kasami 1965,
Younger 1967; Hopcroft, Motwani and Ullman, *Introduction to Automata Theory, Languages, and
Computation*, 3rd ed., Pearson, 2006: the normal form in §7.1.5, CYK in §7.4.4). The table and its
proof follow cslib-frontier's CYK (`CslibFrontier/Algorithms/Lean/CYK/Basic.lean`, Samuel
Schlesinger, 2026). Up to PaperLib v4.36.0 the two could not be imported together (both declared
`ContextFreeGrammar.derives_append_iff`); from v4.37.0 PaperLib's is private and cslib-frontier's
is `Cslib.ForMathlib.ContextFreeGrammar.derives_append_iff`, so they now can.

**The normal form.** A nonterminal of the new grammar is a list of old symbols, standing for their
concatenation (so `[X]` stands for `X`). Its rules (`cnfRules`):

* *one-for-one rules removed*: for each symbol `A` and each `C` that `A` reaches by one-for-one
  rules (`closure`, computed to a fixpoint and proved exact: `mem_closure_iff`), each rule `C → a`
  gives `[A] → a`, and each rule `C → x y …` gives `[A] → [x] [y …]`;
* *long right sides split*: each suffix `x y …` of a right side gives `[x y …] → [x] [y …]`;
* *surface symbols inside right sides*: `[c] → c`.

Rather than read the new rules as a second grammar, the proof reads them against the old trees
(`Seq`: what a list of old symbols derives) and shows that one step of the table matches one rule
(`seq_iff_step`). The grammar must have no empty right side (Rohrmeier's have none).
-/

@[expose] public section

namespace GrammarTree

open PTree

variable {T S : Type} [DecidableEq T] [DecidableEq S]
variable (rhs : S → List (List (Symbol T S)))

/-! ## The symbols a symbol reaches by one-for-one rules -/

/-- The symbol `B` of a right side `[B]`. -/
def unitTarget : List (Symbol T S) → Option S
  | [.nonterminal B] => some B
  | _ => none

omit [DecidableEq T] [DecidableEq S] in
theorem unitTarget_eq_some {o : List (Symbol T S)} {B : S} :
    unitTarget o = some B ↔ o = [.nonterminal B] := by
  match o with
  | [] => simp [unitTarget]
  | [.nonterminal C] => simp [unitTarget]
  | [.terminal _] => simp [unitTarget]
  | _ :: _ :: _ => simp [unitTarget]

/-- The symbols a symbol can be rewritten as, one for one. -/
def succs (X : S) : List S := (rhs X).filterMap unitTarget

omit [DecidableEq T] [DecidableEq S] in
theorem mem_succs {X Y : S} : Y ∈ succs rhs X ↔ [.nonterminal Y] ∈ rhs X := by
  simp [succs, unitTarget_eq_some]

/-- One step of the closure. -/
def stepL (F : List S) : List S := (F ++ F.flatMap (succs rhs)).dedup

/-- Add one-for-one successors until nothing changes or the fuel runs out. -/
def grow : ℕ → List S → List S
  | 0, F => F
  | k + 1, F => if stepL rhs F ⊆ F then F else grow k (stepL rhs F)

/-- The symbols `A` reaches by one-for-one rules, given a list `syms` of all symbols. -/
def closure (syms : List S) (A : S) : List S := grow rhs syms.length [A]

/-- `A` reaches `B` by one-for-one rules. -/
def Reach (A B : S) : Prop := Relation.ReflTransGen (fun X Y => [.nonterminal Y] ∈ rhs X) A B

variable {rhs}

omit [DecidableEq T] in
theorem mem_stepL {F : List S} {x : S} :
    x ∈ stepL rhs F ↔ x ∈ F ∨ ∃ y ∈ F, [.nonterminal x] ∈ rhs y := by
  simp [stepL, List.mem_dedup, mem_succs]

omit [DecidableEq T] in
theorem subset_grow : ∀ (k : ℕ) (F : List S), F ⊆ grow rhs k F
  | 0, _ => fun _ h => h
  | k + 1, F => by
    unfold grow
    split_ifs
    · exact fun _ h => h
    · exact fun x hx => subset_grow k _ (mem_stepL.2 (Or.inl hx))

omit [DecidableEq T] in
theorem reach_of_mem_grow {A : S} : ∀ (k : ℕ) (F : List S), (∀ x ∈ F, Reach rhs A x) →
    ∀ x ∈ grow rhs k F, Reach rhs A x
  | 0, _, h => h
  | k + 1, F, h => by
    unfold grow
    split_ifs
    · exact h
    · refine reach_of_mem_grow k _ fun x hx => ?_
      rcases mem_stepL.1 hx with hx | ⟨y, hy, hxy⟩
      · exact h x hx
      · exact (h y hy).tail hxy

omit [DecidableEq T] in
theorem closed_grow {syms : List S} (hsyms : ∀ X, X ∈ syms) : ∀ (k : ℕ) (F : List S),
    F.Nodup → syms.length < k + F.length →
    ∀ x ∈ grow rhs k F, ∀ y, [.nonterminal y] ∈ rhs x → y ∈ grow rhs k F
  | 0, F, hF, hk => by
    have := (hF.subperm fun x _ => hsyms x).length_le
    simp at hk; omega
  | k + 1, F, hF, hk => by
    unfold grow
    split_ifs with hsub
    · exact fun x hx y hy => hsub (mem_stepL.2 (Or.inr ⟨x, hx, hy⟩))
    · have hnd : (stepL rhs F).Nodup := List.nodup_dedup _
      have hsp : F.Subperm (stepL rhs F) := hF.subperm fun x hx => mem_stepL.2 (Or.inl hx)
      have hlen : F.length < (stepL rhs F).length := by
        by_contra hle
        exact hsub ((hsp.perm_of_length_le (by omega)).symm.subset)
      exact closed_grow hsyms k _ hnd (by omega)

omit [DecidableEq T] in
/-- **The closure is exact**: `closure syms A` lists the symbols `A` reaches. -/
theorem mem_closure_iff {syms : List S} (hsyms : ∀ X, X ∈ syms) {A B : S} :
    B ∈ closure rhs syms A ↔ Reach rhs A B := by
  constructor
  · exact reach_of_mem_grow _ _ (fun x hx => by
      rw [List.mem_singleton.1 hx]; exact Relation.ReflTransGen.refl) B
  · intro h
    induction h with
    | refl => exact subset_grow _ _ (List.mem_singleton_self A)
    | tail _ hyz ih =>
      exact closed_grow hsyms _ [A] (List.nodup_singleton A) (by simp) _ ih _ hyz

/-! ## The rules in Chomsky normal form -/

/-- A rule `A → a` or `A → B C`. -/
inductive Rule (T N : Type)
  | leaf (A : N) (a : T)
  | node (A B C : N)
  deriving DecidableEq

/-- The nonterminals of the normal form: lists of old symbols. -/
abbrev NT (T S : Type) := List (Symbol T S)

variable (rhs)

/-- The rules `[A] → …` that a right side `o` of a symbol reached from `A` gives. -/
def lhsRules (A : S) : List (Symbol T S) → List (Rule T (NT T S))
  | [.terminal a] => [.leaf [.nonterminal A] a]
  | x :: y :: rest => [.node [.nonterminal A] [x] (y :: rest)]
  | _ => []

/-- The rule splitting a suffix of a right side. -/
def splitRule : List (Symbol T S) → List (Rule T (NT T S))
  | x :: y :: rest => [.node (x :: y :: rest) [x] (y :: rest)]
  | _ => []

/-- The rule `[c] → c` for a surface symbol. -/
def termRule : Symbol T S → Option (Rule T (NT T S))
  | .terminal c => some (.leaf [.terminal c] c)
  | .nonterminal _ => none

/-- The rules splitting a right side `o`: `[x y …] → [x] [y …]` for its suffixes, `[c] → c` for
its surface symbols. -/
def splitRules (o : List (Symbol T S)) : List (Rule T (NT T S)) :=
  o.tails.flatMap splitRule ++ o.filterMap termRule

/-- **The rules of the grammar in Chomsky normal form**, given a list `syms` of all symbols. -/
def cnfRules (syms : List S) : List (Rule T (NT T S)) :=
  (syms.flatMap fun A => (closure rhs syms A).flatMap fun C => (rhs C).flatMap (lhsRules A))
    ++ syms.flatMap fun X => (rhs X).flatMap splitRules

variable {rhs}

omit [DecidableEq T] [DecidableEq S] in
theorem mem_lhsRules {A : S} {o : List (Symbol T S)} {r} : r ∈ lhsRules A o ↔
    (∃ a, o = [.terminal a] ∧ r = .leaf [.nonterminal A] a) ∨
    (∃ x y rest, o = x :: y :: rest ∧ r = .node [.nonterminal A] [x] (y :: rest)) := by
  match o with
  | [] => simp [lhsRules]
  | [.terminal a] => simp [lhsRules, eq_comm]
  | [.nonterminal _] => simp [lhsRules]
  | x :: y :: rest => simp [lhsRules]

omit [DecidableEq T] [DecidableEq S] in
theorem mem_splitRules {o : List (Symbol T S)} {r} : r ∈ splitRules o ↔
    (∃ x y rest, (x :: y :: rest) <:+ o ∧ r = .node (x :: y :: rest) [x] (y :: rest)) ∨
    (∃ c, .terminal c ∈ o ∧ r = .leaf [.terminal c] c) := by
  simp only [splitRules, List.mem_append, List.mem_flatMap, List.mem_tails, List.mem_filterMap]
  apply or_congr
  · constructor
    · rintro ⟨l, hl, hr⟩
      match l, hr with
      | x :: y :: rest, hr => simp [splitRule] at hr; exact ⟨x, y, rest, hl, hr⟩
    · rintro ⟨x, y, rest, hl, rfl⟩
      exact ⟨_, hl, by simp [splitRule]⟩
  · constructor
    · rintro ⟨x, hx, hr⟩
      match x, hr with
      | .terminal c, hr => simp [termRule] at hr; exact ⟨c, hx, hr.symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, hc, rfl⟩

variable {syms : List S}

omit [DecidableEq T] in
theorem mem_cnfRules {r} : r ∈ cnfRules rhs syms ↔
    (∃ A ∈ syms, ∃ C ∈ closure rhs syms A, ∃ o ∈ rhs C, r ∈ lhsRules A o) ∨
    (∃ X ∈ syms, ∃ o ∈ rhs X, r ∈ splitRules o) := by
  simp [cnfRules, List.mem_flatMap]

/-! ## What a list of old symbols derives -/

/-- What a list of old symbols derives: the leaves of a list of valid trees, one for each. -/
def Seq (rhs : S → List (List (Symbol T S))) (l : List (Symbol T S)) (w : List T) : Prop :=
  ∃ ts : List (PTree T S), validAll rhs ts = true ∧ ts.map sym = l ∧ yieldAll ts = w

/-- The lists of old symbols the normal form speaks of. -/
def Relevant (rhs : S → List (List (Symbol T S))) (syms : List S) (l : List (Symbol T S)) :
    Prop :=
  (∃ A, l = [.nonterminal A]) ∨
  (∃ c, l = [.terminal c] ∧ ∃ X ∈ syms, ∃ o ∈ rhs X, .terminal c ∈ o) ∨
  (∃ x y rest, l = x :: y :: rest ∧ ∃ X ∈ syms, ∃ o ∈ rhs X, (x :: y :: rest) <:+ o)

/-- One step of the table: a rule `l → a`, or a rule `l → B C` with `B` and `C` deriving the two
parts of the word. -/
def Step (rhs : S → List (List (Symbol T S))) (syms : List S) (l : List (Symbol T S))
    (w : List T) : Prop :=
  (∃ a, w = [a] ∧ .leaf l a ∈ cnfRules rhs syms) ∨
  ∃ B C u v, .node l B C ∈ cnfRules rhs syms ∧ u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
    Seq rhs B u ∧ Seq rhs C v

theorem seq_singleton {x : Symbol T S} {w : List T} :
    Seq rhs [x] w ↔ ∃ t : PTree T S, t.sym = x ∧ t.yield = w ∧ t.valid rhs = true := by
  constructor
  · rintro ⟨_ | ⟨t, _ | ⟨_, _⟩⟩, hv, hs, hy⟩
    · simp at hs
    · simp [validAll, yieldAll] at hv hs hy; exact ⟨t, hs, hy, hv⟩
    · simp at hs
  · rintro ⟨t, hs, hy, hv⟩
    exact ⟨[t], by simp [validAll, hv], by simp [hs], by simp [yieldAll, hy]⟩

theorem seq_cons {x : Symbol T S} {l : List (Symbol T S)} {u v : List T}
    (hx : Seq rhs [x] u) (hl : Seq rhs l v) : Seq rhs (x :: l) (u ++ v) := by
  obtain ⟨t, hs, hy, hv⟩ := seq_singleton.1 hx
  obtain ⟨ts, hv', hs', hy'⟩ := hl
  exact ⟨t :: ts, by simp [validAll, hv, hv'], by simp [hs, hs'], by simp [yieldAll, hy, hy']⟩

/-- A tree of a symbol reached from `A` gives a tree of `A`. -/
theorem lift {A B : S} (h : Reach rhs A B) {t : PTree T S} (ht : t.sym = .nonterminal B)
    (hv : t.valid rhs = true) :
    ∃ t' : PTree T S, t'.sym = .nonterminal A ∧ t'.yield = t.yield ∧ t'.valid rhs = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨t, ht, rfl, hv⟩
  | @head X Y hXY _ ih =>
    obtain ⟨t', h1, h2, h3⟩ := ih
    refine ⟨.node X [t'], rfl, by simp [yield, yieldAll, h2], ?_⟩
    simp [valid, validAll, h1, h3, hXY]

omit [DecidableEq T] [DecidableEq S] in
theorem size_lt_node (X : S) (t : PTree T S) (ts : List (PTree T S)) :
    t.size < (PTree.node X (t :: ts)).size := by
  simp only [size, sizeAll]; omega

/-- With no empty right side, a valid tree has leaves. -/
theorem yield_ne_nil (hne : ∀ X, [] ∉ rhs X) :
    ∀ (n : ℕ) (t : PTree T S), t.size ≤ n → t.valid rhs = true → t.yield ≠ []
  | _, .term _, _, _ => by simp [yield]
  | n, .node X [], _, hv => by simp [valid] at hv; exact (hne X hv.1).elim
  | n + 1, .node X (t :: ts), hn, hv => by
    simp only [valid, validAll, Bool.and_eq_true] at hv
    have := yield_ne_nil hne n t (by have := size_lt_node X t ts; omega) hv.2.1
    simp [yield, yieldAll, this]
  | 0, .node X (t :: ts), hn, _ => by have := size_lt_node X t ts; omega

/-! ## The rules match the trees -/

section Rules

variable (hsyms : ∀ X, X ∈ syms)
include hsyms

/-- **A step of the table is a tree**. -/
theorem seq_of_step {l : List (Symbol T S)} {w : List T} (h : Step rhs syms l w) :
    Seq rhs l w := by
  rcases h with ⟨a, rfl, ha⟩ | ⟨B, C, u, v, hr, -, -, rfl, hB, hC⟩
  · rcases mem_cnfRules.1 ha with ⟨A, -, D, hD, o, ho, hr⟩ | ⟨X, -, o, ho, hr⟩
    · rcases mem_lhsRules.1 hr with ⟨a', rfl, heq⟩ | ⟨x, y, rest, -, heq⟩
      · cases heq
        obtain ⟨t', h1, h2, h3⟩ := lift ((mem_closure_iff hsyms).1 hD)
          (t := .node D [.term a]) rfl (by simp [valid, validAll, sym, ho])
        exact seq_singleton.2 ⟨t', h1, by simpa [yield, yieldAll] using h2, h3⟩
      · cases heq
    · rcases mem_splitRules.1 hr with ⟨x, y, rest, -, heq⟩ | ⟨c, -, heq⟩
      · cases heq
      · cases heq
        exact seq_singleton.2 ⟨.term a, rfl, rfl, rfl⟩
  · rcases mem_cnfRules.1 hr with ⟨A, -, D, hD, o, ho, hr⟩ | ⟨X, -, o, ho, hr⟩
    · rcases mem_lhsRules.1 hr with ⟨a', -, heq⟩ | ⟨x, y, rest, rfl, heq⟩
      · cases heq
      · cases heq
        obtain ⟨ts, hv, hs, hy⟩ := seq_cons hB hC
        obtain ⟨t', h1, h2, h3⟩ := lift ((mem_closure_iff hsyms).1 hD)
          (t := .node D ts) rfl (by simp [valid, hv, hs, ho])
        exact seq_singleton.2 ⟨t', h1, by simpa [yield, hy] using h2, h3⟩
    · rcases mem_splitRules.1 hr with ⟨x, y, rest, -, heq⟩ | ⟨c, -, heq⟩
      · cases heq
        exact seq_cons hB hC
      · cases heq

omit [DecidableEq T] [DecidableEq S] in
theorem relevant_singleton {x : Symbol T S} {X : S} {o : List (Symbol T S)} (ho : o ∈ rhs X)
    (hx : x ∈ o) : Relevant rhs syms [x] := by
  cases x with
  | nonterminal A => exact Or.inl ⟨A, rfl⟩
  | terminal c => exact Or.inr (Or.inl ⟨c, rfl, X, hsyms X, o, ho, hx⟩)

omit [DecidableEq T] [DecidableEq S] in
theorem relevant_suffix {l : List (Symbol T S)} {X : S} {o : List (Symbol T S)} (ho : o ∈ rhs X)
    (hl : l <:+ o) (hne : l ≠ []) : Relevant rhs syms l := by
  match l, hne with
  | [x], _ => exact relevant_singleton hsyms ho (hl.subset (List.mem_singleton_self x))
  | x :: y :: rest, _ => exact Or.inr (Or.inr ⟨x, y, rest, rfl, X, hsyms X, o, ho, hl⟩)

/-- The left side of a rule is relevant. -/
theorem relevant_of_step {l : List (Symbol T S)} {w : List T} (h : Step rhs syms l w) :
    Relevant rhs syms l := by
  have key : ∀ r ∈ cnfRules rhs syms, ∀ l', (∃ a, r = .leaf l' a) ∨ (∃ B C, r = .node l' B C) →
      Relevant rhs syms l' := by
    intro r hr l' hl'
    rcases mem_cnfRules.1 hr with ⟨A, -, D, -, o, -, hr⟩ | ⟨X, -, o, ho, hr⟩
    · rcases mem_lhsRules.1 hr with ⟨a, -, rfl⟩ | ⟨x, y, rest, -, rfl⟩ <;>
        rcases hl' with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h <;> exact Or.inl ⟨A, rfl⟩
    · rcases mem_splitRules.1 hr with ⟨x, y, rest, hs, rfl⟩ | ⟨c, hc, rfl⟩ <;>
        rcases hl' with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      · exact relevant_suffix hsyms ho hs (by simp)
      · exact relevant_singleton hsyms ho hc
  rcases h with ⟨a, -, ha⟩ | ⟨B, C, -, -, hr, -⟩
  · exact key _ ha l (Or.inl ⟨a, rfl⟩)
  · exact key _ hr l (Or.inr ⟨B, C, rfl⟩)

omit [DecidableEq T] in
/-- The right side of a rule is relevant. -/
theorem relevant_of_node {l B C : List (Symbol T S)} (hr : .node l B C ∈ cnfRules rhs syms) :
    Relevant rhs syms B ∧ Relevant rhs syms C := by
  rcases mem_cnfRules.1 hr with ⟨A, -, D, -, o, ho, hr⟩ | ⟨X, -, o, ho, hr⟩
  · rcases mem_lhsRules.1 hr with ⟨a, -, h⟩ | ⟨x, y, rest, rfl, h⟩
    · cases h
    · cases h
      exact ⟨relevant_singleton hsyms ho (by simp),
        relevant_suffix hsyms ho (List.suffix_cons x _) (by simp)⟩
  · rcases mem_splitRules.1 hr with ⟨x, y, rest, hs, h⟩ | ⟨c, -, h⟩
    · cases h
      exact ⟨relevant_singleton hsyms ho (hs.subset (by simp)),
        relevant_suffix hsyms ho ((List.suffix_cons x _).trans hs) (by simp)⟩
    · cases h

/-- What the rules of `[A]` say about a tree of `A`: a symbol `D` that `A` reaches, rewritten as a
surface symbol or as two symbols or more. -/
def Core (rhs : S → List (List (Symbol T S))) (syms : List S) (A : S) (w : List T) : Prop :=
  ∃ D ∈ closure rhs syms A,
    (∃ a, w = [a] ∧ [.terminal a] ∈ rhs D) ∨
    (∃ x y rest, x :: y :: rest ∈ rhs D ∧ ∃ u v, u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
      Seq rhs [x] u ∧ Seq rhs (y :: rest) v)

omit hsyms in
theorem step_of_core {A : S} {w : List T} (hA : A ∈ syms) (h : Core rhs syms A w) :
    Step rhs syms [.nonterminal A] w := by
  obtain ⟨D, hD, ⟨a, rfl, ha⟩ | ⟨x, y, rest, ho, u, v, hu, hv, rfl, hx, hy⟩⟩ := h
  · exact Or.inl ⟨a, rfl, mem_cnfRules.2 (Or.inl ⟨A, hA, D, hD, _, ha, by simp [lhsRules]⟩)⟩
  · exact Or.inr ⟨_, _, u, v, mem_cnfRules.2 (Or.inl ⟨A, hA, D, hD, _, ho, by simp [lhsRules]⟩),
      hu, hv, rfl, hx, hy⟩

theorem core_of_tree (hne : ∀ X, [] ∉ rhs X) :
    ∀ (n : ℕ) (t : PTree T S) (A : S), t.size ≤ n → t.sym = .nonterminal A →
      t.valid rhs = true → Core rhs syms A t.yield
  | _, .term _, _, _, hs, _ => by simp [sym] at hs
  | n, .node X ts, A, hn, hs, hv => by
    simp only [sym, Symbol.nonterminal.injEq] at hs
    subst hs
    have hX : X ∈ closure rhs syms X := (mem_closure_iff hsyms).2 .refl
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hr, hva⟩ := hv
    match ts, hr, hva, n, hn with
    | [], hr, _, _, _ => exact (hne X hr).elim
    | [.term a], hr, _, _, _ => exact ⟨X, hX, Or.inl ⟨a, rfl, hr⟩⟩
    | [.node B us], hr, hva, n + 1, hn =>
      simp only [validAll, Bool.and_true] at hva
      obtain ⟨D, hD, hcore⟩ :=
        core_of_tree hne n (.node B us) B (by have := size_lt_node X (.node B us) []; omega)
          rfl hva
      have hBD : Reach rhs B D := (mem_closure_iff hsyms).1 hD
      have hXB : Reach rhs X B := Relation.ReflTransGen.single hr
      exact ⟨D, (mem_closure_iff hsyms).2 (hXB.trans hBD), by
        simpa [yield, yieldAll] using hcore⟩
    | [.node B us], _, _, 0, hn => have := size_lt_node X (.node B us) []; omega
    | t₁ :: t₂ :: rs, hr, hva, _, _ =>
      simp only [validAll, Bool.and_eq_true] at hva
      refine ⟨X, hX, Or.inr ⟨t₁.sym, t₂.sym, rs.map sym, by simpa using hr, t₁.yield,
        yieldAll (t₂ :: rs), yield_ne_nil hne _ t₁ le_rfl hva.1,
        by simp [yieldAll, yield_ne_nil hne _ t₂ le_rfl hva.2.1], by simp [yield, yieldAll],
        seq_singleton.2 ⟨t₁, rfl, rfl, hva.1⟩,
        ⟨t₂ :: rs, by simp [validAll, hva.2.1, hva.2.2], by simp, rfl⟩⟩⟩

/-- **A tree of a relevant list is a step of the table.** -/
theorem step_of_seq (hne : ∀ X, [] ∉ rhs X) {l : List (Symbol T S)} {w : List T}
    (hl : Relevant rhs syms l) (h : Seq rhs l w) : Step rhs syms l w := by
  rcases hl with ⟨A, rfl⟩ | ⟨c, rfl, X, hX, o, ho, hc⟩ | ⟨x, y, rest, rfl, X, hX, o, ho, hs⟩
  · obtain ⟨t, hs, rfl, hv⟩ := seq_singleton.1 h
    exact step_of_core (hsyms A) (core_of_tree hsyms hne _ t A le_rfl hs hv)
  · obtain ⟨t, hs, rfl, hv⟩ := seq_singleton.1 h
    match t, hs with
    | .term c', hs =>
      simp only [sym, Symbol.terminal.injEq] at hs
      subst hs
      exact Or.inl ⟨c', rfl, mem_cnfRules.2 (Or.inr ⟨X, hX, o, ho,
        mem_splitRules.2 (Or.inr ⟨c', hc, rfl⟩)⟩)⟩
  · obtain ⟨ts, hv, hsym, rfl⟩ := h
    match ts, hsym with
    | t₁ :: t₂ :: rs, hsym =>
      simp only [List.map_cons, List.cons.injEq] at hsym
      obtain ⟨rfl, rfl, rfl⟩ := hsym
      simp only [validAll, Bool.and_eq_true] at hv
      refine Or.inr ⟨[t₁.sym], t₂.sym :: rs.map sym, t₁.yield, yieldAll (t₂ :: rs),
        mem_cnfRules.2 (Or.inr ⟨X, hX, o, ho, mem_splitRules.2 (Or.inl ⟨_, _, _, hs, rfl⟩)⟩),
        yield_ne_nil hne _ t₁ le_rfl hv.1,
        by simp [yieldAll, yield_ne_nil hne _ t₂ le_rfl hv.2.1], by simp [yieldAll],
        seq_singleton.2 ⟨t₁, rfl, rfl, hv.1⟩,
        ⟨t₂ :: rs, by simp [validAll, hv.2.1, hv.2.2], by simp, rfl⟩⟩

omit hsyms in
/-- A table step is exactly a relevant list deriving the word. -/
theorem step_iff (hsyms : ∀ X, X ∈ syms) (hne : ∀ X, [] ∉ rhs X) {l : List (Symbol T S)}
    {w : List T} : Step rhs syms l w ↔ Relevant rhs syms l ∧ Seq rhs l w :=
  ⟨fun h => ⟨relevant_of_step hsyms h, seq_of_step hsyms h⟩,
    fun h => step_of_seq hsyms hne h.1 h.2⟩

end Rules

/-! ## The CYK table -/

/-- A table: the cells filled so far, each with its position `i` and length `l`. -/
abbrev Table (T S : Type) := List ((ℕ × ℕ) × List (NT T S))

/-- The nonterminals found for the `l` symbols from position `i`. -/
def get : Table T S → ℕ → ℕ → List (NT T S)
  | [], _, _ => []
  | ((a, b), c) :: tbl, i, l => if i = a ∧ l = b then c else get tbl i l

/-- The rules `A → B C` grouped by `B`: for each `B`, the pairs `(A, C)`. -/
abbrev NodeIndex (T S : Type) := List (NT T S × List (NT T S × NT T S))

/-- Add `(A, C)` to the group of `B`. -/
def addTo : NodeIndex T S → NT T S → NT T S × NT T S → NodeIndex T S
  | [], B, x => [(B, [x])]
  | (B', xs) :: rest, B, x => if B' = B then (B', x :: xs) :: rest else (B', xs) :: addTo rest B x

/-- The group of `B`. -/
def lookupG : NodeIndex T S → NT T S → List (NT T S × NT T S)
  | [], _ => []
  | (B', xs) :: rest, B => if B' = B then xs else lookupG rest B

/-- The rules `A → B C` of a list, grouped by `B`. -/
def groupNode (rs : List (Rule T (NT T S))) : NodeIndex T S :=
  rs.foldl (fun acc r => match r with
    | .node A B C => addTo acc B (A, C)
    | .leaf .. => acc) []

theorem mem_lookupG_addTo (g : NodeIndex T S) (B B' : NT T S) (x y : NT T S × NT T S) :
    y ∈ lookupG (addTo g B x) B' ↔ y ∈ lookupG g B' ∨ (B = B' ∧ y = x) := by
  induction g with
  | nil => by_cases h : B = B' <;> simp [addTo, lookupG, h]
  | cons p rest ih =>
    obtain ⟨B₀, xs⟩ := p
    by_cases h0 : B₀ = B <;> by_cases h1 : B₀ = B' <;> simp_all [addTo, lookupG] <;> tauto

theorem mem_lookupG_groupNode (rs : List (Rule T (NT T S))) (A B C : NT T S) :
    (A, C) ∈ lookupG (groupNode rs) B ↔ Rule.node A B C ∈ rs := by
  suffices ∀ (l : List (Rule T (NT T S))) (acc : NodeIndex T S),
      (A, C) ∈ lookupG (l.foldl (fun acc r => match r with
        | .node A B C => addTo acc B (A, C)
        | .leaf .. => acc) acc) B ↔ (A, C) ∈ lookupG acc B ∨ Rule.node A B C ∈ l by
    simpa [groupNode, lookupG] using this rs []
  intro l
  induction l with
  | nil => simp
  | cons r l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    cases r with
    | leaf => simp
    | node A' B' C' =>
      simp only [mem_lookupG_addTo, List.mem_cons, Rule.node.injEq, Prod.mk.injEq]
      constructor
      · rintro ((h | ⟨rfl, rfl, rfl⟩) | h) <;> tauto
      · rintro (h | ⟨rfl, rfl, rfl⟩ | h) <;> tauto

section Table

variable (rs : List (Rule T (NT T S))) (idx : NodeIndex T S) (w : List T)

/-- The nonterminals `A` with a rule `A → a`, for `x = some a`. -/
def leafCell (x : Option T) : List (NT T S) :=
  (rs.filterMap fun r => match r with
    | .leaf A b => if x = some b then some A else none
    | .node .. => none).dedup

/-- The nonterminals `A` with a rule `A → B C`, `B` found for the first `k + 1` symbols and `C` for
the remaining `l - k - 1`. -/
def nodeCell (tbl : Table T S) (i l : ℕ) : List (NT T S) :=
  ((List.range (l - 1)).flatMap fun k =>
    let Lc := get tbl (i + k + 1) (l - k - 1)
    (get tbl i (k + 1)).flatMap fun B =>
      (lookupG idx B).filterMap fun p => if p.2 ∈ Lc then some p.1 else none).dedup

/-- The cell of the `l` symbols from position `i`. -/
def cell (tbl : Table T S) (i l : ℕ) : List (NT T S) :=
  if l = 1 then leafCell rs w[i]? else nodeCell idx tbl i l

/-- Overwrite one cell. -/
def setCell (tbl : Table T S) (i l : ℕ) (c : List (NT T S)) : Table T S :=
  ((i, l), c) :: tbl

/-- Fill the cells of length `l`. -/
def level (tbl : Table T S) (l : ℕ) : Table T S :=
  (List.range (w.length + 1 - l)).foldl (fun t i => setCell t i l (cell rs idx w tbl i l)) tbl

/-- The table with the cells of lengths `1, …, L` filled. -/
def table : ℕ → Table T S
  | 0 => []
  | L + 1 => level rs idx w (table L) (L + 1)

variable {rs w}

theorem mem_leafCell {x : Option T} {A : NT T S} :
    A ∈ leafCell rs x ↔ ∃ b, x = some b ∧ .leaf A b ∈ rs := by
  simp only [leafCell, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    match r, h with
    | .leaf A' b, h =>
      by_cases hb : x = some b
      · simp [hb] at h; subst h; exact ⟨b, hb, hr⟩
      · simp [hb] at h
  · rintro ⟨b, hb, hr⟩
    exact ⟨_, hr, by simp [hb]⟩

theorem mem_nodeCell (hidx : ∀ A B C, (A, C) ∈ lookupG idx B ↔ Rule.node A B C ∈ rs)
    {tbl : Table T S} {i l : ℕ} {A : NT T S} :
    A ∈ nodeCell idx tbl i l ↔ ∃ k < l - 1, ∃ B C, .node A B C ∈ rs ∧ B ∈ get tbl i (k + 1) ∧
      C ∈ get tbl (i + k + 1) (l - k - 1) := by
  simp only [nodeCell, List.mem_dedup, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, B, hB, ⟨A', C⟩, hp, h⟩
    by_cases hc : C ∈ get tbl (i + k + 1) (l - k - 1)
    · simp [hc] at h; subst h; exact ⟨k, hk, B, C, (hidx _ _ _).1 hp, hB, hc⟩
    · simp [hc] at h
  · rintro ⟨k, hk, B, C, hr, hB, hC⟩
    exact ⟨k, hk, B, hB, (A, C), (hidx _ _ _).2 hr, by simp [hC]⟩

omit [DecidableEq T] [DecidableEq S] in
theorem foldl_setCell (l : ℕ) (f : ℕ → List (NT T S)) (i' l' : ℕ) :
    ∀ (is : List ℕ) (t₀ : Table T S),
      get (is.foldl (fun t i => setCell t i l (f i)) t₀) i' l' =
        if l' = l ∧ i' ∈ is then f i' else get t₀ i' l'
  | [], _ => by simp
  | i :: is, t₀ => by
    rw [List.foldl_cons, foldl_setCell l f i' l' is]
    by_cases h1 : l' = l <;> by_cases h2 : i' ∈ is <;> by_cases h3 : i' = i <;>
      simp_all [setCell, get]

theorem level_apply (tbl : Table T S) (l i' l' : ℕ) :
    get (level rs idx w tbl l) i' l' =
      if l' = l ∧ i' < w.length + 1 - l then cell rs idx w tbl i' l else get tbl i' l' := by
  rw [level, foldl_setCell]; simp

end Table

/-- The words of a table cell: the `l` symbols of `w` from position `i`. -/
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

section Correct

variable (hsyms : ∀ X, X ∈ syms) (hne : ∀ X, [] ∉ rhs X)
include hsyms hne

/-- **The table is right**: after filling lengths `1, …, L`, a cell lists exactly the relevant lists
deriving its symbols. -/
theorem mem_table_iff {w : List T} :
    ∀ (L i l : ℕ), 0 < l → l ≤ L → i + l ≤ w.length → ∀ A : NT T S,
      A ∈ get (table (cnfRules rhs syms) (groupNode (cnfRules rhs syms)) w L) i l ↔ Relevant rhs syms A ∧ Seq rhs A (sub w i l)
  | 0, _, _, hl, hL, _, _ => by omega
  | L + 1, i, l, hl, hL, hi, A => by
    have ih := mem_table_iff (w := w) L
    rw [table, level_apply]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      rw [← step_iff hsyms hne]
      unfold cell
      split_ifs with h1
      · -- one symbol
        have hi' : i < w.length := by omega
        rw [mem_leafCell, h1, sub_one hi', List.getElem?_eq_getElem hi']
        constructor
        · rintro ⟨b, hb, hr⟩
          cases hb
          exact Or.inl ⟨_, rfl, hr⟩
        · rintro (⟨a, ha, hr⟩ | ⟨B, C, u, v, -, hu, hv, huv, -⟩)
          · cases ha; exact ⟨_, rfl, hr⟩
          · have := congrArg List.length huv
            simp at this
            have := List.length_pos_of_ne_nil hu
            have := List.length_pos_of_ne_nil hv
            omega
      · -- two symbols or more
        rw [mem_nodeCell (hidx := mem_lookupG_groupNode _)]
        constructor
        · rintro ⟨k, hk, B, C, hr, hB, hC⟩
          rw [ih i (k + 1) (by omega) (by omega) (by omega)] at hB
          rw [ih (i + k + 1) (L + 1 - k - 1) (by omega) (by omega) (by omega)] at hC
          refine Or.inr ⟨B, C, sub w i (k + 1), sub w (i + k + 1) (L + 1 - k - 1), hr, ?_, ?_,
            ?_, hB.2, hC.2⟩
          · rw [← List.length_pos_iff, length_sub (by omega)]; omega
          · rw [← List.length_pos_iff, length_sub (by omega)]; omega
          · rw [sub_split (k := k + 1) (by omega)]
            congr 2
        · rintro (⟨a, ha, -⟩ | ⟨B, C, u, v, hr, hu, hv, huv, hB, hC⟩)
          · have := congrArg List.length ha
            rw [length_sub (by omega)] at this
            simp at this; omega
          · have hlen := congrArg List.length huv
            rw [length_sub hi, List.length_append] at hlen
            have hu0 := List.length_pos_of_ne_nil hu
            have hv0 := List.length_pos_of_ne_nil hv
            have hsplit := sub_split (w := w) (i := i) (k := u.length) (l := L + 1) (by omega)
            rw [huv] at hsplit
            have hlu : (sub w i u.length).length = u.length := length_sub (by omega)
            obtain ⟨hu', hv'⟩ := List.append_inj hsplit hlu.symm
            have hRB := relevant_of_node hsyms hr
            refine ⟨u.length - 1, by omega, B, C, hr, ?_, ?_⟩
            · rw [ih i (u.length - 1 + 1) (by omega) (by omega) (by omega),
                show u.length - 1 + 1 = u.length by omega, ← hu']
              exact ⟨hRB.1, hB⟩
            · rw [ih (i + (u.length - 1) + 1) (L + 1 - (u.length - 1) - 1) (by omega) (by omega)
                (by omega), show i + (u.length - 1) + 1 = i + u.length by omega,
                show L + 1 - (u.length - 1) - 1 = L + 1 - u.length by omega, ← hv']
              exact ⟨hRB.2, hC⟩
    · exact ih i l hl (by omega) hi A

end Correct

/-! ## The recogniser -/

/-- **The recogniser**: the CYK table of the grammar in Chomsky normal form, given a list `syms` of
all symbols, asked whether the start symbol derives the whole word. -/
def recognise (rhs : S → List (List (Symbol T S))) (syms : List S) (s₀ : S) (w : List T) :
    Bool :=
  let rs := cnfRules rhs syms
  w ≠ [] && decide ([.nonterminal s₀] ∈ get (table rs (groupNode rs) w w.length) 0 w.length)

/-- **The recogniser is right**: it accepts exactly the words of the language, for a grammar with
no empty right side, given a list of all its symbols. -/
theorem recognise_iff [Fintype S] {rhs : S → List (List (Symbol T S))} {syms : List S}
    (hsyms : ∀ X, X ∈ syms) (hne : ∀ X, [] ∉ rhs X) (s₀ : S) (w : List T) :
    recognise rhs syms s₀ w = true ↔ w ∈ (grammarOf rhs s₀).language := by
  rw [mem_language_iff]
  by_cases hw : w = []
  · subst hw
    simp only [recognise, ne_eq, not_true_eq_false, decide_false, Bool.false_and,
      Bool.false_eq_true, false_iff, not_exists, not_and]
    intro t _ hy hv
    exact yield_ne_nil hne _ t le_rfl hv hy
  · simp only [recognise, ne_eq, hw, not_false_eq_true, decide_true, Bool.true_and,
      decide_eq_true_eq]
    rw [mem_table_iff hsyms hne w.length 0 w.length (List.length_pos_iff.2 hw) le_rfl
      (by simp), sub, List.drop_zero, List.take_length, seq_singleton]
    exact ⟨fun h => h.2, fun h => ⟨Or.inl ⟨s₀, rfl⟩, h⟩⟩

end GrammarTree
