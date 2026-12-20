module

public import MusicConjectures.Grammar.Steedman1984
public import PaperLib.Computability.TermRewriting.ConfluenceCriticalPairs.NewmanKnuthBendixRpo

/-!
# Undoing Steedman's splitting rules: one plainest form

**In music.** Steedman's rules 1 and 2 (`Steedman1984.lean`) elaborate a blues by splitting a
chord's time in two halves: into the chord twice (rule 1; the first half drops its seventh), or
into the chord followed by its subdominant (rule 2). Run backwards, they simplify: two halves
that one of the rules could have made are merged back into the chord they came from. This file
shows that the simplification always stops and that the order in which halves are merged does not
matter: **every elaborated tree has exactly one plainest form** (`existsUnique_hasNormalForm`).

**The trees.** A metric tree (`MTree`) is a chord, or a span split into two halves, each a metric
tree: the tree of Steedman's Fig. 2, p. 59, with chords at the leaves. One simplification step
(`Unsplit`) merges two sister leaves `x⁽⁷⁾` without seventh then `x⁽⁷⁾` (undoing rule 1), or `x`
then `Sd_x` (undoing rule 2), into the one leaf `x`, anywhere in the tree.

**Why it converges.** Each step removes a node, so steps stop (`isStrongNormalizing_unsplit`). Two
steps in different places commute; two steps on the same pair of sisters give the same chord,
since the second sister fixes it in both cases (`isLocallyConfluent_unsplit`). Newman's lemma
(PaperLib's `newmanLemma_confluent_of_sn_local`) then gives confluence.

## Why the whole grammar is not treated this way

* **Forward, the grammar is not confluent, by design.** It is meant to produce many blues: already
  the realisations (32), p. 69, write one chord `I` as `I`, `IΔ` or `I⁷`, three surface sequences
  that no rule changes further. A generative grammar with more than one sentence has more than one
  normal form.
* **Rules 3 to 6 are not rules on terms.** Each rewrites a chord according to its neighbour (rule 3
  the chord before a dominant seventh, rule 4 the dominant before its target, rules 5 and 6 a chord
  between two others), and the neighbour can sit in another branch of the metric tree (his (12) and
  (13), p. 64, where `w` ends one four-bar line and the seventh opens the next). A rule on terms
  rewrites a subterm whatever surrounds it, so these rules are not of that kind. Rule 3 also cannot
  be undone: the chord `w` it replaced is lost.

**Sources.** M. J. Steedman, "A generative grammar for jazz chord sequences", *Music Perception*
2(1) (1984) 52–77: the metric tree, Fig. 2, p. 59; rules 1 and 2, (5)–(6), pp. 61–62, and their
collected form (31), p. 68; the realisations (32), p. 69; rule 3 across lines, (12)–(13), p. 64.
The Lean rests on PaperLib, release v4.36.0 (AI-written and agent-reviewed):
`newmanLemma_confluent_of_sn_local` and the rewriting vocabulary (`IsStrongNormalizing`,
`IsLocallyConfluent`, `IsConfluent`, `HasNormalForm`) of
`Computability/TermRewriting/ConfluenceCriticalPairs/NewmanKnuthBendixRpo.lean`. The reading of
rules 1 and 2 backwards on trees is ours.
-/

@[expose] public section

namespace Steedman1984

open Computability.RewritingLambda
open Relation (ReflTransGen)

variable {n : ℕ} (g : ZMod n)

/-- A metric tree: a chord, or a span split into two halves. -/
inductive MTree (n : ℕ)
  | leaf (c : SChord n)
  | split (l r : MTree n)
  deriving DecidableEq

/-- The number of nodes of a tree. -/
def MTree.size : MTree n → ℕ
  | .leaf _ => 1
  | .split l r => l.size + r.size + 1

/-- The two sister chords that rule 1 or rule 2 makes of a chord `c`. -/
inductive Halves : SChord n → SChord n → SChord n → Prop
  | rule1 (c : SChord n) : Halves { c with sev := false } c c
  | rule2 (c : SChord n) : Halves c (sd g c.root) c

/-- **One simplification step**: two sister leaves that rule 1 or rule 2 makes of a chord are
merged back into that chord, anywhere in the tree. -/
inductive Unsplit : MTree n → MTree n → Prop
  | merge {a b c : SChord n} : Halves g a b c → Unsplit (.split (.leaf a) (.leaf b)) (.leaf c)
  | left {l l' : MTree n} (r : MTree n) : Unsplit l l' → Unsplit (.split l r) (.split l' r)
  | right (l : MTree n) {r r' : MTree n} : Unsplit r r' → Unsplit (.split l r) (.split l r')

variable {g}

theorem Halves.cases {a b c : SChord n} (h : Halves g a b c) :
    (c = b ∧ a = { b with sev := false }) ∨ (c = a ∧ b = sd g a.root) := by
  cases h with
  | rule1 => exact .inl ⟨rfl, rfl⟩
  | rule2 => exact .inr ⟨rfl, rfl⟩

/-- The chord two halves come from is fixed by the halves. -/
theorem Halves.eq {a b c c' : SChord n} (h : Halves g a b c) (h' : Halves g a b c') : c = c' := by
  have mixed : ∀ {a b : SChord n}, a = { b with sev := false } → b = sd g a.root → b = a := by
    intro a b ha hb
    have hsev : b.sev = false := by rw [hb]; rfl
    rw [ha]; cases b; simp_all
  rcases h.cases with ⟨rfl, ha⟩ | ⟨rfl, hb⟩ <;> rcases h'.cases with ⟨rfl, ha'⟩ | ⟨rfl, hb'⟩
  · rfl
  · exact mixed ha hb'
  · exact (mixed ha' hb).symm
  · rfl

theorem Unsplit.size_lt {s t : MTree n} (h : Unsplit g s t) : t.size < s.size := by
  induction h with
  | merge => simp [MTree.size]
  | left _ _ ih => simp only [MTree.size]; omega
  | right _ _ ih => simp only [MTree.size]; omega

/-- **Simplification stops.** -/
theorem isStrongNormalizing_unsplit : IsStrongNormalizing (Unsplit g (n := n)) :=
  isStrongNormalizing_iff.mpr <| Subrelation.wf (fun h => Unsplit.size_lt h) (measure MTree.size).wf

theorem not_unsplit_leaf (c : SChord n) (t : MTree n) : ¬ Unsplit g (.leaf c) t := by
  intro h; cases h

theorem reflTransGen_split_left {l l' : MTree n} (r : MTree n)
    (h : ReflTransGen (Unsplit g) l l') : ReflTransGen (Unsplit g) (.split l r) (.split l' r) := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.tail (.left r h)

theorem reflTransGen_split_right (l : MTree n) {r r' : MTree n}
    (h : ReflTransGen (Unsplit g) r r') : ReflTransGen (Unsplit g) (.split l r) (.split l r') := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.tail (.right l h)

/-- **Two simplifications of one tree can be brought together.** -/
theorem isLocallyConfluent_unsplit :
    Computability.RewritingLambda.IsLocallyConfluent (Unsplit g (n := n)) := by
  refine isLocallyConfluent_iff.mpr fun s t₁ t₂ h₁ h₂ => ?_
  induction h₁ generalizing t₂ with
  | merge h =>
    cases h₂ with
    | merge h' => exact ⟨_, .refl, by rw [h.eq h']⟩
    | left _ h' => exact absurd h' (not_unsplit_leaf _ _)
    | right _ h' => exact absurd h' (not_unsplit_leaf _ _)
  | @left l l' r h ih =>
    cases h₂ with
    | merge => exact absurd h (not_unsplit_leaf _ _)
    | left _ h' =>
      obtain ⟨d, hd₁, hd₂⟩ := ih _ h'
      exact ⟨_, reflTransGen_split_left r hd₁, reflTransGen_split_left r hd₂⟩
    | right _ h' => exact ⟨_, .single (.right _ h'), .single (.left _ h)⟩
  | @right l r r' h ih =>
    cases h₂ with
    | merge => exact absurd h (not_unsplit_leaf _ _)
    | left _ h' => exact ⟨_, .single (.left _ h'), .single (.right _ h)⟩
    | right _ h' =>
      obtain ⟨d, hd₁, hd₂⟩ := ih _ h'
      exact ⟨_, reflTransGen_split_right l hd₁, reflTransGen_split_right l hd₂⟩

/-- **The order of the simplifications does not matter.** -/
theorem isConfluent_unsplit : Computability.RewritingLambda.IsConfluent (Unsplit g (n := n)) :=
  newmanLemma_confluent_of_sn_local isStrongNormalizing_unsplit isLocallyConfluent_unsplit

/-- **Every elaborated tree has exactly one plainest form**: a tree that simplification reaches
and that cannot be simplified further. -/
theorem existsUnique_hasNormalForm (t : MTree n) :
    ∃! u, Computability.RewritingLambda.HasNormalForm (Unsplit g) t u := by
  obtain ⟨u, hu⟩ := exists_hasNormalForm_of_isStrongNormalizing isStrongNormalizing_unsplit t
  exact ⟨u, hu, fun v hv => normalForm_unique_of_isConfluent isConfluent_unsplit hv hu⟩

end Steedman1984
