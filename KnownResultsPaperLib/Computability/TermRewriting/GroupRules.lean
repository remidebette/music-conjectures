module

public import KnownResultsPaperLib.Computability.TermRewriting.BirkhoffConversion
public import TauCeti.ModelTheory.Algebra.Group.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases

/-!
# The ten group rules of Knuth and Bendix terminate and are confluent

In the first-order language of groups (Tau Ceti's `Language.group`: a constant `1`, a unary `⁻¹`
and a binary `*`), with variables `x = 0`, `y = 1`, `z = 2` in `ℕ`, the rules `groupRules` are

`1 * x → x`, `x⁻¹ * x → 1`, `(x * y) * z → x * (y * z)`, `x⁻¹ * (x * z) → z`, `y * 1 → y`,
`y⁻¹⁻¹ → y`, `1⁻¹ → 1`, `y * y⁻¹ → 1`, `y * (y⁻¹ * x) → x`, `(x * y)⁻¹ → y⁻¹ * x⁻¹`.

* `isStrongNormalizing_groupRules`: rewriting with them always stops. The lexicographic path order
  of the precedence `1 < * < ⁻¹` decreases along every rule.
* `isConfluent_groupRules`: the order in which they are applied does not matter. Two reducts of
  one term always have a common reduct.
* `allFirstOrderCriticalPairsJoinable_groupRules`: so every critical pair is joinable, by the
  Knuth–Bendix criterion.

So every group term has exactly one normal form. The proof of confluence does not go through the
critical pairs one by one. It describes the normal forms: a term to which no rule applies is `1`,
a letter (`x` or `x⁻¹`), or a letter times such a term, nested to the right
(`eq_ofWordList_of_isNormalForm`), and the letters, read from left to right, form a reduced word
(no letter next to its inverse). Every rule holds in every group (`GroupStep.realize_eq`), so a
term and its reducts have the same value in the free group, and a reduced word is the only
reduced word of its value. Two normal forms of the same term are therefore equal.

Musically: read a sequence of chord transformations (moves of the Tonnetz) as a group term. The
rules simplify it, and the result does not depend on the order of the simplifications. The
normal form is the reduced word of the moves.

**Sources.** J. W. Klop, *Term rewriting systems: from Church–Rosser to Knuth–Bendix and beyond*,
CWI report CS-R9013 (1990), §2.1.2, Table 5, p. 8 (the ten rules and their completion), and
Theorem 2.2.3, p. 10 (the Knuth–Bendix criterion). J. W. Klop, *Term rewriting systems: a
tutorial*, CWI note CS-N8701 (1987), §4, p. 23, Table 12, p. 25 (the ten rules), and p. 26,
which credits the rules to D. E. Knuth and P. B. Bendix (1970) and notes that their termination
follows from a Knuth–Bendix ordering or a recursive path order. The Lean rests on PaperLib,
release v4.36.0 (AI-written and agent-reviewed),
`Computability/TermRewriting/ConfluenceCriticalPairs/NewmanKnuthBendixRpo.lean`:
`TermRewriteStep`, `Lpo`, `isStrongNormalizing_termRewriteStep_of_lpo`,
`knuthBendix_confluent_iff_criticalPairs_of_sn`; on Tau Ceti's language of groups and its
interpretation in a group (`TauCeti.Group.structureOfGroup`,
`ModelTheory/Algebra/Group/Basic.lean`); and on Mathlib's reduced words of a free group
(`FreeGroup.IsReduced`, `FreeGroup.IsReduced.reduce_eq`).
-/

@[expose] public section

namespace Computability.RewritingLambda

open FirstOrder FirstOrder.Language Relation TauCeti

/-! ### Group terms as functions applied to arguments -/

section Shape

variable {α : Type*}

theorem group_mul_eq_func (t s : Language.group.Term α) :
    t * s = Term.func (L := Language.group) groupFunc.mul ![t, s] := by
  rw [Group.mul_def]; rfl

theorem group_inv_eq_func (t : Language.group.Term α) :
    t⁻¹ = Term.func (L := Language.group) groupFunc.inv ![t] := by
  rw [Group.inv_def]; rfl

theorem group_func_one (ts : Fin 0 → Language.group.Term α) :
    Term.func (L := Language.group) groupFunc.one ts = 1 := by
  rw [Group.one_def, Constants.term]; congr 1; funext i; exact i.elim0

theorem group_func_inv (ts : Fin 1 → Language.group.Term α) :
    Term.func (L := Language.group) groupFunc.inv ts = (ts 0)⁻¹ := by
  rw [group_inv_eq_func]; congr 1; funext i; fin_cases i; rfl

theorem group_func_mul (ts : Fin 2 → Language.group.Term α) :
    Term.func (L := Language.group) groupFunc.mul ts = ts 0 * ts 1 := by
  rw [group_mul_eq_func]; congr 1; funext i; fin_cases i <;> rfl

/-- Induction on group terms: variables, `1`, inverses and products. -/
theorem group_term_induction {P : Language.group.Term α → Prop} (hvar : ∀ x, P (Term.var x))
    (hone : P 1) (hinv : ∀ t, P t → P t⁻¹) (hmul : ∀ t s, P t → P s → P (t * s)) :
    ∀ t, P t := by
  intro t
  induction t with
  | var x => exact hvar x
  | func f ts ih =>
    cases f with
    | one => rw [group_func_one]; exact hone
    | inv => rw [group_func_inv]; exact hinv _ (ih 0)
    | mul => rw [group_func_mul]; exact hmul _ _ (ih 0) (ih 1)

variable {β : Type*} (σ : α → Language.group.Term β)

@[simp] theorem group_subst_one : (1 : Language.group.Term α).subst σ = 1 := by
  rw [Group.one_def, Group.one_def, Constants.term, Constants.term]
  change Term.func _ _ = Term.func _ _
  congr 1; funext i; exact i.elim0

@[simp] theorem group_subst_inv (t : Language.group.Term α) :
    t⁻¹.subst σ = (t.subst σ)⁻¹ := by
  rw [group_inv_eq_func, group_inv_eq_func]
  change Term.func _ _ = Term.func _ _
  congr 1; funext i; fin_cases i; rfl

@[simp] theorem group_subst_mul (t s : Language.group.Term α) :
    (t * s).subst σ = t.subst σ * s.subst σ := by
  rw [group_mul_eq_func, group_mul_eq_func]
  change Term.func _ _ = Term.func _ _
  congr 1; funext i; fin_cases i <;> rfl

end Shape

/-! ### The rules -/

/-- The ten rules of Knuth and Bendix for groups, with the variables `x = 0`, `y = 1`, `z = 2`. -/
inductive groupRules : Language.group.Term ℕ → Language.group.Term ℕ → Prop
  | one_mul : groupRules (1 * Term.var 0) (Term.var 0)
  | inv_mul_cancel : groupRules ((Term.var 0)⁻¹ * Term.var 0) 1
  | mul_assoc : groupRules ((Term.var 0 * Term.var 1) * Term.var 2)
      (Term.var 0 * (Term.var 1 * Term.var 2))
  | inv_mul_cancel_left : groupRules ((Term.var 0)⁻¹ * (Term.var 0 * Term.var 2)) (Term.var 2)
  | mul_one : groupRules (Term.var 1 * 1) (Term.var 1)
  | inv_inv : groupRules (Term.var 1)⁻¹⁻¹ (Term.var 1)
  | inv_one : groupRules (1 : Language.group.Term ℕ)⁻¹ 1
  | mul_inv_cancel : groupRules (Term.var 1 * (Term.var 1)⁻¹) 1
  | mul_inv_cancel_left : groupRules (Term.var 1 * ((Term.var 1)⁻¹ * Term.var 0)) (Term.var 0)
  | mul_inv_rev : groupRules (Term.var 0 * Term.var 1)⁻¹ ((Term.var 1)⁻¹ * (Term.var 0)⁻¹)

/-- One step of the group rules. -/
abbrev GroupStep := TermRewriteStep groupRules

section Rules

attribute [local instance] Group.structureOfGroup

/-- **Every group rule holds in every group**, so one step does not change the value of a term. -/
theorem GroupStep.realize_eq {G : Type*} [_root_.Group G] {s t : Language.group.Term ℕ}
    (h : GroupStep s t) (v : ℕ → G) : s.realize v = t.realize v :=
  TermRewriteStep.realize_eq (fun l r hlr v => by
    cases hlr <;> simp [_root_.mul_assoc]) h v

/-- The same along any number of steps. -/
theorem GroupStep.realize_eq_of_reflTransGen {G : Type*} [_root_.Group G]
    {s t : Language.group.Term ℕ} (h : ReflTransGen GroupStep s t) (v : ℕ → G) :
    s.realize v = t.realize v := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (h.realize_eq v)

end Rules

/-! ### Termination -/

/-- The precedence `1 < * < ⁻¹` on the function symbols, as a rank. -/
def groupRank : (Σ n, Language.group.Functions n) → ℕ
  | ⟨_, groupFunc.one⟩ => 0
  | ⟨_, groupFunc.mul⟩ => 1
  | ⟨_, groupFunc.inv⟩ => 2

/-- The precedence of the group symbols. -/
def groupPrec (F G : Σ n, Language.group.Functions n) : Prop := groupRank F < groupRank G

section Lpo

variable {α : Type*}

local notation "lpo" => Lpo (V := ℕ) groupPrec

theorem lpo_mul_left (t s : Language.group.Term ℕ) : lpo t (t * s) := by
  rw [group_mul_eq_func t s]; exact Lpo.subterm_eq 0 rfl

theorem lpo_mul_right (t s : Language.group.Term ℕ) : lpo s (t * s) := by
  rw [group_mul_eq_func t s]; exact Lpo.subterm_eq 1 rfl

theorem lpo_inv (t : Language.group.Term ℕ) : lpo t t⁻¹ := by
  rw [group_inv_eq_func t]; exact Lpo.subterm_eq 0 rfl

theorem lpo_of_lpo_mul_left {u t s : Language.group.Term ℕ} (h : lpo u t) : lpo u (t * s) := by
  rw [group_mul_eq_func t s]; exact Lpo.subterm_lt 0 h

theorem lpo_of_lpo_mul_right {u t s : Language.group.Term ℕ} (h : lpo u s) : lpo u (t * s) := by
  rw [group_mul_eq_func t s]; exact Lpo.subterm_lt 1 h

theorem lpo_of_lpo_inv {u t : Language.group.Term ℕ} (h : lpo u t) : lpo u t⁻¹ := by
  rw [group_inv_eq_func t]; exact Lpo.subterm_lt 0 h

theorem lpo_one_mul (t s : Language.group.Term ℕ) : lpo 1 (t * s) := by
  rw [← group_func_one (fun i => i.elim0), group_mul_eq_func t s]
  exact Lpo.prec_gt (by unfold groupPrec; decide) fun j => j.elim0

/-- Every rule decreases in the lexicographic path order of `1 < * < ⁻¹`. -/
theorem lpo_of_groupRules {l r : Language.group.Term ℕ} (h : groupRules l r) : lpo r l := by
  cases h with
  | one_mul => exact lpo_mul_right _ _
  | inv_mul_cancel => exact lpo_one_mul _ _
  | mul_assoc =>
    rw [group_mul_eq_func (Term.var 0) (Term.var 1 * Term.var 2),
      group_mul_eq_func (Term.var 0 * Term.var 1) (Term.var 2)]
    refine Lpo.lex 0 (fun j hj => absurd hj (Fin.not_lt_zero j)) (lpo_mul_left _ _) fun j => ?_
    fin_cases j
    · exact Lpo.subterm_lt 0 (lpo_mul_left _ _)
    · show lpo (Term.var 1 * Term.var 2) _
      rw [group_mul_eq_func (Term.var 1) (Term.var 2)]
      refine Lpo.lex 0 (fun j hj => absurd hj (Fin.not_lt_zero j)) (lpo_mul_right _ _) fun j => ?_
      fin_cases j
      · exact Lpo.subterm_lt 0 (lpo_mul_right _ _)
      · exact Lpo.subterm_eq 1 rfl
  | inv_mul_cancel_left => exact lpo_of_lpo_mul_right (lpo_mul_right _ _)
  | mul_one => exact lpo_mul_left _ _
  | inv_inv => exact lpo_of_lpo_inv (lpo_inv _)
  | inv_one => exact lpo_inv _
  | mul_inv_cancel => exact lpo_one_mul _ _
  | mul_inv_cancel_left => exact lpo_of_lpo_mul_right (lpo_mul_right _ _)
  | mul_inv_rev =>
    rw [group_inv_eq_func (Term.var 0 * Term.var 1),
      group_mul_eq_func (Term.var 1)⁻¹ (Term.var 0)⁻¹]
    refine Lpo.prec_gt (by unfold groupPrec; decide) fun j => ?_
    fin_cases j
    · show lpo (Term.var 1)⁻¹ _
      rw [group_inv_eq_func (Term.var 1)]
      refine Lpo.lex 0 (fun j hj => absurd hj (Fin.not_lt_zero j)) (lpo_mul_right _ _) fun j => ?_
      fin_cases j
      exact Lpo.subterm_lt 0 (lpo_mul_right _ _)
    · show lpo (Term.var 0)⁻¹ _
      rw [group_inv_eq_func (Term.var 0)]
      refine Lpo.lex 0 (fun j hj => absurd hj (Fin.not_lt_zero j)) (lpo_mul_left _ _) fun j => ?_
      fin_cases j
      exact Lpo.subterm_lt 0 (lpo_mul_left _ _)

end Lpo

/-- **The group rules terminate.** -/
theorem isStrongNormalizing_groupRules : IsStrongNormalizing GroupStep :=
  isStrongNormalizing_termRewriteStep_of_lpo (measure groupRank).wf
    fun _ _ h => lpo_of_groupRules h

/-! ### Normal forms -/

/-- The group term of one letter of a word: `x` or `x⁻¹`. -/
def groupLetter (e : ℕ × Bool) : Language.group.Term ℕ :=
  if e.2 then Term.var e.1 else (Term.var e.1)⁻¹

/-- The group term of a word: `1`, one letter, or a letter times the term of the rest. -/
def ofWordList : List (ℕ × Bool) → Language.group.Term ℕ
  | [] => 1
  | [e] => groupLetter e
  | e :: f :: l => groupLetter e * ofWordList (f :: l)

theorem ofWordList_cons_cons (e f : ℕ × Bool) (l : List (ℕ × Bool)) :
    ofWordList (e :: f :: l) = groupLetter e * ofWordList (f :: l) := rfl

section Value

attribute [local instance] Group.structureOfGroup

/-- The value of a word's term in the free group is the word. -/
theorem realize_ofWordList (L : List (ℕ × Bool)) :
    (ofWordList L).realize FreeGroup.of = FreeGroup.mk L := by
  induction L with
  | nil => rw [ofWordList, Group.realize_one]; rfl
  | cons e l ih =>
    have hletter : (groupLetter e).realize FreeGroup.of = FreeGroup.mk [e] := by
      obtain ⟨x, b⟩ := e
      cases b
      · simp [groupLetter, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      · simp [groupLetter, FreeGroup.of]
    cases l with
    | nil => exact hletter
    | cons f l =>
      rw [ofWordList_cons_cons, Group.realize_mul, hletter, ih, FreeGroup.mul_mk]; rfl

end Value

/-- A step inside an inverse. -/
theorem GroupStep.inv {t t' : Language.group.Term ℕ} (h : GroupStep t t') :
    GroupStep t⁻¹ t'⁻¹ := by
  rw [group_inv_eq_func t, group_inv_eq_func t']
  have := TermRewriteStep.func (R := groupRules) groupFunc.inv 0 ![t] (t' := t') h
  convert this using 2; funext i; fin_cases i; rfl

/-- A step in the left factor of a product. -/
theorem GroupStep.mul_left {t t' : Language.group.Term ℕ} (s : Language.group.Term ℕ)
    (h : GroupStep t t') : GroupStep (t * s) (t' * s) := by
  rw [group_mul_eq_func t, group_mul_eq_func t']
  have := TermRewriteStep.func (R := groupRules) groupFunc.mul 0 ![t, s] (t' := t') h
  convert this using 2; funext i; fin_cases i <;> rfl

/-- A step in the right factor of a product. -/
theorem GroupStep.mul_right (t : Language.group.Term ℕ) {s s' : Language.group.Term ℕ}
    (h : GroupStep s s') : GroupStep (t * s) (t * s') := by
  rw [group_mul_eq_func t s, group_mul_eq_func t s']
  have := TermRewriteStep.func (R := groupRules) groupFunc.mul 1 ![t, s] (t' := s') h
  convert this using 2; funext i; fin_cases i <;> rfl

/-- The substitution sending `0`, `1`, `2` to `a`, `b`, `c`. -/
def subst3 (a b c : Language.group.Term ℕ) : ℕ → Language.group.Term ℕ
  | 0 => a
  | 1 => b
  | _ => c

/-- A rule applies at the root of the term it rewrites, under `subst3`. -/
theorem not_isNormalForm_of_rule {l r : Language.group.Term ℕ} (h : groupRules l r)
    (a b c : Language.group.Term ℕ) {t : Language.group.Term ℕ}
    (ht : l.subst (subst3 a b c) = t) : ¬ IsNormalForm GroupStep t :=
  fun hnf => isNormalForm_iff.mp hnf _ (ht ▸ TermRewriteStep.root _ h)

/-- **The normal forms of the group rules**: a term to which no rule applies is the term of a
reduced word. -/
theorem eq_ofWordList_of_isNormalForm :
    ∀ t : Language.group.Term ℕ, IsNormalForm GroupStep t →
      ∃ L, FreeGroup.IsReduced L ∧ t = ofWordList L := by
  refine group_term_induction (fun x _ => ⟨[(x, true)], .singleton, rfl⟩)
    (fun _ => ⟨[], .nil, rfl⟩) ?_ ?_
  · intro t ih hnf
    obtain ⟨L, -, rfl⟩ := ih (isNormalForm_iff.mpr fun t' h => isNormalForm_iff.mp hnf _ h.inv)
    match L with
    | [] => exact absurd hnf (not_isNormalForm_of_rule .inv_one 1 1 1 (by simp [ofWordList]))
    | [(x, true)] => exact ⟨[(x, false)], .singleton, by simp [ofWordList, groupLetter]⟩
    | [(x, false)] =>
      exact absurd hnf (not_isNormalForm_of_rule .inv_inv 1 (Term.var x) 1
        (by simp [ofWordList, groupLetter, subst3]))
    | e :: f :: l =>
      exact absurd hnf (not_isNormalForm_of_rule .mul_inv_rev (groupLetter e)
        (ofWordList (f :: l)) 1 (by simp [ofWordList_cons_cons, subst3]))
  · intro t s iht ihs hnf
    obtain ⟨L₁, h₁, rfl⟩ :=
      iht (isNormalForm_iff.mpr fun t' h => isNormalForm_iff.mp hnf _ (h.mul_left s))
    obtain ⟨L₂, h₂, rfl⟩ :=
      ihs (isNormalForm_iff.mpr fun s' h => isNormalForm_iff.mp hnf _ (h.mul_right _))
    rcases L₁ with _ | ⟨e, _ | ⟨f, l⟩⟩
    · exact absurd hnf (not_isNormalForm_of_rule .one_mul (ofWordList L₂) 1 1
        (by simp [ofWordList, subst3]))
    rotate_left
    · exact absurd hnf (not_isNormalForm_of_rule .mul_assoc (groupLetter e)
        (ofWordList (f :: l)) (ofWordList L₂) (by simp [ofWordList_cons_cons, subst3]))
    rcases L₂ with _ | ⟨f, l⟩
    · exact absurd hnf (not_isNormalForm_of_rule .mul_one 1 (ofWordList [e]) 1
        (by simp [ofWordList, subst3]))
    · show ∃ L, _ ∧ groupLetter e * ofWordList (f :: l) = ofWordList L
      refine ⟨e :: f :: l, ?_, rfl⟩
      refine FreeGroup.isReduced_cons_cons.mpr ⟨fun hef => ?_, h₂⟩
      obtain ⟨x, b⟩ := e
      obtain ⟨y, c⟩ := f
      simp only at hef
      subst hef
      by_contra hbc
      have hcb : c = !b := by cases b <;> cases c <;> simp_all
      subst hcb
      cases b
      · -- `x⁻¹` followed by `x`
        cases l with
        | nil => exact absurd hnf (not_isNormalForm_of_rule .inv_mul_cancel (Term.var x) 1 1
            (by simp [ofWordList, groupLetter, subst3]))
        | cons g l => exact absurd hnf (not_isNormalForm_of_rule .inv_mul_cancel_left (Term.var x)
            1 (ofWordList (g :: l)) (by simp [ofWordList, groupLetter, subst3]))
      · -- `x` followed by `x⁻¹`
        cases l with
        | nil => exact absurd hnf (not_isNormalForm_of_rule .mul_inv_cancel 1 (Term.var x) 1
            (by simp [ofWordList, groupLetter, subst3]))
        | cons g l => exact absurd hnf (not_isNormalForm_of_rule .mul_inv_cancel_left
            (ofWordList (g :: l)) (Term.var x) 1
            (by simp [ofWordList, groupLetter, subst3]))

/-- Two normal forms with the same value in the free group are equal. -/
theorem eq_of_isNormalForm_of_realize_eq {t t' : Language.group.Term ℕ}
    (ht : IsNormalForm GroupStep t) (ht' : IsNormalForm GroupStep t')
    (h : @Term.realize _ _ (Group.structureOfGroup _) _ FreeGroup.of t =
      @Term.realize _ _ (Group.structureOfGroup _) _ FreeGroup.of t') : t = t' := by
  obtain ⟨L, hL, rfl⟩ := eq_ofWordList_of_isNormalForm t ht
  obtain ⟨L', hL', rfl⟩ := eq_ofWordList_of_isNormalForm t' ht'
  rw [realize_ofWordList, realize_ofWordList, ← FreeGroup.toWord_inj, FreeGroup.toWord_mk,
    FreeGroup.toWord_mk, hL.reduce_eq, hL'.reduce_eq] at h
  rw [h]

/-- **The group rules are confluent.** -/
theorem isConfluent_groupRules : IsConfluent GroupStep := by
  refine isConfluent_iff.mpr fun a b c hb hc => ?_
  obtain ⟨b', hbn⟩ := exists_hasNormalForm_of_isStrongNormalizing
    isStrongNormalizing_groupRules b
  obtain ⟨c', hcn⟩ := exists_hasNormalForm_of_isStrongNormalizing
    isStrongNormalizing_groupRules c
  obtain ⟨hbb', hb'⟩ := hasNormalForm_iff.mp hbn
  obtain ⟨hcc', hc'⟩ := hasNormalForm_iff.mp hcn
  refine ⟨b', hbb', ?_⟩
  have := eq_of_isNormalForm_of_realize_eq (isNormalForm_iff.mpr hb') (isNormalForm_iff.mpr hc')
    ((GroupStep.realize_eq_of_reflTransGen (hb.trans hbb') _).symm.trans
      (GroupStep.realize_eq_of_reflTransGen (hc.trans hcc') _))
  exact this ▸ hcc'

/-- **The group rules form a convergent system**: they terminate and are confluent. -/
theorem groupRules_terminating_and_confluent :
    IsStrongNormalizing GroupStep ∧ IsConfluent GroupStep :=
  ⟨isStrongNormalizing_groupRules, isConfluent_groupRules⟩

/-- Every critical pair of the group rules is joinable (the Knuth–Bendix criterion read
backwards). -/
theorem allFirstOrderCriticalPairsJoinable_groupRules :
    AllFirstOrderCriticalPairsJoinable groupRules :=
  (knuthBendix_confluent_iff_criticalPairs_of_sn isStrongNormalizing_groupRules).mp
    isConfluent_groupRules

end Computability.RewritingLambda
