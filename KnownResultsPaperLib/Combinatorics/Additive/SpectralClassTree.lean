module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralClassRows
import all KnownResultsPaperLib.Combinatorics.Additive.PackedFarkas

/-!
# Lists of contradictions between orders, and the case tree that uses them

A *literal* is a number below 120: "order number `i` occurs", or "does not occur", on one of the two
sides of a spectral pair on 720 pulses (`ClassPairs.Lit`). A certificate (`ClassPairs.Cert`) is a list of
literals with a combination of the inequalities of `SpectralClassRows.lean` that says that they do not all
hold. A case tree (`ClassPairs.CTree`) splits on the orders; each leaf names a certificate, or a rule, that
the literals of the branch contradict. `ClassPairs.CTree.false_of_check` says that a tree that checks is a
contradiction. The steps of a proof (`ClassPairs.Steps`) are certificates and case trees; each case tree
may use the steps before it, so that a part of the cases met twice is written once. The kernel checks each
step once.
-/

@[expose] public section

namespace TilingCanons

open ZMod PackedFarkas

namespace ClassPairs

/-- The side of a literal: the first below `60`. -/
def litSide (k : ℕ) : Bool := Nat.blt k 60

/-- The literal number `k`: on each side, the 30 orders occur, then the 30 orders do not occur. -/
def Lit (V : Bool → Finset (ZMod 720)) (k : ℕ) : Prop :=
  if k % 60 < 30 then pairsGcd (V (litSide k)) (720 / ord (k % 30)) ≠ 0 else
    pairsGcd (V (litSide k)) (720 / ord (k % 30)) = 0

/-- The unknowns that are zero when order number `i` does not occur; for the order `1`, those that are
always zero. -/
def absentBits (S : Side) (i : ℕ) : ℕ :=
  (List.range 90).foldr (fun c x => if S.part.getD (c / 10) 0 * ord80 (c % 10) = ord i then
    x ||| 2 ^ pos (31 + c) else x) (if i = 0 then 0 else 2 ^ pos (i + 1))

/-- What a literal says of the unknowns. -/
def litBits (S : Bool → Side) (k : ℕ) : ℕ :=
  if k % 60 < 30 then occurs (k % 30) else absentBits (S (litSide k)) (k % 30)

/-- What is known of the side `s` under some literals, `bits` being the list of the `litBits` and `x` what
is known already. -/
noncomputable def known (bits : List ℕ) (s : Bool) (x : ℕ) (l : List ℕ) : ℕ :=
  List.rec x (fun k _ y => Bool.rec y (y ||| bits.getD k 0) (Bool.rec (!s) s (litSide k))) l

/-- A contradiction between literals. -/
structure Cert where
  /-- The literals. -/
  lits : List ℕ
  /-- The side of the inequalities. -/
  side : Bool
  /-- The number of bits of a multiplier. -/
  w : ℕ
  /-- The pairs of a row number and a multiplier. -/
  code : ℕ

/-- The data of the checker. -/
structure Checker where
  /-- The inequalities of each side. -/
  data : Bool → Data CFact
  /-- The list of the `litBits`. -/
  bits : List ℕ
  /-- What is known at the start. -/
  start : Bool → ℕ

/-- Checks a certificate. -/
noncomputable def Checker.cert (C : Checker) (c : Cert) : Bool :=
  force (known C.bits c.side (C.start c.side) c.lits) fun a =>
    force (known C.bits (!c.side) (C.start !c.side) c.lits) fun b =>
      (C.data c.side).leaf c.side a b (2 ^ c.w) (2 ^ (c.w + 8)) 128 c.code 0

/-- The data are those of the description `S`, with the literals `root` known at the start. -/
def Checker.Ok (C : Checker) (S : Bool → Side) (root : List ℕ) : Prop :=
  (∀ s, (C.data s).base = 2 ^ (40 * size) ∧ (C.data s).half = pack (fun _ => 2 ^ 39) size ∧
    (C.data s).off = pack (fun _ => 16384) size ∧ (C.data s).moves = [] ∧
      RowsOk (S s) s (C.data s).rows) ∧
    (∀ k < 120, C.bits.getD k 0 = litBits S k) ∧ (∀ k ∈ root, k < 120) ∧
      ∀ s, C.start s = known C.bits s (mark s ||| absentBits (S s) 0) root

section Sound

variable {V : Bool → Finset (ZMod 720)} {σ : Bool → Equiv.Perm (Fin 3)} {S : Bool → Side}

theorem known_absentBits (hV : PairOk V σ S) {s : Bool} {i : ℕ} (hi : i < 30)
    (h : i ≠ 0 → pairsGcd (V s) (720 / ord i) = 0) (b : ℕ) (hb : (absentBits (S s) i).testBit b) :
    Known size (unk V σ S) s b := by
  have hS := hV.side s
  have h0 : ∀ b, (if i = 0 then 0 else 2 ^ pos (i + 1)).testBit b → Known size (unk V σ S) s b := by
    intro b hb
    split_ifs at hb with h0
    · simp at hb
    · refine Known.of_pow (by unfold size; lia) ?_ b hb
      rw [unk, ite_eq_right (by lia), ite_eq_left (by lia), Nat.add_sub_cancel, h h0]
  unfold absentBits at hb
  revert b
  have hl : ∀ c ∈ List.range 90, c < 90 := fun c hc => List.mem_range.1 hc
  generalize (if i = 0 then 0 else 2 ^ pos (i + 1)) = x₀ at h0 ⊢
  generalize List.range 90 = l at hl ⊢
  induction l with
  | nil => exact h0
  | cons c l ih =>
    have hc := hl c List.mem_cons_self
    have ih := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
    intro b hb
    rw [List.foldr_cons] at hb
    split_ifs at hb with h1
    · refine Known.of_or ih (Known.of_pow (by unfold size; lia) ?_) b hb
      rw [unk, ite_eq_right (by lia), ite_eq_right (by lia), Nat.add_sub_cancel_left]
      by_cases h0 : i = 0
      · subst h0; exact count_eq_zero_of_one hS h1
      · exact Nat.le_zero.1 ((count_le hS _ _).trans (by rw [h1, h h0]))
    · exact ih b hb

theorem known_litBits (hV : PairOk V σ S) {k : ℕ} (h : Lit V k) (b : ℕ)
    (hb : (litBits S k).testBit b) : Known size (unk V σ S) (litSide k) b := by
  unfold Lit at h
  unfold litBits at hb
  have hi : k % 30 < 30 := Nat.mod_lt _ (by norm_num)
  split_ifs at h hb with h1
  · rw [occurs, Nat.testBit_two_pow, decide_eq_true_iff] at hb
    refine Or.inr (Or.inl ⟨k % 30 + 1, by unfold size; lia, by rw [← hb]; congr 1; lia, ?_⟩)
    rwa [unk, ite_eq_right (by lia), ite_eq_left (by lia), Nat.add_sub_cancel]
  · exact known_absentBits hV hi (fun _ => h) b hb

theorem known_known (hV : PairOk V σ S) {bits : List ℕ} (hbits : ∀ k < 120, bits.getD k 0 = litBits S k)
    {s : Bool} {x : ℕ} (hx : ∀ b, x.testBit b → Known size (unk V σ S) s b) :
    ∀ l : List ℕ, (∀ k ∈ l, k < 120) → (∀ k ∈ l, Lit V k) → ∀ b, (known bits s x l).testBit b →
      Known size (unk V σ S) s b
  | [], _, _ => hx
  | k :: l, hl, hk => by
    have ih := known_known hV hbits hx l (fun k h => hl k (List.mem_cons_of_mem _ h))
      fun k h => hk k (List.mem_cons_of_mem _ h)
    have h1 : known bits s x (k :: l) = Bool.rec (motive := fun _ => ℕ) (known bits s x l)
      (known bits s x l ||| bits.getD k 0) (Bool.rec (motive := fun _ => Bool) (!s) s (litSide k)) := rfl
    rw [h1, hbits k (hl k List.mem_cons_self)]
    have h2 := known_litBits hV (hk k List.mem_cons_self)
    cases h3 : litSide k <;> rw [h3] at h2 <;> cases s <;> first | exact ih | exact Known.of_or ih h2

theorem known_mark (s : Bool) (b : ℕ) (hb : (mark s).testBit b) : Known size (unk V σ S) s b := by
  rw [mark, Nat.testBit_two_pow, decide_eq_true_iff] at hb
  cases s
  · exact Or.inr (Or.inr (Or.inr ⟨hb.symm, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩))

/-- **A certificate that checks**: its literals do not all hold. -/
theorem not_forall_of_cert (hV : PairOk V σ S) {C : Checker} {root : List ℕ} (hC : C.Ok S root)
    (hroot : ∀ k ∈ root, Lit V k) {c : Cert} (hl : ∀ k ∈ c.lits, k < 120) (h : C.cert c = true) :
    ¬ ∀ k ∈ c.lits, Lit V k := by
  intro hk
  obtain ⟨h1, h2, h3, h4⟩ := hC
  have h5 : ∀ s b, (C.start s).testBit b → Known size (unk V σ S) s b := fun s => by
    rw [h4]
    exact known_known hV h2 (Known.of_or (known_mark s)
      (known_absentBits hV (by norm_num) fun h => absurd rfl h)) root h3 hroot
  have h6 : ∀ s, (C.data s).Holds size (unk V σ S) := fun s =>
    { base := (h1 s).1
      half := (h1 s).2.1
      off := (h1 s).2.2.1
      moves := fun s' j _ b hb => by rw [(h1 s).2.2.2.1] at hb; simp at hb
      rows := fun i => by
        obtain ⟨f, h7, h8, h9⟩ := (h1 s).2.2.2.2.get i
        rw [h9]
        exact row_holds hV h7 h8 }
  rw [Checker.cert, force_eq, force_eq] at h
  refine Data.leaf_sound (h6 c.side) (by unfold size; norm_num) (by simp [unk])
    (known_known hV h2 (h5 _) _ hl hk) (known_known hV h2 (h5 _) _ hl hk) _ _ _ _ _
    ⟨0, fun _ => 0, fun _ => 0, fun _ _ => by simp, ?_, by simp⟩ h
  have := pack_mul 0 (fun _ => 0) size
  simp only [zero_mul] at this
  rw [this]; simp

end Sound

/-! ### The case tree -/

/-- A case tree: a leaf names an earlier step or a rule, a split is on a literal `k` with `k % 60 < 30`, first
true, then false. -/
inductive CTree
  | cert (i : ℕ)
  | rule (i : ℕ)
  | split (k : ℕ) (t f : CTree)

/-- The steps of a proof, in a binary tree. Each has a mask, the set of literals that it says do not all
hold, with a certificate (for checker number `r`) or a case tree that uses the steps before. -/
inductive Steps
  | cert (m r : ℕ) (c : Cert)
  | tree (m : ℕ) (t : CTree)
  | node (m : ℕ) (l r : Steps)

/-- The mask of step number `i`: at a node, the left part holds the numbers below `m`. -/
noncomputable def Steps.mask (t : Steps) (i : ℕ) : ℕ :=
  Steps.rec (fun m _ _ => m) (fun m _ => m) (fun m _ _ l r => Bool.rec r l (Nat.blt i m)) t

/-- The mask of a list of literals. -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun k x => x ||| 2 ^ k) 0

/-- Whether a rule, a list of lists of literals, has in each of its lists a literal that is known. -/
def ruleCheck (st : ℕ) (R : List (List ℕ)) : Bool := R.all fun l => l.any fun k => st.testBit k

/-- Checks a case tree that uses the steps below `n`. -/
noncomputable def CTree.check (T : Steps) (rules : List (List (List ℕ))) (n : ℕ) (t : CTree) : ℕ → Bool :=
  CTree.rec (fun i st => Bool.rec false (force (T.mask i) fun m => Nat.beq (m &&& st) m) (Nat.blt i n))
    (fun i st => ruleCheck st (rules.getD i [[]]))
    (fun k _ _ t f st => Bool.rec false (Bool.rec false (force (st ||| 2 ^ (k + 30)) f)
      (force (st ||| 2 ^ k) t)) (Nat.blt (k % 60) 30)) t

/-- Checks the steps of the part `t` of `T`, the first having number `n`; `root` is the mask of the
literals known at the start. -/
noncomputable def Steps.check (C : ℕ → Checker) (t T : Steps) (rules : List (List (List ℕ)))
    (root : ℕ) : ℕ → Bool :=
  Steps.rec (fun m r c _ => Nat.beq (maskOf c.lits) m && (c.lits.all (Nat.blt · 120) && (C r).cert c))
    (fun m t n => t.check T rules n (m ||| root))
    (fun m _ _ l r n => Bool.rec false (r m) (l n)) t

variable {V : Bool → Finset (ZMod 720)}

theorem lit_not {k : ℕ} (hk : k % 60 < 30) (h : ¬ Lit V k) : Lit V (k + 30) := by
  have h1 : litSide (k + 30) = litSide k := by
    unfold litSide
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
    lia
  unfold Lit at h ⊢
  rw [ite_eq_left hk, not_not] at h
  rwa [ite_eq_right (by lia), h1, Nat.add_mod_right]

theorem testBit_maskOf {l : List ℕ} {b : ℕ} (h : b ∈ l) : (maskOf l).testBit b := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    rw [maskOf, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr Nat.testBit_two_pow_self
    · exact Or.inl (ih h)

theorem Steps.check_node (C : ℕ → Checker) (T : Steps) (rules : List (List (List ℕ))) (root m n : ℕ)
    (l r : Steps) : (Steps.node m l r).check C T rules root n =
      (l.check C T rules root n && r.check C T rules root m) := by
  change Bool.rec (motive := fun _ => Bool) false (r.check C T rules root m) (l.check C T rules root n) = _
  cases l.check C T rules root n <;> rfl

/-- **A case tree that checks is a contradiction.** -/
theorem CTree.false_of_check {T : Steps} {n : ℕ} (hT : ∀ i < n, ¬ ∀ b, (T.mask i).testBit b → Lit V b)
    {rules : List (List (List ℕ))} (hR : ∀ R ∈ rules, ¬ ∀ l ∈ R, ∃ k ∈ l, Lit V k) :
    ∀ (t : CTree) (st : ℕ), (∀ b, st.testBit b → Lit V b) → t.check T rules n st = true → False
  | .cert i, st, hst, h => by
    have h1 : (CTree.cert i).check T rules n st =
        (Nat.blt i n && force (T.mask i) fun m => Nat.beq (m &&& st) m) := by
      change Bool.rec (motive := fun _ => Bool) false (force (T.mask i) fun m => Nat.beq (m &&& st) m)
        (Nat.blt i n) = _
      cases Nat.blt i n <;> rfl
    rw [h1, force_eq, Bool.and_eq_true, Nat.blt_eq] at h
    refine hT i h.1 fun b hb => hst b ?_
    rw [← Nat.eq_of_beq_eq_true h.2, Nat.testBit_and, Bool.and_eq_true] at hb
    exact hb.2
  | .rule i, st, hst, h => by
    change ruleCheck st (rules.getD i [[]]) = true at h
    rcases lt_or_ge i rules.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi] at h
      refine hR _ (List.getElem_mem hi) fun l hl => ?_
      obtain ⟨k, hk, h1⟩ := List.any_eq_true.1 (List.all_eq_true.1 h l hl)
      exact ⟨k, hk, hst k h1⟩
    · rw [List.getD_eq_default _ _ hi] at h
      simp [ruleCheck] at h
  | .split k t f, st, hst, h => by
    have h1 : (CTree.split k t f).check T rules n st = (Nat.blt (k % 60) 30 &&
        (t.check T rules n (st ||| 2 ^ k) && f.check T rules n (st ||| 2 ^ (k + 30)))) := by
      change Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (force (st ||| 2 ^ (k + 30)) (f.check T rules n)) (force (st ||| 2 ^ k) (t.check T rules n)))
          (Nat.blt (k % 60) 30) = _
      rw [force_eq, force_eq]
      cases Nat.blt (k % 60) 30 <;> cases t.check T rules n (st ||| 2 ^ k) <;> rfl
    rw [h1, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    have h2 : ∀ j, Lit V j → ∀ b, (st ||| 2 ^ j).testBit b → Lit V b := fun j hj b hb => by
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at hb
      rcases hb with hb | rfl
      · exact hst b hb
      · exact hj
    by_cases h3 : Lit V k
    · exact CTree.false_of_check hT hR t _ (h2 k h3) h.1
    · exact CTree.false_of_check hT hR f _ (h2 _ (lit_not (by simpa using h0) h3)) h.2

/-- One step, if those before hold. -/
theorem Steps.mask_spec_aux {C : ℕ → Checker} (hC : ∀ r, ∀ c : Cert, (∀ k ∈ c.lits, k < 120) →
    (C r).cert c = true → ¬ ∀ k ∈ c.lits, Lit V k) {rules : List (List (List ℕ))}
    (hR : ∀ R ∈ rules, ¬ ∀ l ∈ R, ∃ k ∈ l, Lit V k) {root : ℕ} (hroot : ∀ b, root.testBit b → Lit V b)
    {T : Steps} {i : ℕ} (hT : ∀ j < i, ¬ ∀ b, (T.mask j).testBit b → Lit V b) :
    ∀ (t : Steps) (n : ℕ), n ≤ i → t.check C T rules root n = true →
      ¬ ∀ b, (t.mask i).testBit b → Lit V b
  | .cert m r c, _, _, h => by
    change (Nat.beq (maskOf c.lits) m && (c.lits.all (Nat.blt · 120) && (C r).cert c)) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    exact fun h1 => hC r c (fun k hk => by simpa using List.all_eq_true.1 h.2.1 k hk) h.2.2
      fun k hk => h1 k (testBit_maskOf hk)
  | .tree m t, n, hn, h => fun h1 =>
    CTree.false_of_check (fun j hj => hT j (hj.trans_le hn)) hR t (m ||| root) (fun b hb => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hb
      exact hb.elim (h1 b) (hroot b)) h
  | .node m l r, n, hn, h => by
    rw [Steps.check_node, Bool.and_eq_true] at h
    have h2 : (Steps.node m l r).mask i =
        Bool.rec (motive := fun _ => ℕ) (r.mask i) (l.mask i) (Nat.blt i m) := rfl
    rw [h2]
    cases h3 : Nat.blt i m
    · exact Steps.mask_spec_aux hC hR hroot hT r m (not_lt.1 fun h4 => by
        rw [← Nat.blt_eq, h3] at h4; exact absurd h4 (by decide)) h.2
    · exact Steps.mask_spec_aux hC hR hroot hT l n hn h.1

/-- **Steps that check**: the literals of no step all hold. -/
theorem Steps.mask_spec {C : ℕ → Checker} (hC : ∀ r, ∀ c : Cert, (∀ k ∈ c.lits, k < 120) →
    (C r).cert c = true → ¬ ∀ k ∈ c.lits, Lit V k) {rules : List (List (List ℕ))}
    (hR : ∀ R ∈ rules, ¬ ∀ l ∈ R, ∃ k ∈ l, Lit V k) {root : ℕ} (hroot : ∀ b, root.testBit b → Lit V b)
    {T : Steps} (h : T.check C T rules root 0 = true) (i : ℕ) : ¬ ∀ b, (T.mask i).testBit b → Lit V b := by
  induction i using Nat.strong_induction_on with
  | _ i ih => exact Steps.mask_spec_aux hC hR hroot ih T 0 (Nat.zero_le _) h

end ClassPairs

end TilingCanons
