module

public import MusicConjectures.Metre.SevenTwenty.SpectralPairTree
import all MusicConjectures.Metre.SevenTwenty.PackedFarkas

/-!
# Spectral rhythms of one size, by contradictions between orders that are used again

`SpectralPairTree.lean` proves that every spectral rhythm of `k` onsets on `n` pulses tiles by one case tree on the
orders of the differences, with a combination of inequalities at each leaf. Here the same inequalities (`Fact`) are
used once for each contradiction, and the contradictions are used many times.

* A *literal* is a number: "order number `j` occurs", or "does not occur", on one of the two sides of the pair
  (`PairSteps.Lit`).
* A *step* (`PairSteps.Steps`) says that some literals do not all hold. Its proof is a combination of inequalities; or
  the bound on the powers of a prime `p` that occur (at most the exponent of `p` in `k`); or a case tree
  (`PairSteps.CTree`) whose leaves name steps before it; or a chain of steps before it, each of which gives one more
  literal (`PairSteps.chainCheck`).
* `TilingCanons.PairSteps.exists_isTiling_of_check`: if the steps check and one of them has no literal, every spectral
  rhythm of `k` onsets on `n` pulses tiles.

An inequality may be multiplied by a fraction, the coefficients being rounded up (`PairSteps.rowBy`): those of a large
order would not fit in the packed numbers of `PackedFarkas.lean` otherwise, and very small ones need large multipliers.

The steps and the trees follow `SevenTwenty/SpectralClassTree.lean`, where the counts are finer and the length is 720.
-/

@[expose] public section

namespace TilingCanons

open ZMod PackedFarkas

namespace PairSteps

variable (c : Cycle)

/-! ### Inequalities times a fraction -/

/-- The coefficients of an inequality; the entry 0 is the constant. -/
def coef (f : Fact) (j : ℕ) : ℤ :=
  if j = 0 then c.k * c.weight f 1 - c.bound f else c.weight f (c.ord j)

/-- A coefficient times `u / t`, rounded up: the inequality stays true, as the counts are not negative. -/
def coefBy (f : Fact) (u t j : ℕ) : ℤ := -(-(u * coef c f j) / t)

/-- The row of an inequality times `u / t`. -/
def rowBy (f : Fact) (u t : ℕ) : Row where
  val := pack (fun j => (coefBy c f u t j + 16384).toNat) c.size + 2 ^ (40 * c.size)
  need := c.need f
  any := c.any f
  only := f.isClause

/-- The coefficients are small enough. -/
def SmallBy (f : Fact) (u t : ℕ) : Prop :=
  t ≠ 0 ∧ ∀ j < c.size, -16384 ≤ coefBy c f u t j ∧ coefBy c f u t j ≤ 16384

instance (f : Fact) (u t : ℕ) : Decidable (SmallBy c f u t) := by unfold SmallBy; infer_instance

/-- The data are those of the cycle. -/
def Compiled (P : Data (Fact × ℕ × ℕ)) : Prop :=
  P.base = 2 ^ (40 * c.size) ∧ P.half = pack (fun _ => 2 ^ 39) c.size ∧
    P.off = pack (fun _ => 16384) c.size ∧ P.moves = [] ∧
      P.rows.All fun f r => c.Ok f.1 ∧ SmallBy c f.1 f.2.1 f.2.2 ∧ r = rowBy c f.1 f.2.1 f.2.2

variable {c}

theorem rowBy_holds [NeZero c.n] {V : Bool → Finset (ZMod c.n)} (hc : c.Valid)
    (hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s)) (hk : ∀ s, (V s).card = c.k) {f : Fact} {u t : ℕ}
    (hT : f.isClause = true → ¬ ∃ C, IsTiling (V true) C) (hf : c.Ok f) (hs : SmallBy c f u t) :
    (rowBy c f u t).Holds c.size (Cycle.count V) := by
  intro s h1 h2 h3
  obtain ⟨ht, hs⟩ := hs
  refine ⟨_, hs, rfl, ?_⟩
  have h := Cycle.bound_le hc hV hk hT hf h1 h2 h3
  rw [← Cycle.sum_ord hc fun d => c.weight f d * pairsGcd (V s) (c.n / d)] at h
  have h0 : 0 ≤ ∑ j ∈ Finset.range c.size, coef c f j * Cycle.count V s j := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Cycle.size_pos hc)
    rw [zero_add] at hm
    rw [hm, Finset.sum_range_succ'] at h ⊢
    rw [Finset.sum_congr rfl (g := fun j => c.weight f (c.ord (j + 1)) *
      (pairsGcd (V s) (c.n / c.ord (j + 1)) : ℤ)) fun j hj => by
        have := Finset.mem_range.1 hj
        rw [coef, ite_eq_right j.succ_ne_zero, Cycle.count, ite_eq_right (by lia)]]
    rw [hc.2.1, Nat.div_one, pairsGcd_self, hk] at h
    rw [coef, ite_eq_left rfl, Cycle.count, ite_eq_left (Or.inl rfl)]
    push_cast
    linarith
  have ht' : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have h4 : u * ∑ j ∈ Finset.range c.size, coef c f j * Cycle.count V s j ≤
      t * ∑ j ∈ Finset.range c.size, coefBy c f u t j * Cycle.count V s j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
    have := Int.mul_ediv_self_le (x := -(u * coef c f j)) ht'.ne'
    rw [coefBy]
    linarith
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (Int.natCast_nonneg u) h0).trans h4) ht'

/-! ### Literals -/

/-- The side of a literal, for `D` orders: the first below `2 D`. -/
def litSide (D k : ℕ) : Bool := Nat.blt k (2 * D)

/-- Whether the literal says that an order occurs. -/
def litPos (D k : ℕ) : Bool := Nat.blt (k % (2 * D)) D

/-- The literal number `k`: on each side, the orders occur, then the orders do not occur. -/
def Lit [NeZero c.n] (V : Bool → Finset (ZMod c.n)) (k : ℕ) : Prop :=
  if litPos c.size k then Cycle.count V (litSide c.size k) (k % c.size) ≠ 0
  else Cycle.count V (litSide c.size k) (k % c.size) = 0

/-- What a literal says, as a bit of `PackedFarkas.Known`. -/
def litBit (D k : ℕ) : ℕ := 2 ^ pos (bif litPos D k then D + k % D else k % D)

/-- What is known of the side `s` under some literals. -/
def known (D : ℕ) (s : Bool) : List ℕ → ℕ
  | [] => 0
  | k :: l => bif litSide D k == s then known D s l ||| litBit D k else known D s l

/-- The mask of a list of literals. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | k :: l => maskOf l ||| 2 ^ k

theorem testBit_maskOf {l : List ℕ} {b : ℕ} (h : b ∈ l) : (maskOf l).testBit b := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr Nat.testBit_two_pow_self
    · exact Or.inl (ih h)

/-! ### The steps -/

/-- A case tree: a leaf names a step, a split is on a literal that says that an order occurs, first true, then
false. -/
inductive CTree
  | step (i : ℕ)
  | split (k : ℕ) (t f : CTree)

/-- The steps of a proof, in a binary tree. Each has a mask, the set of literals that it says do not all hold. -/
inductive Steps
  /-- A combination of inequalities on the side `s`: `code` lists the rows and the multipliers, of `w` bits. -/
  | cert (m : ℕ) (lits : List ℕ) (s : Bool) (w code : ℕ)
  /-- Too many powers of `p` occur, `p ^ a` being the largest that divides the length. -/
  | power (m : ℕ) (s : Bool) (p a : ℕ) (J : List ℕ)
  /-- A case tree that uses the steps before. -/
  | tree (m : ℕ) (t : CTree)
  /-- A chain of `len` steps before: `code` has 24 bits for each, 8 for a literal, then 16 for the number of the step.
  With the literals known so far, the step says that the literal does not hold, and its opposite is known from there
  on; the last step is a contradiction. -/
  | chain (m len code : ℕ)
  /-- The left part holds the steps with a number below `m`. -/
  | node (m : ℕ) (l r : Steps)

/-- The mask of step number `i`. -/
noncomputable def Steps.mask (t : Steps) (i : ℕ) : ℕ :=
  Steps.rec (fun m _ _ _ _ => m) (fun m _ _ _ _ => m) (fun m _ => m) (fun m _ _ => m)
    (fun m _ _ l r => Bool.rec r l (Nat.blt i m)) t

/-- Checks a case tree that uses the steps below `n`, `st` being the mask of the literals known. -/
noncomputable def CTree.check (D : ℕ) (T : Steps) (n : ℕ) (t : CTree) : ℕ → Bool :=
  CTree.rec (fun i st => Bool.rec false (force (T.mask i) fun m => Nat.beq (m &&& st) m) (Nat.blt i n))
    (fun k _ _ t f st => Bool.rec false (Bool.rec false (force (st ||| 2 ^ (k + D)) f)
      (force (st ||| 2 ^ k) t)) (litPos D k)) t

/-- The number of the opposite literal. -/
def opp (D k : ℕ) : ℕ := bif litPos D k then k + D else k - D

/-- Checks a chain that uses the steps below `n`, `st` being the mask of the literals known. -/
noncomputable def chainCheck (D : ℕ) (T : Steps) (n len : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih code st =>
    Bool.rec false
      (force (T.mask (code / 256 % 65536)) fun m =>
        Bool.rec
          (Bool.rec false (force (st ||| 2 ^ opp D (code % 256)) (ih (code / 16777216)))
            (Nat.beq (m &&& (st ||| 2 ^ (code % 256))) m))
          true (Nat.beq (m &&& st) m))
      (Nat.blt (code / 256 % 65536) n)) len

variable (c) in
/-- Checks a combination of inequalities. -/
noncomputable def certCheck (P : Data (Fact × ℕ × ℕ)) (l : List ℕ) (s : Bool) (w code : ℕ) : Bool :=
  force (known c.size s l) fun a => force (known c.size (!s) l) fun b =>
    P.leaf s a b (2 ^ w) (2 ^ (w + 8)) 128 code 0

variable (c) in
/-- Checks that the orders `J` are too many powers of `p`. -/
def powerCheck (p a : ℕ) (J : List ℕ) : Prop :=
  p.Prime ∧ p ^ a ∣ c.n ∧ J.Nodup ∧ (∀ j ∈ J, j < c.size ∧ j ≠ 0 ∧ c.ord j ∣ p ^ a) ∧ ¬ p ^ J.length ∣ c.k

instance (p a : ℕ) (J : List ℕ) : Decidable (powerCheck c p a J) := by unfold powerCheck; infer_instance

variable (c) in
/-- Checks the steps of the part `t` of `T`, the first having number `n`. -/
noncomputable def Steps.check (P : Data (Fact × ℕ × ℕ)) (t T : Steps) : ℕ → Bool :=
  Steps.rec (fun m l s w code _ => Nat.beq (maskOf l) m && certCheck c P l s w code)
    (fun m s p a J _ => Nat.beq (maskOf (J.map fun j => bif s then j else 2 * c.size + j)) m &&
      decide (powerCheck c p a J))
    (fun m t n => t.check c.size T n m) (fun m len code n => chainCheck c.size T n len code m)
    (fun m _ _ l r n => Bool.rec false (r m) (l n)) t

theorem Steps.check_node (P : Data (Fact × ℕ × ℕ)) (T : Steps) (m n : ℕ) (l r : Steps) :
    (Steps.node m l r).check c P T n = (l.check c P T n && r.check c P T m) := by
  change Bool.rec (motive := fun _ => Bool) false (r.check c P T m) (l.check c P T n) = _
  cases l.check c P T n <;> rfl

/-! ### Soundness -/

section Sound

variable [NeZero c.n] {V : Bool → Finset (ZMod c.n)}

theorem known_litBit (hD : 0 < c.size) {k : ℕ} (h : Lit V k) (b : ℕ) (hb : (litBit c.size k).testBit b) :
    Known c.size (Cycle.count V) (litSide c.size k) b := by
  have hj := Nat.mod_lt k hD
  rw [litBit, Nat.testBit_two_pow, decide_eq_true_iff] at hb
  unfold Lit at h
  cases h1 : litPos c.size k <;> rw [h1] at h hb
  · exact Or.inl ⟨_, hj, hb.symm, by simpa using h⟩
  · exact Or.inr (Or.inl ⟨_, hj, hb.symm, by simpa using h⟩)

theorem known_known (hD : 0 < c.size) (s : Bool) : ∀ l : List ℕ, (∀ k ∈ l, Lit V k) →
    ∀ b, (known c.size s l).testBit b → Known c.size (Cycle.count V) s b
  | [], _ => by simp [known]
  | k :: l, h => by
    have ih := known_known hD s l fun k hk => h k (List.mem_cons_of_mem _ hk)
    rw [known]
    cases h1 : litSide c.size k == s
    · exact ih
    · have h2 := known_litBit hD (h k List.mem_cons_self)
      rw [beq_iff_eq.1 h1] at h2
      exact Known.of_or ih h2

theorem lit_not {k : ℕ} (hk : litPos c.size k = true) (h : ¬ Lit V k) : Lit V (k + c.size) := by
  have hk' := hk
  rw [litPos, Nat.blt_eq] at hk
  have h4 : 2 * c.size * (k / (2 * c.size)) + k % (2 * c.size) = k := Nat.div_add_mod _ _
  have h1 : litSide c.size (k + c.size) = litSide c.size k := by
    unfold litSide
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
    rcases Nat.eq_zero_or_pos (k / (2 * c.size)) with h5 | h5
    · rw [h5] at h4; lia
    · have := Nat.mul_le_mul_left (2 * c.size) h5
      lia
  have h2 : litPos c.size (k + c.size) = false := by
    rw [litPos, Bool.eq_false_iff, ne_eq, Nat.blt_eq, not_lt]
    rw [show k + c.size = k % (2 * c.size) + c.size + 2 * c.size * (k / (2 * c.size)) by lia,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
    lia
  unfold Lit at h ⊢
  rw [hk'] at h
  rw [h2, h1, Nat.add_mod_right]
  simpa using h

/-- A combination that checks: its literals do not all hold. -/
theorem not_forall_of_cert (hc : c.Valid) {P : Data (Fact × ℕ × ℕ)} (hP : P.Holds c.size (Cycle.count V)) {l : List ℕ}
    {s : Bool} {w code : ℕ} (h : certCheck c P l s w code = true) : ¬ ∀ k ∈ l, Lit V k := by
  intro hk
  have hD := Cycle.size_pos hc
  rw [certCheck, force_eq, force_eq] at h
  refine Data.leaf_sound hP hD (by simp [Cycle.count]) (known_known hD _ _ hk) (known_known hD _ _ hk) _ _ _ _ _
    ⟨0, fun _ => 0, fun _ => 0, fun _ _ => by simp, ?_, by simp⟩ h
  have := pack_mul 0 (fun _ => 0) c.size
  simp only [zero_mul] at this
  rw [this]; simp

/-- No more powers of `p` occur than the exponent of `p` in the number of onsets. -/
theorem not_forall_of_power (hc : c.Valid) (hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s))
    (hk : ∀ s, (V s).card = c.k) {p a : ℕ} {J : List ℕ} (h : powerCheck c p a J) (s : Bool) :
    ¬ ∀ j ∈ J, Cycle.count V s j ≠ 0 := by
  classical
  obtain ⟨hp, ha, hJ, hj, hpk⟩ := h
  intro h0
  have hV' : ZMod.IsSpectralPair (V !s) (V s) := by simpa only [Bool.not_not] using hV !s
  have h1 : ∀ j ∈ J, ∃ u ∈ levels p a (V !s), c.ord j = p ^ u := fun j hjJ => by
    obtain ⟨hj1, hj2, hj3⟩ := hj j hjJ
    have h2 : c.ord j ≠ 1 := fun h => hj2 (Cycle.ord_inj hc hj1 (Cycle.size_pos hc) (h.trans hc.2.1.symm))
    have h3 := h0 j hjJ
    rw [Cycle.count, ite_eq_right (by lia)] at h3
    have h4 := Cycle.cyclotomic_dvd_of_pairsGcd hV' (Cycle.ord_dvd hc hj1) h2 h3
    obtain ⟨u, hu, hu'⟩ := (Nat.dvd_prime_pow hp).1 hj3
    rw [hu'] at h2 h4
    exact ⟨u, mem_levels.2 ⟨⟨Nat.pos_of_ne_zero fun h => h2 (by simp [h]), hu⟩, h4⟩, hu'⟩
  choose! u hu hu' using h1
  have h5 : J.length ≤ (levels p a (V !s)).card := by
    rw [← List.toFinset_card_of_nodup hJ]
    refine Finset.card_le_card_of_injOn u (fun j hj => hu j (by simpa using hj)) fun i hi j hj' h => ?_
    have hi := List.mem_toFinset.1 (Finset.mem_coe.1 hi)
    have hj' := List.mem_toFinset.1 (Finset.mem_coe.1 hj')
    exact Cycle.ord_inj hc (hj i hi).1 (hj j hj').1 (by rw [hu' i hi, hu' j hj', h])
  exact hpk (hk (!s) ▸ (pow_dvd_pow p h5).trans (pow_card_levels_dvd hp ha _))

/-- A case tree that checks is a contradiction. -/
theorem CTree.false_of_check {T : Steps} {n : ℕ} (hT : ∀ i < n, ¬ ∀ b, (T.mask i).testBit b → Lit V b) :
    ∀ (t : CTree) (st : ℕ), (∀ b, st.testBit b → Lit V b) → t.check c.size T n st = true → False
  | .step i, st, hst, h => by
    have h1 : (CTree.step i).check c.size T n st =
        (Nat.blt i n && force (T.mask i) fun m => Nat.beq (m &&& st) m) := by
      change Bool.rec (motive := fun _ => Bool) false (force (T.mask i) fun m => Nat.beq (m &&& st) m)
        (Nat.blt i n) = _
      cases Nat.blt i n <;> rfl
    rw [h1, force_eq, Bool.and_eq_true, Nat.blt_eq] at h
    refine hT i h.1 fun b hb => hst b ?_
    rw [← Nat.eq_of_beq_eq_true h.2, Nat.testBit_and, Bool.and_eq_true] at hb
    exact hb.2
  | .split k t f, st, hst, h => by
    have h1 : (CTree.split k t f).check c.size T n st = (litPos c.size k &&
        (t.check c.size T n (st ||| 2 ^ k) && f.check c.size T n (st ||| 2 ^ (k + c.size)))) := by
      change Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (force (st ||| 2 ^ (k + c.size)) (f.check c.size T n)) (force (st ||| 2 ^ k) (t.check c.size T n)))
          (litPos c.size k) = _
      rw [force_eq, force_eq]
      cases litPos c.size k <;> cases t.check c.size T n (st ||| 2 ^ k) <;> rfl
    rw [h1, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    have h2 : ∀ j, Lit V j → ∀ b, (st ||| 2 ^ j).testBit b → Lit V b := fun j hj b hb => by
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at hb
      rcases hb with hb | rfl
      · exact hst b hb
      · exact hj
    by_cases h3 : Lit V k
    · exact CTree.false_of_check hT t _ (h2 k h3) h.1
    · exact CTree.false_of_check hT f _ (h2 _ (lit_not h0 h3)) h.2

theorem lit_opp (hD : 0 < c.size) {k : ℕ} (h : ¬ Lit V k) : Lit V (opp c.size k) := by
  unfold opp
  cases hk : litPos c.size k
  · have hk' := hk
    rw [litPos, Bool.eq_false_iff, ne_eq, Nat.blt_eq, not_lt] at hk
    have h4 : 2 * c.size * (k / (2 * c.size)) + k % (2 * c.size) = k := Nat.div_add_mod _ _
    have h0 : k % (2 * c.size) < 2 * c.size := Nat.mod_lt _ (by lia)
    have h1 : litSide c.size (k - c.size) = litSide c.size k := by
      unfold litSide
      rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
      rcases Nat.eq_zero_or_pos (k / (2 * c.size)) with h5 | h5
      · rw [h5] at h4; lia
      · have := Nat.mul_le_mul_left (2 * c.size) h5
        lia
    have h2 : litPos c.size (k - c.size) = true := by
      rw [litPos, Nat.blt_eq]
      rw [show k - c.size = k % (2 * c.size) - c.size + 2 * c.size * (k / (2 * c.size)) by lia,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
      lia
    have h3 : (k - c.size) % c.size = k % c.size := (Nat.mod_eq_sub_mod (by lia)).symm
    unfold Lit at h ⊢
    rw [hk'] at h
    rw [Bool.cond_false, h2, h1, h3]
    simpa using h
  · exact lit_not hk h

/-- A chain that checks is a contradiction. -/
theorem false_of_chainCheck (hD : 0 < c.size) {T : Steps} {n : ℕ} (hT : ∀ i < n, ¬ ∀ b, (T.mask i).testBit b → Lit V b) :
    ∀ (len code st : ℕ), (∀ b, st.testBit b → Lit V b) → chainCheck c.size T n len code st = true → False
  | 0, _, _, _, h => Bool.false_ne_true h
  | l + 1, code, st, hst, h => by
    set i := code / 256 % 65536 with hi
    set k := code % 256 with hk
    have h1 : chainCheck c.size T n (l + 1) code st = (Nat.blt i n && (Nat.beq (T.mask i &&& st) (T.mask i) ||
        (Nat.beq (T.mask i &&& (st ||| 2 ^ k)) (T.mask i) &&
          chainCheck c.size T n l (code / 16777216) (st ||| 2 ^ opp c.size k)))) := by
      change Bool.rec (motive := fun _ => Bool) false (force (T.mask i) fun m => Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (force (st ||| 2 ^ opp c.size k)
          (chainCheck c.size T n l (code / 16777216))) (Nat.beq (m &&& (st ||| 2 ^ k)) m)) true
            (Nat.beq (m &&& st) m)) (Nat.blt i n) = _
      rw [force_eq, force_eq]
      cases Nat.blt i n <;> cases Nat.beq (T.mask i &&& st) (T.mask i) <;>
        cases Nat.beq (T.mask i &&& (st ||| 2 ^ k)) (T.mask i) <;> rfl
    have h2 : ∀ s, Nat.beq (T.mask i &&& s) (T.mask i) = true → ∀ b, (T.mask i).testBit b → s.testBit b :=
      fun s h b hb => by
        rw [← Nat.eq_of_beq_eq_true h, Nat.testBit_and, Bool.and_eq_true] at hb
        exact hb.2
    have h3 : ∀ j, Lit V j → ∀ b, (st ||| 2 ^ j).testBit b → Lit V b := fun j hj b hb => by
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at hb
      rcases hb with hb | rfl
      · exact hst b hb
      · exact hj
    rw [h1, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨h0, h | ⟨h, h'⟩⟩ := h
    · exact hT i h0 fun b hb => hst b (h2 _ h b hb)
    · by_cases h4 : Lit V k
      · exact hT i h0 fun b hb => h3 k h4 b (h2 _ h b hb)
      · exact false_of_chainCheck hD hT l _ _ (h3 _ (lit_opp hD h4)) h'

/-- One step, if those before hold. -/
theorem Steps.mask_spec_aux (hc : c.Valid) (hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s))
    (hk : ∀ s, (V s).card = c.k) {P : Data (Fact × ℕ × ℕ)} (hP : P.Holds c.size (Cycle.count V)) {T : Steps} {i : ℕ}
    (hT : ∀ j < i, ¬ ∀ b, (T.mask j).testBit b → Lit V b) :
    ∀ (t : Steps) (n : ℕ), n ≤ i → t.check c P T n = true → ¬ ∀ b, (t.mask i).testBit b → Lit V b
  | .cert m l s w code, _, _, h => by
    change (Nat.beq (maskOf l) m && certCheck c P l s w code) = true at h
    rw [Bool.and_eq_true] at h
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    exact fun h1 => not_forall_of_cert hc hP h.2 fun k hk => h1 k (testBit_maskOf hk)
  | .power m s p a J, _, _, h => by
    change (Nat.beq (maskOf (J.map fun j => bif s then j else 2 * c.size + j)) m &&
      decide (powerCheck c p a J)) = true at h
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    refine fun h1 => not_forall_of_power hc hV hk h.2 s fun j hj => ?_
    have h2 := h1 _ (testBit_maskOf (List.mem_map_of_mem hj))
    have hjD := (h.2.2.2.2.1 j hj).1
    unfold Lit litPos litSide at h2
    cases s
    · have h3 : Nat.blt (2 * c.size + j) (2 * c.size) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; lia
      have h4 : Nat.blt ((2 * c.size + j) % (2 * c.size)) c.size = true := by
        rw [Nat.blt_eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by lia)]; exact hjD
      have h5 : (2 * c.size + j) % c.size = j := by
        rw [show 2 * c.size + j = j + c.size * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjD]
      simpa only [Bool.cond_false, h3, h4, h5, ite_true] using h2
    · have h3 : Nat.blt j (2 * c.size) = true := by rw [Nat.blt_eq]; lia
      have h4 : Nat.blt (j % (2 * c.size)) c.size = true := by
        rw [Nat.blt_eq, Nat.mod_eq_of_lt (by lia)]; exact hjD
      simpa only [Bool.cond_true, h3, h4, Nat.mod_eq_of_lt hjD, ite_true] using h2
  | .tree m t, n, hn, h => fun h1 =>
    CTree.false_of_check (fun j hj => hT j (hj.trans_le hn)) t m h1 h
  | .chain m len code, n, hn, h => fun h1 =>
    false_of_chainCheck (Cycle.size_pos hc) (fun j hj => hT j (hj.trans_le hn)) len code m h1 h
  | .node m l r, n, hn, h => by
    rw [Steps.check_node, Bool.and_eq_true] at h
    have h2 : (Steps.node m l r).mask i =
        Bool.rec (motive := fun _ => ℕ) (r.mask i) (l.mask i) (Nat.blt i m) := rfl
    rw [h2]
    cases h3 : Nat.blt i m
    · exact Steps.mask_spec_aux hc hV hk hP hT r m (not_lt.1 fun h4 => by
        rw [← Nat.blt_eq, h3] at h4; exact absurd h4 (by decide)) h.2
    · exact Steps.mask_spec_aux hc hV hk hP hT l n hn h.1

/-- **Steps that check**: the literals of no step all hold. -/
theorem Steps.mask_spec (hc : c.Valid) (hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s))
    (hk : ∀ s, (V s).card = c.k) {P : Data (Fact × ℕ × ℕ)} (hP : P.Holds c.size (Cycle.count V)) {T : Steps}
    (h : T.check c P T 0 = true) (i : ℕ) : ¬ ∀ b, (T.mask i).testBit b → Lit V b := by
  induction i using Nat.strong_induction_on with
  | _ i ih => exact Steps.mask_spec_aux hc hV hk hP ih T 0 (Nat.zero_le _) h

end Sound

/-- **Steps prove the tilings.** If the steps check and one of them has no literal, every rhythm of `k` onsets on `n`
pulses that has a spectrum tiles. -/
theorem exists_isTiling_of_check [NeZero c.n] (hc : c.Valid) {P : Data (Fact × ℕ × ℕ)} (hP : Compiled c P)
    {T : Steps} (h : T.check c P T 0 = true) {i : ℕ} (hi : T.mask i = 0) {A B : Finset (ZMod c.n)}
    (hAB : ZMod.IsSpectralPair A B) (hA : A.card = c.k) : ∃ C, IsTiling A C := by
  by_contra hT
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  set V : Bool → Finset (ZMod c.n) := fun s => if s then A else B
  have hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s) := fun s => by
    cases s
    · exact hAB.symm
    · exact hAB
  have hk : ∀ s, (V s).card = c.k := fun s => by
    cases s
    · exact hAB.card_eq.symm.trans hA
    · exact hA
  refine Steps.mask_spec hc hV hk ⟨h1, h2, h3, fun s j _ b hb => ?_, fun i => ?_⟩ h i (by simp [hi])
  · rw [h4] at hb; simp at hb
  · obtain ⟨f, hf, hs, hr⟩ := h5.get i
    rw [hr]
    exact rowBy_holds hc hV hk (fun _ => hT) hf hs

end PairSteps

end TilingCanons
