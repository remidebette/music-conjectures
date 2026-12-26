module

public import MusicConjectures.Paths.TurnCheck

/-!
# Blocks whose strands leave at a shifted place

In `TurnBlocks.lean` each strand leaves a block above the place where it enters. Here it leaves
at the place `τ p` above the place `p`, for one permutation `τ` of a layer. After `k` blocks the
closing `s` has become `s τ⁻¹ … τ⁻¹`.

`τ` commutes with the steps that climb. A step that stays in its layer can also be turned round:
`τ` then takes the edge from `p` to `π p` to an edge that arrives at `τ p`. This happens when a
step goes round cycles, and `τ` is a symmetry that reverses some of them.

* `Turns π up τ`: this hypothesis.
* `shift`: the colours moved by `τ`, and `Good.shift`: a good word stays good.
* `Good.insert_shift`: one block; **`Good.repeat_shift`**: any number of blocks.
* `Turn.ShiftGood`: what the kernel checks.
-/

@[expose] public section

namespace TurnBlocks

variable {ν : ℕ} {H : Type*} [DecidableEq H]

variable (π : Fin ν → Equiv.Perm H) (up : Fin ν → Bool)

/-- `τ` takes the edges of each step to edges of the same step, in the same direction for a step
that climbs. -/
def Turns (τ : Equiv.Perm H) : Prop :=
  (∀ i q, (τ (π i q) = π i (τ q) ∧ τ ((π i).symm q) = (π i).symm (τ q)) ∨
    (up i = false ∧ τ (π i q) = (π i).symm (τ q) ∧ τ ((π i).symm q) = π i (τ q))) ∧
  ∀ i, up i = false → ∀ q, π i (π i q) ≠ q

instance [Fintype H] (τ : Equiv.Perm H) : Decidable (Turns π up τ) := by
  unfold Turns; infer_instance

/-- The colours of a row, moved by `τ`: the edge from `p` along the step `i` takes the colour of its
image. -/
def shiftRow (τ : Equiv.Perm H) (r : Row ν H) : Row ν H := fun i p =>
  if τ (π i p) = π i (τ p) then r i (τ p) else r i (τ (π i p))

variable {π up} {τ s : Equiv.Perm H} {w b : ℕ → Row ν H} {n d : ℕ} {κ : Row ν H} {o : H}

omit [DecidableEq H] in
/-- A permutation and its inverse, in the two orders. -/
theorem inv_perm (σ : Equiv.Perm H) (p : H) : σ⁻¹ (σ p) = p ∧ σ (σ⁻¹ p) = p :=
  ⟨σ.symm_apply_apply p, σ.apply_symm_apply p⟩

omit [DecidableEq H] in
theorem Turns.climb (h : Turns π up τ) {i : Fin ν} (hi : up i = true) (q : H) :
    τ (π i q) = π i (τ q) ∧ τ ((π i).symm q) = (π i).symm (τ q) := by
  rcases h.1 i q with h | h
  · exact h
  · rw [hi] at h
    exact absurd h.1 (by decide)

theorem shiftRow_up (h : Turns π up τ) {i : Fin ν} (hi : up i = true) (r : Row ν H) (p : H) :
    shiftRow π τ r i p = r i (τ p) := ite_eq_left (h.climb hi p).1

/-- When the step is turned round at `q`, so are the edge from `q` and the edge to `q`. -/
theorem shiftRow_turned (h : Turns π up τ) {i : Fin ν} (hi : up i = false) {q : H}
    (h1 : τ (π i q) = (π i).symm (τ q)) (h2 : τ ((π i).symm q) = π i (τ q)) (r : Row ν H) :
    shiftRow π τ r i q = r i ((π i).symm (τ q)) ∧ shiftRow π τ r i ((π i).symm q) = r i (τ q) := by
  constructor
  · rw [shiftRow, ite_eq_right, h1]
    rw [h1]
    intro e
    exact h.2 i hi ((π i).symm (τ q)) (by rw [Equiv.apply_symm_apply, ← e])
  · rw [shiftRow, ite_eq_right, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply, h2]
    exact fun e => h.2 i hi (τ q) e.symm

/-- The move that `τ` makes of a move from `q`. -/
def turned (π : Fin ν → Equiv.Perm H) (τ : Equiv.Perm H) (q : H) (m : Fin ν × Bool) :
    Fin ν × Bool :=
  if τ (π m.1 q) = π m.1 (τ q) then m else (m.1, !m.2)

theorem turned_turned (q : H) (m : Fin ν × Bool) : turned π τ q (turned π τ q m) = m := by
  unfold turned
  split_ifs <;> simp_all

theorem Two.shift (h : Turns π up τ) {κ κ' r : Row ν H} (hr : Two π up κ r)
    (hk : ∀ i, up i = true → ∀ q, κ' i ((π i).symm q) = κ i ((π i).symm (τ q))) :
    Two π up κ' (shiftRow π τ r) := by
  intro q c
  rw [← hr (τ q) c]
  refine Finset.card_nbij' (turned π τ q) (turned π τ q) ?_ ?_ (fun m _ => turned_turned q m)
    fun m _ => turned_turned q m
  all_goals
    intro m hm
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm ⊢
    rw [← hm]
  · exact (near_shift h hk q m).symm
  · rw [near_shift h hk q (turned π τ q m), turned_turned]
where
  near_shift (h : Turns π up τ) {κ κ' r : Row ν H}
      (hk : ∀ i, up i = true → ∀ q, κ' i ((π i).symm q) = κ i ((π i).symm (τ q))) (q : H)
      (m : Fin ν × Bool) :
      near π up κ' (shiftRow π τ r) q m = near π up κ r (τ q) (turned π τ q m) := by
    obtain ⟨i, a⟩ := m
    cases hi : up i
    · by_cases e : τ (π i q) = π i (τ q)
      · have e' : τ ((π i).symm q) = (π i).symm (τ q) := by
          rcases h.1 i q with h1 | h1
          · exact h1.2
          · exact absurd (h1.2.1.symm.trans e) fun e => h.2 i hi ((π i).symm (τ q)) (by
              rw [Equiv.apply_symm_apply, ← e])
        have e1 : shiftRow π τ r i ((π i).symm q) = r i ((π i).symm (τ q)) := by
          rw [shiftRow, ite_eq_left (by rw [Equiv.apply_symm_apply, e', Equiv.apply_symm_apply]),
            e']
        cases a <;> simp [near, turned, e, hi, e1]
        rw [shiftRow, ite_eq_left e]
      · obtain ⟨h1, h2⟩ : τ (π i q) = (π i).symm (τ q) ∧ τ ((π i).symm q) = π i (τ q) := by
          rcases h.1 i q with h1 | h1
          exacts [absurd h1.1 e, h1.2]
        obtain ⟨e1, e2⟩ := shiftRow_turned h hi h1 h2 r
        cases a <;> simp [near, turned, e, hi, e1, e2]
    · have e := (h.climb hi q).1
      cases a <;> simp [near, turned, e, hi, hk i hi, shiftRow_up h hi]

/-- **A good word stays good when `τ` moves its colours.** -/
theorem Good.shift (h : Good π up o w n s) (ht : Turns π up τ)
    (hs : ∀ p, τ (s p) = s (τ p)) :
    Good π up (τ.symm o) (fun l => shiftRow π τ (w l)) n s := by
  have hs' : ∀ p, τ (s.symm p) = s.symm (τ p) := fun p => by
    rw [Equiv.eq_symm_apply, ← hs, Equiv.apply_symm_apply]
  refine ⟨fun l hl => Two.shift ht (h.1 l hl) fun i hi q => ?_, fun c F hF hc l hl p => ?_⟩
  · unfold below
    split_ifs
    · simp only [shiftRow_up ht hi, Equiv.apply_symm_apply]
      rw [(ht.climb hi _).2, hs']
    · simp only [shiftRow_up ht hi]
      rw [(ht.climb hi _).2]
  · have back : ∀ q, τ.symm (s q) = s (τ.symm q) := fun q => by
      rw [Equiv.symm_apply_eq, hs, Equiv.apply_symm_apply]
    have key := h.2 c (fun l q => F l (τ.symm q)) (fun l hl i q hq => ?_) fun q => by
      simp only [hc, back]
    · have := key l hl (τ p)
      simpa using this
    · -- the edge from `q` is the image of an edge from `τ⁻¹ q`, or of one that arrives there
      obtain ⟨p, rfl⟩ := τ.surjective q
      simp only [Equiv.symm_apply_apply]
      rcases ht.1 i p with ⟨h1, -⟩ | ⟨hi, h1, h2⟩
      · rw [← h1, Equiv.symm_apply_apply]
        exact hF l hl i p ((ite_eq_left h1).trans hq)
      · rw [← h2, Equiv.symm_apply_apply]
        have := hF l hl i ((π i).symm p) ((shiftRow_turned ht hi h1 h2 (w l)).2.trans hq)
        rw [Equiv.apply_symm_apply] at this
        rw [hi] at this ⊢
        exact this.symm

/-! ### Insertion -/

/-- `b` can be inserted after a word that ends with the colours `κ`; its strands leave at `τ p`. -/
def ShiftBlock (π : Fin ν → Equiv.Perm H) (up : Fin ν → Bool) (b : ℕ → Row ν H) (d : ℕ)
    (κ : Row ν H) (τ : Equiv.Perm H) : Prop :=
  0 < d ∧ (∀ i, up i = true → ∀ p, b (d - 1) i (τ p) = κ i p) ∧
    (∀ l < d, Two π up (if l = 0 then κ else b (l - 1)) (b l)) ∧
    ∀ c F, Keeps π up b d c F →
      (∀ i p, up i = true → κ i p = c → F 0 (π i p) = F d (τ (π i p))) ∧
        ∀ l < d, ∀ q, ∃ i p, up i = true ∧ κ i p = c ∧ F l q = F 0 (π i p)

omit [DecidableEq H] in
/-- **A shifted block added to a good word.** -/
theorem Good.insert_shift (h : Good π up o w n s) (hn : 0 < n) (ht : Turns π up τ)
    (hw : ∀ i, up i = true → w (n - 1) i = κ i) (B : ShiftBlock π up b d κ τ) :
    Good π up o (app w b n) (n + d) (s * τ⁻¹) := by
  obtain ⟨hd, hb, two, pass⟩ := B
  have lo : ∀ {l}, l < n → app w b n l = w l := fun h => ite_eq_left h
  have hi : ∀ l, app w b n (n + l) = b l := fun l => by simp [app]
  have last : app w b n (n + d - 1) = b (d - 1) := by
    rw [show n + d - 1 = n + (d - 1) by omega, hi]
  have hst' : ∀ p, (s * τ⁻¹).symm p = τ (s.symm p) := fun p => by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, (inv_perm τ _).1,
      Equiv.apply_symm_apply]
  refine ⟨fun l hl => ?_, fun c F hF hs => ?_⟩
  · rcases Nat.lt_or_ge l n with hl' | hl'
    · rw [lo hl']
      refine (h.1 l hl').congr fun i hi' => ?_
      unfold below
      split_ifs
      · funext q
        change w (n - 1) i _ = app w b n (n + d - 1) i _
        rw [last, hst', ← (ht.climb hi' _).2, hb i hi', hw i hi']
      · rw [lo (by omega)]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl'
      rw [hi]
      refine (two l (by omega)).congr fun i hi' => ?_
      rw [show below π (app w b n) (n + d) (s * τ⁻¹) (n + l) = app w b n (n + l - 1) from
        ite_eq_right (by omega)]
      by_cases h0 : l = 0
      · subst h0
        rw [Nat.add_zero, lo (by omega), hw i hi']
        rfl
      · rw [ite_eq_right h0, show n + l - 1 = n + (l - 1) by omega, hi]
  · obtain ⟨p1, p2⟩ := pass c (fun l => F (n + l)) fun l hl i p hc => by
      have := hF (n + l) (by omega) i p (by rw [hi]; exact hc)
      rwa [Nat.add_assoc] at this
    -- the word without the block
    have key := h.2 c (fun l p => if l < n then F l p else F (n + d) (τ p)) (fun l hl i p hc => ?_)
      (fun p => ?_)
    · have base : ∀ l < n, ∀ p, F l p = F 0 o := fun l hl p => by simpa [hl, hn] using key l hl p
      intro l hl p
      rcases Nat.lt_or_ge l n with hl' | hl'
      · exact base l hl' p
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl'
        obtain ⟨i, q, hi', hc, k⟩ := p2 l (by omega) p
        rw [← hw i hi'] at hc
        have := hF (n - 1) (by omega) i q (by rw [lo (by omega)]; exact hc)
        rw [hi', show n - 1 + true.toNat = n by simp; omega] at this
        exact k.trans (this.symm.trans (base _ (by omega) q))
    · have k := hF l (by omega) i p (by rw [lo hl]; exact hc)
      simp only [hl, ite_true]
      split_ifs with h1
      · exact k
      · have hi' : up i = true := by
          cases h2 : up i
          · rw [h2] at h1
            exact absurd hl h1
          · rfl
        rw [hi'] at k h1
        obtain rfl : l = n - 1 := by rw [Bool.toNat_true] at h1; omega
        rw [show n - 1 + true.toNat = n by simp; omega] at k
        rw [k]
        exact p1 i p hi' (by rw [← hw i hi']; exact hc)
    · have := hs (τ p)
      rw [Equiv.Perm.mul_apply, (inv_perm τ p).1] at this
      simpa [hn] using this

/-- **Any number of shifted blocks.** -/
theorem Good.repeat_shift (h : Good π up o w n s) (hn : 0 < n) (ht : Turns π up τ)
    (hst : ∀ p, τ (s p) = s (τ p)) (hw : ∀ i, up i = true → w (n - 1) i = κ i)
    (B : ShiftBlock π up b d κ τ) (k : ℕ) : ∃ (o' : H) (w' : ℕ → Row ν H),
      Good π up o' w' (n + k * d) (s * (τ ^ k)⁻¹) ∧
        ∀ i, up i = true → w' (n + k * d - 1) i = κ i := by
  induction k with
  | zero => exact ⟨o, w, by simpa using ⟨h, hw⟩⟩
  | succ k ih =>
    obtain ⟨o', w', h1, h2⟩ := ih
    have com : ∀ (j : ℕ) p, τ ((τ ^ j) p) = (τ ^ j) (τ p) := fun j p => by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', pow_succ]
    have com' : ∀ (j : ℕ) p, τ ((τ ^ j)⁻¹ p) = (τ ^ j)⁻¹ (τ p) := fun j p => by
      rw [Equiv.Perm.eq_inv_iff_eq, ← com, (inv_perm _ p).2]
    have e : s * (τ ^ k)⁻¹ * τ⁻¹ = s * (τ ^ (k + 1))⁻¹ := by
      rw [mul_assoc, ← mul_inv_rev, ← pow_succ']
    have g := h1.insert_shift (by omega) ht h2 B
    rw [e] at g
    have c2 : ∀ p, τ ((s * (τ ^ (k + 1))⁻¹) p) = (s * (τ ^ (k + 1))⁻¹) (τ p) := fun p => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hst, com']
    rw [show n + (k + 1) * d = n + k * d + d by ring]
    refine ⟨_, _, g.shift ht c2, fun i hi => ?_⟩
    funext p
    rw [shiftRow_up ht hi, show n + k * d + d - 1 = n + k * d + (d - 1) by have := B.1; omega]
    have : app w' b (n + k * d) (n + k * d + (d - 1)) = b (d - 1) := by simp [app]
    rw [this]
    exact B.2.1 i hi p

/-! ### What the kernel checks -/

namespace Turn

variable [NeZero ν] (T : Turn) (π : Fin ν → Equiv.Perm H) (up : Fin ν → Bool) (s τ : Equiv.Perm H)
  (o : H) (num : H → ℕ)

/-- The colours that enter the block. -/
def enter : Row ν H := fun i p => word ν num T.block (T.d - 1) i (τ p)

/-- The walk through the block from an edge that enters. -/
def shiftPass (i : Fin ν) (p : H) : List (ℕ × H) :=
  trace π up (word ν num T.block) T.d none (T.enter τ num i p)
    ((T.strand.getD i.val []).getD (num p) []) (0, π i p)

/-- The place `q` of the layer `l` of the block is on a walk of the colour `c`. -/
def ShiftMet (c : Fin ν) (l : ℕ) (q : H) : Prop :=
  ∃ i, ∃ p, up i = true ∧ T.enter τ num i p = c ∧ (l, q) ∈ T.shiftPass π up τ num i p

/-- What the kernel checks. -/
def ShiftGood : Prop :=
  0 < T.n ∧ 0 < T.d ∧
    ((∀ i, up i = true → ∀ p, word ν num T.start (T.n - 1) i p = T.enter τ num i p) ∧
      (∀ l < T.n, Two π up (below π (word ν num T.start) T.n s l) (word ν num T.start l)) ∧
      ∀ l < T.d, Two π up (if l = 0 then T.enter τ num else word ν num T.block (l - 1))
        (word ν num T.block l)) ∧
    T.Joined π up s o num ∧
    (∀ i, up i = true → ∀ p, (T.d, τ (π i p)) ∈ T.shiftPass π up τ num i p) ∧
    ∀ c, ∀ l < T.d, ∀ q, T.ShiftMet π up τ num c l q

instance [Fintype H] (c : Fin ν) (l : ℕ) (q : H) : Decidable (T.ShiftMet π up τ num c l q) := by
  unfold ShiftMet
  infer_instance

instance [Fintype H] : Decidable (T.ShiftGood π up s τ o num) := by
  unfold ShiftGood; infer_instance

variable {T π up s τ o num}

omit [DecidableEq H] in
theorem ShiftGood.start (h : T.ShiftGood π up s τ o num) :
    TurnBlocks.Good π up o (word ν num T.start) T.n s :=
  ⟨h.2.2.1.2.1, fun c => one_of_trace (h.2.2.2.1 c)⟩

omit [DecidableEq H] in
theorem ShiftGood.block (h : T.ShiftGood π up s τ o num) :
    ShiftBlock π up (word ν num T.block) T.d (T.enter τ num) τ := by
  refine ⟨h.2.1, fun _ _ _ => rfl, h.2.2.1.2.2, fun c F hF => ?_⟩
  have hs : ∀ t ∈ (none : Option (Equiv.Perm H)), ∀ p, F T.d p = F 0 (t p) := by simp
  refine ⟨fun i p hi hc => ?_, fun l hl q => ?_⟩
  · have := h.2.2.2.2.1 i hi p
    rw [shiftPass, hc] at this
    exact (trace_eq hF hs this).symm
  · obtain ⟨i, p, hi, hc, k⟩ := h.2.2.2.2.2 c l hl q
    rw [shiftPass, hc] at k
    exact ⟨i, p, hi, hc, trace_eq hF hs k⟩

/-- **A start and a shifted block that the kernel has checked**, for any number `k` of blocks. -/
theorem ShiftGood.isHamiltonDecomposableInto {A : Type*} [Finite A] {G : SimpleGraph A}
    {P : Fin ν → Equiv.Perm A} (h : T.ShiftGood π up s τ o num) (ht : Turns π up τ)
    (hst : ∀ p, τ (s p) = s (τ p)) (k : ℕ) (f : ℕ → H → A)
    (bij : Function.Bijective fun a : Fin (T.n + k * T.d) × H => f a.1 a.2)
    (hs : ∀ p, f (T.n + k * T.d) p = f 0 (s ((τ ^ k)⁻¹ p)))
    (hP : ∀ l < T.n + k * T.d, ∀ i p, P i (f l p) = f (l + (up i).toNat) (π i p))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move P x m) (inj : ∀ x, Function.Injective (move P x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G ν := by
  obtain ⟨o', w', g, -⟩ := h.start.repeat_shift h.1 ht hst
    (fun i hi => funext (h.2.2.1.1 i hi)) h.block k
  exact isHamiltonDecomposableInto_of_good g (Nat.add_pos_left h.1 _) f bij hs hP hG inj

end Turn

end TurnBlocks
