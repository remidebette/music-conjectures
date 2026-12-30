module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic

/-!
# Merging cycles with scattered free adjacent transpositions

On `ZMod m` (`m ≥ 2`), let `L : List (Option (ZMod m))` be a sequence of slots where `some a`
represents the fixed adjacent transposition `Equiv.swap a (a + 1)` and `none` is a free slot.

* **`CycleMerge.exists_fill_single_cycle`**: if `L` has at least `m - 1` free (`none`) slots and
  the parity condition `Equiv.Perm.sign shift * (-1 : ℤˣ) ^ L.length = (-1 : ℤˣ) ^ (m - 1)` holds,
  then there exists a filling `xs : List (ZMod m)` agreeing with `L` on every `some a` slot such
  that `(xs.foldr (fun a p => Equiv.swap a (a + 1) * p) shift)` is a single `m`-cycle
  (`∀ x y, p.SameCycle x y`).

The proof is completely elementary and works for **every** `m ≥ 2` and **every** scattered layout
of the free slots: insert the free slots one by one, merging two adjacent cycles whenever the
current permutation has more than one cycle, and splitting once with `Equiv.swap 0 1` whenever it
already has a single cycle with at least two free slots remaining (forced by parity).
-/

@[expose] public section

namespace CycleMerge

open Equiv.Perm

section Cycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The equivalence relation of lying in the same cycle of `p`. -/
def sameCycleSetoid (p : Equiv.Perm α) : Setoid α :=
  ⟨p.SameCycle, SameCycle.equivalence p⟩

/-- The number of cycles (orbits, including fixed points) of `p`. -/
noncomputable def cycleCount (p : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (sameCycleSetoid p))

omit [DecidableEq α] in
theorem cycleCount_pos [Nonempty α] (p : Equiv.Perm α) : 0 < cycleCount p := by
  classical
  have : Nonempty (Quotient (sameCycleSetoid p)) := ⟨Quotient.mk _ (Classical.arbitrary α)⟩
  exact Nat.card_pos

omit [DecidableEq α] in
theorem cycleCount_le_card (p : Equiv.Perm α) : cycleCount p ≤ Fintype.card α := by
  classical
  have : Finite (Quotient (sameCycleSetoid p)) := Finite.of_surjective _ Quotient.mk_surjective
  have h := Nat.card_le_card_of_surjective (Quotient.mk (sameCycleSetoid p)) Quotient.mk_surjective
  exact h.trans_eq Nat.card_eq_fintype_card

omit [Fintype α] [DecidableEq α] in
theorem cycleCount_eq_one_iff [Nonempty α] (p : Equiv.Perm α) :
    cycleCount p = 1 ↔ ∀ x y : α, p.SameCycle x y := by
  have : Nonempty (Quotient (sameCycleSetoid p)) := ⟨Quotient.mk _ (Classical.arbitrary α)⟩
  constructor
  · intro h x y
    have hsub : Subsingleton (Quotient (sameCycleSetoid p)) :=
      Nat.card_eq_one_iff_exists.1 h |>.elim fun q hq =>
        ⟨fun a b => (hq a).trans (hq b).symm⟩
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (sameCycleSetoid p) x)
      (Quotient.mk (sameCycleSetoid p) y))
  · intro h
    refine Nat.card_eq_one_iff_exists.2 ⟨Quotient.mk _ (Classical.arbitrary α), fun q => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    exact Quotient.sound (h x _)

omit [Fintype α] [DecidableEq α] in
/-- Conjugating a permutation preserves `cycleCount`. -/
theorem cycleCount_conj (p q : Equiv.Perm α) : cycleCount (q * p * q⁻¹) = cycleCount p := by
  have hsc : ∀ x y : α, (q * p * q⁻¹).SameCycle (q x) (q y) ↔ p.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hconj : (q * p * q⁻¹) ^ k = q * p ^ k * q⁻¹ := by
        rw [show q * p * q⁻¹ = q * (p * q⁻¹) from mul_assoc q p q⁻¹, ← mul_assoc, conj_zpow]
      have : ((q * p * q⁻¹) ^ k) (q x) = q y := hk
      rw [hconj] at this
      exact q.injective (by simpa [Equiv.Perm.mul_apply] using this)
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hconj : (q * p * q⁻¹) ^ k = q * p ^ k * q⁻¹ := by
        rw [show q * p * q⁻¹ = q * (p * q⁻¹) from mul_assoc q p q⁻¹, ← mul_assoc, conj_zpow]
      change ((q * p * q⁻¹) ^ k) (q x) = q y
      rw [hconj]; simp [Equiv.Perm.mul_apply, ← hk]
  let f : Quotient (sameCycleSetoid p) → Quotient (sameCycleSetoid (q * p * q⁻¹)) :=
    Quotient.lift (fun x => Quotient.mk _ (q x)) fun x y h => Quotient.sound ((hsc x y).2 h)
  let g : Quotient (sameCycleSetoid (q * p * q⁻¹)) → Quotient (sameCycleSetoid p) :=
    Quotient.lift (fun x => Quotient.mk _ (q⁻¹ x)) fun x y h =>
      Quotient.sound ((hsc (q⁻¹ x) (q⁻¹ y)).1 (by
        have h1 : q (q⁻¹ x) = x := q.apply_symm_apply x
        have h2 : q (q⁻¹ y) = y := q.apply_symm_apply y
        rwa [h1, h2]))
  have e : Quotient (sameCycleSetoid p) ≃ Quotient (sameCycleSetoid (q * p * q⁻¹)) :=
    ⟨f, g,
      fun c => by obtain ⟨x, rfl⟩ := Quotient.mk_surjective c; exact Quotient.sound (by simp),
      fun c => by obtain ⟨x, rfl⟩ := Quotient.mk_surjective c; exact Quotient.sound (by simp)⟩
  exact (Nat.card_congr e).symm

/-- `cycleCount (l * r) = cycleCount (r * l)`. -/
theorem cycleCount_mul_comm (l r : Equiv.Perm α) : cycleCount (l * r) = cycleCount (r * l) := by
  have := cycleCount_conj (l * r) r
  rw [show r * (l * r) * r⁻¹ = r * l by group] at this
  exact this.symm

omit [Fintype α] [DecidableEq α] in
private lemma iterate_eq_pow_apply (p : Equiv.Perm α) (n : ℕ) (x : α) :
    p^[n] x = (p ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ih]

private lemma exists_nat_iterate_eq_zpow (p : Equiv.Perm α) (k : ℤ) (x : α) :
    ∃ n : ℕ, p^[n] x = (p ^ k) x := by
  have ho := orderOf_pos p
  refine ⟨(k % (orderOf p : ℤ)).toNat, ?_⟩
  have hnonneg : 0 ≤ k % (orderOf p : ℤ) := Int.emod_nonneg k (by omega)
  have hpk : p ^ k = p ^ (k % (orderOf p : ℤ)) := by
    conv_lhs => rw [show k = k % orderOf p + orderOf p * (k / orderOf p) by
      have := Int.emod_add_mul_ediv k (orderOf p); omega]
    rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  rw [hpk, show p ^ (k % (orderOf p : ℤ)) = p ^ ((k % (orderOf p : ℤ)).toNat) by
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]]
  exact iterate_eq_pow_apply p _ x

/-- If `a` and `b` are in different cycles of `p`, multiplying on the right by `swap a b`
reduces `cycleCount` by 1 (merges their two cycles). -/
theorem cycleCount_mul_swap_of_not_sameCycle (p : Equiv.Perm α) {a b : α}
    (h : ¬ p.SameCycle a b) : cycleCount (p * Equiv.swap a b) + 1 = cycleCount p := by
  classical
  set q := p * Equiv.swap a b with hq
  -- Any two elements in the same p-cycle remain in the same q-cycle!
  -- Actually: the q-cycle of a is the union of the p-cycles of a and b, and all other cycles stay unchanged.
  have hwalk : ∀ x : α, p.SameCycle x a ∨ p.SameCycle x b ∨ q.SameCycle x (p x) := by
    intro x
    by_cases hxa : x = a
    · exact Or.inl (hxa ▸ SameCycle.rfl)
    by_cases hxb : x = b
    · exact Or.inr (Or.inl (hxb ▸ SameCycle.rfl))
    right; right
    refine ⟨1, ?_⟩
    simp [hq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hqa : q a = p b := by simp [hq, Equiv.Perm.mul_apply]
  have hqb : q b = p a := by simp [hq, Equiv.Perm.mul_apply]
  -- Forward step in p stays in q-orbits if we collapse [a] and [b]!
  -- Define a map from Quotient p to Quotient q by Quotient.lift!
  have hq_sc_step : ∀ x : α, x ≠ a → x ≠ b → q.SameCycle x (p x) := fun x h1 h2 =>
    ⟨1, by simp [hq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]⟩
  -- For any x, p-orbit of x ⊆ q-orbit of x ∪ q-orbit of a ∪ q-orbit of b:
  -- Prove q.SameCycle a b first!
  have hq_ab : q.SameCycle a b := by
    -- Take the minimal positive k such that p^[k] a = a!
    have hmin_ex : ∃ n : ℕ, 0 < n ∧ p^[n] a = a := by
      refine ⟨orderOf p, orderOf_pos p, ?_⟩
      rw [iterate_eq_pow_apply, pow_orderOf_eq_one]; rfl
    set N := Nat.find hmin_ex with hN_def
    have hN := Nat.find_spec hmin_ex
    have hN_min : ∀ i, 0 < i → i < N → p^[i] a ≠ a := fun i hi1 hi2 he =>
      Nat.find_min hmin_ex hi2 ⟨hi1, he⟩
    have hN_path : ∀ n : ℕ, 1 ≤ n → n ≤ N → q^[n] b = p^[n] a := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ m ih =>
        intro _ hle
        cases m with
        | zero => simp [hqb]
        | succ r =>
          have hih : q^[r + 1] b = p^[r + 1] a := ih (by omega) (by omega)
          have hne_a : p^[r + 1] a ≠ a := hN_min (r + 1) (by omega) (by omega)
          have hne_b : p^[r + 1] a ≠ b := fun he => h ⟨((r + 1 : ℕ) : ℤ), by
            rw [zpow_natCast, ← iterate_eq_pow_apply]; exact he⟩
          rw [show q^[r + 1 + 1] b = q (q^[r + 1] b) from Function.iterate_succ_apply' _ _ _,
            show p^[r + 1 + 1] a = p (p^[r + 1] a) from Function.iterate_succ_apply' _ _ _,
            hih]
          change (p * Equiv.swap a b) (p^[r + 1] a) = p (p^[r + 1] a)
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
    have : q^[N] b = a := by rw [hN_path N hN.1 (le_refl _), hN.2]
    exact SameCycle.symm ⟨(N : ℤ), by rw [zpow_natCast, ← iterate_eq_pow_apply]; exact this⟩
  -- Also every p-orbit is contained in a q-orbit!
  have hp_to_q : ∀ x y : α, p.SameCycle x y → q.SameCycle x y := by
    have hstep : ∀ x : α, q.SameCycle x (p x) := fun x => by
      by_cases hxa : x = a
      · rw [hxa]
        exact hq_ab.trans ⟨1, by simp [hqb]⟩
      by_cases hxb : x = b
      · rw [hxb]
        exact hq_ab.symm.trans ⟨1, by simp [hqa]⟩
      exact hq_sc_step x hxa hxb
    intro x y ⟨k, hk⟩
    have hnat : ∀ (n : ℕ) z, q.SameCycle z (p^[n] z) := fun n z => by
      induction n with
      | zero => exact SameCycle.rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (hstep _)
    obtain ⟨n, hn⟩ := exists_nat_iterate_eq_zpow p k x
    rw [← hk, ← hn]
    exact hnat n x
  -- Conversely, q.SameCycle x y → p.SameCycle x y ∨ (p.SameCycle x a ∧ p.SameCycle y b) ∨ (p.SameCycle x b ∧ p.SameCycle y a)
  let R : α → α → Prop := fun x y =>
    p.SameCycle x y ∨ (p.SameCycle x a ∧ p.SameCycle y b) ∨ (p.SameCycle x b ∧ p.SameCycle y a)
  have hR_step : ∀ x : α, R x (q x) := fun x => by
    by_cases hxa : x = a
    · rw [hxa, hqa]; exact Or.inr (Or.inl ⟨SameCycle.rfl, SameCycle.symm ⟨1, by simp⟩⟩)
    by_cases hxb : x = b
    · rw [hxb, hqb]; exact Or.inr (Or.inr ⟨SameCycle.rfl, SameCycle.symm ⟨1, by simp⟩⟩)
    exact Or.inl ⟨1, by simp [hq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩
  have hR_trans : ∀ {x y z : α}, R x y → R y z → R x z := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
    · exact Or.inr (Or.inr ⟨h1.trans h2b, h2a⟩)
    · exact Or.inr (Or.inl ⟨h1a, h2.symm.trans h1b⟩)
    · exact (h (h2a.symm.trans h1b)).elim
    · exact Or.inl (h1a.trans h2a.symm)
    · exact Or.inr (Or.inr ⟨h1b, h2.symm.trans h1a⟩)
    · exact Or.inl (h1b.trans h2b.symm)
    · exact (h (h1a.symm.trans h2b)).elim
  have hq_to_R : ∀ x y : α, q.SameCycle x y → R x y := by
    intro x y ⟨k, hk⟩
    have hnat : ∀ (n : ℕ) z, R z (q^[n] z) := fun n z => by
      induction n with
      | zero => exact Or.inl SameCycle.rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hR_trans ih (hR_step _)
    obtain ⟨n, hn⟩ := exists_nat_iterate_eq_zpow q k x
    rw [← hk, ← hn]
    exact hnat n x
  -- Now compare the two quotients via the canonical surjection π : Q(p) → Q(q):
  -- π is injective except it identifies [a]_p and [b]_p!
  let π : Quotient (sameCycleSetoid p) → Quotient (sameCycleSetoid q) :=
    Quotient.lift (fun x => Quotient.mk _ x) fun x y hxy => Quotient.sound (hp_to_q x y hxy)
  have hπ_sur : Function.Surjective π := fun c => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective c
    exact ⟨Quotient.mk _ x, rfl⟩
  let ca : Quotient (sameCycleSetoid p) := Quotient.mk _ a
  let cb : Quotient (sameCycleSetoid p) := Quotient.mk _ b
  have hcab : ca ≠ cb := fun he => h (Quotient.exact he)
  have hπ_ab : π ca = π cb := Quotient.sound hq_ab
  let S : Finset (Quotient (sameCycleSetoid p)) :=
    (Finset.univ : Finset (Quotient (sameCycleSetoid p))).erase cb
  have hbij : Function.Bijective (fun x : S => π x.1) := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      obtain ⟨ux, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨uy, rfl⟩ := Quotient.mk_surjective y
      have hne_x : Quotient.mk (sameCycleSetoid p) ux ≠ cb := (Finset.mem_erase.1 hx).1
      have hne_y : Quotient.mk (sameCycleSetoid p) uy ≠ cb := (Finset.mem_erase.1 hy).1
      have hR := hq_to_R ux uy (Quotient.exact hxy)
      rcases hR with h1 | ⟨_, h1b⟩ | ⟨h1b, _⟩
      · exact Subtype.ext (Quotient.sound h1)
      · exact (hne_y (Quotient.sound h1b)).elim
      · exact (hne_x (Quotient.sound h1b)).elim
    · intro c
      obtain ⟨x, rfl⟩ := hπ_sur c
      by_cases hx : x = cb
      · refine ⟨⟨ca, Finset.mem_erase.2 ⟨hcab, Finset.mem_univ _⟩⟩, ?_⟩
        dsimp only; rw [hx, hπ_ab]
      · exact ⟨⟨x, Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩⟩, rfl⟩
  have hcard_eq : Fintype.card S = Nat.card (Quotient (sameCycleSetoid q)) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [cycleCount, cycleCount, ← hcard_eq, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ cb), Finset.card_univ,
    Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card (Quotient (sameCycleSetoid p)) :=
    Fintype.card_pos_iff.2 ⟨ca⟩
  omega

/-- If `a ≠ b` are in the same cycle of `p`, multiplying on the right by `swap a b`
increases `cycleCount` by 1 (splits their cycle into two). -/
theorem cycleCount_mul_swap_of_sameCycle (p : Equiv.Perm α) {a b : α} (hne : a ≠ b)
    (h : p.SameCycle a b) : cycleCount (p * Equiv.swap a b) = cycleCount p + 1 := by
  set q := p * Equiv.swap a b with hq
  -- Show ¬ q.SameCycle a b, then apply cycleCount_mul_swap_of_not_sameCycle to q!
  have hnot : ¬ q.SameCycle a b := by
    -- Suppose q.SameCycle a b; then in q, swapping a and b back merges them...
    -- Even simpler: prove directly that the orbit of b in q stays strictly between p a and b!
    intro hqab
    -- Consider the minimal positive N such that p^[N] a = b
    have hpos_ex : ∃ n : ℕ, 0 < n ∧ p^[n] a = b := by
      obtain ⟨k, hk⟩ := h
      obtain ⟨n, hn⟩ := exists_nat_iterate_eq_zpow p k a
      have hn_eq : p^[n] a = b := hn.trans hk
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hn_eq; exact hne hn_eq)
      exact ⟨n, hn_pos, hn_eq⟩
    set N := Nat.find hpos_ex
    have hN := Nat.find_spec hpos_ex
    have hN_min : ∀ i, 0 < i → i < N → p^[i] a ≠ b := fun i hi1 hi2 he =>
      Nat.find_min hpos_ex hi2 ⟨hi1, he⟩
    -- Take the minimal M such that p^[M] a = a
    have hret_ex : ∃ m : ℕ, 0 < m ∧ p^[m] a = a := by
      refine ⟨orderOf p, orderOf_pos p, ?_⟩
      rw [iterate_eq_pow_apply, pow_orderOf_eq_one]; rfl
    set M := Nat.find hret_ex
    have hM := Nat.find_spec hret_ex
    have hM_min : ∀ i, 0 < i → i < M → p^[i] a ≠ a := fun i hi1 hi2 he =>
      Nat.find_min hret_ex hi2 ⟨hi1, he⟩
    have hN_lt_M : N < M := by
      by_contra hle
      have hsub : p^[N - M] a = b := by
        have := congrArg (fun x => p^[N - M] x) hM.2
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hN.2] at this
        exact this.symm
      have : 0 < N - M := by
        by_contra h0
        have hNM : N = M := by omega
        have hMb : p^[M] a = b := hNM ▸ hN.2
        exact hne (hM.2.symm.trans hMb)
      exact hN_min (N - M) this (by omega) hsub
    -- Now the set T = {p^[i] a | 1 ≤ i ≤ N} is q-invariant!
    let T : Set α := {x | ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ p^[i] a = x}
    have hT_inv : ∀ x ∈ T, q x ∈ T := by
      rintro x ⟨i, hi1, hi2, rfl⟩
      by_cases hiN : i = N
      · rw [hiN, hN.2]
        refine ⟨1, le_refl 1, hN.1, ?_⟩
        simp [hq, Equiv.Perm.mul_apply]
      · have hne_b : p^[i] a ≠ b := hN_min i hi1 (by omega)
        have hne_a : p^[i] a ≠ a := hM_min i hi1 (by omega)
        refine ⟨i + 1, by omega, by omega, ?_⟩
        simp [hq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
          Function.iterate_succ_apply']
    have hT_iter : ∀ n : ℕ, q^[n] b ∈ T := by
      intro n
      induction n with
      | zero => exact ⟨N, hN.1, le_refl N, hN.2⟩
      | succ n ih => rw [Function.iterate_succ_apply']; exact hT_inv _ ih
    have ha_in_T : a ∈ T := by
      obtain ⟨k, hk⟩ := hqab.symm
      obtain ⟨n, hn⟩ := exists_nat_iterate_eq_zpow q k b
      rw [← hk, ← hn]; exact hT_iter n
    obtain ⟨i, hi1, hi2, hi_eq⟩ := ha_in_T
    by_cases hiN : i = N
    · rw [hiN, hN.2] at hi_eq; exact hne hi_eq.symm
    · exact hM_min i hi1 (by omega) hi_eq
  have h1 := cycleCount_mul_swap_of_not_sameCycle q hnot
  have hback : q * Equiv.swap a b = p := by
    rw [hq, mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hback] at h1
  exact h1.symm

/-- Sign of a permutation in terms of `cycleCount`: `sign p = (-1)^(card α - cycleCount p)`. -/
theorem sign_eq_neg_one_pow_sub_cycleCount [Nonempty α] (p : Equiv.Perm α) :
    Equiv.Perm.sign p = (-1 : ℤˣ) ^ (Fintype.card α - cycleCount p) := by
  classical
  -- Induct on the number of non-fixed points? Even simpler: induct on `cycleCount p` backwards
  -- by splitting cycles with swaps, OR use strong induction on `Fintype.card α - cycleCount p`!
  generalize hk : Fintype.card α - cycleCount p = k
  induction k generalizing p with
  | zero =>
    have hge : Fintype.card α ≤ cycleCount p := by omega
    have heq : cycleCount p = Fintype.card α := le_antisymm (cycleCount_le_card p) hge
    have hp1 : p = 1 := by
      have : Fintype (Quotient (sameCycleSetoid p)) := Fintype.ofFinite _
      have hsur : Function.Surjective (Quotient.mk (sameCycleSetoid p)) := Quotient.mk_surjective
      have hbij : Function.Bijective (Quotient.mk (sameCycleSetoid p)) := by
        refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsur, ?_⟩
        rw [← Nat.card_eq_fintype_card (α := Quotient (sameCycleSetoid p))]
        exact heq.symm
      ext x
      have : p.SameCycle x (p x) := ⟨1, by simp⟩
      have he := hbij.1 (Quotient.sound this : Quotient.mk (sameCycleSetoid p) x = Quotient.mk _ (p x))
      exact he.symm
    rw [hp1, Equiv.Perm.sign_one, pow_zero]
  | succ k ih =>
    have hne : p ≠ 1 := by
      intro h1
      rw [h1] at hk
      have hcard : cycleCount (1 : Equiv.Perm α) = Fintype.card α := by
        have hbij : Function.Bijective (Quotient.mk (sameCycleSetoid (1 : Equiv.Perm α))) :=
          ⟨fun x y h => by
            obtain ⟨n, hn⟩ := Quotient.exact h
            simpa using hn,
           Quotient.mk_surjective⟩
        rw [cycleCount, ← Nat.card_eq_fintype_card]
        exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
      omega
    obtain ⟨a, ha⟩ : ∃ a : α, p a ≠ a := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    have hsc : p.SameCycle a (p a) := ⟨1, by simp⟩
    have hsplit := cycleCount_mul_swap_of_sameCycle p ha.symm hsc
    have hcle : cycleCount p ≤ Fintype.card α := cycleCount_le_card p
    have hk' : Fintype.card α - cycleCount (p * Equiv.swap a (p a)) = k := by omega
    have hih := ih (p * Equiv.swap a (p a)) hk'
    have hneg : ∀ u : ℤˣ, u * (-1) = (-1) ^ k → u = (-1) ^ (k + 1) := fun u hu => by
      rw [pow_succ, ← hu, mul_assoc]; simp
    exact hneg _ (by simpa [map_mul, Equiv.Perm.sign_swap ha.symm] using hih)

end Cycles

/-! ### Main theorem on `ZMod m` -/

/-- If a permutation on `ZMod m` (`m ≥ 2`) has more than one cycle, there is some `a`
such that `a` and `a + 1` lie in different cycles. -/
theorem exists_adj_not_sameCycle {m : ℕ} [NeZero m] (_hm : 2 ≤ m) (p : Equiv.Perm (ZMod m))
    (h : 1 < cycleCount p) : ∃ a : ZMod m, ¬ p.SameCycle a (a + 1) := by
  by_contra hall
  push Not at hall
  have h0 : ∀ n : ℕ, p.SameCycle 0 (n : ZMod m) := fun n => by
    induction n with
    | zero => simpa using (SameCycle.rfl : p.SameCycle 0 0)
    | succ n ih => exact ih.trans (by simpa [Nat.cast_succ] using hall (n : ZMod m))
  have hsc : ∀ x y : ZMod m, p.SameCycle x y := fun x y => by
    have hx : p.SameCycle 0 x := by simpa using h0 x.val
    have hy : p.SameCycle 0 y := by simpa using h0 y.val
    exact hx.symm.trans hy
  have h1 := (cycleCount_eq_one_iff p).2 hsc
  omega

/-- Product of adjacent transpositions along a list, applied on top of `shift`. -/
def slotProd {m : ℕ} [NeZero m] (xs : List (ZMod m)) (shift : Equiv.Perm (ZMod m)) :
    Equiv.Perm (ZMod m) :=
  xs.foldr (fun a p => Equiv.swap a (a + 1) * p) shift

/-- A filling `xs` agrees with a slot template `L` on all `some a` entries. -/
def Fills {α : Type*} : List (Option α) → List α → Prop
  | [], [] => True
  | some a :: L, x :: xs => x = a ∧ Fills L xs
  | none :: L, _ :: xs => Fills L xs
  | _, _ => False

private lemma sign_neg_one_pow_eq_iff {a b : ℕ} :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b ↔ a % 2 = b % 2 := by
  constructor
  · intro h
    have := congrArg (fun u : ℤˣ => (u : ℤ)) h
    push_cast at this
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · omega
    · rw [Even.neg_one_pow (Nat.even_iff.2 ha), Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at this
      norm_num at this
    · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), Even.neg_one_pow (Nat.even_iff.2 hb)] at this
      norm_num at this
    · omega
  · intro h
    rw [show (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ (a % 2) by
      conv_lhs => rw [← Nat.div_add_mod a 2]; rw [pow_add, pow_mul]; norm_num,
      show (-1 : ℤˣ) ^ b = (-1 : ℤˣ) ^ (b % 2) by
      conv_lhs => rw [← Nat.div_add_mod b 2]; rw [pow_add, pow_mul]; norm_num, h]

/-- **Core insertion lemma**: given fixed product `base` (the product of all `some` slots and
`shift`), and `r` free slots scattered across `L`, as long as `cycleCount base ≤ r + 1` and
`r % 2 = (cycleCount base - 1) % 2`, we can fill the free slots to get a single `m`-cycle. -/
private theorem exists_fill_aux {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ∀ (r : ℕ) (L : List (Option (ZMod m))) (shift : Equiv.Perm (ZMod m)),
      L.count none = r →
      let base := L.foldr (fun o p => match o with
        | some a => Equiv.swap a (a + 1) * p
        | none => p) shift
      cycleCount base ≤ r + 1 →
      r % 2 = (cycleCount base - 1) % 2 →
      ∃ xs : List (ZMod m), Fills L xs ∧ ∀ x y : ZMod m, (slotProd xs shift).SameCycle x y
  | 0, L, shift, hr, hle, _ => by
    have hnone : none ∉ L := fun h => by
      have := List.count_pos_iff.2 h; omega
    have hbase_eq : ∀ (l : List (Option (ZMod m))), none ∉ l →
        ∃ xs : List (ZMod m), Fills l xs ∧
        slotProd xs shift = l.foldr (fun o p => match o with
          | some a => Equiv.swap a (a + 1) * p
          | none => p) shift := by
      intro l hl
      induction l with
      | nil => exact ⟨[], trivial, rfl⟩
      | cons o t ih =>
        have ho : o ≠ none := fun h => hl (h ▸ List.mem_cons_self)
        have ht : none ∉ t := fun h => hl (List.mem_cons_of_mem o h)
        obtain ⟨xs, hxs, hprod⟩ := ih ht
        cases o with
        | none => exact (ho rfl).elim
        | some a =>
          refine ⟨a :: xs, ⟨rfl, hxs⟩, ?_⟩
          simp only [slotProd, List.foldr_cons]; rw [← slotProd, hprod]
    obtain ⟨xs, hxs, hprod⟩ := hbase_eq L hnone
    refine ⟨xs, hxs, ?_⟩
    rw [hprod]
    have hpos := cycleCount_pos (L.foldr (fun o p => match o with
      | some a => Equiv.swap a (a + 1) * p
      | none => p) shift)
    have h1 : cycleCount (L.foldr (fun o p => match o with
      | some a => Equiv.swap a (a + 1) * p
      | none => p) shift) = 1 := by omega
    exact (cycleCount_eq_one_iff _).1 h1
  | r + 1, L, shift, hr, hle, hpar => by
    -- Split L at the first `none`: L = pre ++ none :: post
    have hmem : none ∈ L := List.count_pos_iff.1 (by omega)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
    -- pre has no `none`, so foldr on pre gives fixed permutation P_pre
    have hsplit_base : (pre ++ none :: post).foldr (fun o p => match o with
        | some a => Equiv.swap a (a + 1) * p
        | none => p) shift =
      pre.foldr (fun o p => match o with
        | some a => Equiv.swap a (a + 1) * p
        | none => p) 1 *
      post.foldr (fun o p => match o with
        | some a => Equiv.swap a (a + 1) * p
        | none => p) shift := by
      have hfold_mul : ∀ (l : List (Option (ZMod m))) (q : Equiv.Perm (ZMod m)),
          l.foldr (fun o p => match o with
            | some a => Equiv.swap a (a + 1) * p
            | none => p) q =
          l.foldr (fun o p => match o with
            | some a => Equiv.swap a (a + 1) * p
            | none => p) 1 * q := by
        intro l q
        induction l with
        | nil => simp
        | cons o t ih =>
          cases o with
          | none => simp [ih]
          | some a => simp [ih, mul_assoc]
      rw [List.foldr_append]
      exact hfold_mul pre _
    set L_pre := pre.foldr (fun o p => match o with
      | some a => Equiv.swap a (a + 1) * p
      | none => p) (1 : Equiv.Perm (ZMod m))
    set R_post := post.foldr (fun o p => match o with
      | some a => Equiv.swap a (a + 1) * p
      | none => p) shift
    set base := L_pre * R_post
    have hc_base : cycleCount (R_post * L_pre) = cycleCount base :=
      (cycleCount_mul_comm L_pre R_post).symm
    have hpos_base : 0 < cycleCount base := cycleCount_pos base
    -- Choose a : ZMod m for the `none` slot
    have hconj_eq : (pre ++ none :: post).foldr (fun o p => match o with
        | some a => Equiv.swap a (a + 1) * p
        | none => p) shift = base := hsplit_base
    have hle_base : cycleCount base ≤ r + 1 + 1 := by rwa [← hconj_eq]
    have hpar_base : (r + 1) % 2 = (cycleCount base - 1) % 2 := by rwa [← hconj_eq]
    have hchoose : ∃ a : ZMod m,
        cycleCount (L_pre * (Equiv.swap a (a + 1) * R_post)) ≤ r + 1 ∧
        r % 2 = (cycleCount (L_pre * (Equiv.swap a (a + 1) * R_post)) - 1) % 2 := by
      have hconj : ∀ a : ZMod m,
          cycleCount (L_pre * (Equiv.swap a (a + 1) * R_post)) =
          cycleCount ((R_post * L_pre) * Equiv.swap a (a + 1)) := fun a => by
        have := cycleCount_mul_comm (L_pre * Equiv.swap a (a + 1)) R_post
        rw [show L_pre * (Equiv.swap a (a + 1) * R_post) = (L_pre * Equiv.swap a (a + 1)) * R_post by
          rw [mul_assoc], this, mul_assoc]
      by_cases hc1 : 1 < cycleCount base
      · have hgt : 1 < cycleCount (R_post * L_pre) := by rw [hc_base]; exact hc1
        obtain ⟨a, ha⟩ := exists_adj_not_sameCycle hm (R_post * L_pre) hgt
        refine ⟨a, ?_, ?_⟩
        · rw [hconj a]
          have hm1 := cycleCount_mul_swap_of_not_sameCycle (R_post * L_pre) ha
          omega
        · rw [hconj a]
          have hm1 := cycleCount_mul_swap_of_not_sameCycle (R_post * L_pre) ha
          omega
      · have hc_eq1 : cycleCount base = 1 := by omega
        have hr_ge1 : 1 ≤ r := by
          by_contra h0; have : r = 0 := by omega
          rw [this, hc_eq1] at hpar_base; norm_num at hpar_base
        have hsc01 : (R_post * L_pre).SameCycle 0 (0 + 1) :=
          (cycleCount_eq_one_iff _).1 (by rw [hc_base, hc_eq1]) 0 (0 + 1)
        have h01 : (0 : ZMod m) ≠ 0 + 1 := by
          intro h
          have : (1 : ZMod m) = 0 := by simpa using h.symm
          have h1 := congrArg ZMod.val this
          rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at h1
          omega
        refine ⟨0, ?_, ?_⟩
        · rw [hconj 0]
          have hs := cycleCount_mul_swap_of_sameCycle (R_post * L_pre) h01 hsc01
          rw [hc_base, hc_eq1] at hs; omega
        · rw [hconj 0]
          have hs := cycleCount_mul_swap_of_sameCycle (R_post * L_pre) h01 hsc01
          rw [hc_base, hc_eq1] at hs; omega
    obtain ⟨a, hle', hpar'⟩ := hchoose
    have hcnt' : (pre ++ some a :: post).count none = r := by
      simp only [List.count_append, List.count_cons] at hr ⊢
      simp at hr ⊢
      omega
    have hbase' : (pre ++ some a :: post).foldr (fun o p => match o with
        | some b => Equiv.swap b (b + 1) * p
        | none => p) shift =
      L_pre * (Equiv.swap a (a + 1) * R_post) := by
      have hfold_mul : ∀ (l : List (Option (ZMod m))) (q : Equiv.Perm (ZMod m)),
          l.foldr (fun o p => match o with
            | some b => Equiv.swap b (b + 1) * p
            | none => p) q =
          l.foldr (fun o p => match o with
            | some b => Equiv.swap b (b + 1) * p
            | none => p) 1 * q := by
        intro l q
        induction l with
        | nil => simp
        | cons o t ih =>
          cases o with
          | none => simp [ih]
          | some b => simp [ih, mul_assoc]
      rw [List.foldr_append]
      exact hfold_mul pre _
    have hle_b : cycleCount ((pre ++ some a :: post).foldr (fun o p => match o with
        | some b => Equiv.swap b (b + 1) * p
        | none => p) shift) ≤ r + 1 := by rwa [hbase']
    have hpar_b : r % 2 = (cycleCount ((pre ++ some a :: post).foldr (fun o p => match o with
        | some b => Equiv.swap b (b + 1) * p
        | none => p) shift) - 1) % 2 := by rwa [hbase']
    obtain ⟨xs, hxs, hsc⟩ := exists_fill_aux hm r (pre ++ some a :: post) shift hcnt' hle_b hpar_b
    refine ⟨xs, ?_, hsc⟩
    have hfills_mono : ∀ (l1 l2 : List (Option (ZMod m))) (ys : List (ZMod m)),
        Fills (l1 ++ some a :: l2) ys → Fills (l1 ++ none :: l2) ys := by
      intro l1 l2 ys
      induction l1 generalizing ys with
      | nil =>
        cases ys with
        | nil => intro h; exact h
        | cons y yt => intro h; exact h.2
      | cons o t ih =>
        cases o with
        | none =>
          cases ys with
          | nil => intro h; exact h
          | cons y yt => intro h; exact ih yt h
        | some b =>
          cases ys with
          | nil => intro h; exact h
          | cons y yt => intro h; exact ⟨h.1, ih yt h.2⟩
    exact hfills_mono pre post xs hxs

/-- **Main theorem**: on `ZMod m` (`m ≥ 2`), any template of fixed/free adjacent transpositions
with at least `m - 1` free slots and the right parity can be filled to produce a single `m`-cycle. -/
theorem exists_fill_single_cycle {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (L : List (Option (ZMod m))) (shift : Equiv.Perm (ZMod m))
    (hfree : m - 1 ≤ L.count none)
    (hpar : Equiv.Perm.sign shift * (-1 : ℤˣ) ^ L.length = (-1 : ℤˣ) ^ (m - 1)) :
    ∃ xs : List (ZMod m), Fills L xs ∧ ∀ x y : ZMod m, (slotProd xs shift).SameCycle x y := by
  set r := L.count none
  set base := L.foldr (fun o p => match o with
    | some a => Equiv.swap a (a + 1) * p
    | none => p) shift
  have hcle : cycleCount base ≤ r + 1 := by
    have h1 := cycleCount_le_card base
    rw [ZMod.card] at h1
    omega
  -- Compute sign of base!
  have hsign_base : Equiv.Perm.sign base =
      Equiv.Perm.sign shift * (-1 : ℤˣ) ^ (L.length - r) := by
    have hgen : ∀ (l : List (Option (ZMod m))),
        Equiv.Perm.sign (l.foldr (fun o p => match o with
          | some a => Equiv.swap a (a + 1) * p
          | none => p) shift) =
        Equiv.Perm.sign shift * (-1 : ℤˣ) ^ (l.length - l.count none) := by
      intro l
      induction l with
      | nil => simp
      | cons o t ih =>
        cases o with
        | none =>
          simp only [List.foldr_cons, List.length_cons, List.count_cons, beq_self_eq_true,
            ↓reduceIte]
          rw [show t.length + 1 - (t.count none + 1) = t.length - t.count none by omega]
          exact ih
        | some a =>
          have ha : a ≠ a + 1 := by
            intro h
            have h1 : (1 : ZMod m) = 0 := by simpa using h.symm
            have h2 := congrArg ZMod.val h1
            rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at h2
            omega
          simp only [List.foldr_cons, map_mul, Equiv.Perm.sign_swap ha, List.length_cons,
            List.count_cons_of_ne (by simp : (some a : Option (ZMod m)) ≠ none)]
          have hle_cnt : t.count none ≤ t.length := List.count_le_length
          rw [ih, show t.length + 1 - t.count none = (t.length - t.count none) + 1 by omega,
            pow_succ]
          simp
    exact hgen L
  have hbase_sgn := sign_eq_neg_one_pow_sub_cycleCount base
  rw [ZMod.card] at hbase_sgn
  have hpar_r : r % 2 = (cycleCount base - 1) % 2 := by
    have hr_le : r ≤ L.length := List.count_le_length
    have hc_pos : 1 ≤ cycleCount base := cycleCount_pos base
    have hc_le : cycleCount base ≤ m := by
      have := cycleCount_le_card base; rwa [ZMod.card] at this
    have heq : (-1 : ℤˣ) ^ (m - cycleCount base + r) = (-1 : ℤˣ) ^ (m - 1) := by
      rw [pow_add, ← hbase_sgn, hsign_base, mul_assoc, ← pow_add,
        Nat.sub_add_cancel hr_le, hpar]
    have hmod := sign_neg_one_pow_eq_iff.1 heq
    omega
  exact exists_fill_aux hm r L shift rfl hcle hpar_r

end CycleMerge
