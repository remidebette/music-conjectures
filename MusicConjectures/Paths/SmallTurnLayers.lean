module

public import MusicConjectures.Paths.OwnOppositeSteps
public import MusicConjectures.Paths.ShiftBlocks

/-!
# Two steps equal to their own opposite: small layers, any number of them

The six neighbours are `±s`, `±r`, `a` and `b`, with `2 a = 0` and `2 b = 0`, and `r = x` or `r
= s + x`. The layers are the copies of the part that `x`, `a` and `b` reach: the places `j x +
v`, with `j` up to `k` and `v` one of `0`, `a`, `b`, `a + b`, where `(k + 1) x` is one of these
four. The step `s` climbs one layer, and `n` layers up is the first layer moved by some `j x +
v`.

When `r = s + x`, each block of two layers leaves the strands `x` further (`ShiftBlocks.lean`).

**`isHamiltonDecomposableInto_of_turn`**: a start and a block that the kernel has checked give
three Hamilton cycles for every number of blocks.
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

universe v

/-! ### The layers -/

/-- The step `x` on the places `j x + v`, when `(k + 1) x` is the place `w`. -/
def shift (k : ℕ) (w : Fin 4) : Equiv.Perm (Fin (k + 1) × Fin 4) where
  toFun p := (p.1 + 1, if p.1 = Fin.last k then plus w p.2 else p.2)
  invFun p := (p.1 - 1, if p.1 = 0 then plus w p.2 else p.2)
  left_inv p := by
    have h : plus w (plus w p.2) = p.2 := (plus w).left_inv p.2
    refine Prod.ext (add_sub_cancel_right _ _) ?_
    by_cases h1 : p.1 = Fin.last k
    · simp only [h1, Fin.last_add_one, ite_true, h]
    · have : p.1 + 1 ≠ 0 := fun h2 => h1 (add_right_cancel (h2.trans (Fin.last_add_one k).symm))
      simp only [h1, this, ite_false]
  right_inv p := by
    have h : plus w (plus w p.2) = p.2 := (plus w).left_inv p.2
    have h0 : (0 : Fin (k + 1)) - 1 = Fin.last k := sub_eq_iff_eq_add.2 (Fin.last_add_one k).symm
    refine Prod.ext (sub_add_cancel _ _) ?_
    by_cases h1 : p.1 = 0
    · simp only [h1, h0, ite_true, h]
    · have : p.1 - 1 ≠ Fin.last k := fun h2 => h1 (by
        rw [sub_eq_iff_eq_add.1 h2, Fin.last_add_one])
      simp only [h1, this, ite_false]

/-- Adding `v` or going round, on the places `j x + v`. -/
def inner (k : ℕ) (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin (k + 1) × Fin 4) :=
  Equiv.prodCongr (Equiv.refl _) π

/-- The three steps on a layer: `s` changes nothing, `r` adds `x`, the third goes round. -/
def layerSteps (k : ℕ) (w : Fin 4) : Fin 3 → Equiv.Perm (Fin (k + 1) × Fin 4) :=
  ![Equiv.refl _, shift k w, inner k round]

/-- `s` climbs, and `r` too when `both`. -/
def rising (both : Bool) : Fin 3 → Bool := ![true, both, false]

/-- Moving a layer by `j x + v`. -/
def closing (k : ℕ) (w : Fin 4) (j : ℕ) (v : Fin 4) : Equiv.Perm (Fin (k + 1) × Fin 4) :=
  (shift k w) ^ j * inner k (plus v)

/-- The number of the place `j x + v`. -/
def rank (k : ℕ) (p : Fin (k + 1) × Fin 4) : ℕ := 4 * p.1.val + p.2.val

variable {A : Type v} [AddCommGroup A]

/-- Layers that the steps lead round reach the whole group. -/
theorem bijective_of_layers [Finite A] {H : Type*} [Finite H] {n : ℕ} (hn : 0 < n) {f : ℕ → H → A}
    {σ : H → H} (hs : ∀ p, f n p = f 0 (σ p)) {U : Set A} (gen : AddSubgroup.closure U = ⊤)
    (o : H) (h0 : f 0 o = 0)
    (step : ∀ u ∈ U, ∀ l < n, ∀ p, ∃ l' ≤ n, ∃ q, f l p + u = f l' q)
    (card : Nat.card A = n * Nat.card H) :
    Function.Bijective fun z : Fin n × H => f z.1 z.2 := by
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨?_, by rw [card, Nat.card_prod, Nat.card_fin]⟩
  let R : Set A := Set.range fun z : Fin n × H => f z.1 z.2
  have key : ∀ u ∈ U, ∀ y ∈ R, y + u ∈ R := by
    rintro u hu _ ⟨⟨⟨l, hl⟩, p⟩, rfl⟩
    obtain ⟨l', hl', q, h⟩ := step u hu l hl p
    change f l p + u ∈ R
    rw [h]
    rcases hl'.lt_or_eq with h1 | rfl
    · exact ⟨(⟨l', h1⟩, q), rfl⟩
    · exact ⟨(⟨0, hn⟩, σ q), (hs q).symm⟩
  have all : ∀ t ∈ AddSubgroup.closure U, ∀ y ∈ R, y + t ∈ R := by
    intro t ht
    induction ht using AddSubgroup.closure_induction with
    | mem t ht => exact key t ht
    | zero => intro y hy; rwa [add_zero]
    | add t t' _ _ h1 h2 => intro y hy; rw [← add_assoc]; exact h2 _ (h1 y hy)
    | neg t _ h1 =>
      intro y hy
      let g : R → R := fun z => ⟨z.1 + t, h1 _ z.2⟩
      have inj : Function.Injective g := fun z z' h =>
        Subtype.ext (add_right_cancel (congrArg Subtype.val h))
      obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 inj) ⟨y, hy⟩
      have : z.1 + t = y := congrArg Subtype.val hz
      rw [← this, add_neg_cancel_right]
      exact z.2
  intro y
  have := all y (gen ▸ AddSubgroup.mem_top y) 0 ⟨(⟨0, hn⟩, o), h0⟩
  rwa [zero_add] at this

/-- The place `j x + v` of the layer `l`. -/
def spotAt (s x a b : A) {k : ℕ} (l : ℕ) (p : Fin (k + 1) × Fin 4) : A :=
  l • s + p.1.val • x + spot a b p.2

variable {s x a b : A} {k : ℕ} {w : Fin 4}

theorem spotAt_inner (ha : a + a = 0) (hb : b + b = 0) (l : ℕ) (p : Fin (k + 1) × Fin 4)
    (v : Fin 4) : spotAt s x a b l (inner k (plus v) p) = spotAt s x a b l p + spot a b v := by
  change l • s + p.1.val • x + spot a b (plus v p.2) = _
  rw [spot_plus ha hb, ← add_assoc]
  rfl

theorem spotAt_shift (ha : a + a = 0) (hb : b + b = 0) (hx : (k + 1) • x = spot a b w) (l : ℕ)
    (p : Fin (k + 1) × Fin 4) : spotAt s x a b l (shift k w p) = spotAt s x a b l p + x := by
  obtain ⟨j, v⟩ := p
  by_cases h : j = Fin.last k
  · subst h
    have h1 : k • x + x = spot a b w := by rw [← succ_nsmul, hx]
    simp only [spotAt, shift, Equiv.coe_fn_mk, ite_true, Fin.last_add_one, Fin.val_zero, zero_nsmul,
      add_zero, spot_plus ha hb, ← h1, Fin.val_last]
    abel
  · have h1 : (j + 1).val = j.val + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)
    simp only [spotAt, shift, Equiv.coe_fn_mk, h, ite_false, h1, succ_nsmul]
    abel

theorem spotAt_pow (ha : a + a = 0) (hb : b + b = 0) (hx : (k + 1) • x = spot a b w) (l j : ℕ)
    (p : Fin (k + 1) × Fin 4) :
    spotAt s x a b l (((shift k w) ^ j) p) = spotAt s x a b l p + j • x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, spotAt_shift ha hb hx, ih, succ_nsmul, add_assoc]

theorem spotAt_closing (ha : a + a = 0) (hb : b + b = 0) (hx : (k + 1) • x = spot a b w) (l j : ℕ)
    (v : Fin 4) (p : Fin (k + 1) × Fin 4) :
    spotAt s x a b l (closing k w j v p) = spotAt s x a b l p + (j • x + spot a b v) := by
  rw [closing, Equiv.Perm.mul_apply, spotAt_pow ha hb hx, spotAt_inner ha hb]
  abel

/-! ### The shift of a block -/

/-- A block moves the strands by `x` when `r = s + x`: one layer up by `s` and one by `r` come to
`2 s + x`. When `r = x` it moves nothing. -/
def leaving (k : ℕ) (w : Fin 4) (both : Bool) : Equiv.Perm (Fin (k + 1) × Fin 4) :=
  shift k w ^ both.toNat

theorem leaving_closing (both : Bool) (j : ℕ) (v : Fin 4) (p : Fin (k + 1) × Fin 4) :
    leaving k w both (closing k w j v p) = closing k w j v (leaving k w both p) := by
  have h : Commute (shift k w) (inner k (plus v)) := by
    refine Equiv.ext fun p => ?_
    have h : ∀ w v q : Fin 4, plus w (plus v q) = plus v (plus w q) := by decide
    change (p.1 + 1, _) = (p.1 + 1, _)
    refine Prod.ext rfl ?_
    change (if p.1 = Fin.last k then plus w (plus v p.2) else plus v p.2) =
      plus v (if p.1 = Fin.last k then plus w p.2 else p.2)
    split_ifs
    exacts [h w v _, rfl]
  have c : Commute (leaving k w both) (closing k w j v) :=
    (Commute.pow_pow_self _ _ _).mul_right (h.pow_left _)
  exact congrArg (fun e : Equiv.Perm (Fin (k + 1) × Fin 4) => e p) c

theorem turns_leaving (hk : k = 1 ∨ k = 2 ∨ k = 3) {both : Bool}
    (h : ¬ (both = false ∧ k = 1 ∧ w = 0)) :
    Turns (layerSteps k w) (rising both) (leaving k w both) := by
  rcases hk with rfl | rfl | rfl <;> cases both <;> fin_cases w <;>
    first
      | exact absurd ⟨rfl, rfl, rfl⟩ h
      | decide +kernel

/-- `r` is not its own opposite. -/
theorem not_small {r : A} (six : Apart ![s, r] a b) {both : Bool} (hr : r = both.toNat • s + x)
    (hx : (k + 1) • x = spot a b w) : ¬ (both = false ∧ k = 1 ∧ w = 0) := by
  rintro ⟨rfl, rfl, rfl⟩
  have h : r = x := by simpa using hr
  have h2 : r + r = 0 := by rw [h, ← two_nsmul]; exact hx
  have := @six.steps (1, true) (1, false) (eq_neg_of_add_eq_zero_left h2)
  simp at this

/-- **The six neighbours, seen in the layers**: when `n` layers up is the first layer moved by `σ`,
the places of the layers are the group, and three permutations move them as `layerSteps` says. -/
theorem exists_layer_moves [Finite A] {r : A} (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) {both : Bool} (hr : r = both.toNat • s + x)
    (hx : (k + 1) • x = spot a b w) {n : ℕ} (hn : 0 < n)
    {σ : Equiv.Perm (Fin (k + 1) × Fin 4)}
    (close : ∀ p, spotAt s x a b n p = spotAt s x a b 0 (σ p))
    (card : Nat.card A = n * ((k + 1) * 4)) (gen : AddSubgroup.closure {s, r, a, b} = ⊤) :
    (Function.Bijective fun z : Fin n × (Fin (k + 1) × Fin 4) => spotAt s x a b z.1 z.2) ∧
      ∃ P : Fin 3 → Equiv.Perm A,
        (∀ l < n, ∀ i p, P i (spotAt s x a b l p) =
          spotAt s x a b (l + (rising both i).toNat) (layerSteps k w i p)) ∧
        (∀ y y', (circulantGraph {s, r, a, b}).Adj y y' ↔ ∃ m, y' = move P y m) ∧
        ∀ y, Function.Injective (move P y) := by
  have up : ∀ l (p : Fin (k + 1) × Fin 4), spotAt s x a b l p + s = spotAt s x a b (l + 1) p :=
    fun l p => by simp only [spotAt, succ_nsmul]; abel
  have side : ∀ l (p : Fin (k + 1) × Fin 4),
      spotAt s x a b l p + r = spotAt s x a b (l + both.toNat) (shift k w p) := fun l p => by
    rw [spotAt_shift ha hb hx, hr]
    simp only [spotAt, add_nsmul]
    abel
  have bij := bijective_of_layers hn close gen 0 (by simp [spotAt, spot]) (by
    rintro u (rfl | rfl | rfl | rfl) l hl p
    · exact ⟨l + 1, hl, p, up l p⟩
    · exact ⟨l + both.toNat, by cases both <;> simp <;> omega, _, side l p⟩
    · exact ⟨l, hl.le, _, (spotAt_inner ha hb l p 1).symm⟩
    · exact ⟨l, hl.le, _, (spotAt_inner ha hb l p 2).symm⟩) (by rw [card]; simp)
  obtain ⟨Q, hQ, turn⟩ := exists_round (ι := Fin n × Fin (k + 1)) ha hb
    (f := fun z => spotAt s x a b z.1.1 (z.1.2, z.2))
    (bij.comp (Equiv.prodAssoc _ _ _).bijective) fun i p => by
      simp only [spotAt]
      change _ = _ + 0 + _
      rw [add_zero]
  let P : Fin 3 → Equiv.Perm A := ![Equiv.addRight s, Equiv.addRight r, Q]
  have mv := moves ha hb six turn (P := P) (fun i => by fin_cases i <;> rfl) rfl
  have e : ({s, r, a, b} : Set A) = Set.range ![s, r] ∪ {a, b} := by
    ext y
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_union, Set.mem_empty_iff_false]
    tauto
  rw [e]
  refine ⟨bij, P, fun l hl i p => ?_, mv.1, mv.2⟩
  fin_cases i
  · exact up l p
  · exact side l p
  · exact hQ (⟨l, hl⟩, p.1) p.2

/-- **Small layers, any number of them**: `T` is a start and a block that the kernel has checked. -/
theorem isHamiltonDecomposableInto_of_turn [Finite A] {r : A} (ha : a + a = 0) (hb : b + b = 0)
    (six : Apart ![s, r] a b) {both : Bool} (hr : r = both.toNat • s + x)
    (hk : k = 1 ∨ k = 2 ∨ k = 3) (hx : (k + 1) • x = spot a b w) {T : Turn} {j : ℕ} {v : Fin 4}
    (good : T.ShiftGood (layerSteps k w) (rising both) (closing k w j v) (leaving k w both) 0
      (rank k)) (m : ℕ)
    (hs : (T.n + m * T.d) • s + (both.toNat * m) • x = j • x + spot a b v)
    (card : Nat.card A = (T.n + m * T.d) * ((k + 1) * 4))
    (gen : AddSubgroup.closure {s, r, a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, r, a, b}) 3 := by
  have hn : 0 < T.n + m * T.d := Nat.add_pos_left good.1 _
  have close : ∀ p : Fin (k + 1) × Fin 4, spotAt s x a b (T.n + m * T.d) p =
      spotAt s x a b 0 (closing k w j v ((leaving k w both ^ m)⁻¹ p)) := fun p => by
    obtain ⟨q, rfl⟩ := (leaving k w both ^ m).surjective p
    rw [(inv_perm _ q).1, spotAt_closing ha hb hx, ← hs, leaving, ← pow_mul, spotAt_pow ha hb hx]
    simp only [spotAt, zero_nsmul]
    abel
  obtain ⟨bij, P, hP, hG, inj⟩ := exists_layer_moves ha hb six hr hx hn
    (σ := closing k w j v * (leaving k w both ^ m)⁻¹) close card gen
  exact good.isHamiltonDecomposableInto (P := P) (turns_leaving hk (not_small six hr hx))
    (leaving_closing both j v) m (spotAt s x a b) bij close hP hG inj

/-! ### All the starts and blocks that are needed -/

/-- Exchanging `a` and `b` brings the other places `w` and `v` to these. -/
def Allowed (w v : Fin 4) : Prop := w ≠ 2 ∧ (w = 1 ∨ v ≠ 2)

instance (w v : Fin 4) : Decidable (Allowed w v) := by unfold Allowed; infer_instance

/-- For each `w` and each closing, there are a start of 3 layers, a start of 4 layers, and a
block of 2 layers for each. -/
def Stock (both : Bool) (k : ℕ) : Prop :=
  ∀ (w v : Fin 4) (j : Fin (k + 1)) (odd : Bool), Allowed w v → ¬ (both = false ∧ k = 1 ∧ w = 0) →
    ∃ T : Turn, T.n = (bif odd then 3 else 4) ∧ T.d = 2 ∧
      T.ShiftGood (layerSteps k w) (rising both) (closing k w j v) (leaving k w both) 0 (rank k)

end TurnBlocks
