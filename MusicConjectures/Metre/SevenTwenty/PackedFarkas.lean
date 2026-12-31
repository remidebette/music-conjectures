module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A case tree with Farkas certificates, checked by the kernel in one evaluation

Two vectors of natural numbers, one for each side `s : Bool`, satisfy linear inequalities, some of
them only under conditions. A case tree (`PackedFarkas.Tree`) splits on `z s j = 0` or
`z s j ≠ 0`; at a leaf, a combination of the known
inequalities with natural multipliers is a contradiction (Farkas). `PackedFarkas.Tree.check` checks
the tree; `PackedFarkas.Tree.false_of_check` says that, if it returns `true`, no such vectors exist.

The check is made for `decide +kernel`, whose arithmetic on natural numbers is fast:

* the coefficients of an inequality are packed in one number, 40 bits each, with an offset that
  makes them nonnegative (`pack`, `Row`); a combination is then a few products and sums, and all the
  signs are read at once by a bitwise "and" (`Data.final`);
* what is known of one side is one number too: bit `j` for `z s j = 0`, bit `D + j` for
  `z s j ≠ 0`, in the same positions (`bit`, `Known`);
* a leaf is one number, the list of its pairs (row, multiplier).
-/

@[expose] public section

namespace PackedFarkas

/-! ### Packed vectors -/

/-- The numbers `f 0, …, f (D - 1)`, packed in 40 bits each. -/
def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | D + 1 => 2 ^ (40 * D) * f D + pack f D

/-- The position of the highest bit of entry `j`. -/
def pos (j : ℕ) : ℕ := 40 * j + 39

theorem pack_lt {f : ℕ → ℕ} : ∀ {D : ℕ}, (∀ j < D, f j < 2 ^ 40) → pack f D < 2 ^ (40 * D)
  | 0, _ => by simp [pack]
  | D + 1, h => by
    have h1 := pack_lt fun j hj => h j (Nat.lt_succ_of_lt hj)
    have h2 : 2 ^ (40 * D) * (f D + 1) ≤ 2 ^ (40 * D) * 2 ^ 40 := Nat.mul_le_mul_left _ (h D D.lt_succ_self)
    rw [pack, show 40 * (D + 1) = 40 * D + 40 by ring, pow_add]
    lia

theorem pack_add (f g : ℕ → ℕ) (D : ℕ) : pack (fun j => f j + g j) D = pack f D + pack g D := by
  induction D with
  | zero => rfl
  | succ D ih => rw [pack, pack, pack, ih]; ring

theorem pack_mul (y : ℕ) (f : ℕ → ℕ) (D : ℕ) : pack (fun j => y * f j) D = y * pack f D := by
  induction D with
  | zero => rfl
  | succ D ih => rw [pack, pack, ih]; ring

theorem pack_congr {f g : ℕ → ℕ} : ∀ {D : ℕ}, (∀ j < D, f j = g j) → pack f D = pack g D
  | 0, _ => rfl
  | D + 1, h => by
    rw [pack, pack, h D D.lt_succ_self, pack_congr fun j hj => h j (Nat.lt_succ_of_lt hj)]

theorem pack_single (D : ℕ) : pack (fun j => if j = 0 then 1 else 0) (D + 1) = 1 := by
  induction D with
  | zero => simp [pack]
  | succ D ih => rw [pack, ih]; simp

theorem testBit_pack {f : ℕ → ℕ} : ∀ {D : ℕ}, (∀ j < D, f j < 2 ^ 40) → ∀ {j : ℕ}, j < D →
    (pack f D).testBit (pos j) = (f j).testBit 39
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | D + 1, h, j, hj => by
    have h1 := pack_lt fun j hj => h j (Nat.lt_succ_of_lt hj)
    rw [pack, Nat.testBit_two_pow_mul_add _ h1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [ite_eq_left (by unfold pos; lia), testBit_pack (fun j hj => h j (Nat.lt_succ_of_lt hj)) hj]
    · rw [ite_eq_right (by unfold pos; lia), pos, Nat.add_sub_cancel_left]

theorem testBit_39 {x : ℕ} (h : x < 2 ^ 40) : x.testBit 39 = true ↔ 2 ^ 39 ≤ x := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  lia

/-! ### The checker -/

/-- An inequality `0 ≤ ∑ c j * z s j`: `val` packs the `c j + 4096`, with one more entry `1`; it
holds when the bits of `need` are known for the side `s`, one bit of each number of `any` for the
other side, and, if `only`, when `s` is the first side. -/
structure Row where
  /-- The packed coefficients. -/
  val : ℕ
  /-- What must be known of the side. -/
  need : ℕ
  /-- What must be known of the other side: one bit of each number. -/
  any : List ℕ
  /-- Whether the inequality is for the first side only. -/
  only : Bool
  deriving DecidableEq

/-- The rows, in a binary tree; `ι` is a label that says why a row holds. -/
inductive Table (ι : Type*)
  | one (i : ι) (r : Row)
  | node (m : ℕ) (l r : Table ι)

namespace Table

variable {ι : Type*}

/-- Row number `i`: at a node, the left part holds the numbers below `m`. -/
noncomputable def get (t : Table ι) (i : ℕ) : Row :=
  Table.rec (fun _ r => r) (fun m _ _ l r => Bool.rec r l (Nat.blt i m)) t

theorem get_node (m : ℕ) (l r : Table ι) (i : ℕ) :
    (node m l r).get i = Bool.rec (r.get i) (l.get i) (Nat.blt i m) := rfl

/-- A property of all the rows with their labels. -/
def All (p : ι → Row → Prop) : Table ι → Prop
  | one i r => p i r
  | node _ l r => l.All p ∧ r.All p

instance decidableAll (p : ι → Row → Prop) [∀ i r, Decidable (p i r)] :
    (t : Table ι) → Decidable (t.All p)
  | one i r => inferInstanceAs (Decidable (p i r))
  | node _ l r => @instDecidableAnd _ _ (l.decidableAll p) (r.decidableAll p)

theorem All.get {p : ι → Row → Prop} : ∀ {t : Table ι}, t.All p → ∀ i, ∃ a, p a (t.get i)
  | one a _, h, _ => ⟨a, h⟩
  | node m l r, h, i => by
    rw [get_node]
    cases Nat.blt i m
    · exact h.2.get i
    · exact h.1.get i

end Table

/-- A case tree. A leaf combines rows for the side `s`: the number `c` lists the pairs of a row
number (8 bits) and a multiplier (`w` bits). A split is on the entry `j` of the side `s`, first not
zero, then zero. -/
inductive Tree
  | leaf (s : Bool) (w c : ℕ)
  | split (s : Bool) (j : ℕ) (t f : Tree)

/-- The value of `f` at `a`; the kernel computes `a` first, instead of copying it unevaluated. -/
def force {α : Sort*} (a : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) a

theorem force_eq {α : Sort*} (a : ℕ) (f : ℕ → α) : force a f = f a := by cases a <;> rfl

/-- The numbers that the checker uses, computed once: for vectors of length `D`, `base` is
`2 ^ (40 D)`, `half` packs the `2 ^ 39` and `off` the `4096`. `moves` gives for each `j` what is
known when `z s j ≠ 0`. -/
structure Data (ι : Type*) where
  /-- `2 ^ (40 D)`. -/
  base : ℕ
  /-- The highest bits of the entries. -/
  half : ℕ
  /-- The offsets of the coefficients. -/
  off : ℕ
  /-- What follows from `z s j ≠ 0`. -/
  moves : List ℕ
  /-- The inequalities. -/
  rows : Table ι

variable {ι : Type*}

/-- The combination `T` is a contradiction, `st` being known: the constant is negative, and each
coefficient is at most 0 or that of an entry 0. -/
def Data.final (P : Data ι) (st T : ℕ) : Bool :=
  force (T / P.base) fun Y => Nat.blt Y (2 ^ 24) &&
    Nat.beq (((Y * P.off + P.half - 1 - T % P.base) ||| st) &&& P.half) P.half

/-- Whether one bit of each number of the list is in `st`. -/
noncomputable def meets (st : ℕ) (l : List ℕ) : Bool :=
  List.rec true (fun m _ h => Bool.rec h false (Nat.beq (m &&& st) 0)) l

/-- Adds to `T` the combination of rows `c`, then checks that it is a contradiction. The state is
`st` for the side `s` and `st'` for the other one. The recursors are written out because the kernel
unfolds them faster than a definition by equations. -/
noncomputable def Data.leaf (P : Data ι) (s : Bool) (st st' y m : ℕ) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ next c T => Bool.rec
    (Row.rec (fun val need any only =>
      Bool.rec false
        (Bool.rec false
          (Bool.rec false
            (force (c / m) fun c' => force (T + c / 256 % y * val) fun T' => next c' T')
            (Bool.rec true s only))
          (meets st' any))
        (Nat.beq (need &&& st) need)) (P.rows.get (c % 256)))
    (P.final st T) (Nat.beq c 0)) fuel

/-- Checks the tree, `a` and `b` being known of the two sides. -/
noncomputable def Tree.check (P : Data ι) (t : Tree) : ℕ → ℕ → Bool :=
  Tree.rec
    (fun s w c a b => Bool.rec (P.leaf false b a (2 ^ w) (2 ^ (w + 8)) 32 c 0)
      (P.leaf true a b (2 ^ w) (2 ^ (w + 8)) 32 c 0) s)
    (fun s j _ _ t f a b => Bool.rec
      (Bool.rec false (force (b ||| 2 ^ pos j) fun x => f a x)
        (force (b ||| P.moves.getD j 0) fun x => t a x))
      (Bool.rec false (force (a ||| 2 ^ pos j) fun x => f x b)
        (force (a ||| P.moves.getD j 0) fun x => t x b)) s) t

private theorem rec_false (b x : Bool) : Bool.rec (motive := fun _ => Bool) false x b = (b && x) := by
  cases b <;> rfl

theorem meets_eq (st : ℕ) (l : List ℕ) : meets st l = l.all fun m => !Nat.beq (m &&& st) 0 := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [List.all_cons, ← ih]
    change Bool.rec (motive := fun _ => Bool) (meets st l) false (Nat.beq (m &&& st) 0) = _
    cases Nat.beq (m &&& st) 0 <;> rfl

theorem Data.leaf_succ (P : Data ι) (s : Bool) (st st' y m fuel c T : ℕ) :
    P.leaf s st st' y m (fuel + 1) c T = bif Nat.beq c 0 then P.final st T else
      Nat.beq ((P.rows.get (c % 256)).need &&& st) (P.rows.get (c % 256)).need &&
        (meets st' (P.rows.get (c % 256)).any && ((!(P.rows.get (c % 256)).only || s) &&
          P.leaf s st st' y m fuel (c / m) (T + c / 256 % y * (P.rows.get (c % 256)).val))) := by
  have h : P.leaf s st st' y m (fuel + 1) c T = Bool.rec (motive := fun _ => Bool)
      (Row.rec (motive := fun _ => Bool) (fun val need any only =>
        Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false (force (c / m) fun c' =>
            force (T + c / 256 % y * val) fun T' => P.leaf s st st' y m fuel c' T')
            (Bool.rec (motive := fun _ => Bool) true s only)) (meets st' any))
          (Nat.beq (need &&& st) need)) (P.rows.get (c % 256)))
      (P.final st T) (Nat.beq c 0) := rfl
  rw [h]
  generalize P.rows.get (c % 256) = r
  obtain ⟨val, need, any, only⟩ := r
  simp only [force_eq, rec_false]
  cases Nat.beq c 0 <;> cases only <;> rfl

theorem Tree.check_split (P : Data ι) (s : Bool) (j : ℕ) (t f : Tree) (a b : ℕ) :
    (split s j t f).check P a b = bif s then
      t.check P (a ||| P.moves.getD j 0) b && f.check P (a ||| 2 ^ pos j) b else
      t.check P a (b ||| P.moves.getD j 0) && f.check P a (b ||| 2 ^ pos j) := by
  have h : (split s j t f).check P a b = Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (force (b ||| 2 ^ pos j) fun x => f.check P a x)
        (force (b ||| P.moves.getD j 0) fun x => t.check P a x))
      (Bool.rec (motive := fun _ => Bool) false (force (a ||| 2 ^ pos j) fun x => f.check P x b)
        (force (a ||| P.moves.getD j 0) fun x => t.check P x b)) s := rfl
  rw [h]
  simp only [force_eq, rec_false]
  cases s <;> rfl

/-- A split checks when its two parts do, at the states `x` and `y` of the side `s`. With it the
parts of a large tree are checked apart, each with a cache of its own in the kernel. -/
theorem Tree.check_split_of {P : Data ι} {s : Bool} {j : ℕ} {t f : Tree} {a b : ℕ} (x y : ℕ)
    (ht : t.check P (bif s then x else a) (bif s then b else x) = true)
    (hf : f.check P (bif s then y else a) (bif s then b else y) = true)
    (h : (Nat.beq ((bif s then a else b) ||| P.moves.getD j 0) x &&
      Nat.beq ((bif s then a else b) ||| 2 ^ pos j) y) = true) :
    (split s j t f).check P a b = true := by
  rw [Bool.and_eq_true] at h
  obtain rfl := Nat.eq_of_beq_eq_true h.1
  obtain rfl := Nat.eq_of_beq_eq_true h.2
  rw [Tree.check_split]
  cases s <;> simpa using ⟨ht, hf⟩

/-! ### Soundness -/

section Sound

variable (D : ℕ) (z : Bool → ℕ → ℕ)

/-- What bit `b` says of the side `s`. -/
def Known (s : Bool) (b : ℕ) : Prop :=
  (∃ j < D, b = pos j ∧ z s j = 0) ∨ (∃ j < D, b = pos (D + j) ∧ z s j ≠ 0) ∨
    (b = pos (2 * D) ∧ s = true) ∨ (b = pos (2 * D + 1) ∧ s = false)

/-- The row holds for `z`. -/
def Row.Holds (r : Row) : Prop :=
  ∀ s, (∀ b, r.need.testBit b → Known D z s b) →
    (∀ m ∈ r.any, ∃ b, m.testBit b ∧ Known D z (!s) b) → (r.only → s = true) →
    ∃ c : ℕ → ℤ, (∀ j < D, -16384 ≤ c j ∧ c j ≤ 16384) ∧
      r.val = pack (fun j => (c j + 16384).toNat) D + 2 ^ (40 * D) ∧
      0 ≤ ∑ j ∈ Finset.range D, c j * z s j

/-- The data are those of vectors of length `D`, and what they say holds for `z`. -/
structure Data.Holds (P : Data ι) : Prop where
  base : P.base = 2 ^ (40 * D)
  half : P.half = pack (fun _ => 2 ^ 39) D
  off : P.off = pack (fun _ => 16384) D
  moves : ∀ s j, z s j ≠ 0 → ∀ b, (P.moves.getD j 0).testBit b → Known D z s b
  rows : ∀ i, (P.rows.get i).Holds D z

variable {D z}

/-- `T` is a combination of inequalities that hold. -/
private def Comb (D : ℕ) (x : ℕ → ℕ) (T : ℕ) : Prop :=
  ∃ (Y : ℕ) (R : ℕ → ℤ) (t : ℕ → ℕ), (∀ j < D, (t j : ℤ) = R j + 16384 * Y ∧ t j ≤ 32768 * Y) ∧
    T = pack t D + Y * 2 ^ (40 * D) ∧ 0 ≤ ∑ j ∈ Finset.range D, R j * x j

private theorem Comb.add {x : ℕ → ℕ} {T v : ℕ} (h : Comb D x T) (y : ℕ) {c : ℕ → ℤ}
    (hc : ∀ j < D, -16384 ≤ c j ∧ c j ≤ 16384)
    (hv : v = pack (fun j => (c j + 16384).toNat) D + 2 ^ (40 * D))
    (h0 : 0 ≤ ∑ j ∈ Finset.range D, c j * x j) : Comb D x (T + y * v) := by
  obtain ⟨Y, R, t, ht, rfl, hR⟩ := h
  refine ⟨Y + y, fun j => R j + y * c j, fun j => t j + y * (c j + 16384).toNat, fun j hj => ?_, ?_,
    ?_⟩
  · obtain ⟨h1, h2⟩ := ht j hj
    obtain ⟨h3, h4⟩ := hc j hj
    have h5 : (((c j + 16384).toNat : ℕ) : ℤ) = c j + 16384 := Int.toNat_of_nonneg (by lia)
    refine ⟨by push_cast; rw [h5, h1]; ring, ?_⟩
    have h6 : y * (c j + 16384).toNat ≤ y * 32768 := Nat.mul_le_mul_left _ (by lia)
    lia
  · rw [pack_add, pack_mul, hv]; ring
  · have h1 : ∑ j ∈ Finset.range D, (R j + y * c j) * x j =
        ∑ j ∈ Finset.range D, R j * x j + y * ∑ j ∈ Finset.range D, c j * x j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    exact add_nonneg hR (mul_nonneg (Int.natCast_nonneg y) h0)

private theorem Comb.false {P : Data ι} (hP : P.Holds D z) (hD : 0 < D) {s : Bool}
    (hz : z s 0 = 1) {st T : ℕ} (hst : ∀ b, st.testBit b → Known D z s b) (h : Comb D (z s) T)
    (hf : P.final st T = true) : False := by
  obtain ⟨Y, R, t, ht, rfl, hR⟩ := h
  rw [Data.final, force_eq, Bool.and_eq_true, hP.base, hP.half, hP.off] at hf
  obtain ⟨hY, hf⟩ := hf
  have hY := Nat.le_of_ble_eq_true hY
  have hf := Nat.eq_of_beq_eq_true hf
  have hB : 0 < 2 ^ (40 * D) := Nat.two_pow_pos _
  have hYlt : Y < 2 ^ 24 := lt_of_le_of_lt
    ((Nat.le_div_iff_mul_le hB).2 (Nat.le_add_left _ _)) hY
  have htlt : ∀ j < D, t j < 2 ^ 39 := fun j hj => by have := (ht j hj).2; lia
  have hpt : pack t D < 2 ^ (40 * D) := pack_lt fun j hj => (htlt j hj).trans (by norm_num)
  rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hpt, zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hpt] at hf
  -- the entries of the difference
  set δ : ℕ → ℕ := fun j => if j = 0 then 1 else 0
  set u : ℕ → ℕ := fun j => Y * 16384 + 2 ^ 39 - δ j - t j
  have hδ : ∀ j, δ j ≤ 1 := fun j => by simp only [δ]; split_ifs <;> lia
  have hu : Y * pack (fun _ => 16384) D + pack (fun _ => 2 ^ 39) D - 1 - pack t D = pack u D := by
    have h1 : pack δ D = 1 := by
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_lt hD
      rw [zero_add]
      exact pack_single D
    have h2 : Y * pack (fun _ => 16384) D + pack (fun _ => 2 ^ 39) D =
        pack u D + pack t D + pack δ D := by
      rw [← pack_mul, ← pack_add, ← pack_add, ← pack_add]
      exact pack_congr fun j hj => by have := htlt j hj; have := hδ j; simp only [u]; lia
    rw [h2, h1]
    lia
  rw [hu] at hf
  have hult : ∀ j < D, u j < 2 ^ 40 := fun j _ => by simp only [u]; lia
  have key : ∀ j < D, (R j + δ j ≤ 0) ∨ z s j = 0 := fun j hj => by
    have h1 : (pack (fun _ => 2 ^ 39) D).testBit (pos j) = true := by
      rw [testBit_pack (fun _ _ => by norm_num) hj]
      exact Nat.testBit_two_pow_self
    rw [← hf, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at h1
    rcases h1.1 with h2 | h2
    · left
      rw [testBit_pack hult hj, testBit_39 (hult j hj)] at h2
      have h3 := (ht j hj).1
      have := htlt j hj
      have := hδ j
      simp only [u] at h2
      lia
    · right
      rcases hst _ h2 with ⟨i, _, h3, h4⟩ | ⟨i, _, h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩
      · obtain rfl : j = i := by unfold pos at h3; lia
        exact h4
      · unfold pos at h3; lia
      · unfold pos at h3; lia
      · unfold pos at h3; lia
  have h1 : ∑ j ∈ Finset.range D, R j * z s j ≤ ∑ j ∈ Finset.range D, -(δ j : ℤ) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rcases key j (Finset.mem_range.1 hj) with h2 | h2
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hz]; push_cast; lia
      · have h3 : δ j = 0 := by simp [δ, hj0.ne']
        rw [h3] at h2 ⊢
        have := mul_nonneg (show (0 : ℤ) ≤ -R j by push_cast at h2; lia) (Int.natCast_nonneg (z s j))
        push_cast
        linarith
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · lia
      · simp [h2, δ, hj0.ne']
  have h2 : ∑ j ∈ Finset.range D, -(δ j : ℤ) = -1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hD)
      fun j _ hj => by simp [δ, hj]]
    simp [δ]
  lia

private theorem Data.leaf_sound {P : Data ι} (hP : P.Holds D z) (hD : 0 < D) {s : Bool}
    (hz : z s 0 = 1) {st st' : ℕ} (hst : ∀ b, st.testBit b → Known D z s b)
    (hst' : ∀ b, st'.testBit b → Known D z (!s) b) (y m : ℕ) :
    ∀ fuel c T, Comb D (z s) T → P.leaf s st st' y m fuel c T = true → False
  | 0, _, _, _, h => absurd h Bool.false_ne_true
  | fuel + 1, c, T, hT, h => by
    rw [Data.leaf_succ] at h
    cases hc : Nat.beq c 0
    swap
    · rw [hc, Bool.cond_true] at h
      exact hT.false hP hD hz hst h
    rw [hc, Bool.cond_false] at h
    have hr := hP.rows (c % 256)
    generalize P.rows.get (c % 256) = r at h hr
    obtain ⟨v, need, any, only⟩ := r
    simp only [meets_eq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨d, hd1, hd2, hd3⟩ := hr s (fun b hb => hst b (by
        have h5 := Nat.eq_of_beq_eq_true h1
        have h6 : need.testBit b = true := hb
        rw [← h5, Nat.testBit_and, Bool.and_eq_true] at h6
        exact h6.2)) (fun a ha => by
        have h5 : a &&& st' ≠ 0 := fun h0 => by
          have h6 := h2 a ha
          rw [h0] at h6
          exact absurd h6 (by decide)
        obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero h5
        rw [Nat.testBit_and, Bool.and_eq_true] at hb
        exact ⟨b, hb.1, hst' b hb.2⟩) fun ho => h3.resolve_left fun h5 => by
          rw [show only = true from ho] at h5; exact absurd h5 (by decide)
    exact Data.leaf_sound hP hD hz hst hst' y m fuel _ _ (hT.add _ hd1 hd2 hd3) h4

theorem Known.of_or {s : Bool} {a m : ℕ} (ha : ∀ b, a.testBit b → Known D z s b)
    (hm : ∀ b, m.testBit b → Known D z s b) (b : ℕ) (h : (a ||| m).testBit b) : Known D z s b := by
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha b) (hm b)

theorem Known.of_pow {s : Bool} {j : ℕ} (hj : j < D) (h : z s j = 0) (b : ℕ)
    (hb : (2 ^ pos j).testBit b) : Known D z s b := by
  rw [Nat.testBit_two_pow, decide_eq_true_iff] at hb
  exact Or.inl ⟨j, hj, hb.symm, h⟩

/-- **Soundness.** If the tree checks, no vectors `z` satisfy the inequalities. -/
theorem Tree.false_of_check {P : Data ι} (hP : P.Holds D z) (hD : 0 < D) (hz : ∀ s, z s 0 = 1)
    (hout : ∀ s j, D ≤ j → z s j ≠ 0) :
    ∀ (t : Tree) (a b : ℕ), (∀ i, a.testBit i → Known D z true i) →
      (∀ i, b.testBit i → Known D z false i) → t.check P a b = true → False := by
  have h0 : ∀ s, Comb D (z s) 0 := fun s =>
    ⟨0, fun _ => 0, fun _ => 0, fun _ _ => by simp, by
      have := pack_mul 0 (fun _ => 0) D
      simp only [zero_mul] at this
      rw [this]; simp, by simp⟩
  intro t
  induction t with
  | leaf s w c =>
    intro a b ha hb h
    cases s
    · exact P.leaf_sound hP hD (hz _) hb ha (2 ^ w) (2 ^ (w + 8)) 32 c 0 (h0 _) h
    · exact P.leaf_sound hP hD (hz _) ha hb (2 ^ w) (2 ^ (w + 8)) 32 c 0 (h0 _) h
  | split s j t f iht ihf =>
    intro a b ha hb h
    have h1 : ∀ s, z s j = 0 → ∀ i, (2 ^ pos j).testBit i → Known D z s i := fun s h0 =>
      Known.of_pow (not_le.1 fun hj => hout s j hj h0) h0
    cases s
    all_goals simp only [Tree.check_split, Bool.cond_false, Bool.cond_true, Bool.and_eq_true] at h
    · by_cases h0 : z false j = 0
      · exact ihf a _ ha (Known.of_or hb (h1 _ h0)) h.2
      · exact iht a _ ha (Known.of_or hb (hP.moves _ j h0)) h.1
    · by_cases h0 : z true j = 0
      · exact ihf _ b (Known.of_or ha (h1 _ h0)) hb h.2
      · exact iht _ b (Known.of_or ha (hP.moves _ j h0)) hb h.1

end Sound

end PackedFarkas
