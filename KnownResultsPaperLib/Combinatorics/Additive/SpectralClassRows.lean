module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralClassCounts
import all KnownResultsPaperLib.Combinatorics.Additive.PackedFarkas

/-!
# Contradictions between orders, by certificates on the numbers of pairs by class

Let `V true` and `V false` be the two sides of a spectral pair on 720 pulses. For each side there are 121
unknowns (`ClassPairs.unk`): `1`, the numbers of pairs of each of the 30 orders, and the numbers of
pairs `ClassPairs.count`, by family and by order modulo `80`. `ClassPairs.CFact` lists linear
inequalities between them: squares, squares that are zero because an order occurs on the other side, and
totals. A *certificate* combines them into a contradiction, under a list of literals "this order occurs"
or "this order does not occur"; `ClassPairs.not_forall_of_cert` says that these literals do not all hold.
The arithmetic is that of `PackedFarkas.lean`.
-/

@[expose] public section

namespace TilingCanons

open ZMod PackedFarkas

namespace ClassPairs

/-- The orders on 720 pulses. -/
def orders720 : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72,
  80, 90, 120, 144, 180, 240, 360, 720]

/-- Order number `i` on 720 pulses. -/
def ord (i : ℕ) : ℕ := orders720.getD i 0

/-- Order number `k` modulo `80`. -/
def ord80 (k : ℕ) : ℕ := orders80.getD k 0

/-- The weight of a list. -/
def wt (w : List ℤ) (l : Fin 9) : ℤ := w.getD l.val 0

/-- The first label of the same third. -/
def base (l : Fin 9) : Fin 9 := ⟨3 * (l.val / 3), by lia⟩

/-- A sum of products of weights that depends on the family only. -/
structure Shape where
  /-- The weights by label. -/
  W : List (List ℤ × List ℤ)
  /-- The sum of the products, by family. -/
  g : List ℤ
  /-- Whether the products are squares. -/
  sq : Bool
  /-- The products are zero if the power sum of order `3 ^ k * q` is, for these `k`. -/
  null : List ℕ
  /-- Whether the total is known. -/
  tot : Bool

/-- What is known of a side. -/
structure Side where
  /-- The family of two labels. -/
  fam : Fin 9 → Fin 9 → ℕ
  /-- The power of `3` in the order of a difference, by family. -/
  part : List ℕ
  /-- The number of onsets of each label, or of each third at its first label. -/
  mass : List ℤ
  /-- Whether each label is known, or only each third. -/
  fine : Bool
  /-- Whether the power sum of order `3` is zero. -/
  thirds : Bool
  /-- The shapes. -/
  shapes : List Shape

/-- What a shape says is true. -/
def Shape.Ok (S : Side) (sh : Shape) : Prop :=
  (∀ l l', (sh.W.map fun w => wt w.1 l * wt w.2 l').sum = sh.g.getD (S.fam l l') 0) ∧
    (S.fine = false → ∀ l, sh.g.getD (S.fam l l) 0 = sh.g.getD (S.fam (base l) (base l)) 0) ∧
      (sh.sq = true → ∀ w ∈ sh.W, w.1 = w.2) ∧
        (∀ k ∈ sh.null, k < 3 ∧ ∀ w ∈ sh.W, wt w.1 ∈ squares k ∨ wt w.2 ∈ squares k) ∧
          (sh.tot = true → S.fine = false → ∀ w ∈ sh.W, ∀ l, wt w.1 l = wt w.1 (base l) ∧
            wt w.2 l = wt w.2 (base l))

instance (S : Side) (sh : Shape) : Decidable (sh.Ok S) := by unfold Shape.Ok; infer_instance

/-- The Ramanujan sums of the orders modulo `80`. -/
def ram80 : List (List ℤ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, -1, 1, 1, -1],
  [2, 2, 2, 2, -2, 2, 0, 2, -2, 0],
  [4, 4, 4, -1, 4, -1, 4, -1, -1, -1],
  [4, 4, -4, 4, 0, 4, 0, -4, 0, 0],
  [4, 4, 4, -1, 4, -1, -4, -1, -1, 1],
  [8, -8, 0, 8, 0, -8, 0, 0, 0, 0],
  [8, 8, 8, -2, -8, -2, 0, -2, 2, 0],
  [16, 16, -16, -4, 0, -4, 0, 4, 0, 0],
  [32, -32, 0, -8, 0, 8, 0, 0, 0, 0]]

/-- The Ramanujan sum of the orders number `q` and `k`. -/
def ram (q k : ℕ) : ℤ := (ram80.getD q []).getD k 0

theorem ram_eq : ∀ q < 10, ∀ k < 10, ram q k = ramanujanSum (ord80 q) (80 / ord80 k) := by
  decide +kernel

/-- The inequalities. -/
inductive CFact
  /-- A sum of squares is not negative. -/
  | square (sh q : ℕ)
  /-- It is zero if the order `3 ^ k * q` occurs on the other side. -/
  | null (neg : Bool) (k sh q : ℕ)
  /-- The total of some families. -/
  | total (neg : Bool) (sh : ℕ)
  /-- If one difference has order number `i`, two have. -/
  | present (i : ℕ)

/-- A sign. -/
def sgn (neg : Bool) : ℤ := if neg then -1 else 1

/-- Shape number `i`. -/
def Side.shape (S : Side) (i : ℕ) : Shape := S.shapes.getD i ⟨[], [], false, [], false⟩

/-- The sum over the onsets of a function of the label. -/
def Side.sum (S : Side) (φ : Fin 9 → ℤ) : ℤ := ((List.finRange 9).map fun l => S.mass.getD l.val 0 * φ l).sum

/-- The part of the pairs of equal onsets. -/
def Side.diag (S : Side) (sh : Shape) : ℤ := S.sum fun l => sh.g.getD (S.fam l l) 0

/-- The coefficient of the family `f` and the order number `k`. -/
def CFact.coef (S : Side) : CFact → ℕ → ℕ → ℤ
  | .square sh q, f, k => (S.shape sh).g.getD f 0 * ram q k
  | .null neg _ sh q, f, k => sgn neg * ((S.shape sh).g.getD f 0 * ram q k)
  | .total neg sh, f, _ => sgn neg * (S.shape sh).g.getD f 0
  | .present i, f, k => if S.part.getD f 0 * ord80 k = ord i then 1 else 0

/-- The constant. -/
def CFact.const (S : Side) : CFact → ℤ
  | .square sh q => ram q 0 * S.diag (S.shape sh)
  | .null neg _ sh q => sgn neg * (ram q 0 * S.diag (S.shape sh))
  | .total neg sh => sgn neg * (S.diag (S.shape sh) -
      ((S.shape sh).W.map fun w => S.sum (wt w.1) * S.sum (wt w.2)).sum)
  | .present _ => -2

/-- The number of unknowns. -/
def size : ℕ := 121

/-- The bit "order number `i` occurs". -/
def occurs (i : ℕ) : ℕ := 2 ^ pos (size + 1 + i)

/-- The mark of a side. -/
def mark (s : Bool) : ℕ := 2 ^ pos (if s then 2 * size else 2 * size + 1)

/-- The coefficients of an inequality. -/
def CFact.vec (S : Side) (f : CFact) (j : ℕ) : ℤ :=
  if j = 0 then f.const S else if j < 31 then 0 else f.coef S ((j - 31) / 10) ((j - 31) % 10)

/-- The row of an inequality. -/
def CFact.toRow (S : Side) (s : Bool) (f : CFact) : Row where
  val := pack (fun j => (f.vec S j + 16384).toNat) size + 2 ^ (40 * size)
  need := match f with
    | .present i => mark s ||| occurs i
    | _ => mark s
  any := match f with
    | .null _ k _ q => if S.thirds = true ∧ k = 1 ∧ q = 0 then [] else
        [occurs (orders720.idxOf (3 ^ k * ord80 q))]
    | _ => []
  only := false

/-- What an inequality needs of its parameters. -/
def CFact.Ok (S : Side) : CFact → Prop
  | .square sh q => sh < S.shapes.length ∧ q < 10 ∧ (S.shape sh).sq = true
  | .null _ k sh q => sh < S.shapes.length ∧ q < 10 ∧ k ∈ (S.shape sh).null ∧ (k = 0 → q ≠ 0)
  | .total _ sh => sh < S.shapes.length ∧ (S.shape sh).tot = true
  | .present i => 0 < i ∧ i < 30

instance (S : Side) : DecidablePred (CFact.Ok S) := fun f => by cases f <;> unfold CFact.Ok <;> infer_instance

/-- The coefficients are small. -/
def CFact.Small (S : Side) (f : CFact) : Prop :=
  (-16384 ≤ f.const S ∧ f.const S ≤ 16384) ∧
    ∀ i < 9, ∀ k < 10, -16384 ≤ f.coef S i k ∧ f.coef S i k ≤ 16384

instance (S : Side) : DecidablePred (CFact.Small S) := fun f => by unfold CFact.Small; infer_instance

/-- The rows are those of inequalities. -/
def RowsOk (S : Side) (s : Bool) (rows : Table CFact) : Prop :=
  rows.All fun f r => f.Ok S ∧ f.Small S ∧ r = f.toRow S s

instance (S : Side) (s : Bool) (rows : Table CFact) : Decidable (RowsOk S s rows) := by
  unfold RowsOk; infer_instance

/-! ### Soundness -/

/-- The description of a side is right. -/
structure SideOk (S : Side) (σ : Equiv.Perm (Fin 3)) (A : Finset (ZMod 720)) : Prop where
  fam_lt : ∀ l l', S.fam l l' < 9
  part : ∀ l l', S.part.getD (S.fam l l') 0 = if l = l' then 1 else if l.val / 3 = l'.val / 3 then 3 else 9
  mass : ∀ φ : Fin 9 → ℤ, (S.fine = false → ∀ l, φ l = φ (base l)) → ∑ a ∈ A, φ (label σ a) = S.sum φ
  thirds : S.thirds = true → power A 3 = 0
  shapes : ∀ sh ∈ S.shapes, sh.Ok S

/-- The unknowns. -/
def unk (V : Bool → Finset (ZMod 720)) (σ : Bool → Equiv.Perm (Fin 3)) (S : Bool → Side) (s : Bool)
    (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j < 31 then pairsGcd (V s) (720 / ord (j - 1)) else
    count (σ s) (S s).fam (V s) ((j - 31) / 10) (ord80 ((j - 31) % 10))

theorem sum_ord80 (φ : ℕ → ℤ) : ∑ d ∈ orders80.toFinset, φ d = ∑ k ∈ Finset.range 10, φ (ord80 k) := by
  simp [orders80, ord80, Finset.sum_range_succ]
  ring

theorem sum_range_mul (φ : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n * 10), φ j = ∑ f ∈ Finset.range n, ∑ k ∈ Finset.range 10, φ (f * 10 + k) := by
  induction n with
  | zero => simp
  | succ n ih => 
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    exact (Finset.sum_range_succ (fun f => ∑ k ∈ Finset.range 10, φ (f * 10 + k)) n).symm

/-- A row, as a sum over the families and the orders. -/
theorem sum_row (V : Bool → Finset (ZMod 720)) (σ : Bool → Equiv.Perm (Fin 3)) (S : Bool → Side)
    (s : Bool) (c₀ : ℤ) (c : ℕ → ℕ → ℤ) :
    ∑ j ∈ Finset.range size, (if j = 0 then c₀ else if j < 31 then 0 else c ((j - 31) / 10) ((j - 31) % 10)) *
      (unk V σ S s j : ℤ) = c₀ + ∑ f ∈ Finset.range 9, ∑ k ∈ Finset.range 10,
        c f k * count (σ s) (S s).fam (V s) f (ord80 k) := by
  rw [show size = 31 + 9 * 10 from rfl, Finset.sum_range_add, sum_range_mul]
  congr 1
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun j hj h0 => by
      rw [ite_eq_right h0, ite_eq_left (Finset.mem_range.1 hj), zero_mul]]
    simp [unk]

theorem classForm_comm {n : ℕ} [NeZero n] {q : ℕ} (hq : q ∣ n) (A : Finset (ZMod n)) (w w' : ZMod n → ℤ) :
    classForm A q w w' = classForm A q w' w := by
  have h : (classForm A q w w' : ℝ) = classForm A q w' w := by
    rw [classForm_eq_sum hq, classForm_eq_sum hq]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  exact_mod_cast h

theorem ord80_mem {q : ℕ} (hq : q < 10) : ord80 q ∈ orders80 := by revert q; decide +kernel

theorem ord80_dvd {q : ℕ} (hq : q < 10) : ord80 q ∣ 80 := by revert q; decide +kernel

section Rows

variable {V : Bool → Finset (ZMod 720)} {σ : Bool → Equiv.Perm (Fin 3)} {S : Bool → Side}

/-- A shape at a frequency, through the unknowns. -/
theorem sum_shape {s : Bool} (hS : SideOk (S s) (σ s) (V s)) {sh : Shape} (hsh : sh.Ok (S s)) {q : ℕ}
    (hq : q < 10) :
    (sh.W.map fun w => classForm (V s) (ord80 q) (fun a => wt w.1 (label (σ s) a))
      fun a => wt w.2 (label (σ s) a)).sum = ram q 0 * (S s).diag sh +
        ∑ f ∈ Finset.range 9, ∑ k ∈ Finset.range 10,
          sh.g.getD f 0 * ram q k * count (σ s) (S s).fam (V s) f (ord80 k) := by
  have h := sum_eq (F := 9) (σ s) hS.fam_lt (V s) (ord80_dvd hq)
    (W := sh.W.map fun w => (wt w.1, wt w.2)) (g := fun f => sh.g.getD f 0) fun l l' => by
      rw [List.map_map]; exact hsh.1 l l'
  rw [List.map_map] at h
  refine h.trans ?_
  congr 1
  · rw [ram_eq q hq 0 (by norm_num), Side.diag, ← hS.mass _ hsh.2.1]
    rfl
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [sum_ord80 fun d => sh.g.getD f 0 * ramanujanSum (ord80 q) (80 / d) * (count (σ s) (S s).fam (V s) f d : ℤ)]
    exact Finset.sum_congr rfl fun k hk => by rw [ram_eq q hq k (Finset.mem_range.1 hk)]

theorem classForm_ord_one (A : Finset (ZMod 720)) (w w' : ZMod 720 → ℤ) :
    classForm A 1 w w' = (∑ a ∈ A, w a) * ∑ a ∈ A, w' a := by
  have h : ∀ g, ramanujanSum 1 g = 1 := fun g => by
    simp [ramanujanSum, Finset.filter_singleton]
  simp only [classForm, h, mul_one, Finset.sum_mul_sum]

theorem order_eq : ∀ t : ZMod 720, 720 / Nat.gcd t.val 720 =
    (if 9 ∣ t.val then 1 else if 3 ∣ t.val then 3 else 9) * (80 / Nat.gcd t.val 80) := by
  decide +kernel

/-- The order of a difference through its family. -/
theorem order_eq_part {s : Bool} (hS : SideOk (S s) (σ s) (V s)) (x y : ZMod 720) :
    720 / Nat.gcd (x - y).val 720 = (S s).part.getD ((S s).fam (label (σ s) x) (label (σ s) y)) 0 *
      (80 / Nat.gcd (x - y).val 80) := by
  simp only [order_eq, hS.part, (dvd_sub_iff (σ s) x y).1, (dvd_sub_iff (σ s) x y).2]

theorem count_le {s : Bool} (hS : SideOk (S s) (σ s) (V s)) (f d : ℕ) :
    count (σ s) (S s).fam (V s) f d ≤ pairsGcd (V s) (720 / ((S s).part.getD f 0 * d)) := by
  refine Finset.card_le_card (Finset.monotone_filter_right _ fun x _ hx => ?_)
  obtain ⟨-, rfl, rfl⟩ := hx
  rw [← order_eq_part hS, Nat.div_div_self (Nat.gcd_dvd_right _ _) (by norm_num)]

theorem count_eq_zero_of_one {s : Bool} (hS : SideOk (S s) (σ s) (V s)) {f d : ℕ}
    (h : (S s).part.getD f 0 * d = 1) : count (σ s) (S s).fam (V s) f d = 0 := by
  rw [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x - ⟨h1, rfl, rfl⟩
  rw [← order_eq_part hS] at h
  have h2 : ∀ t : ZMod 720, 720 / Nat.gcd t.val 720 = 1 → t = 0 := by decide +kernel
  exact h1 (sub_eq_zero.1 (h2 _ h))

theorem sum_present {s : Bool} (hS : SideOk (S s) (σ s) (V s)) {e : ℕ} (he : e ∣ 720) (he1 : e ≠ 1) :
    ∑ f ∈ Finset.range 9, ∑ k ∈ Finset.range 10, (if (S s).part.getD f 0 * ord80 k = e then 1 else 0) *
      (count (σ s) (S s).fam (V s) f (ord80 k) : ℤ) = pairsGcd (V s) (720 / e) := by
  classical
  have h1 : ∀ f, ∑ k ∈ Finset.range 10, (if (S s).part.getD f 0 * ord80 k = e then 1 else 0) *
      (count (σ s) (S s).fam (V s) f (ord80 k) : ℤ) = ∑ d ∈ orders80.toFinset,
        (if (S s).part.getD f 0 * d = e then 1 else 0) * (count (σ s) (S s).fam (V s) f d : ℤ) := fun f =>
    (sum_ord80 fun d => (if (S s).part.getD f 0 * d = e then 1 else 0) *
      (count (σ s) (S s).fam (V s) f d : ℤ)).symm
  have hd : orders80.toFinset = Nat.divisors 80 := by decide +kernel
  rw [Finset.sum_congr rfl fun f _ => h1 f]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_product', ← Finset.sum_filter, pairsGcd,
    Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod 720 × ZMod 720 =>
      ((S s).fam (label (σ s) x.1) (label (σ s) x.2), 80 / Nat.gcd (x.1 - x.2).val 80))
      (t := (Finset.range 9 ×ˢ orders80.toFinset).filter fun x => (S s).part.getD x.1 0 * x.2 = e)]
  · push_cast
    refine Finset.sum_congr rfl fun fd hfd => ?_
    have h2 := (Finset.mem_filter.1 hfd).2
    rw [count, Finset.filter_filter]
    congr 2
    refine Finset.filter_congr fun x _ => ?_
    rw [Prod.ext_iff]
    refine ⟨fun ⟨_, h3, h4⟩ => ⟨?_, h3, h4⟩, fun ⟨h3, h4, h5⟩ => ⟨?_, h4, h5⟩⟩
    · rw [← h2, ← h3, ← h4, ← order_eq_part hS, Nat.div_div_self (Nat.gcd_dvd_right _ _) (by norm_num)]
    · intro h6
      rw [h6, sub_self, ZMod.val_zero, Nat.gcd_zero_left] at h3
      have h7 := Nat.div_mul_cancel he
      have : e = 1 := by rw [← h3] at h7; lia
      exact he1 this
  · intro x hx
    have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (hS.fam_lt _ _), ?_⟩, ?_⟩)
    · rw [hd]
      exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), by norm_num⟩
    · dsimp only
      rw [← order_eq_part hS, h3, Nat.div_div_self he (by norm_num)]

/-- What is supposed of the two sides. -/
structure PairOk (V : Bool → Finset (ZMod 720)) (σ : Bool → Equiv.Perm (Fin 3)) (S : Bool → Side) : Prop where
  pair : ∀ s, ZMod.IsSpectralPair (V s) (V !s)
  side : ∀ s, SideOk (S s) (σ s) (V s)

theorem known_occurs {s : Bool} {i : ℕ} (hi : i < 30) (h : ∃ b, (occurs i).testBit b ∧ Known size (unk V σ S) s b) :
    pairsGcd (V s) (720 / ord i) ≠ 0 := by
  obtain ⟨b, hb, h⟩ := h
  rw [occurs, Nat.testBit_two_pow, decide_eq_true_iff] at hb
  subst hb
  unfold Known pos size at h
  rcases h with ⟨j, hj, h1, -⟩ | ⟨j, hj, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · lia
  · obtain rfl : j = i + 1 := by lia
    rwa [unk, ite_eq_right (by lia), ite_eq_left (by lia), Nat.add_sub_cancel] at h2
  · lia
  · lia

theorem side_of_mark {s s' : Bool} (h : ∀ b, (mark s).testBit b → Known size (unk V σ S) s' b) : s' = s := by
  have h1 := h _ (by rw [mark, Nat.testBit_two_pow_self])
  unfold Known pos size at h1
  cases s <;> cases s' <;> simp only [Bool.false_eq_true, ite_false, ite_true, and_false, or_false,
    false_or, and_true, reduceCtorEq] at h1 ⊢
  · rcases h1 with ⟨j, hj, h1, -⟩ | ⟨j, hj, h1, h2⟩ | h1 <;> lia
  · rcases h1 with ⟨j, hj, h1, -⟩ | ⟨j, hj, h1, h2⟩ | h1 <;> lia

/-- The value of an inequality. -/
def CFact.value (V : Bool → Finset (ZMod 720)) (σ : Bool → Equiv.Perm (Fin 3)) (S : Bool → Side) (s : Bool)
    (f : CFact) : ℤ :=
  f.const (S s) + ∑ i ∈ Finset.range 9, ∑ k ∈ Finset.range 10,
    f.coef (S s) i k * count (σ s) (S s).fam (V s) i (ord80 k)

theorem square_nonneg {s : Bool} (hS : SideOk (S s) (σ s) (V s)) {sh q : ℕ}
    (hsh : ((S s).shape sh).Ok (S s)) (hq : q < 10) (h : ((S s).shape sh).sq = true) :
    0 ≤ (CFact.square sh q).value V σ S s := by
  simp only [CFact.value, CFact.const, CFact.coef]
  rw [← sum_shape hS hsh hq]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  rw [hsh.2.2.1 h w hw]
  exact classForm_self_nonneg ((ord80_dvd hq).trans (by norm_num)) _ _

theorem sum_neg (neg : Bool) (c₀ : ℤ) (c : ℕ → ℕ → ℤ) (x : ℕ → ℕ → ℕ) :
    sgn neg * c₀ + ∑ i ∈ Finset.range 9, ∑ k ∈ Finset.range 10, sgn neg * c i k * x i k =
      sgn neg * (c₀ + ∑ i ∈ Finset.range 9, ∑ k ∈ Finset.range 10, c i k * x i k) := by
  simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem null_nonneg {s : Bool} (hS : SideOk (S s) (σ s) (V s)) {k sh q : ℕ} (neg : Bool)
    (hsh : ((S s).shape sh).Ok (S s)) (hq : q < 10) (h : k ∈ ((S s).shape sh).null)
    (hp : power (V s) (3 ^ k * ord80 q) = 0) : 0 ≤ (CFact.null neg k sh q).value V σ S s := by
  obtain ⟨hk, h4⟩ := hsh.2.2.2.1 k h
  have h5 : ((S s).shape sh).W.map (fun w => classForm (V s) (ord80 q)
      (fun a => wt w.1 (label (σ s) a)) fun a => wt w.2 (label (σ s) a)) =
      ((S s).shape sh).W.map fun _ => 0 := List.map_congr_left fun w hw => by
    rcases h4 w hw with h5 | h5
    · exact classForm_eq_zero_of_power (σ s) hk (ord80_mem hq) hp h5 _
    · rw [classForm_comm ((ord80_dvd hq).trans (by norm_num))]
      exact classForm_eq_zero_of_power (σ s) hk (ord80_mem hq) hp h5 _
  have h6 := sum_shape hS hsh hq
  rw [h5] at h6
  simp only [CFact.value, CFact.const, CFact.coef]
  rw [sum_neg neg _ fun f k => ((S s).shape sh).g.getD f 0 * ram q k, ← h6]
  simp

theorem total_nonneg {s : Bool} (hS : SideOk (S s) (σ s) (V s)) {sh : ℕ} (neg : Bool)
    (hsh : ((S s).shape sh).Ok (S s)) (h : ((S s).shape sh).tot = true) :
    0 ≤ (CFact.total neg sh).value V σ S s := by
  have h6 := sum_shape (q := 0) hS hsh (by norm_num)
  have h7 : ∀ k < 10, ram 0 k = 1 := by decide +kernel
  have h8 : ((S s).shape sh).W.map (fun w => classForm (V s) (ord80 0)
      (fun a => wt w.1 (label (σ s) a)) fun a => wt w.2 (label (σ s) a)) =
      ((S s).shape sh).W.map fun w => (S s).sum (wt w.1) * (S s).sum (wt w.2) :=
    List.map_congr_left fun w hw => by
      rw [show ord80 0 = 1 from rfl, classForm_ord_one,
        hS.mass _ fun h' l => (hsh.2.2.2.2 h h' w hw l).1, hS.mass _ fun h' l => (hsh.2.2.2.2 h h' w hw l).2]
  rw [h8, h7 0 (by norm_num), one_mul] at h6
  have h9 : ∑ f ∈ Finset.range 9, ∑ k ∈ Finset.range 10, ((S s).shape sh).g.getD f 0 * ram 0 k *
      (count (σ s) (S s).fam (V s) f (ord80 k) : ℤ) =
      ∑ f ∈ Finset.range 9, ∑ k ∈ Finset.range 10, ((S s).shape sh).g.getD f 0 *
        (count (σ s) (S s).fam (V s) f (ord80 k) : ℤ) :=
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k hk => by
      rw [h7 k (Finset.mem_range.1 hk), mul_one]
  simp only [CFact.value, CFact.const, CFact.coef]
  rw [sum_neg neg _ fun f _ => ((S s).shape sh).g.getD f 0, h6, h9]
  apply le_of_eq
  ring

theorem ord_dvd : ∀ i < 30, ord i ∣ 720 ∧ (0 < i → ord i ≠ 1) := by decide +kernel

theorem present_nonneg {s : Bool} (hS : SideOk (S s) (σ s) (V s)) {i : ℕ} (h1 : 0 < i) (h2 : i < 30)
    (h : pairsGcd (V s) (720 / ord i) ≠ 0) : 0 ≤ (CFact.present i).value V σ S s := by
  simp only [CFact.value, CFact.const, CFact.coef]
  rw [sum_present hS (ord_dvd i h2).1 ((ord_dvd i h2).2 h1)]
  have h5 := (pairsGcd_eq_zero_or_two_le (V s) (ord_dvd i h2).1 ((ord_dvd i h2).2 h1)).resolve_left h
  lia

theorem idx_spec : ∀ k < 3, ∀ q < 10, orders720.idxOf (3 ^ k * ord80 q) < 30 ∧
    ord (orders720.idxOf (3 ^ k * ord80 q)) = 3 ^ k * ord80 q ∧ 3 ^ k * ord80 q ∣ 720 ∧
      ((k = 0 → q ≠ 0) → 3 ^ k * ord80 q ≠ 1) := by decide +kernel

/-- An order that occurs on the other side makes a power sum zero. -/
theorem power_eq_zero_of_occurs {s : Bool} (h : ZMod.IsSpectralPair (V s) (V !s)) {e : ℕ} (he : e ∣ 720)
    (he1 : e ≠ 1) (h0 : pairsGcd (V !s) (720 / e) ≠ 0) : power (V s) e = 0 := by
  refine power_eq_zero (by_contra fun h12 => h0 (pairsGcd_eq_zero h (fun h13 => he1 ?_) ?_))
  · have h14 := Nat.div_mul_cancel he
    rw [h13] at h14
    lia
  · rwa [Nat.div_div_self he (by norm_num)]

theorem mark_of_need {s s' : Bool} {f : CFact} (h : ∀ b, (f.toRow (S s) s).need.testBit b →
    Known size (unk V σ S) s' b) : s' = s := by
  refine side_of_mark (V := V) (σ := σ) (S := S) fun b hb => h b ?_
  cases f with
  | present i => rw [CFact.toRow, Nat.testBit_or, hb, Bool.true_or]
  | _ => exact hb

/-- **The inequalities hold.** -/
theorem row_holds (hV : PairOk V σ S) {s : Bool} {f : CFact} (hf : f.Ok (S s)) (hs : f.Small (S s)) :
    (f.toRow (S s) s).Holds size (unk V σ S) := by
  intro s' hneed hany _
  obtain rfl := mark_of_need hneed
  have hS := hV.side s'
  have hmem : ∀ {i}, i < (S s').shapes.length → ((S s').shape i).Ok (S s') := fun {i} hi =>
    hS.shapes _ (by rw [Side.shape, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  refine ⟨f.vec (S s'), fun j hj => ?_, rfl, ?_⟩
  · unfold CFact.vec
    split_ifs with h1 h2
    · exact hs.1
    · norm_num
    · exact hs.2 _ (by unfold size at hj; lia) _ (by lia)
  have h0 : ∑ j ∈ Finset.range size, f.vec (S s') j * (unk V σ S s' j : ℤ) = f.value V σ S s' :=
    sum_row V σ S s' (f.const (S s')) (f.coef (S s'))
  rw [h0]
  cases f with
  | square sh q => exact square_nonneg hS (hmem hf.1) hf.2.1 hf.2.2
  | null neg k sh q =>
    obtain ⟨h1, h2, h3, h4⟩ := hf
    obtain ⟨hk, -⟩ := (hmem h1).2.2.2.1 k h3
    refine null_nonneg hS neg (hmem h1) h2 h3 ?_
    by_cases h5 : (S s').thirds = true ∧ k = 1 ∧ q = 0
    · obtain ⟨h5, rfl, rfl⟩ := h5
      exact hS.thirds h5
    obtain ⟨h7, h8, h9, h11⟩ := idx_spec k hk q h2
    have h10 := known_occurs h7 (hany (occurs (orders720.idxOf (3 ^ k * ord80 q))) (by
      simp only [CFact.toRow, ite_eq_right h5]; exact List.mem_singleton_self _))
    rw [h8] at h10
    exact power_eq_zero_of_occurs (hV.pair s') h9 (h11 h4) h10
  | total neg sh => exact total_nonneg hS neg (hmem hf.1) hf.2
  | present i =>
    refine present_nonneg hS hf.1 hf.2 (known_occurs hf.2 ⟨_, Nat.testBit_two_pow_self, hneed _ ?_⟩)
    rw [CFact.toRow, Nat.testBit_or, occurs, Nat.testBit_two_pow_self, Bool.or_true]

end Rows

end ClassPairs

end TilingCanons
