module

public import KnownResultsPaperLib.Combinatorics.Additive.PackedFarkas
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairBounds
public import Mathlib.Data.List.GetD

/-!
# Spectral rhythms of one size, by a case tree on the orders of the differences

Let `A` be a rhythm of `k` onsets on `n` pulses, with a spectrum `B`. For each divisor `d` of `n`,
the unknowns are the numbers of ordered pairs of `A`, and of `B`, whose difference has order `d`
(`pairsGcd _ (n / d)`). `SpectralPairCounts.lean` and `SpectralPairBounds.lean` prove
linear inequalities between them, some of which need that certain orders occur in the other set, or
do not occur in the same one. `Fact` lists these inequalities, `Cycle.row` writes them in the form
that `PackedFarkas` checks, and `Cycle.exists_isTiling_of_check` is the conclusion: if a case tree
checks, every spectral rhythm of `k` onsets on `n` pulses tiles.
-/

@[expose] public section

namespace TilingCanons

open ZMod PackedFarkas

/-! ### The power sums through the numbers of pairs -/

/-- The Ramanujan sum: the sum of the `g`-th powers of the roots of unity of order `d`. -/
def ramanujanSum (d g : ℕ) : ℤ :=
  ∑ e ∈ d.divisors with e ∣ g, ArithmeticFunction.moebius (d / e) * e

theorem power_eq_sum {n : ℕ} [NeZero n] (A : Finset (ZMod n)) {d : ℕ} (hd : d ∣ n) :
    power A d = ∑ g ∈ n.divisors, (ramanujanSum d g : ℝ) * pairsGcd A g := by
  have h1 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℝ) (f := power A)
    (g := fun e => e * pairsDvd A e) {e | e ∣ n} fun _ _ => Dvd.dvd.trans).1
    (fun e _ he => sum_power he A) d (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)) hd
  rw [← h1, Nat.sum_divisorsAntidiagonal' fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) *
    (b * pairsDvd A b)]
  simp only [ramanujanSum, Int.cast_sum, Finset.sum_mul]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [pairsDvd_eq_sum ((Nat.dvd_of_mem_divisors he).trans hd), Finset.sum_filter, Nat.cast_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> push_cast <;> ring

/-! ### The inequalities -/

/-- A size `k` on a cycle of `n` pulses, with the list of the divisors of `n`, first 1, and some
prime powers `(p, a)` with `p ^ a ∣ n`. -/
structure Cycle where
  /-- The number of pulses. -/
  n : ℕ
  /-- The number of onsets. -/
  k : ℕ
  /-- The divisors of `n`. -/
  orders : List ℕ
  /-- The prime powers. -/
  primes : List (ℕ × ℕ)

/-- The inequalities, for one side of a spectral pair. -/
inductive Fact
  /-- There are at most `k ^ 2` pairs. -/
  | total
  /-- The power sum of order `d` is nonnegative. -/
  | power (d : ℕ)
  /-- It is zero if `d` is the order of a difference on the other side. -/
  | powerZero (d : ℕ)
  /-- If one difference has order `d`, two have. -/
  | present (d : ℕ)
  /-- The pairs that agree modulo `s` are the fewest when the classes are even. -/
  | even (s : ℕ)
  /-- The classes modulo `n / m` are small if the orders of the standard set `S` of `ℤ/m` do not
  occur. -/
  | standard (m : ℕ) (S : List ℕ)
  /-- For `n = p ^ a * r`, with `v` the exponent of `p` in `k`, the classes modulo a multiple `e`
  of `r` have at most `p ^ v` points. -/
  | cofactor (p a r v e : ℕ)
  /-- The classes modulo `s` have the same number of points modulo `p`, `α` or `α + p` at best. -/
  | modular (p s α : ℕ)
  /-- They have at least `α` points each, which is too many. -/
  | crowded (p s α : ℕ)
  /-- The orders of the standard set `S`, of size `n / k`, do not all miss, or the set tiles. -/
  | clause (S : List ℕ)

/-- Whether the inequality is a clause; those are for the set that does not tile. -/
def Fact.isClause : Fact → Bool
  | .clause _ => true
  | _ => false

/-- The order `n / g` is that of a difference of the standard set of `S` in `ℤ/n`; the exponents
are tested up to 9. -/
def standardOrder (n : ℕ) (S : List ℕ) (g : ℕ) : Bool :=
  decide (∀ p ∈ n.primeFactors, ∀ v ∈ Finset.range 10, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ n →
    p ^ (v + 1) ∈ S)

namespace Cycle

variable (c : Cycle)

/-- Order number `j`. -/
def ord (j : ℕ) : ℕ := c.orders.getD j 0

/-- The number of orders. -/
def size : ℕ := c.orders.length

/-- The lists are what they should be. -/
def Valid : Prop :=
  c.k ≠ 0 ∧ c.ord 0 = 1 ∧ c.orders.Nodup ∧ c.orders.toFinset = c.n.divisors ∧
    ∀ q ∈ c.primes, q.1.Prime ∧ q.1 ^ q.2 ∣ c.n

instance : Decidable c.Valid := by unfold Valid; infer_instance

/-- The bits of the orders that satisfy `q`, at the positions from `o`. -/
def mask (q : ℕ → Bool) (o : ℕ) : ℕ → ℕ
  | 0 => 0
  | J + 1 => bif q (c.ord J) then mask q o J ||| 2 ^ pos (o + J) else mask q o J

/-- The orders that satisfy `q` do not occur. -/
def absent (q : ℕ → Bool) : ℕ := c.mask q 0 c.size

/-- The orders that satisfy `q` occur. -/
def present (q : ℕ → Bool) : ℕ := c.mask q c.size c.size

/-- The row of the inequality `b ≤ ∑ w d * x d`, over the orders `d`. -/
def row (w : ℕ → ℤ) (b : ℤ) (need : ℕ) (any : List ℕ) (only : Bool) : Row where
  val := pack (fun j => ((if j = 0 then c.k * w 1 - b else w (c.ord j)) + 16384).toNat) c.size +
    2 ^ (40 * c.size)
  need := need
  any := any
  only := only

/-- The numbers of pairs that agree modulo `e`, as weights. -/
def agree (e d : ℕ) : ℤ := if e ∣ c.n / d then 1 else 0

/-- The weights of an inequality. -/
def weight : Fact → ℕ → ℤ
  | .total, d => -c.agree 1 d
  | .power d, d' => ramanujanSum d (c.n / d')
  | .powerZero d, d' => -ramanujanSum d (c.n / d')
  | .present d, d' => if d' = d then 1 else 0
  | .even s, d => c.agree s d
  | .standard m _, d => -c.agree (c.n / m) d
  | .cofactor _ _ _ _ e, d => -c.agree e d
  | .modular _ s _, d => c.agree s d
  | .crowded _ _ _, _ => 0
  | .clause S, d => if d ≠ 1 ∧ standardOrder c.n S (c.n / d) then 1 else 0

/-- The lower bound of an inequality. -/
def bound : Fact → ℤ
  | .total => -c.k ^ 2
  | .power _ | .powerZero _ => 0
  | .present _ | .clause _ => 2
  | .even s => (c.k % s * (c.k / s + 1) ^ 2 + (s - c.k % s) * (c.k / s) ^ 2 : ℕ)
  | .standard m S => -((m / ∏ s ∈ S.toFinset, s.minFac) * c.k : ℕ)
  | .cofactor p _ _ v _ => -(p ^ v * c.k : ℕ)
  | .modular p s α => (2 * α + p) * c.k - s * (α * (α + p))
  | .crowded _ _ _ => 1

/-- The orders that must not occur on the same side. -/
def need : Fact → ℕ
  | .present d => c.present (· == d)
  | .standard m S => c.absent fun d => decide (d ≠ 1 ∧ d ∣ m) && standardOrder m S (m / d)
  | _ => 0

/-- The orders that must occur on the other side: one of each list. -/
def any : Fact → List ℕ
  | .powerZero d => [c.present (· == d)]
  | .modular p s _ | .crowded p s _ => (c.orders.filter fun d => decide (d ≠ 1 ∧ d ∣ s)).map fun d =>
      c.present fun d' => decide (∃ i < 10, d' = p ^ i * d)
  | _ => []

/-- The row of an inequality. -/
def factRow (f : Fact) : Row :=
  c.row (c.weight f) (c.bound f) (c.need f) (c.any f) f.isClause

/-- What the inequality needs of its parameters. -/
def Ok : Fact → Prop
  | .total => True
  | .power d | .powerZero d | .present d => d ∣ c.n ∧ d ≠ 1
  | .even s => s ∣ c.n
  | .standard m S => m ∣ c.n ∧ S.toFinset ⊆ m.divisors.filter IsPrimePow
  | .cofactor p a r v e => p.Prime ∧ p.Coprime r ∧ c.n = p ^ a * r ∧ ¬ p ^ (v + 1) ∣ c.k ∧ r ∣ e ∧
      e ∣ c.n
  | .modular p s α => p.Prime ∧ ¬ p ∣ s ∧ s ∣ c.n ∧ s * α ≡ c.k [MOD p]
  | .crowded p s α => p.Prime ∧ ¬ p ∣ s ∧ s ∣ c.n ∧ s * α ≡ c.k [MOD p] ∧ α < p ∧ c.k < s * α
  | .clause S => S.toFinset ⊆ c.n.divisors.filter IsPrimePow ∧
      c.k * ∏ s ∈ S.toFinset, s.minFac = c.n

instance : DecidablePred c.Ok := fun f => by cases f <;> unfold Ok <;> infer_instance

/-- The coefficients of an inequality are small enough. -/
def Small (f : Fact) : Prop :=
  ∀ j < c.size, -16384 ≤ (if j = 0 then c.k * c.weight f 1 - c.bound f else c.weight f (c.ord j)) ∧
    (if j = 0 then c.k * c.weight f 1 - c.bound f else c.weight f (c.ord j)) ≤ 16384

instance : DecidablePred c.Small := fun f => by unfold Small; infer_instance

/-- What follows if order number `j` occurs: when `p ^ 2` does not divide the size, no two powers
of `p` occur, and none does when `p` does not divide it. -/
def move (j : ℕ) : ℕ :=
  c.present (· == c.ord j) ||| c.absent fun d => c.primes.any fun q =>
    decide (¬ q.1 ^ (if d = c.ord j then 1 else 2) ∣ c.k ∧ d ≠ 1 ∧ c.ord j ≠ 1 ∧
      d ∣ q.1 ^ q.2 ∧ c.ord j ∣ q.1 ^ q.2)

/-- The data are those of the cycle. -/
def Compiled (P : Data Fact) : Prop :=
  P.base = 2 ^ (40 * c.size) ∧ P.half = pack (fun _ => 2 ^ 39) c.size ∧
    P.off = pack (fun _ => 16384) c.size ∧ P.moves = (List.range c.size).map c.move ∧
      P.rows.All fun f r => c.Ok f ∧ c.Small f ∧ r = c.factRow f

/-! ### Soundness -/

variable {c}

theorem testBit_mask {q : ℕ → Bool} {o b : ℕ} : ∀ {J : ℕ},
    (c.mask q o J).testBit b = true ↔ ∃ j < J, q (c.ord j) = true ∧ b = pos (o + j)
  | 0 => by simp [mask]
  | J + 1 => by
    have ih := testBit_mask (q := q) (o := o) (b := b) (J := J)
    rw [mask]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
    cases h : q (c.ord J)
    · simp [ih]
    · simp [ih, Nat.testBit_or, Nat.testBit_two_pow, eq_comm (a := b)]

theorem sum_ord (hc : c.Valid) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range c.size, f (c.ord j) = ∑ d ∈ c.n.divisors, f d := by
  have h : ∀ l : List ℕ, ∑ j ∈ Finset.range l.length, f (l.getD j 0) = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
        ← ih, add_comm]; rfl
  rw [← hc.2.2.2.1, List.sum_toFinset f hc.2.2.1]
  exact h c.orders

theorem exists_ord (hc : c.Valid) {d : ℕ} (hd : d ∣ c.n) (hn : c.n ≠ 0) :
    ∃ j < c.size, c.ord j = d := by
  have h : d ∈ c.orders := List.mem_toFinset.1 (hc.2.2.2.1 ▸ Nat.mem_divisors.2 ⟨hd, hn⟩)
  obtain ⟨j, hj, h⟩ := List.getElem_of_mem h
  exact ⟨j, hj, by rw [ord, List.getD_eq_getElem _ _ hj, h]⟩

theorem ord_dvd (hc : c.Valid) {j : ℕ} (hj : j < c.size) : c.ord j ∣ c.n := by
  refine Nat.dvd_of_mem_divisors (hc.2.2.2.1 ▸ List.mem_toFinset.2 ?_)
  rw [ord, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem size_pos (hc : c.Valid) : 0 < c.size := by
  by_contra h
  have h1 := hc.2.1
  rw [ord, List.getD_eq_default _ _ (by unfold size at h; lia)] at h1
  exact absurd h1 (by decide)

theorem ord_inj (hc : c.Valid) {i j : ℕ} (hi : i < c.size) (hj : j < c.size)
    (h : c.ord i = c.ord j) : i = j := by
  rw [ord, ord, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff hc.2.2.1).1 h

section Pair

variable [NeZero c.n] (V : Bool → Finset (ZMod c.n))

/-- The unknowns: the number of pairs of each order, and 1 in position 0 for the constants. -/
def count (s : Bool) (j : ℕ) : ℕ :=
  if j = 0 ∨ c.size ≤ j then 1 else pairsGcd (V s) (c.n / c.ord j)

variable {V}

theorem absent_spec (hc : c.Valid) {q : ℕ → Bool} {s : Bool}
    (h : ∀ b, (c.absent q).testBit b → Known c.size (count V) s b) {d : ℕ} (hd : d ∣ c.n)
    (hq : q d = true) : pairsGcd (V s) (c.n / d) = 0 := by
  obtain ⟨j, hj, rfl⟩ := exists_ord hc hd (NeZero.ne _)
  rcases h (pos (0 + j)) (testBit_mask.2 ⟨j, hj, hq, rfl⟩) with ⟨i, _, h1, h2⟩ | ⟨i, _, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain rfl : j = i := by unfold pos at h1; lia
    unfold count at h2
    split_ifs at h2 with h3
    exact h2
  · unfold pos at h1; lia
  · unfold pos at h1; lia
  · unfold pos at h1; lia

omit [NeZero c.n] in
theorem present_spec (hc : c.Valid) {q : ℕ → Bool} {s : Bool} {b : ℕ}
    (hb : (c.present q).testBit b) (h : Known c.size (count V) s b) :
    ∃ d, d ∣ c.n ∧ q d = true ∧ (d ≠ 1 → pairsGcd (V s) (c.n / d) ≠ 0) := by
  obtain ⟨j, hj, hq, rfl⟩ := testBit_mask.1 hb
  refine ⟨c.ord j, ord_dvd hc hj, hq, fun h1 => ?_⟩
  rcases h with ⟨i, hi, h2, -⟩ | ⟨i, _, h2, h3⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
  · unfold pos at h2; lia
  · obtain rfl : j = i := by unfold pos at h2; lia
    unfold count at h3
    rwa [ite_eq_right] at h3
    rintro (rfl | h4)
    · exact h1 hc.2.1
    · lia
  · unfold pos at h2; lia
  · unfold pos at h2; lia

theorem sum_agree {A : Finset (ZMod c.n)} {e : ℕ} (he : e ∣ c.n) :
    ∑ d ∈ c.n.divisors, c.agree e d * pairsGcd A (c.n / d) = pairsDvd A e := by
  unfold agree
  rw [Nat.sum_div_divisors c.n fun g => (if e ∣ g then (1 : ℤ) else 0) * pairsGcd A g,
    pairsDvd_eq_sum he, Finset.sum_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp

theorem sum_ramanujanSum {A : Finset (ZMod c.n)} {d : ℕ} (hd : d ∣ c.n) :
    ((∑ d' ∈ c.n.divisors, ramanujanSum d (c.n / d') * pairsGcd A (c.n / d') : ℤ) : ℝ) =
      power A d := by
  rw [Nat.sum_div_divisors c.n fun g => ramanujanSum d g * (pairsGcd A g : ℤ), power_eq_sum A hd]
  push_cast
  rfl

/-- `Φ_d` divides the mask of one side if `d` is the order of a difference of the other. -/
theorem cyclotomic_dvd_of_pairsGcd {A B : Finset (ZMod c.n)} (h : ZMod.IsSpectralPair A B) {d : ℕ}
    (hd : d ∣ c.n) (hd1 : d ≠ 1) (h0 : pairsGcd B (c.n / d) ≠ 0) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly A := by
  by_contra h1
  have h2 : c.n / (c.n / d) = d := Nat.div_div_self hd (NeZero.ne _)
  refine h0 (pairsGcd_eq_zero h (fun h3 => hd1 ?_) (by rwa [h2]))
  rw [← h2, h3, Nat.div_self (NeZero.pos _)]

theorem standardOrder_of_forall {n : ℕ} {S : List ℕ} {g : ℕ}
    (h : ∀ p ∈ n.primeFactors, ∀ v, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ n →
      p ^ (v + 1) ∈ S.toFinset) : standardOrder n S g = true :=
  decide_eq_true fun p hp v _ h1 h2 h3 => List.mem_toFinset.1 (h p hp v h1 h2 h3)

/-- What `card_class_modEq` needs, from the orders that occur on the other side. -/
theorem cyclotomic_dvd_of_any (hc : c.Valid) {A : Finset (ZMod c.n)} {s : Bool}
    (h : ZMod.IsSpectralPair A (V s)) {p r α : ℕ} (hr : r ∣ c.n)
    (h2 : ∀ m ∈ c.any (.modular p r α), ∃ b, m.testBit b ∧ Known c.size (count V) s b) :
    ∀ d ∈ r.divisors.erase 1, ∃ i, Polynomial.cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A := by
  intro d hd
  obtain ⟨hd1, hd⟩ := Finset.mem_erase.1 hd
  have hd := Nat.dvd_of_mem_divisors hd
  obtain ⟨b, hb, hb'⟩ := h2 _ (List.mem_map_of_mem (List.mem_filter.2
    ⟨List.mem_toFinset.1 (hc.2.2.2.1 ▸ Nat.mem_divisors.2 ⟨hd.trans hr, NeZero.ne _⟩),
      decide_eq_true (⟨hd1, hd⟩ : d ≠ 1 ∧ d ∣ r)⟩))
  obtain ⟨d', hd', h4, h5⟩ := present_spec hc hb hb'
  obtain ⟨i, -, rfl⟩ := of_decide_eq_true h4
  have h6 : p ^ i * d ≠ 1 := fun h => hd1 (Nat.eq_one_of_mul_eq_one_left h)
  exact ⟨i, cyclotomic_dvd_of_pairsGcd h hd' h6 (h5 h6)⟩

/-- The inequalities hold. Only a clause needs that the first side does not tile. -/
theorem bound_le (hc : c.Valid) (hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s))
    (hk : ∀ s, (V s).card = c.k) {f : Fact}
    (hT : f.isClause = true → ¬ ∃ C, IsTiling (V true) C) (hf : c.Ok f)
    {s : Bool} (h1 : ∀ b, (c.need f).testBit b → Known c.size (count V) s b)
    (h2 : ∀ m ∈ c.any f, ∃ b, m.testBit b ∧ Known c.size (count V) (!s) b)
    (h3 : f.isClause = true → s = true) :
    c.bound f ≤ ∑ d ∈ c.n.divisors, c.weight f d * pairsGcd (V s) (c.n / d) := by
  have hn := NeZero.ne c.n
  cases f with
  | total =>
    simp only [weight, bound, neg_mul, Finset.sum_neg_distrib]
    rw [sum_agree (one_dvd _), pairsDvd_one, hk]
    push_cast
    exact le_rfl
  | power d =>
    simp only [weight, bound]
    have h := power_nonneg (V s) d
    rw [← sum_ramanujanSum hf.1] at h
    exact_mod_cast h
  | powerZero d =>
    obtain ⟨b, hb, hb'⟩ := h2 _ List.mem_cons_self
    obtain ⟨d', hd', h4, h5⟩ := present_spec hc hb hb'
    obtain rfl := beq_iff_eq.1 h4
    have h := power_eq_zero (cyclotomic_dvd_of_pairsGcd (hV s) hf.1 hf.2 (h5 hf.2))
    rw [← sum_ramanujanSum hf.1] at h
    simp only [weight, bound, neg_mul, Finset.sum_neg_distrib]
    rw [Int.cast_eq_zero.1 h, neg_zero]
  | present d =>
    obtain ⟨j, hj, hd⟩ := exists_ord hc hf.1 hn
    have hb : (c.present (· == d)).testBit (pos (c.size + j)) = true :=
      testBit_mask.2 ⟨j, hj, beq_iff_eq.2 hd, rfl⟩
    obtain ⟨d', hd', h4, h5⟩ := present_spec hc hb (h1 _ hb)
    obtain rfl := beq_iff_eq.1 h4
    simp only [weight, bound, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq', ite_eq_left (Nat.mem_divisors.2 ⟨hf.1, hn⟩)]
    exact_mod_cast (pairsGcd_eq_zero_or_two_le (V s) hf.1 hf.2).resolve_left (h5 hf.2)
  | even r =>
    simp only [weight, bound]
    rw [sum_agree hf]
    have h := le_pairsDvd_even hf (V s)
    rw [hk] at h
    exact_mod_cast h
  | standard m S =>
    obtain ⟨hm, hS⟩ := hf
    have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn hm
    have : NeZero m := ⟨hm0⟩
    simp only [weight, bound, neg_mul, Finset.sum_neg_distrib]
    rw [sum_agree (Nat.div_dvd_of_dvd hm), neg_le_neg_iff, ← hk s]
    refine Nat.cast_le.2 (pairsDvd_le_of_standard hm hS _ fun g hg h4 => ?_)
    obtain ⟨hg1, hg⟩ := Finset.mem_erase.1 hg
    have hg := Nat.dvd_of_mem_divisors hg
    refine absent_spec hc h1 ((Nat.div_dvd_of_dvd hg).trans hm) ?_
    rw [Nat.div_div_self hg hm0, standardOrder_of_forall h4, Bool.and_true, decide_eq_true_iff]
    refine ⟨fun h5 => hg1 ?_, Nat.div_dvd_of_dvd hg⟩
    rw [← Nat.div_mul_cancel hg, h5, one_mul]
  | cofactor p a r v e =>
    obtain ⟨hp, hpr, hn', hv, hre, he⟩ := hf
    simp only [weight, bound, neg_mul, Finset.sum_neg_distrib]
    rw [sum_agree he, neg_le_neg_iff, ← hk s]
    refine Nat.cast_le.2 (le_trans (b := pairsDvd (V s) r) (Finset.card_le_card
      (Finset.monotone_filter_right _ fun _ _ h => hre.trans h)) ?_)
    obtain ⟨n, k, orders, primes⟩ := c
    obtain rfl : n = p ^ a * r := hn'
    have h := hV !s
    rw [Bool.not_not] at h
    rw [← h.card_eq]
    exact pairsDvd_le hp (Nat.pos_of_ne_zero fun h0 => hn (by simp [h0])) hpr h (by rwa [hk])
  | modular p r α =>
    obtain ⟨hp, hpr, hr, hα⟩ := hf
    simp only [weight, bound]
    rw [sum_agree hr]
    have h := le_pairsDvd_add hp hpr hr (cyclotomic_dvd_of_any hc (hV s) hr h2) (by rwa [hk])
    rw [hk] at h
    have h := (Nat.cast_le (α := ℤ)).2 h
    push_cast at h
    linarith
  | crowded p r α =>
    obtain ⟨hp, hpr, hr, hα, hαp, hlt⟩ := hf
    refine absurd hlt (not_lt.2 ?_)
    rw [← hk s, card_eq_sum_class_of_dvd hr (V s), ← smul_eq_mul, ← Finset.card_range r,
      ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_le_sum fun y hy => ?_
    have h := card_class_modEq_of_mul hp hpr hr (cyclotomic_dvd_of_any (α := α) hc (hV s) hr h2)
      (by rwa [hk]) (Finset.mem_range.1 hy)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hαp] at h
    exact h ▸ Nat.mod_le _ _
  | clause S =>
    obtain rfl := h3 rfl
    obtain ⟨hS, hcard⟩ := hf
    by_contra hlt
    refine hT rfl (exists_isTiling_of_pairsGcd_eq_zero (Finset.card_pos.1 ?_) hS (by rwa [hk])
      fun g hg h4 => ?_)
    · rw [hk]; exact Nat.pos_of_ne_zero hc.1
    obtain ⟨hg1, hg⟩ := Finset.mem_erase.1 hg
    have hg := Nat.dvd_of_mem_divisors hg
    have hgg : c.n / (c.n / g) = g := Nat.div_div_self hg hn
    have hd1 : c.n / g ≠ 1 := fun h => hg1 (by rw [← hgg, h, Nat.div_one])
    have h5 := pairsGcd_eq_zero_or_two_le (V true) (Nat.div_dvd_of_dvd hg) hd1
    rw [hgg] at h5
    refine h5.resolve_right fun h6 => hlt ?_
    refine le_trans (b := c.weight (.clause S) (c.n / g) * pairsGcd (V true) (c.n / (c.n / g))) ?_
      (Finset.single_le_sum (f := fun d => c.weight (.clause S) d * pairsGcd (V true) (c.n / d))
        (fun d _ => mul_nonneg (by simp only [weight]; split_ifs <;> simp) (Int.natCast_nonneg _))
        (Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hg, hn⟩))
    rw [weight, hgg, ite_eq_left ⟨hd1, standardOrder_of_forall h4⟩, one_mul, bound]
    exact_mod_cast h6

theorem factRow_holds (hc : c.Valid) (hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s))
    (hk : ∀ s, (V s).card = c.k) {f : Fact}
    (hT : f.isClause = true → ¬ ∃ C, IsTiling (V true) C) (hf : c.Ok f) (hs : c.Small f) : (c.factRow f).Holds c.size (count V) := by
  intro s h1 h2 h3
  refine ⟨_, hs, rfl, ?_⟩
  have h := bound_le hc hV hk hT hf h1 h2 h3
  rw [← sum_ord hc fun d => c.weight f d * pairsGcd (V s) (c.n / d)] at h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (size_pos hc)
  rw [zero_add] at hm
  rw [hm, Finset.sum_range_succ'] at h ⊢
  rw [Finset.sum_congr rfl (g := fun j => c.weight f (c.ord (j + 1)) *
    (pairsGcd (V s) (c.n / c.ord (j + 1)) : ℤ)) fun j hj => by
      have := Finset.mem_range.1 hj
      rw [ite_eq_right j.succ_ne_zero, count, ite_eq_right (by lia)]]
  rw [hc.2.1, Nat.div_one, pairsGcd_self, hk] at h
  rw [ite_eq_left rfl, count, ite_eq_left (Or.inl rfl)]
  push_cast
  linarith

theorem move_spec (hc : c.Valid) (hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s))
    (hk : ∀ s, (V s).card = c.k) {s : Bool} {j : ℕ} (hj : j < c.size) (h : count V s j ≠ 0) :
    ∀ b, (c.move j).testBit b → Known c.size (count V) s b := by
  classical
  refine Known.of_or (fun b hb => ?_) fun b hb => ?_
  · obtain ⟨i, hi, h1, rfl⟩ := testBit_mask.1 hb
    exact Or.inr (Or.inl ⟨i, hi, rfl, ord_inj hc hi hj (beq_iff_eq.1 h1) ▸ h⟩)
  · obtain ⟨i, hi, h1, rfl⟩ := testBit_mask.1 hb
    refine Or.inl ⟨i, hi, by rw [zero_add], ?_⟩
    obtain ⟨⟨p, a⟩, hq, h2⟩ := List.any_eq_true.1 h1
    obtain ⟨hpk, hi1, hj1, hip, hjp⟩ := of_decide_eq_true h2
    obtain ⟨hp, ha⟩ := hc.2.2.2.2 _ hq
    have hne : ∀ {l}, c.ord l ≠ 1 → l ≠ 0 := fun h h0 => h (h0 ▸ hc.2.1)
    have hcount : ∀ {l}, l < c.size → c.ord l ≠ 1 →
        count V s l = pairsGcd (V s) (c.n / c.ord l) := fun hl h => by
      rw [count, ite_eq_right (by have := hne h; lia)]
    rw [hcount hj hj1] at h
    rw [hcount hi hi1]
    by_contra h0
    have hV' : ZMod.IsSpectralPair (V !s) (V s) := by simpa only [Bool.not_not] using hV !s
    have h3 := cyclotomic_dvd_of_pairsGcd hV' (ord_dvd hc hj) hj1 h
    have h4 := cyclotomic_dvd_of_pairsGcd hV' (ord_dvd hc hi) hi1 h0
    obtain ⟨u, hu, hu'⟩ := (Nat.dvd_prime_pow hp).1 hjp
    obtain ⟨w, hw, hw'⟩ := (Nat.dvd_prime_pow hp).1 hip
    rw [hu'] at h3 hj1 hpk
    rw [hw'] at h4 hi1 hpk
    have h6 : u ∈ levels p a (V !s) :=
      mem_levels.2 ⟨⟨Nat.pos_of_ne_zero fun h => hj1 (by simp [h]), hu⟩, h3⟩
    have h7 : w ∈ levels p a (V !s) :=
      mem_levels.2 ⟨⟨Nat.pos_of_ne_zero fun h => hi1 (by simp [h]), hw⟩, h4⟩
    have h5 : (if p ^ w = p ^ u then 1 else 2) ≤ (levels p a (V !s)).card := by
      split_ifs with h8
      · exact Finset.card_pos.2 ⟨u, h6⟩
      · exact Finset.one_lt_card.2 ⟨u, h6, w, h7, fun h => h8 (by rw [h])⟩
    exact hpk (hk (!s) ▸ (pow_dvd_pow p h5).trans (pow_card_levels_dvd hp ha _))

end Pair

/-- **A case tree proves the tilings.** If the tree checks, every rhythm of `k` onsets on `n`
pulses that has a spectrum tiles. -/
theorem exists_isTiling_of_check [NeZero c.n] (hc : c.Valid) {P : Data Fact} (hP : c.Compiled P)
    {t : Tree} (ht : t.check P 0 0 = true) {A B : Finset (ZMod c.n)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = c.k) : ∃ C, IsTiling A C := by
  by_contra hT
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  set V : Bool → Finset (ZMod c.n) := fun s => if s then A else B
  have hV : ∀ s, ZMod.IsSpectralPair (V s) (V !s) := fun s => by
    cases s
    · exact h.symm
    · exact h
  have hk : ∀ s, (V s).card = c.k := fun s => by
    cases s
    · exact h.card_eq.symm.trans hA
    · exact hA
  refine Tree.false_of_check (z := count V) ⟨h1, h2, h3, fun s j hj => ?_, fun i => ?_⟩
    (size_pos hc) (fun s => ite_eq_left (Or.inl rfl)) (fun s j hj => ?_) t 0 0 (by simp) (by simp) ht
  · rw [h4]
    rcases lt_or_ge j c.size with h6 | h6
    · rw [List.getD_eq_getElem _ _ (by simpa using h6), List.getElem_map, List.getElem_range]
      exact move_spec hc hV hk h6 hj
    · rw [List.getD_eq_default _ _ (by simpa using h6)]
      simp
  · obtain ⟨f, hf, hs, hr⟩ := h5.get i
    rw [hr]
    exact factRow_holds hc hV hk (fun _ => hT) hf hs
  · rw [count, ite_eq_left (Or.inr hj)]
    exact one_ne_zero

end Cycle

end TilingCanons
