module

public import MusicConjectures.Paths.FairOrderPQSmall
public import MusicConjectures.Paths.FairSquaresStart
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Fair traversals from tables of loops made of squares

What the tables of `Data/SquareLoop*.lean` give, for one `q` and all the primes `p` of a range. A tree of
squares over all the cosets has `(p - 1) / 3` squares, so it can exist only when `p` is `1` modulo `3`;
when `p` is `2` modulo `3` the squares are put on a loop of five squares on 14 cosets, given by a
word (`FairSquaresStart.lean`). `p` is not a multiple of `3`, being a prime above `q`.

* `loopOk`: the test of one entry, of either kind.
* `fair_order_pq_of_tables`: if every table passes, and no prime from `lo` to `hi` is left out, every
  set that generates a non-abelian group of order `q p`, `q < p < hi`, gives a Cayley graph with a
  fair traversal. The primes below `lo` are in `FairOrderPQSmall.lean` (`p q < 2000`).

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset

/-- The test of an entry `(r, T)` for `p`: a tree of squares when `p` is `1` modulo `3`, and otherwise
squares put on the loop of the word `w`, made of five squares. -/
def loopOk (p q : ℕ) (w : List ℕ) (r : ℕ) (T : List ℕ) : Bool :=
  if p % 3 == 1 then symTreeOk p q r T || treeOk p q r T else grownOk p q 5 w r T

/-- The test of the table of a prime. -/
def loopTableOk (q : ℕ) (w : List ℕ) (a : ℕ × List (ℕ × List ℕ)) : Bool :=
  tableOk a.1 q (loopOk a.1 q w) a.2

/-- The tables leave out no prime: a number from `lo` to `hi - 1` that is `1` modulo `q` has a
divisor `d` with `2 ≤ d < 71` other than itself, or has a table. -/
def primesOk (q lo hi : ℕ) (tables : List (List (ℕ × List (ℕ × List ℕ)))) : Bool :=
  (List.range hi).all fun p => Nat.blt p lo || !(p % q == 1) ||
    ((List.range 71).any fun d => Nat.blt 1 d && Nat.blt d p && p % d == 0) ||
      tables.any fun l => l.any fun a => a.1 == p

theorem hasSquareLoop_of_loopOk {p q : ℕ} [Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q) (hp5 : 5 ≤ p)
    {w : List ℕ} {r : ℕ} {T : List ℕ} (hr1 : (r : ZMod p) ≠ 1) (hrq : (r : ZMod p) ^ q = 1)
    (h : loopOk p q w r T = true) : HasSquareLoop p q (r : ZMod p) := by
  unfold loopOk at h
  split_ifs at h
  · rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact hasSquareLoop_of_symTreeOk (by omega) hq (by omega) hr1 hrq h
    · exact hasSquareLoop_of_treeOk (by omega) hq (by omega) hr1 hrq h
  · exact hasSquareLoop_of_grownOk hq hq5 hp5 hr1 hrq h

/-- A residue of order `q` modulo `p` makes `p` a number that is `1` modulo `q`. -/
theorem mod_eq_one_of_pow_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {r : ZMod p} (hr1 : r ≠ 1)
    (hr : r ^ q = 1) : p % q = 1 := by
  have hp' : Fact p.Prime := ⟨hp⟩
  have h0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at hr
    exact zero_ne_one hr
  have h1 : q ∣ p - 1 := by
    rw [← orderOf_eq_prime hr hr1 (hp := ⟨hq⟩)]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  obtain ⟨m, hm⟩ := h1
  have h2 := hp.two_le
  rw [show p = 1 + q * m by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.one_lt]

/-- **Loops over all the cosets from tables**, for each `r ≠ 1` with `r ^ q = 1` modulo a prime `p` of
the range, or for `r⁻¹`. -/
theorem hasSquareLoop_of_tables {q lo hi : ℕ} {w : List ℕ}
    {tables : List (List (ℕ × List (ℕ × List ℕ)))} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hok : ∀ l ∈ tables, l.all (loopTableOk q w) = true) (hall : primesOk q lo hi tables = true)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hlo : lo ≤ p) (hhi : p < hi) (r : ZMod p) (hr1 : r ≠ 1)
    (hr : r ^ q = 1) : HasSquareLoop p q r ∨ HasSquareLoop p q r⁻¹ := by
  have hp' : Fact p.Prime := ⟨hp⟩
  have hpq := mod_eq_one_of_pow_eq_one hp hq hr1 hr
  have h := List.all_eq_true.1 hall p (List.mem_range.2 hhi)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, List.any_eq_true,
    Bool.and_eq_true, Nat.blt_eq, hpq, ne_eq, not_true_eq_false, or_false, not_lt.2 hlo,
    false_or, List.mem_range] at h
  rcases h with ⟨d, -, ⟨h1, h2⟩, h3⟩ | ⟨l, hl, a, ha, rfl⟩
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h3) with rfl | rfl <;> omega
  · exact hasSquareLoop_of_tableOk hq
      (fun _ _ h1 h2 h3 => hasSquareLoop_of_loopOk (hq.odd_of_ne_two (by omega)) hq5 hp5 h1 h2 h3)
      (List.all_eq_true.1 (hok l hl) a ha) r hr1 hr

/-- **Fair traversals from tables.** Let `G` be a non-abelian group of order `q p`, with `5 ≤ q < p`
primes and `p < hi`, and `S` any set that generates `G`. If the tables pass the test and leave out no
prime from `lo` on, and `p q < 2000` for the primes `p < lo`, then `mulCayley S` has a nonempty list of
Hamiltonian paths that use every edge the same positive number of times. -/
theorem fair_order_pq_of_tables {q lo hi : ℕ} {w : List ℕ}
    {tables : List (List (ℕ × List (ℕ × List ℕ)))} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hok : ∀ l ∈ tables, l.all (loopTableOk q w) = true) (hall : primesOk q lo hi tables = true)
    (hsmall : lo * q ≤ 2000) {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ} (hp : p.Prime)
    (hqp : q < p) (hlt : p < hi) (hG : Fintype.card G = q * p) (hnc : ¬ ∀ a b : G, a * b = b * a)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  rcases Nat.lt_or_ge p lo with h | h
  · exact fair_order_pq_of_lt_two_thousand hp hq hqp (by omega)
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by omega)) hsmall)
      (hG.trans (mul_comm _ _)) hnc S hS
  · exact fair_order_pq_of_squareLoops hp hq hqp (by omega) (hG.trans (mul_comm _ _)) hnc S hS
      (hasSquareLoop_of_tables hq hq5 hok hall hp (by omega) h hlt)

end FairOrderPQ
