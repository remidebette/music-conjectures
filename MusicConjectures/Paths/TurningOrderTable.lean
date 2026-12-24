module

public import MusicConjectures.Paths.TurningOrder
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Bitwise

/-!
# Turning orders of `ℤ/p` read from a table

A test on lists of natural numbers, made for the kernel, that a table is a turning order
(`TurningOrder.HasTurningOrder`) of `ℤ/p` for a residue `t` and an exponent modulo `q`.

* `check p q t xs es`: `xs` lists the residues in order, and `es` the exponents of the steps. The
  test asks that `xs` has `p` entries and holds every residue (`mask`, one number whose binary
  digit `i` is `1` when `i` is in the list, must be `2 ^ p - 1`), that each step is `± t ^ e`
  modulo `p`, and that the exponent moves by `1` or `-1` modulo `q` (`stepsOk`).
  `hasTurningOrder_of_check`: then there is a turning order.
* `pairOk p q T`: the tables of `T` pass the test, and every residue `t ≠ 1` with `t ^ q = 1`
  modulo `p` has one. `hasTurningOrder_of_pairOk`: then there is a turning order for each such `t`,
  the hypothesis of `FairOrderPQ.fair_order_pq_of_turning`.

The tables are in `Data/TurningOrderData.lean`, used in `FairOrderPQSmall.lean`.

Ours (no source): the test and the proofs.
-/

@[expose] public section

namespace TurningOrder

/-- The number whose binary digit `i` is `1` exactly when `i` is in the list. -/
def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| mask xs

/-- Two exponents differ by `1` or `-1` modulo `q` (both below `q`). -/
def turnOk (q e : ℕ) : List ℕ → Bool
  | [] => true
  | f :: _ => (e + 1) % q == f || (f + 1) % q == e

/-- Each step of the list of residues is `± t ^ e` modulo `p`, with `e` the entry of the second
list, and these exponents are below `q` and move by `1` or `-1` modulo `q`. -/
def stepsOk (p q t : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | x, y :: ys, e :: es => ((x + t ^ e) % p == y || (y + t ^ e) % p == x) && Nat.blt e q &&
      turnOk q e es && stepsOk p q t y ys es
  | _, _, _ => false

/-- The test that `xs`, `es` is a turning order of `ℤ/p` for `t`. -/
def check (p q t : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => false
  | x :: xs, es => (x :: xs).length == p && mask (x :: xs) == 2 ^ p - 1 && stepsOk p q t x xs es

/-- The tables `(t, xs, es)` pass the test, and every `t ≠ 1` with `t ^ q = 1` modulo `p` has
one. -/
def pairOk (p q : ℕ) (T : List (ℕ × List ℕ × List ℕ)) : Bool :=
  (T.all fun a => check p q a.1 a.2.1 a.2.2) &&
    (List.range p).all fun t => t == 1 || !(t ^ q % p == 1) || T.any fun a => a.1 == t

theorem testBit_mask (xs : List ℕ) (i : ℕ) : (mask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, eq_comm]

/-- A list of length `p` with a full mask holds each number below `p` once. -/
theorem nodup_of_mask {p : ℕ} {xs : List ℕ} (hlen : xs.length = p) (hm : mask xs = 2 ^ p - 1) :
    xs.Nodup ∧ ∀ i ∈ xs, i < p := by
  have hmem : ∀ i, i ∈ xs ↔ i < p := fun i => by
    rw [← testBit_mask, hm, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  refine ⟨?_, fun i hi => (hmem i).1 hi⟩
  have h1 : xs.toFinset = Finset.range p := by ext i; simp [hmem]
  refine Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 ?_)
  change xs.toFinset.card = xs.length
  rw [h1, Finset.card_range, hlen]

/-- What `stepsOk` says, entry by entry. -/
theorem stepsOk_spec {p q t : ℕ} : ∀ {x : ℕ} {xs es : List ℕ}, stepsOk p q t x xs es = true →
    es.length = xs.length ∧ ∀ k < xs.length,
      (((x :: xs).getD k 0 + t ^ es.getD k 0) % p = (x :: xs).getD (k + 1) 0 ∨
        ((x :: xs).getD (k + 1) 0 + t ^ es.getD k 0) % p = (x :: xs).getD k 0) ∧
      es.getD k 0 < q ∧ (k + 1 < xs.length →
        (es.getD k 0 + 1) % q = es.getD (k + 1) 0 ∨ (es.getD (k + 1) 0 + 1) % q = es.getD k 0)
  | _, [], [], _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | _, [], _ :: _, h => by simp [stepsOk] at h
  | _, _ :: _, [], h => by simp [stepsOk] at h
  | x, y :: ys, e :: es, h => by
    simp only [stepsOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨hlen, ih⟩ := stepsOk_spec h4
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    cases k with
    | zero =>
      refine ⟨by simpa using h1, by simpa using h2, fun hk1 => ?_⟩
      cases es with
      | nil => simp at hlen; simp [← hlen] at hk1
      | cons f fs => simpa [turnOk] using h3
    | succ k =>
      have := ih k (by simpa using hk)
      simpa using this

/-- **A table that passes the test is a turning order.** -/
theorem hasTurningOrder_of_check {p q t : ℕ} {xs es : List ℕ} (h : check p q t xs es = true) :
    HasTurningOrder p q (t : ZMod p) := by
  cases xs with
  | nil => simp [check] at h
  | cons x₀ xs =>
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, hmask⟩, hsteps⟩ := h
  obtain ⟨hnd, hlt⟩ := nodup_of_mask hlen hmask
  obtain ⟨-, hs⟩ := stepsOk_spec hsteps
  have hn : xs.length + 1 = p := by simpa using hlen
  set n := xs.length with hndef
  generalize hX : x₀ :: xs = X at *
  -- the exponents of the table, then one more at each step
  let l : ℕ → ZMod q := fun k => if k = 0 then (es.getD 0 0 : ZMod q) - 1 else
    (es.getD (min (k - 1) (n - 1)) 0 : ZMod q) + ((k - 1 - (n - 1) : ℕ) : ZMod q)
  have hl : ∀ k < n, l (k + 1) = (es.getD k 0 : ZMod q) := fun k hk => by
    simp only [l, Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero k)]
    rw [min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, add_zero]
  refine ⟨fun k => (X.getD k 0 : ZMod p), l, fun i hi j hj hij => ?_, fun k => ?_, fun k hk => ?_⟩
  · have hi' : i < X.length := by omega
    have hj' : j < X.length := by omega
    have hXi : X.getD i 0 = X[i] := by simp [hi']
    have hXj : X.getD j 0 = X[j] := by simp [hj']
    simp only [hXi, hXj] at hij
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ (List.getElem_mem _)),
      Nat.mod_eq_of_lt (hlt _ (List.getElem_mem _))] at hij
    exact (hnd.getElem_inj_iff).1 hij
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · left; simp [l]
    rcases lt_or_ge k n with hkn | hkn
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hl _ hkn, hl j (by omega)]
      rcases (hs j (by omega)).2.2 hkn with h1 | h1
      · left; rw [← h1, ZMod.natCast_mod]; push_cast; rfl
      · right; rw [← h1, ZMod.natCast_mod]; push_cast; ring
    · left
      simp only [l, Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hk0.ne']
      rw [min_eq_right (by omega), min_eq_right (by omega),
        show k - (n - 1) = k - 1 - (n - 1) + 1 by omega]
      push_cast; ring
  · obtain ⟨h1, h2, -⟩ := hs k (by omega)
    simp only []
    rw [hl k (by omega), ZMod.val_natCast, Nat.mod_eq_of_lt h2]
    rcases h1 with h1 | h1
    · left; rw [← h1, ZMod.natCast_mod]; push_cast; rfl
    · right; rw [← h1, ZMod.natCast_mod]; push_cast; ring

/-- **A turning order for every residue of order `q`, from tables that pass the test.** -/
theorem hasTurningOrder_of_pairOk {p q : ℕ} (hp : 1 < p) {T : List (ℕ × List ℕ × List ℕ)}
    (h : pairOk p q T = true) (t : ZMod p) (ht1 : t ≠ 1) (ht : t ^ q = 1) :
    HasTurningOrder p q t := by
  have : Fact (1 < p) := ⟨hp⟩
  have : NeZero p := ⟨by omega⟩
  simp only [pairOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨hT, hall⟩ := h
  rcases hall t.val t.val_lt with (h1 | h1) | ⟨a, ha, h1⟩
  · exact absurd (ZMod.val_injective p (h1.trans (ZMod.val_one p).symm)) ht1
  · refine absurd ?_ h1
    have h2 : ((t.val ^ q : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val, ht]
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp] at h2
  · have h2 := hasTurningOrder_of_check (hT a ha)
    rwa [h1, ZMod.natCast_zmod_val] at h2

end TurningOrder
