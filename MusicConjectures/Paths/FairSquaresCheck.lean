module

public import MusicConjectures.Paths.FairFewSteps
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Loops made of squares tested by the kernel

A tree of squares over all the cosets (`IsSquareLoop`, `FairSquares.lean`) can be put in square by
square from one coset, each new square having one coset already reached and three new ones; and the
same can be done from another loop than a coset. So a list of squares is tested in one pass
(`growOk`), with two numbers as state: the binary digit `a` of the first says whether the coset `a`
is reached, the digit `k p + a` of the second whether the edge of `c` of the coset `a` between the
levels `k` and `k + 1` is given up.

* `exists_isSquareLoop_of_growOk`: a list that passes the test from the state of a loop ends with a
  loop over all the cosets, with three more cosets for each square.
* `hasSquareLoop_of_growOk`: from the coset `0`, it is a tree of squares over all the cosets. The list
  is given with all its squares (`treeOk`), or, for a tree that `(a, k) ↦ (r a, k + 1)` leaves
  unchanged, by those of level `0` (`symTreeOk`), `q` times fewer.
* `hasSquareLoop_of_tableOk`: a table for one `p` and `q` that passes the test has a loop for each
  `r ≠ 1` with `r ^ q = 1`, or for `r⁻¹`.

The tables are in `Data/SquareLoop*.lean`, used in `FairSquaresFive.lean` and its neighbours through
`FairSquaresTables.lean`.

Ours (no source): the test and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset

/-! ### The test -/

/-- `f n`, with `n` computed first: the kernel then hands on a number and not the way to it. -/
def withValue {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem withValue_eq {α : Type*} (n : ℕ) (f : ℕ → α) : withValue n f = f n := by
  cases n <;> rfl

/-- Of the four cosets `c₀, …, c₃`, exactly one is reached (`v`), and its edge of level `k` is not
given up (`g`). -/
def cornersOk (p v g k c₀ c₁ c₂ c₃ : ℕ) : Bool :=
  match v.testBit c₀, v.testBit c₁, v.testBit c₂, v.testBit c₃ with
  | true, false, false, false => !g.testBit (k * p + c₀)
  | false, true, false, false => !g.testBit (k * p + c₁)
  | false, false, true, false => !g.testBit (k * p + c₂)
  | false, false, false, true => !g.testBit (k * p + c₃)
  | _, _, _, _ => false

/-- The squares of the list, `b q + k` for the one of level `k` and base `b`, are put in one by one,
each with one coset already reached; at the end all are. -/
def growOk (p q r : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], v, _ => v == 2 ^ p - 1
  | d :: l, v, g =>
    withValue (d % q) fun k => withValue (d / q % p) fun c₀ =>
    withValue ((c₀ + r ^ k) % p) fun c₁ => withValue ((c₁ + r ^ (k + 1)) % p) fun c₂ =>
    withValue ((c₀ + r ^ (k + 1)) % p) fun c₃ =>
      cornersOk p v g k c₀ c₁ c₂ c₃ &&
        withValue (1 <<< c₀ ||| 1 <<< c₁ ||| 1 <<< c₂ ||| 1 <<< c₃) fun m =>
        withValue (v ||| m) fun v' => withValue (g ||| m <<< (k * p)) fun g' => growOk p q r l v' g'

/-- The digits of `t` in base `B`, the last first, each less `1`; at most `fuel` of them. -/
def unpack (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, t => withValue t fun t => if t == 0 then [] else
      (t % B - 1) :: unpack B fuel (t / B)

/-- The test of a list of numbers, each of which holds at most `64` squares (`unpack`). -/
def treeOk (p q r : ℕ) (T : List ℕ) : Bool :=
  growOk p q r (T.flatMap (unpack (p * q + 1) 64)) 1 0

/-- The images of the square of level `0` and base `b` under `(a, k) ↦ (r a, k + 1)`: the squares of
level `i` and base `b r ^ i`, for `i < q`. -/
def images (p q r b : ℕ) : List ℕ := (List.range q).map fun i => b * r ^ i % p * q + i

/-- The test of a tree that `(a, k) ↦ (r a, k + 1)` leaves unchanged, given by the bases of its squares
of level `0`: a list of numbers, each of which holds at most `64` bases. The images of a square are
put in one after the other. -/
def symTreeOk (p q r : ℕ) (T : List ℕ) : Bool :=
  growOk p q r ((T.flatMap (unpack (p + 1) 64)).flatMap (images p q r)) 1 0

/-- The test of a table `(r, T)`, …, with the test `ok r T` for each entry: the first `r` is not `1`
and `r ^ q = 1` modulo `p`, every `(r, T)` passes, and each power of the first `r` but `1` is one of
the `r` or the inverse of one. -/
def tableOk (p q : ℕ) (ok : ℕ → List ℕ → Bool) : List (ℕ × List ℕ) → Bool
  | [] => false
  | a :: A => !(a.1 % p == 1) && a.1 ^ q % p == 1 && ((a :: A).all fun e => ok e.1 e.2) &&
      (List.range q).all fun i => i == 0 ||
        (a :: A).any fun e => e.1 % p == a.1 ^ i % p || e.1 * a.1 ^ i % p == 1

/-! ### What it says -/

section Proofs

variable {p q : ℕ}

/-- **One more square**, with one coset in the loop and three new ones. -/
theorem IsSquareLoop.grow (hq : 2 < q) {r : ZMod p} (hr : ∀ k, r ^ k ≠ 0) {D : Finset (ZMod p)}
    {C : Finset (ZMod p × ZMod q)} {s : ℕ} (h : IsSquareLoop r D C s) {b : ZMod p} {k : ZMod q}
    (hinj : Function.Injective (corner r b k)) {j : Fin 4} (hj : corner r b k j ∈ D)
    (hcut : (corner r b k j, k) ∉ C) (hnew : ∀ i, i ≠ j → corner r b k i ∉ D) :
    ∃ D' C', IsSquareLoop r D' C' (s + 1) ∧ D'.card = D.card + 3 ∧
      (∀ a, a ∈ D' ↔ a ∈ D ∨ ∃ i, corner r b k i = a) ∧
        ∀ x, x ∈ C' ↔ x ∈ C ∨ ∃ i, (corner r b k i, k) = x := by
  have hdisj : Pairwise fun i i' : Fin 4 => Disjoint (if i = j then D else {corner r b k i})
      (if i' = j then D else {corner r b k i'}) := fun i i' hii => by
    dsimp only; split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hii
    · exact disjoint_singleton_right.2 (hnew _ h2)
    · exact disjoint_singleton_left.2 (hnew _ h1)
    · exact disjoint_singleton.2 fun h3 => hii (hinj h3)
  have hloop := IsSquareLoop.square hq hr b k (D := fun i => if i = j then D else {corner r b k i})
    (C := fun i => if i = j then C else ∅) (s := fun i => if i = j then s else 0) (fun i => ?_)
    (fun i => ?_) (fun i => ?_) hdisj
  · rw [sum_ite_eq' univ j, ite_eq_left (mem_univ j)] at hloop
    refine ⟨_, _, hloop, ?_, fun a => ?_, fun x => ?_⟩
    · rw [card_biUnion fun i _ i' _ hii => hdisj hii]
      have h1 : ∀ i : Fin 4, (if i = j then D else {corner r b k i}).card =
          1 + if i = j then D.card - 1 else 0 := fun i => by
        have h2 : 0 < D.card := card_pos.2 ⟨_, hj⟩
        split_ifs
        · omega
        · simp
      have h2 : 0 < D.card := card_pos.2 ⟨_, hj⟩
      simp only [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega
    · simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi
        · exact Or.inl hi
        · exact Or.inr ⟨i, (mem_singleton.1 hi).symm⟩
      · rintro (ha | ⟨i, rfl⟩)
        · exact ⟨j, by rwa [ite_eq_left rfl]⟩
        · refine ⟨i, ?_⟩
          split_ifs with hi
          · rwa [hi]
          · exact mem_singleton_self _
    · simp only [mem_union, mem_biUnion, mem_image, mem_univ, true_and]
      refine or_congr_left ⟨?_, fun hx => ⟨j, by rwa [ite_eq_left rfl]⟩⟩
      rintro ⟨i, hi⟩
      split_ifs at hi
      · exact hi
      · exact absurd hi (notMem_empty _)
  · split_ifs
    · exact h
    · exact .coset (by omega) _ _
  · split_ifs with hi
    · rwa [hi]
    · exact mem_singleton_self _
  · split_ifs with hi
    · rwa [hi]
    · exact notMem_empty _

/-- The four cosets of a square are different. -/
theorem corner_injective [Fact p.Prime] {r : ZMod p} (hp2 : p ≠ 2) (hq : Odd q) (hr1 : r ≠ 1)
    (hrq : r ^ q = 1) (b : ZMod p) (k : ZMod q) : Function.Injective (corner r b k) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.pos.ne'] at hrq
    exact zero_ne_one hrq
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff _ _).1 h3))
  have hneg : r + 1 ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, hq.neg_one_pow] at hrq
    exact h2 (by linear_combination -hrq)
  have hx : r ^ k.val ≠ 0 := pow_ne_zero _ hr0
  have hy : r ^ (k + 1).val = r ^ k.val * r := by
    have : NeZero q := ⟨hq.pos.ne'⟩
    rw [← pow_succ, ← ZMod.natCast_zmod_val k, ← Nat.cast_succ, ZMod.val_natCast,
      ← pow_eq_pow_mod _ hrq, ZMod.natCast_zmod_val]
  have h1 : r ^ (k + 1).val ≠ 0 := hy ▸ mul_ne_zero hx hr0
  have h3 : r ^ (k + 1).val ≠ r ^ k.val := fun h =>
    hr1 (mul_left_cancel₀ hx ((hy.symm.trans h).trans (mul_one _).symm))
  have h4 : r ^ k.val + r ^ (k + 1).val ≠ 0 := fun h =>
    mul_ne_zero hx hneg (by linear_combination h - hy)
  unfold corner
  generalize r ^ k.val = x at *
  generalize r ^ (k + 1).val = y at *
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [add_assoc, eq_comm]

/-- **A list that passes the test makes a loop over all the cosets**, from the state of a loop. -/
theorem exists_isSquareLoop_of_growOk [Fact p.Prime] (hp2 : p ≠ 2) (hq : Odd q) (hq2 : 2 < q)
    {r : ℕ} (hr1 : (r : ZMod p) ≠ 1) (hrq : (r : ZMod p) ^ q = 1) (l : List ℕ) :
    ∀ (v g : ℕ) (D : Finset (ZMod p)) (C : Finset (ZMod p × ZMod q)) (s : ℕ),
      IsSquareLoop (r : ZMod p) D C s → (∀ a < p, v.testBit a = true ↔ (a : ZMod p) ∈ D) →
      (∀ a < p, ∀ k < q, ((a : ZMod p), (k : ZMod q)) ∈ C → g.testBit (k * p + a) = true) →
      growOk p q r l v g = true → ∃ D' C' s', IsSquareLoop (q := q) (r : ZMod p) D' C' s' ∧
        3 * s' + D.card = 3 * s + p ∧ ∀ a, a ∈ D' := by
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hq.pos.ne'] at hrq
    exact zero_ne_one hrq
  have hq0 : 0 < q := hq.pos
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hne : NeZero p := ⟨hp0.ne'⟩
  induction l with
  | nil =>
    intro v g D C s hT hv _ h
    rw [growOk, beq_iff_eq] at h
    have hD : ∀ a, a ∈ D := fun a => ?_
    · refine ⟨D, C, s, hT, ?_, hD⟩
      rw [eq_univ_of_forall hD, card_univ, ZMod.card]
    rw [← ZMod.natCast_zmod_val a, ← hv _ (ZMod.val_lt a), h, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (ZMod.val_lt a)
  | cons d l ih =>
    intro v g D C s hT hv hg h
    simp only [growOk, withValue_eq, Bool.and_eq_true] at h
    obtain ⟨hok, h⟩ := h
    set k := d % q with hk
    have hkq : k < q := Nat.mod_lt _ hq0
    -- the four cosets, as numbers
    set c : Fin 4 → ℕ := ![d / q % p, (d / q % p + r ^ k) % p,
      ((d / q % p + r ^ k) % p + r ^ (k + 1)) % p, (d / q % p + r ^ (k + 1)) % p] with hc
    have hcp : ∀ i, c i < p := fun i => by fin_cases i <;> exact Nat.mod_lt _ hp0
    have hpow : ∀ m : ℕ, (r : ZMod p) ^ ((m : ZMod q)).val = (r : ZMod p) ^ m := fun m => by
      rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hrq]
    have hcorner : ∀ i, corner (r : ZMod p) ((d / q : ℕ) : ZMod p) (k : ZMod q) i = c i := by
      have h1 : ((k : ZMod q) + 1) = ((k + 1 : ℕ) : ZMod q) := by push_cast; rfl
      intro i
      unfold corner
      rw [h1, hpow, hpow]
      fin_cases i <;> simp [hc]
    have hinj := corner_injective hp2 hq hr1 hrq ((d / q : ℕ) : ZMod p) (k : ZMod q)
    have hbit : ∀ i, v.testBit (c i) = true ↔
        corner (r : ZMod p) ((d / q : ℕ) : ZMod p) (k : ZMod q) i ∈ D := fun i => by
      rw [hcorner, hv _ (hcp i)]
    -- the coset already reached
    obtain ⟨j, hj, hcut, hnew⟩ : ∃ j, v.testBit (c j) = true ∧ g.testBit (k * p + c j) = false ∧
        ∀ i, i ≠ j → v.testBit (c i) = false := by
      change cornersOk p v g k (c 0) (c 1) (c 2) (c 3) = true at hok
      unfold cornersOk at hok
      split at hok
      · rename_i h0 h1 h2 h3
        exact ⟨0, h0, by simpa using hok, fun i hi => by fin_cases i <;> simp_all⟩
      · rename_i h0 h1 h2 h3
        exact ⟨1, h1, by simpa using hok, fun i hi => by fin_cases i <;> simp_all⟩
      · rename_i h0 h1 h2 h3
        exact ⟨2, h2, by simpa using hok, fun i hi => by fin_cases i <;> simp_all⟩
      · rename_i h0 h1 h2 h3
        exact ⟨3, h3, by simpa using hok, fun i hi => by fin_cases i <;> simp_all⟩
      · exact absurd hok (by decide)
    obtain ⟨D', C', hT', hcard, hD', hC'⟩ := hT.grow hq2 (fun k => pow_ne_zero k hr0) hinj ((hbit j).1 hj)
      (fun hmem => by
        rw [hcorner] at hmem
        rw [hg _ (hcp j) _ hkq hmem] at hcut
        exact absurd hcut (by decide))
      (fun i hi hmem => by
        have h1 := hnew i hi
        rw [(hbit i).2 hmem] at h1
        exact absurd h1 (by decide))
    have hcast : ∀ i, ∀ a < p, ((c i : ZMod p) = a ↔ c i = a) := fun i a ha => by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hcp i), Nat.mod_eq_of_lt ha]
    suffices h0 : ∃ D₁ C₁ s₁, IsSquareLoop (q := q) (r : ZMod p) D₁ C₁ s₁ ∧
        3 * s₁ + D'.card = 3 * (s + 1) + p ∧ ∀ a, a ∈ D₁ by
      obtain ⟨D₁, C₁, s₁, h1, h2, h3⟩ := h0
      exact ⟨D₁, C₁, s₁, h1, by omega, h3⟩
    refine ih _ _ D' C' _ hT' (fun a ha => ?_) (fun a ha m hm hmem => ?_) h
    · change (v ||| (1 <<< c 0 ||| 1 <<< c 1 ||| 1 <<< c 2 ||| 1 <<< c 3)).testBit a = true ↔ _
      rw [hD']
      simp only [Nat.testBit_or, Bool.or_eq_true, hv a ha, hcorner, hcast _ a ha,
        Fin.exists_fin_succ, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
      simp [or_assoc]
    · change (g ||| (1 <<< c 0 ||| 1 <<< c 1 ||| 1 <<< c 2 ||| 1 <<< c 3) <<< (k * p)).testBit
        (m * p + a) = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases (hC' _).1 hmem with h1 | ⟨i, h1⟩
      · exact Or.inl (hg a ha m hm h1)
      · right
        rw [hcorner] at h1
        have h2 := (hcast i a ha).1 (congrArg Prod.fst h1)
        have h3 : k = m := by
          have h4 := congrArg Prod.snd h1
          simp only at h4
          rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hkq, Nat.mod_eq_of_lt hm] at h4
        rw [← h2, ← h3, Nat.testBit_shiftLeft]
        fin_cases i <;> simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- **A list of squares that passes the test from the coset `0`** is a tree of squares over all the
cosets. -/
theorem hasSquareLoop_of_growOk [Fact p.Prime] (hp2 : p ≠ 2) (hq : Odd q) (hq2 : 2 < q) {r : ℕ}
    (hr1 : (r : ZMod p) ≠ 1) (hrq : (r : ZMod p) ^ q = 1) {l : List ℕ}
    (h : growOk p q r l 1 0 = true) : HasSquareLoop p q (r : ZMod p) := by
  obtain ⟨D, C, s, h1, h2, h3⟩ := exists_isSquareLoop_of_growOk hp2 hq hq2 hr1 hrq _ 1 0 {0} ∅ 0
    (.coset (by omega) _ 0) (fun a ha => by
      rw [mem_singleton, ZMod.natCast_eq_zero_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun h => h ▸ dvd_zero p, fun h => Nat.eq_zero_of_dvd_of_lt h ha⟩) (by simp) h
  refine ⟨D, C, s, h1, ?_, h3⟩
  rw [card_singleton] at h2
  obtain rfl : p = 3 * s + 1 := by omega
  nlinarith

theorem hasSquareLoop_of_treeOk [Fact p.Prime] (hp2 : p ≠ 2) (hq : Odd q) (hq2 : 2 < q) {r : ℕ}
    (hr1 : (r : ZMod p) ≠ 1) (hrq : (r : ZMod p) ^ q = 1) {T : List ℕ}
    (h : treeOk p q r T = true) : HasSquareLoop p q (r : ZMod p) :=
  hasSquareLoop_of_growOk hp2 hq hq2 hr1 hrq h

theorem hasSquareLoop_of_symTreeOk [Fact p.Prime] (hp2 : p ≠ 2) (hq : Odd q) (hq2 : 2 < q) {r : ℕ}
    (hr1 : (r : ZMod p) ≠ 1) (hrq : (r : ZMod p) ^ q = 1) {T : List ℕ}
    (h : symTreeOk p q r T = true) : HasSquareLoop p q (r : ZMod p) :=
  hasSquareLoop_of_growOk hp2 hq hq2 hr1 hrq h

/-- **A table that passes the test** has a loop for each `t ≠ 1` with `t ^ q = 1`, or for `t⁻¹`,
when a list that passes the test `ok` gives one. -/
theorem hasSquareLoop_of_tableOk [Fact p.Prime] (hq : q.Prime) {ok : ℕ → List ℕ → Bool}
    (hok : ∀ (r : ℕ) (T : List ℕ), (r : ZMod p) ≠ 1 → (r : ZMod p) ^ q = 1 → ok r T = true →
      HasSquareLoop p q (r : ZMod p))
    {A : List (ℕ × List ℕ)} (h : tableOk p q ok A = true) (t : ZMod p) (ht1 : t ≠ 1)
    (ht : t ^ q = 1) : HasSquareLoop p q t ∨ HasSquareLoop p q t⁻¹ := by
  cases A with
  | nil => exact absurd h (by simp [tableOk])
  | cons a A =>
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq' : Fact q.Prime := ⟨hq⟩
  have hcast : ∀ x : ℕ, x % p = 1 ↔ (x : ZMod p) = 1 := fun x => by
    have h1 := ZMod.natCast_eq_natCast_iff' x 1 p
    rw [Nat.mod_eq_of_lt hp1, Nat.cast_one] at h1
    exact h1.symm
  simp only [tableOk, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, Ne, hcast] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  push_cast at h2
  have hprim : IsPrimitiveRoot (a.1 : ZMod p) q :=
    IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime h2 h1)
  obtain ⟨i, hi, rfl⟩ := hprim.eq_pow_of_pow_eq_one ht
  have hi0 : i ≠ 0 := by rintro rfl; exact ht1 (pow_zero _)
  obtain ⟨e, he, h5⟩ := (h4 i hi).resolve_left hi0
  have h6 : (e.1 : ZMod p) = (a.1 : ZMod p) ^ i ∨ (e.1 : ZMod p) = ((a.1 : ZMod p) ^ i)⁻¹ := by
    rcases h5 with h5 | h5
    · left
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h5
      simpa using this
    · right
      push_cast at h5
      exact eq_inv_of_mul_eq_one_left h5
  rcases h6 with h6 | h6
  · left; rw [← h6]
    exact hok _ _ (h6 ▸ ht1) (h6 ▸ ht) (h3 e he)
  · right; rw [← h6]
    exact hok _ _ (h6 ▸ inv_ne_one.2 ht1) (by rw [h6, inv_pow, ht, inv_one]) (h3 e he)

end Proofs

end FairOrderPQ
