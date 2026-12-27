module

public import MusicConjectures.Paths.FairFewSteps
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Trees of squares tested by the kernel

A tree of squares over all the cosets (`IsSquareTree`, `FairSquares.lean`) can be put in square by
square from one coset, each new square having one coset already reached and three new ones. So a list
of squares is tested in one pass (`growOk`), with two numbers as state: the binary digit `a` of the
first says whether the coset `a` is reached, the digit `a q + k` of the second whether the edge of `c`
of the coset `a` between the levels `k` and `k + 1` is given up.

* `hasSquareTree_of_treeOk`: a list that passes the test is a tree of squares over all the cosets.
* `hasSquareTree_of_tableOk`: a table for one `p` and `q` that passes the test has a tree for each
  `r ≠ 1` with `r ^ q = 1`, or for `r⁻¹`.

The tables are in `Data/SquareTreeData.lean`, used in `FairSquaresFive.lean`.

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
def cornersOk (q v g k c₀ c₁ c₂ c₃ : ℕ) : Bool :=
  match v.testBit c₀, v.testBit c₁, v.testBit c₂, v.testBit c₃ with
  | true, false, false, false => !g.testBit (c₀ * q + k)
  | false, true, false, false => !g.testBit (c₁ * q + k)
  | false, false, true, false => !g.testBit (c₂ * q + k)
  | false, false, false, true => !g.testBit (c₃ * q + k)
  | _, _, _, _ => false

/-- The squares of the list, `b q + k` for the one of level `k` and base `b`, are put in one by one,
each with one coset already reached; at the end all are. -/
def growOk (p q r : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], v, _ => v == 2 ^ p - 1
  | d :: l, v, g =>
    withValue (d % q) fun k => withValue (d / q % p) fun c₀ =>
    withValue ((c₀ + r ^ k) % p) fun c₁ => withValue ((c₁ + r ^ (k + 1)) % p) fun c₂ =>
    withValue ((c₀ + r ^ (k + 1)) % p) fun c₃ =>
      cornersOk q v g k c₀ c₁ c₂ c₃ &&
        withValue (v ||| (1 <<< c₀ ||| 1 <<< c₁ ||| 1 <<< c₂ ||| 1 <<< c₃)) fun v' =>
        withValue (g ||| (1 <<< (c₀ * q + k) ||| 1 <<< (c₁ * q + k) ||| 1 <<< (c₂ * q + k) |||
          1 <<< (c₃ * q + k))) fun g' => growOk p q r l v' g'

/-- The digits of `t` in base `B`, the last first, each less `1`; at most `fuel` of them. -/
def unpack (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, t => withValue t fun t => if t == 0 then [] else
      (t % B - 1) :: unpack B fuel (t / B)

/-- The test of a list of numbers, each of which holds at most `64` squares (`unpack`). -/
def treeOk (p q r : ℕ) (T : List ℕ) : Bool :=
  growOk p q r (T.flatMap (unpack (p * q + 1) 64)) 1 0

/-- The test of a table `(r, T)`, …: the first `r` is not `1` and `r ^ q = 1` modulo `p`, every list
`T` is a tree of squares for its `r`, and each power of the first `r` but `1` is one of the `r`
or the inverse of one. -/
def tableOk (p q : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => false
  | a :: A => !(a.1 % p == 1) && a.1 ^ q % p == 1 && ((a :: A).all fun e => treeOk p q e.1 e.2) &&
      (List.range q).all fun i => i == 0 ||
        (a :: A).any fun e => e.1 % p == a.1 ^ i % p || e.1 * a.1 ^ i % p == 1

/-! ### What it says -/

section Proofs

variable {p q : ℕ}

/-- The edges given up belong to the cosets of the tree. -/
theorem IsSquareTree.fst_mem {r : ZMod p} {D : Finset (ZMod p)} {C : Finset (ZMod p × ZMod q)}
    {s : ℕ} (h : IsSquareTree r D C s) : ∀ x ∈ C, x.1 ∈ D := by
  induction h with
  | coset a => simp
  | square b k D C s _ mem _ _ ih =>
    intro x hx
    simp only [mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨i, hi⟩ | ⟨i, rfl⟩
    · exact ⟨i, ih i x hi⟩
    · exact ⟨i, mem i⟩

/-- **One more square**, with one coset in the tree and three new ones. -/
theorem IsSquareTree.grow {r : ZMod p} {D : Finset (ZMod p)} {C : Finset (ZMod p × ZMod q)}
    {s : ℕ} (h : IsSquareTree r D C s) {b : ZMod p} {k : ZMod q}
    (hinj : Function.Injective (corner r b k)) {j : Fin 4} (hj : corner r b k j ∈ D)
    (hcut : (corner r b k j, k) ∉ C) (hnew : ∀ i, i ≠ j → corner r b k i ∉ D) :
    ∃ D' C' s', IsSquareTree r D' C' s' ∧ (∀ a, a ∈ D' ↔ a ∈ D ∨ ∃ i, corner r b k i = a) ∧
      ∀ x, x ∈ C' ↔ x ∈ C ∨ ∃ i, (corner r b k i, k) = x := by
  refine ⟨_, _, _, .square b k (fun i => if i = j then D else {corner r b k i})
    (fun i => if i = j then C else ∅) (fun i => if i = j then s else 0) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun i i' hii => ?_), fun a => ?_, fun x => ?_⟩
  · split_ifs
    · exact h
    · exact .coset _
  · split_ifs with hi
    · rwa [hi]
    · exact mem_singleton_self _
  · split_ifs with hi
    · rwa [hi]
    · exact notMem_empty _
  · dsimp only; split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hii
    · exact disjoint_singleton_right.2 (hnew _ h2)
    · exact disjoint_singleton_left.2 (hnew _ h1)
    · exact disjoint_singleton.2 fun h3 => hii (hinj h3)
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

/-- **A list that passes the test makes a tree**, from the state of a tree. -/
theorem exists_isSquareTree_of_growOk [Fact p.Prime] (hp2 : p ≠ 2) (hq : Odd q) {r : ℕ}
    (hr1 : (r : ZMod p) ≠ 1) (hrq : (r : ZMod p) ^ q = 1) (l : List ℕ) :
    ∀ (v g : ℕ) (D : Finset (ZMod p)) (C : Finset (ZMod p × ZMod q)) (s : ℕ),
      IsSquareTree (r : ZMod p) D C s → (∀ a < p, v.testBit a = true ↔ (a : ZMod p) ∈ D) →
      (∀ a < p, ∀ k < q, ((a : ZMod p), (k : ZMod q)) ∈ C → g.testBit (a * q + k) = true) →
      growOk p q r l v g = true → HasSquareTree p q (r : ZMod p) := by
  have hq0 : 0 < q := hq.pos
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hne : NeZero p := ⟨hp0.ne'⟩
  induction l with
  | nil =>
    intro v g D C s hT hv _ h
    rw [growOk, beq_iff_eq] at h
    refine ⟨D, C, s, hT, fun a => ?_⟩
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
    obtain ⟨j, hj, hcut, hnew⟩ : ∃ j, v.testBit (c j) = true ∧ g.testBit (c j * q + k) = false ∧
        ∀ i, i ≠ j → v.testBit (c i) = false := by
      change cornersOk q v g k (c 0) (c 1) (c 2) (c 3) = true at hok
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
    obtain ⟨D', C', s', hT', hD', hC'⟩ := hT.grow hinj ((hbit j).1 hj)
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
    refine ih _ _ D' C' s' hT' (fun a ha => ?_) (fun a ha m hm hmem => ?_) h
    · change (v ||| (1 <<< c 0 ||| 1 <<< c 1 ||| 1 <<< c 2 ||| 1 <<< c 3)).testBit a = true ↔ _
      rw [hD']
      simp only [Nat.testBit_or, Bool.or_eq_true, hv a ha, hcorner, hcast _ a ha,
        Fin.exists_fin_succ, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
      simp [or_assoc]
    · change (g ||| (1 <<< (c 0 * q + k) ||| 1 <<< (c 1 * q + k) ||| 1 <<< (c 2 * q + k) |||
        1 <<< (c 3 * q + k))).testBit (a * q + m) = true
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq]
      rcases (hC' _).1 hmem with h1 | ⟨i, h1⟩
      · exact Or.inl (hg a ha m hm h1)
      · right
        rw [hcorner] at h1
        have h2 := (hcast i a ha).1 (congrArg Prod.fst h1)
        have h3 : k = m := by
          have h4 := congrArg Prod.snd h1
          simp only at h4
          rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hkq, Nat.mod_eq_of_lt hm] at h4
        rw [← h2, ← h3]
        fin_cases i <;> simp

/-- **A list that passes the test is a tree of squares over all the cosets.** -/
theorem hasSquareTree_of_treeOk [Fact p.Prime] (hp2 : p ≠ 2) (hq : Odd q) {r : ℕ}
    (hr1 : (r : ZMod p) ≠ 1) (hrq : (r : ZMod p) ^ q = 1) {T : List ℕ}
    (h : treeOk p q r T = true) : HasSquareTree p q (r : ZMod p) := by
  refine exists_isSquareTree_of_growOk hp2 hq hr1 hrq _ 1 0 {0} ∅ 0 (.coset 0) (fun a ha => ?_)
    (by simp) h
  rw [mem_singleton, ZMod.natCast_eq_zero_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
  exact ⟨fun h => h ▸ dvd_zero p, fun h => Nat.eq_zero_of_dvd_of_lt h ha⟩

/-- **A table that passes the test** has a tree for each `t ≠ 1` with `t ^ q = 1`, or for `t⁻¹`. -/
theorem hasSquareTree_of_tableOk [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    {A : List (ℕ × List ℕ)} (h : tableOk p q A = true) (t : ZMod p) (ht1 : t ≠ 1)
    (ht : t ^ q = 1) : HasSquareTree p q t ∨ HasSquareTree p q t⁻¹ := by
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
    exact hasSquareTree_of_treeOk hp2 (hq.odd_of_ne_two hq2) (h6 ▸ ht1) (h6 ▸ ht) (h3 e he)
  · right; rw [← h6]
    exact hasSquareTree_of_treeOk hp2 (hq.odd_of_ne_two hq2) (h6 ▸ inv_ne_one.2 ht1)
      (by rw [h6, inv_pow, ht, inv_one]) (h3 e he)

end Proofs

end FairOrderPQ
