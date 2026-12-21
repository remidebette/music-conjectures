module

public import MusicConjectures.Chords.BCIPrimeProductFiber
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two primes: chords with at most one split class

Let `q < p` be primes and `n = q p`. The *fiber translations* are the bijections of `ZMod (q p)`
that keep every class modulo `q` and commute with adding `q`: each moves every class along itself
by a multiple of `q` of its own. They form a group `fib` of order `p ^ q`, a Sylow `p`-subgroup of
the group of all bijections (`p ^ q` is the power of `p` in `(q p)!`, as `q < p`).

A chord in which every class modulo `q` but one lies inside the chord or outside it is kept, with
its blocks, by every fiber translation. If two such chords have isomorphic webs, Sylow's theorem
turns the bijection between their blocks into one that sends adding `q` to a fiber translation;
such a bijection sends classes to classes and is affine along each class. Reading the blocks class
by class then gives a digraph isomorphism of Cayley digraphs on `ZMod q`, settled by Babai's
theorem that groups of prime order are DCI groups, and the affine map along the split class gives
the part modulo `p`.

**Sources.** L. Babai, "Isomorphism problem for a class of point-symmetric structures", Acta Math.
Acad. Sci. Hungar. 29 (1977), 329–336: Lemma 3.1 (isomorphisms and conjugate regular subgroups)
and the prime case. PaperLib (v4.36.0, AI-written and agent-reviewed) proves the prime case for
Cayley digraphs as `Group.babai_isDCIGroup_of_natCard_prime`
(`PaperLib/Combinatorics/Digraph/CayleyIsomorphism/Basic.lean`); we use it through
`Group.isDCIGroup_multiplicative_zmod_prime`. The rest is our own argument.
-/

@[expose] public section

open Finset

namespace OrbitCover.PrimeProduct

open TwicePrime

variable {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]

/-! ### Fiber translations -/

/-- The fiber translations: bijections keeping every class modulo `q` and commuting with adding
`q`. -/
def fib : Subgroup (Equiv.Perm (ZMod (q * p))) where
  carrier := {g | (∀ x, red (g x) = red x) ∧ ∀ x, g (x + q) = g x + q}
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hg1, hh1]
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply, hh2, hg2]
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := hg1 (g⁻¹ x)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
      exact this.symm
    · apply g.injective
      rw [hg2, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.one_apply, Equiv.Perm.one_apply]

omit hp in
theorem mem_fib {g : Equiv.Perm (ZMod (q * p))} :
    g ∈ fib ↔ (∀ x, red (g x) = red x) ∧ ∀ x, g (x + q) = g x + q := Iff.rfl

omit hp in
theorem fib_le_centralizer : (fib : Subgroup (Equiv.Perm (ZMod (q * p)))) ≤
    Subgroup.centralizer {Equiv.addRight (q : ZMod (q * p))} := by
  intro g hg
  rw [Subgroup.mem_centralizer_iff]
  rintro h rfl
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight]
  exact (hg.2 x).symm

theorem isPGroup_fib : IsPGroup p (fib : Subgroup (Equiv.Perm (ZMod (q * p)))) := by
  intro g
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  exact pow_p_eq_one (fib_le_centralizer g.2) g.2.1

/-- The multiple of `q` standing for `j` modulo `p`. -/
def emb (j : ZMod p) : ZMod (q * p) := j.val • (q : ZMod (q * p))

omit hq hp in
theorem mod_nsmul_q (n : ℕ) : (n % p) • (q : ZMod (q * p)) = n • (q : ZMod (q * p)) := by
  rw [nsmul_eq_mul, nsmul_eq_mul]
  conv_rhs => rw [← Nat.mod_add_div n p]
  push_cast
  rw [add_mul, show (p : ZMod (q * p)) * ((n / p : ℕ) : ZMod (q * p)) * q =
    ((q * p : ℕ) : ZMod (q * p)) * ((n / p : ℕ) : ZMod (q * p)) by push_cast; ring,
    ZMod.natCast_self, zero_mul, add_zero]

omit hq in
theorem emb_add (a b : ZMod p) : emb (q := q) (a + b) = emb a + emb b := by
  rw [emb, emb, emb, ZMod.val_add, mod_nsmul_q, add_nsmul]

omit hq in
theorem emb_zero : emb (q := q) (0 : ZMod p) = 0 := by
  rw [emb, ZMod.val_zero, zero_nsmul]

omit hp in
theorem red_emb (j : ZMod p) : red (emb (q := q) j) = 0 := by
  rw [emb, map_nsmul, red_q, smul_zero]

theorem emb_injective : Function.Injective (emb (q := q) (p := p)) := by
  intro a b h
  have h0 : emb (q := q) (a - b) = 0 := by
    have := emb_add (q := q) (a - b) b
    rw [sub_add_cancel, h] at this
    exact add_eq_right.mp this.symm
  rw [emb, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, mul_comm q p] at h0
  have hdvd : p ∣ (a - b).val := Nat.dvd_of_mul_dvd_mul_right hq.out.pos h0
  have : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
  rw [ZMod.val_eq_zero, sub_eq_zero] at this
  exact this

/-- The fiber translation moving the class `i` by `κ i` times `q`. -/
def fibOf (κ : ZMod q → ZMod p) : Equiv.Perm (ZMod (q * p)) where
  toFun x := x + emb (κ (red x))
  invFun x := x + emb (-κ (red x))
  left_inv x := by
    simp only [map_add, red_emb, add_zero]
    rw [add_assoc, ← emb_add, add_neg_cancel, emb_zero, add_zero]
  right_inv x := by
    simp only [map_add, red_emb, add_zero]
    rw [add_assoc, ← emb_add, neg_add_cancel, emb_zero, add_zero]

theorem fibOf_mem (κ : ZMod q → ZMod p) : fibOf κ ∈ fib := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change red (x + emb _) = _
    rw [map_add, red_emb, add_zero]
  · change x + (q : ZMod (q * p)) + emb (κ (red (x + (q : ZMod (q * p))))) =
      x + emb (κ (red x)) + (q : ZMod (q * p))
    rw [map_add, red_q, add_zero]; ring

theorem le_card_fib : p ^ q ≤ Nat.card (fib : Subgroup (Equiv.Perm (ZMod (q * p)))) := by
  have hinj : Function.Injective (fun κ : ZMod q → ZMod p =>
      (⟨fibOf κ, fibOf_mem κ⟩ : (fib : Subgroup (Equiv.Perm (ZMod (q * p)))))) := by
    intro κ κ' h
    funext i
    have := congrArg (fun g : (fib : Subgroup (Equiv.Perm (ZMod (q * p)))) => g.1 (lift i)) h
    change lift i + emb (κ (red (lift i))) = lift i + emb (κ' (red (lift i))) at this
    rw [red_lift, add_right_inj] at this
    exact emb_injective this
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_fun, Nat.card_zmod, Nat.card_zmod] at this

/-- The power of `p` in the order of a group of bijections of `ZMod (q p)` is at most `q`. -/
theorem factorization_card_le (hlt : q < p) (H : Subgroup (Equiv.Perm (ZMod (q * p)))) :
    (Nat.card H).factorization p ≤ q := by
  have hdvd : Nat.card H ∣ (p * q).factorial := by
    have := Subgroup.card_subgroup_dvd_card H
    rw [Nat.card_perm, Nat.card_zmod] at this
    rwa [mul_comm p q]
  have hle := (Nat.factorization_le_iff_dvd Nat.card_pos.ne'
    (Nat.factorial_pos _).ne').mpr hdvd p
  rw [Nat.factorization_factorial_mul hp.out,
    Nat.factorization_eq_zero_of_not_dvd (fun h => absurd
      ((Nat.Prime.dvd_factorial hp.out).mp h) (by omega)), zero_add] at hle
  exact hle

theorem card_fib (hlt : q < p) :
    Nat.card (fib : Subgroup (Equiv.Perm (ZMod (q * p)))) = p ^ q := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (isPGroup_fib (q := q) (p := p))
  have h1 := factorization_card_le hlt fib
  rw [hm, hp.out.factorization_pow, Finsupp.single_eq_same] at h1
  have h2 := le_card_fib (q := q) (p := p)
  rw [hm] at h2 ⊢
  have := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h2
  rw [show m = q by omega]

/-! ### Chords kept by the fiber translations -/

omit hq hp in
/-- A bijection sending every block to a block, onto, keeps the blocks. -/
theorem mem_keepGroup_of_blk {n : ℕ} [NeZero n] {A : Finset (ZMod n)} {g : Equiv.Perm (ZMod n)}
    (φ : ZMod n → ZMod n) (h : ∀ x, TwicePrime.act g (blk A x) = blk A (φ x))
    (hφ : Function.Surjective φ) : g ∈ keepGroup (blocks A) := by
  rw [mem_keepGroup]
  ext t
  simp only [permImg, blocks, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨φ x, (h x).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨_, ⟨x, rfl⟩, h x⟩

/-- A fiber translation moves the notes of one class by one amount. -/
theorem fib_sub_eq {g : Equiv.Perm (ZMod (q * p))} (hg : g ∈ fib) {x y : ZMod (q * p)}
    (h : red y = red x) : g y - y = g x - x := by
  obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq h
  rw [step_nsmul g _ hg.2 m x]
  ring

omit hp in
theorem red_fib_sub {g : Equiv.Perm (ZMod (q * p))} (hg : g ∈ fib) (x : ZMod (q * p)) :
    red (g x - x) = 0 := by
  rw [map_sub, hg.1, sub_self]

/-- **The fiber translations keep the blocks of a chord in which every class but `i₀` lies inside
the chord or outside it.** -/
theorem fib_le_keepGroup {A : Finset (ZMod (q * p))} (i₀ : ZMod q)
    (hA : ∀ a ∈ A, red a ≠ i₀ → ∀ b, red b = red a → b ∈ A) :
    (fib : Subgroup (Equiv.Perm (ZMod (q * p)))) ≤ keepGroup (blocks A) := by
  intro g hg
  obtain ⟨δ, hδ⟩ : ∃ δ : ZMod (q * p) → ZMod (q * p),
      ∀ x, δ x = g (x - lift i₀) - (x - lift i₀) := ⟨_, fun _ => rfl⟩
  have hδred : ∀ x, red (δ x) = 0 := fun x => by rw [hδ]; exact red_fib_sub hg _
  have hsub : ∀ x, TwicePrime.act g (blk A x) ⊆ blk A (x + δ x) := by
    intro x z hz
    rw [TwicePrime.mem_act, mem_blk] at hz
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ A, z = g (x - a) := ⟨x - g.symm z, hz, by simp⟩
    rw [mem_blk]
    by_cases hai : red a = i₀
    · have : g (x - a) - (x - a) = δ x := by
        rw [hδ]
        exact fib_sub_eq hg (by rw [map_sub, map_sub, hai, red_lift])
      rw [show x + δ x - g (x - a) = a by rw [← this]; ring]
      exact ha
    · refine hA a ha hai _ ?_
      rw [map_sub, map_add, hδred, add_zero, hg.1 (x - a), map_sub]
      ring
  refine mem_keepGroup_of_blk (fun x => x + δ x) (fun x => eq_of_subset_of_card_le (hsub x) ?_)
    (fun y => ⟨y - δ y, ?_⟩)
  · rw [card_blk, TwicePrime.act, card_map, card_blk]
  · have h2 := fib_sub_eq hg (x := y - lift i₀) (y := y - δ y - lift i₀)
      (by rw [map_sub, map_sub, map_sub, hδred, sub_zero])
    rw [← hδ, ← hδ] at h2
    show y - δ y + δ (y - δ y) = y
    rw [h2, sub_add_cancel]

/-! ### Sylow: a bijection sending adding `q` to a fiber translation -/

/-- **If the fiber translations keep `S'`, a bijection carrying `S` onto `S'` can be chosen to
send adding `q` to a fiber translation.** -/
theorem exists_conj_fib (hlt : q < p) (S S' : Finset (Finset (ZMod (q * p))))
    (hS : Equiv.addRight (q : ZMod (q * p)) ∈ keepGroup S) (hK : fib ≤ keepGroup S')
    (e : Equiv.Perm (ZMod (q * p))) (he : permImg e S = S') :
    ∃ f : Equiv.Perm (ZMod (q * p)), permImg f S = S' ∧
      f * Equiv.addRight (q : ZMod (q * p)) * f⁻¹ ∈ fib := by
  set τq := Equiv.addRight (q : ZMod (q * p))
  set G := keepGroup S'
  have heS : permImg e⁻¹ S' = S := by
    rw [← he, ← permImg_mul, inv_mul_cancel, permImg_one]
  have hxG : e * τq * e⁻¹ ∈ G := by
    rw [mem_keepGroup, permImg_mul, permImg_mul, heS, mem_keepGroup.mp hS, he]
  set x : G := ⟨_, hxG⟩
  have hxp : x ^ p = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    change (e * τq * e⁻¹) ^ p = 1
    have hτ : τq ^ p = 1 := by
      have := pow_orderOf_eq_one τq
      rwa [orderOf_addRight_q] at this
    rw [conj_pow, hτ, mul_one, mul_inv_cancel]
  have hxP : IsPGroup p (Subgroup.zpowers x) := by
    refine IsPGroup.of_card (n := (orderOf x).factorization p) ?_
    rw [Nat.card_zpowers]
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp
      (show orderOf x ∣ p ^ 1 by rw [pow_one]; exact orderOf_dvd_of_pow_eq_one hxp)
    rw [hk, hp.out.factorization_pow, Finsupp.single_eq_same]
  obtain ⟨P, hP⟩ := hxP.exists_le_sylow
  -- the fiber translations form a Sylow `p`-subgroup of `G`
  have hKcard : Nat.card ((fib : Subgroup (Equiv.Perm (ZMod (q * p)))).subgroupOf G) = p ^ q := by
    rw [← card_fib hlt]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv
  have hfac : (Nat.card G).factorization p = q := by
    refine le_antisymm (factorization_card_le hlt G) ?_
    have hd : p ^ q ∣ Nat.card G := by
      rw [← card_fib hlt]; exact Subgroup.card_dvd_of_le hK
    exact (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd
  let K₀ : Sylow p G := Sylow.ofCard _ (by rw [hKcard, hfac])
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G P K₀
  have hmem : h * x * h⁻¹ ∈ (K₀ : Subgroup G) := by
    rw [← hh, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    exact ⟨x, hP (Subgroup.mem_zpowers x), rfl⟩
  refine ⟨h.1 * e, ?_, ?_⟩
  · rw [permImg_mul, he]; exact h.2
  · have : (h * x * h⁻¹ : G).1 ∈ fib := hmem
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, x]
    group

/-! ### A bijection sending adding `q` to a fiber translation -/

/-- **Such a bijection sends classes into classes and is affine along each class.** -/
theorem cols {f : Equiv.Perm (ZMod (q * p))}
    (hf : f * Equiv.addRight (q : ZMod (q * p)) * f⁻¹ ∈ fib) :
    (∀ x y, red y = red x → red (f y) = red (f x)) ∧
      ∀ x, ∃ d, red d = 0 ∧ d ≠ 0 ∧ ∀ m : ℕ, f (x + m • (q : ZMod (q * p))) = f x + m • d := by
  set k := f * Equiv.addRight (q : ZMod (q * p)) * f⁻¹
  have hk : ∀ x, f (x + q) = k (f x) := fun x => by
    simp [k, Equiv.Perm.mul_apply]
  have hstep : ∀ x (m : ℕ), red (f (x + m • (q : ZMod (q * p)))) = red (f x) := by
    intro x m
    induction m with
    | zero => rw [zero_nsmul, add_zero]
    | succ m ih => rw [succ_nsmul, ← add_assoc, hk, hf.1, ih]
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq hxy
    exact hstep x m
  · refine ⟨k (f x) - f x, red_fib_sub hf _, ?_, fun m => ?_⟩
    · intro h0
      rw [sub_eq_zero, ← hk] at h0
      have h1 := f.injective h0
      rw [add_eq_left, ← Nat.cast_zero (R := ZMod (q * p)), ZMod.natCast_eq_natCast_iff',
        Nat.zero_mod, Nat.mod_eq_of_lt (show q < q * p by nlinarith [hq.out.pos, hp.out.one_lt])]
        at h1
      exact hq.out.ne_zero h1
    · induction m with
      | zero => rw [zero_nsmul, add_zero, zero_nsmul, add_zero]
      | succ m ih =>
        rw [succ_nsmul, ← add_assoc, hk, ih, succ_nsmul, ← add_assoc]
        have := fib_sub_eq hf (x := f x) (y := f x + m • (k (f x) - f x))
          (by rw [map_add, map_nsmul, red_fib_sub hf, smul_zero, add_zero])
        linear_combination this

end OrbitCover.PrimeProduct
