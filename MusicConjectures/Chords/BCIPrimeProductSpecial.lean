module

public import MusicConjectures.Chords.BCIPrimeProductFiber
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Combinatorics.Digraph.CayleyIsomorphism.Basic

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

variable {q p : ℕ} [NeZero q] [hp : Fact p.Prime]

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

omit [NeZero q] hp in
theorem mem_fib {g : Equiv.Perm (ZMod (q * p))} :
    g ∈ fib ↔ (∀ x, red (g x) = red x) ∧ ∀ x, g (x + q) = g x + q := Iff.rfl

omit [NeZero q] hp in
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

omit [NeZero q] hp in
theorem mod_nsmul_q (n : ℕ) : (n % p) • (q : ZMod (q * p)) = n • (q : ZMod (q * p)) := by
  rw [nsmul_eq_mul, nsmul_eq_mul]
  conv_rhs => rw [← Nat.mod_add_div n p]
  push_cast
  rw [add_mul, show (p : ZMod (q * p)) * ((n / p : ℕ) : ZMod (q * p)) * q =
    ((q * p : ℕ) : ZMod (q * p)) * ((n / p : ℕ) : ZMod (q * p)) by push_cast; ring,
    ZMod.natCast_self, zero_mul, add_zero]

omit [NeZero q] in
theorem emb_add (a b : ZMod p) : emb (q := q) (a + b) = emb a + emb b := by
  rw [emb, emb, emb, ZMod.val_add, mod_nsmul_q, add_nsmul]

omit [NeZero q] in
theorem emb_zero : emb (q := q) (0 : ZMod p) = 0 := by
  rw [emb, ZMod.val_zero, zero_nsmul]

omit [NeZero q] hp in
theorem red_emb (j : ZMod p) : red (emb (q := q) j) = 0 := by
  rw [emb, map_nsmul, red_q, smul_zero]

theorem emb_injective : Function.Injective (emb (q := q) (p := p)) := by
  intro a b h
  have h0 : emb (q := q) (a - b) = 0 := by
    have := emb_add (q := q) (a - b) b
    rw [sub_add_cancel, h] at this
    exact add_eq_right.mp this.symm
  rw [emb, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, mul_comm q p] at h0
  have hdvd : p ∣ (a - b).val := Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero (NeZero.ne q)) h0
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

omit [NeZero q] in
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

omit hp in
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

omit [NeZero q] hp in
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
        Nat.zero_mod, Nat.mod_eq_of_lt (show q < q * p by nlinarith [Nat.pos_of_ne_zero (NeZero.ne q), hp.out.one_lt])]
        at h1
      exact NeZero.ne q h1
    · induction m with
      | zero => rw [zero_nsmul, add_zero, zero_nsmul, add_zero]
      | succ m ih =>
        rw [succ_nsmul, ← add_assoc, hk, ih, succ_nsmul, ← add_assoc]
        have := fib_sub_eq hf (x := f x) (y := f x + m • (k (f x) - f x))
          (by rw [map_add, map_nsmul, red_fib_sub hf, smul_zero, add_zero])
        linear_combination this

/-! ### Residues modulo `p` -/

/-- The residue modulo `p` of a note of `ZMod (q p)`. -/
def redp : ZMod (q * p) →+* ZMod p := ZMod.castHom (dvd_mul_left p q) (ZMod p)

/-- A note is fixed by its residues modulo `q` and modulo `p`. -/
theorem eq_of_red_redp (hcop : Nat.Coprime q p) {x y : ZMod (q * p)} (h1 : red x = red y)
    (h2 : redp x = redp y) : x = y := by
  have hw : ((x - y).val : ZMod (q * p)) = x - y := ZMod.natCast_zmod_val _
  have h1' : red (x - y) = 0 := by rw [map_sub, h1, sub_self]
  have h2' : redp (x - y) = 0 := by rw [map_sub, h2, sub_self]
  rw [← hw, map_natCast, ZMod.natCast_eq_zero_iff] at h1' h2'
  have := hcop.mul_dvd_of_dvd_of_dvd h1' h2'
  rw [← ZMod.natCast_eq_zero_iff, hw, sub_eq_zero] at this
  exact this

/-- **The Chinese remainder theorem**: any residues modulo `q` and `p` are those of a note. -/
theorem exists_red_redp (hcop : Nat.Coprime q p) (i : ZMod q) (j : ZMod p) :
    ∃ x : ZMod (q * p), red x = i ∧ redp x = j := by
  have hinj : Function.Injective fun x : ZMod (q * p) => (red x, redp x) := fun x y h =>
    eq_of_red_redp hcop (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]⟩
  obtain ⟨x, hx⟩ := hbij.2 (i, j)
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

/-- A note with residue `0` modulo `p` times `q` is `0`. -/
theorem mul_q_eq_zero {w : ZMod (q * p)} (h : redp w = 0) : w * q = 0 := by
  have hw : ((w.val : ℕ) : ZMod (q * p)) = w := ZMod.natCast_zmod_val _
  rw [← hw, map_natCast, ZMod.natCast_eq_zero_iff] at h
  rw [← hw, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have := Nat.mul_dvd_mul_left q h
  rwa [Nat.mul_comm q w.val] at this

section QPrime

variable [hq : Fact q.Prime]

omit [NeZero q] in
/-- Distinct primes are coprime. -/
theorem coprime_of_ne (hqp : q ≠ p) : Nat.Coprime q p :=
  (Nat.coprime_primes hq.out hp.out).mpr hqp

/-- A unit with given nonzero residues. -/
theorem exists_unit (hqp : q ≠ p) {i : ZMod q} {j : ZMod p} (hi : i ≠ 0) (hj : j ≠ 0) :
    ∃ U V : ZMod (q * p), red U = i ∧ redp U = j ∧ U * V = 1 := by
  obtain ⟨U, hU1, hU2⟩ := exists_red_redp (coprime_of_ne hqp) i j
  obtain ⟨V, hV1, hV2⟩ := exists_red_redp (coprime_of_ne hqp) i⁻¹ j⁻¹
  refine ⟨U, V, hU1, hU2, eq_of_red_redp (coprime_of_ne hqp) ?_ ?_⟩
  · rw [map_mul, map_one, hU1, hV1, mul_inv_cancel₀ hi]
  · rw [map_mul, map_one, hU2, hV2, mul_inv_cancel₀ hj]

end QPrime

/-- A unit with given residues, the first a unit, the second nonzero. -/
theorem exists_unit' (hcop : Nat.Coprime q p) {i : ZMod q} {j : ZMod p} (hi : IsUnit i)
    (hj : j ≠ 0) : ∃ U V : ZMod (q * p), red U = i ∧ redp U = j ∧ U * V = 1 := by
  obtain ⟨U, hU1, hU2⟩ := exists_red_redp hcop i j
  obtain ⟨V, hV1, hV2⟩ := exists_red_redp hcop i⁻¹ j⁻¹
  refine ⟨U, V, hU1, hU2, eq_of_red_redp hcop ?_ ?_⟩
  · rw [map_mul, map_one, hU1, hV1, ZMod.mul_inv_of_unit i hi]
  · rw [map_mul, map_one, hU2, hV2, mul_inv_cancel₀ hj]

/-- An affine map with invertible slope is injective. -/
theorem injective_affine {n : ℕ} {U V b : ZMod n} (hUV : U * V = 1) :
    Function.Injective fun x : ZMod n => U * x + b := by
  intro x y h
  simp only [add_left_inj] at h
  have := congrArg (V * ·) h
  simp only [← mul_assoc, mul_comm V U, hUV, one_mul] at this
  exact this

/-! ### Classes inside a set, meeting it, split by it -/

/-- The class `i` lies inside `T`. -/
def IsFull (T : Finset (ZMod (q * p))) (i : ZMod q) : Prop := ∀ z, red z = i → z ∈ T

omit [NeZero q] hp in
theorem isFull_blk {A : Finset (ZMod (q * p))} {x : ZMod (q * p)} {c : ZMod q} :
    IsFull (blk A x) c ↔ IsFull A (red x - c) := by
  constructor
  · intro h w hw
    have := h (x - w) (by rw [map_sub, hw]; ring)
    rwa [mem_blk, sub_sub_cancel] at this
  · intro h z hz
    rw [mem_blk]
    exact h _ (by rw [map_sub, hz])

omit [NeZero q] hp in
theorem isSplit_blk {A : Finset (ZMod (q * p))} {x : ZMod (q * p)} {c : ZMod q} :
    IsSplit (blk A x) c ↔ IsSplit A (red x - c) := by
  constructor
  · rintro ⟨⟨a, ha, hac⟩, b, hb, hbc⟩
    rw [mem_blk] at ha hb
    exact ⟨⟨_, ha, by rw [map_sub, hac]⟩, _, hb, by rw [map_sub, hbc]⟩
  · rintro ⟨⟨a, ha, hac⟩, b, hb, hbc⟩
    refine ⟨⟨x - a, by rwa [mem_blk, sub_sub_cancel], ?_⟩, x - b, by
      rwa [mem_blk, sub_sub_cancel], ?_⟩
    · rw [map_sub, hac]; ring
    · rw [map_sub, hbc]; ring

section Transfer

variable {f : Equiv.Perm (ZMod (q * p))} {ψ : ZMod q → ZMod q}
  (hψ : ∀ z, red (f z) = ψ (red z)) (hψi : Function.Injective ψ)
include hψ hψi

omit [NeZero q] hp in
theorem isFull_act {T : Finset (ZMod (q * p))} {c : ZMod q} :
    IsFull T c ↔ IsFull (TwicePrime.act f T) (ψ c) := by
  constructor
  · intro h z hz
    rw [TwicePrime.mem_act]
    refine h _ (hψi ?_)
    rw [← hψ, Equiv.apply_symm_apply, hz]
  · intro h z hz
    have := h (f z) (by rw [hψ, hz])
    rwa [TwicePrime.mem_act, Equiv.symm_apply_apply] at this

omit [NeZero q] hp in
theorem isSplit_act {T : Finset (ZMod (q * p))} {c : ZMod q} :
    IsSplit T c ↔ IsSplit (TwicePrime.act f T) (ψ c) := by
  constructor
  · rintro ⟨⟨a, ha, hac⟩, b, hb, hbc⟩
    refine ⟨⟨f a, by rwa [TwicePrime.mem_act, Equiv.symm_apply_apply], by rw [hψ, hac]⟩, f b,
      by rwa [TwicePrime.mem_act, Equiv.symm_apply_apply], by rw [hψ, hbc]⟩
  · rintro ⟨⟨a, ha, hac⟩, b, hb, hbc⟩
    rw [TwicePrime.mem_act] at ha hb
    refine ⟨⟨_, ha, hψi ?_⟩, _, hb, hψi ?_⟩
    · rw [← hψ, Equiv.apply_symm_apply, hac]
    · rw [← hψ, Equiv.apply_symm_apply, hbc]

end Transfer

/-! ### Chords with at most one split class -/

/-- **Two chords, the first with at most one split class, are affine images of each other if a
bijection carries the blocks of one onto those of the other, sends classes into classes and is
affine along each class.** With a split class, the classes inside the chords give isomorphic Cayley
digraphs on `ZMod q` (`exists_mul_of_iff`) and the split class the slope modulo `p`; without one,
the chords are unions of classes and the prime case `isBCI_prime` on `ZMod q` applies. -/
theorem affineEquiv_of_cols' (hcop : Nat.Coprime q p)
    (hDCI : ∀ (FA FB : ZMod q → Prop) (ψ : Equiv.Perm (ZMod q)),
      (∀ z c, FA (z - c) ↔ FB (ψ z - ψ c)) → ∃ u : ZMod q, IsUnit u ∧ ∀ i, FA i → FB (u * i))
    (hBCI : IsBCI q) {A B : Finset (ZMod (q * p))} (hAB : A.card = B.card)
    (f : Equiv.Perm (ZMod (q * p))) (hf : permImg f (blocks A) = blocks B)
    (hred : ∀ x y, red y = red x → red (f y) = red (f x))
    (haff : ∀ x, ∃ d, red d = 0 ∧ d ≠ 0 ∧
      ∀ m : ℕ, f (x + m • (q : ZMod (q * p))) = f x + m • d)
    (hA : ∀ i i', IsSplit A i → IsSplit A i' → i = i') : AffineEquiv A B := by
  -- classes go to classes
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ZMod q → ZMod q, ∀ i, ψ i = red (f (lift i)) := ⟨_, fun _ => rfl⟩
  have hψ : ∀ z, red (f z) = ψ (red z) := fun z => by
    rw [hψdef]; exact hred _ _ (red_lift (p := p) _).symm
  have hψs : Function.Surjective ψ := fun j =>
    ⟨red (f.symm (lift j)), by rw [← hψ, Equiv.apply_symm_apply, red_lift]⟩
  have hψb : Function.Bijective ψ := ⟨Finite.injective_iff_surjective.mpr hψs, hψs⟩
  -- blocks go to blocks
  have hblk : ∀ x, ∃ y, TwicePrime.act f (blk A x) = blk B y := by
    intro x
    have hmem : TwicePrime.act f (blk A x) ∈ permImg f (blocks A) :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))
    rw [hf] at hmem
    obtain ⟨y, -, hy⟩ := mem_image.mp hmem
    exact ⟨y, hy.symm⟩
  have hblk' : ∀ y, ∃ x, TwicePrime.act f (blk A x) = blk B y := by
    intro y
    have hmem : blk B y ∈ blocks B := mem_image_of_mem _ (mem_univ y)
    rw [← hf] at hmem
    obtain ⟨s, hs, hsy⟩ := mem_image.mp hmem
    obtain ⟨x, -, rfl⟩ := mem_image.mp hs
    exact ⟨x, hsy⟩
  have hfull : ∀ x y, TwicePrime.act f (blk A x) = blk B y →
      ∀ c, IsFull A (red x - c) ↔ IsFull B (red y - ψ c) := by
    intro x y hxy c
    rw [← isFull_blk, ← isFull_blk, ← hxy]
    exact isFull_act hψ hψb.1
  have hsplit : ∀ x y, TwicePrime.act f (blk A x) = blk B y →
      ∀ c, IsSplit A (red x - c) ↔ IsSplit B (red y - ψ c) := by
    intro x y hxy c
    rw [← isSplit_blk, ← isSplit_blk, ← hxy]
    exact isSplit_act hψ hψb.1
  by_cases hs : ∃ i₀, IsSplit A i₀
  · obtain ⟨i₀, hi₀⟩ := hs
    -- the split class of `B`
    obtain ⟨y₀, hy₀⟩ := hblk (lift i₀)
    obtain ⟨i₀', hi₀'⟩ : ∃ i₀' : ZMod q, i₀' = red y₀ - ψ 0 := ⟨_, rfl⟩
    have hBi : ∀ j, IsSplit B j ↔ j = i₀' := by
      intro j
      constructor
      · intro hj
        obtain ⟨c, hc⟩ := hψs (red y₀ - j)
        have h1 := (hsplit _ _ hy₀ c).mpr (by rw [hc, sub_sub_cancel]; exact hj)
        have hc0 := hA _ _ h1 hi₀
        rw [red_lift, sub_eq_self] at hc0
        rw [hc0] at hc
        rw [hi₀', hc]
        ring
      · rintro rfl
        have := (hsplit _ _ hy₀ 0).mp (by rw [red_lift, sub_zero]; exact hi₀)
        rwa [← hi₀'] at this
    -- the split class of a block goes to that of its image
    have hyx : ∀ x y, TwicePrime.act f (blk A x) = blk B y → red y = ψ (red x - i₀) + i₀' := by
      intro x y hxy
      have := (hsplit x y hxy (red x - i₀)).mp (by rw [sub_sub_cancel]; exact hi₀)
      rw [hBi] at this
      rw [← this]
      ring
    -- the classes inside: a Cayley digraph on `ZMod q`
    have hrel : ∀ z c, IsFull A (z - c + i₀) ↔ IsFull B (ψ z - ψ c + i₀') := by
      intro z c
      obtain ⟨y, hy⟩ := hblk (lift (z + i₀))
      have h1 := hfull _ _ hy c
      rw [hyx _ _ hy, red_lift, add_sub_cancel_right] at h1
      rw [show z - c + i₀ = z + i₀ - c by ring, h1,
        show ψ z + i₀' - ψ c = ψ z - ψ c + i₀' by ring]
    obtain ⟨u, hu0, hu⟩ := hDCI (fun i => IsFull A (i + i₀))
      (fun i => IsFull B (i + i₀')) (Equiv.ofBijective ψ hψb) (fun z c => hrel z c)
    -- along the split class: the slope modulo `p`
    obtain ⟨d, hd0, hdne, hdm⟩ := haff 0
    obtain ⟨m₀, hm₀⟩ := exists_nsmul_of_red_eq_zero hd0
    have hD : redp (m₀ : ZMod (q * p)) ≠ 0 := by
      intro h0
      apply hdne
      rw [hm₀, nsmul_eq_mul]
      exact mul_q_eq_zero h0
    obtain ⟨U, V, hU1, hU2, hUV⟩ := exists_unit' hcop hu0 hD
    have hUq : U * q = d := by
      have : (U - m₀) * (q : ZMod (q * p)) = 0 := mul_q_eq_zero (by rw [map_sub, hU2, sub_self])
      rw [hm₀, nsmul_eq_mul]
      linear_combination this
    refine ⟨U, V, y₀ - f 0 - U * lift i₀, hUV, eq_of_subset_of_card_le ?_ (by
      rw [card_image_of_injective _ (injective_affine hUV), hAB])⟩
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    by_cases hai : red a = i₀
    · obtain ⟨m, hm⟩ := exists_nsmul_of_red_eq_zero (d := lift i₀ - a)
        (by rw [map_sub, red_lift, hai, sub_self])
      have hfm : f (lift i₀ - a) = f 0 + U * (lift i₀ - a) := by
        have := hdm m
        rw [zero_add] at this
        rw [hm, this, nsmul_eq_mul, nsmul_eq_mul, ← hUq]
        ring
      have hmem : f (lift i₀ - a) ∈ TwicePrime.act f (blk A (lift i₀)) := by
        rw [TwicePrime.mem_act, Equiv.symm_apply_apply, mem_blk, sub_sub_cancel]
        exact ha
      rw [hy₀, mem_blk, hfm] at hmem
      convert hmem using 1
      ring
    · have hfa : IsFull A (red a) := by
        intro z hz
        by_contra hzA
        exact hai (hA _ _ ⟨⟨a, ha, rfl⟩, z, hzA, hz⟩ hi₀)
      have h1 := hu (red a - i₀) (by show IsFull A (red a - i₀ + i₀); rwa [sub_add_cancel])
      refine h1 _ ?_
      have e1 := hyx _ _ hy₀
      rw [red_lift, sub_self] at e1
      have e2 := hψ 0
      rw [map_zero (red (q := q) (p := p))] at e2
      rw [map_add, map_sub, map_sub, map_mul, map_mul, hU1, e1, e2, red_lift]
      ring
  · -- no split class: the chords are unions of classes
    push Not at hs
    have hBs : ∀ j, ¬ IsSplit B j := by
      intro j hj
      obtain ⟨x, hx⟩ := hblk' 0
      obtain ⟨c, hc⟩ := hψs (red (0 : ZMod (q * p)) - j)
      exact hs _ ((hsplit x 0 hx c).mpr (by rw [hc, sub_sub_cancel]; exact hj))
    have hunion : ∀ (C : Finset (ZMod (q * p))), (∀ j, ¬ IsSplit C j) →
        (∀ a, a ∈ C ↔ red a ∈ univ.filter (fun i => lift i ∈ C)) ∧
        ∀ i, IsFull C i ↔ i ∈ univ.filter (fun i => lift i ∈ C) := by
      intro C hC
      have h1 : ∀ a, a ∈ C ↔ red a ∈ univ.filter (fun i => lift i ∈ C) := by
        intro a
        rw [mem_filter, and_iff_right (mem_univ _)]
        constructor
        · intro ha
          by_contra h
          exact hC _ ⟨⟨a, ha, rfl⟩, _, h, red_lift _⟩
        · intro h
          by_contra ha
          exact hC _ ⟨⟨_, h, red_lift _⟩, a, ha, rfl⟩
      refine ⟨h1, fun i => ⟨fun h => ?_, fun h z hz => ?_⟩⟩
      · rw [mem_filter]; exact ⟨mem_univ _, h _ (red_lift _)⟩
      · rw [h1, hz]; exact h
    obtain ⟨hAJ, hFJ⟩ := hunion A hs
    obtain ⟨hBJ, hFJ'⟩ := hunion B hBs
    set J := univ.filter (fun i => lift (p := p) i ∈ A)
    set J' := univ.filter (fun i => lift (p := p) i ∈ B)
    set Ψ := Equiv.ofBijective ψ hψb
    have key : ∀ x y, TwicePrime.act f (blk A x) = blk B y →
        (blk J (red x)).map Ψ.toEmbedding = blk J' (red y) := by
      intro x y hxy
      ext j
      rw [mem_map_equiv, mem_blk, mem_blk, ← hFJ, ← hFJ', hfull x y hxy]
      rw [show ψ (Ψ.symm j) = j from Ψ.apply_symm_apply j]
    have hN : NerveIso J J' := by
      refine nerveIso_of_blocks Ψ (fun x => ?_) (fun y => ?_)
      · obtain ⟨y, hy⟩ := hblk (lift x)
        refine ⟨red y, ?_⟩
        have := key _ _ hy
        rwa [red_lift] at this
      · obtain ⟨x, hx⟩ := hblk' (lift y)
        refine ⟨red x, ?_⟩
        have := key _ _ hx
        rwa [red_lift] at this
    have hcard : J.card = J'.card := by
      obtain ⟨y, hy⟩ := hblk 0
      have := congrArg card (key _ _ hy)
      rwa [card_map, card_blk, card_blk] at this
    obtain ⟨u, v, b, huv, himg⟩ := hBCI J J' hcard hN
    obtain ⟨U, V, hU1, -, hUV⟩ := exists_unit' hcop (i := u) (j := 1)
      (IsUnit.of_mul_eq_one v huv) one_ne_zero
    refine ⟨U, V, lift b, hUV, eq_of_subset_of_card_le ?_ (by
      rw [card_image_of_injective _ (injective_affine hUV), hAB])⟩
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    rw [hBJ, ← himg, map_add, map_mul, hU1, red_lift]
    exact mem_image_of_mem _ ((hAJ a).mp ha)

section QPrime

variable [hq : Fact q.Prime]

/-! ### Cayley digraphs on a prime number of classes -/

omit hp in
/-- **A bijection of `ZMod q` matching two difference relations is matched by a multiplication**,
`q` prime: Babai's theorem that `ZMod q` is a DCI group. -/
theorem exists_mul_of_iff {FA FB : ZMod q → Prop} (ψ : Equiv.Perm (ZMod q))
    (h : ∀ z c, FA (z - c) ↔ FB (ψ z - ψ c)) :
    ∃ u : ZMod q, u ≠ 0 ∧ ∀ i, FA i → FB (u * i) := by
  let SA : Set (Multiplicative (ZMod q)) := {g | FA g.toAdd}
  let SB : Set (Multiplicative (ZMod q)) := {g | FB g.toAdd}
  let E : Multiplicative (ZMod q) ≃ Multiplicative (ZMod q) :=
    Multiplicative.toAdd.trans (ψ.trans Multiplicative.ofAdd)
  have iso : (Digraph.cayley _ SA).Iso (Digraph.cayley _ SB) := ⟨E, fun {a b} => by
    simp only [Digraph.cayley_adj, SA, SB, Set.mem_ofPred_eq, toAdd_mul, toAdd_inv, E,
      Equiv.trans_apply]
    rw [neg_add_eq_sub, neg_add_eq_sub, h]
    rfl⟩
  obtain ⟨α, hα⟩ := Group.isDCIGroup_multiplicative_zmod_prime hq.out SA SB ⟨iso⟩
  refine ⟨(α (Multiplicative.ofAdd 1)).toAdd, fun hu => ?_, fun i hi => ?_⟩
  · have h1 : α (Multiplicative.ofAdd 1) = α 1 := by
      rw [← ofAdd_toAdd (α _), hu, map_one]; rfl
    have := congrArg Multiplicative.toAdd (α.injective h1)
    exact one_ne_zero this
  have hαi : α (Multiplicative.ofAdd i) =
      Multiplicative.ofAdd ((α (Multiplicative.ofAdd 1)).toAdd * i) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val i, ← nsmul_one, ofAdd_nsmul, map_pow]
    rw [← ofAdd_toAdd (α (Multiplicative.ofAdd 1) ^ i.val), toAdd_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val, mul_comm]
  have hmem : α (Multiplicative.ofAdd i) ∈ α '' SA := ⟨_, hi, rfl⟩
  rw [hα, hαi] at hmem
  exact hmem

/-- **Two chords, the first with at most one split class, are affine images of each other if a
bijection carries the blocks of one onto those of the other, sends classes into classes and is
affine along each class**, `q` prime. -/
theorem affineEquiv_of_cols (hqp : q ≠ p) {A B : Finset (ZMod (q * p))} (hAB : A.card = B.card)
    (f : Equiv.Perm (ZMod (q * p))) (hf : permImg f (blocks A) = blocks B)
    (hred : ∀ x y, red y = red x → red (f y) = red (f x))
    (haff : ∀ x, ∃ d, red d = 0 ∧ d ≠ 0 ∧
      ∀ m : ℕ, f (x + m • (q : ZMod (q * p))) = f x + m • d)
    (hA : ∀ i i', IsSplit A i → IsSplit A i' → i = i') : AffineEquiv A B :=
  affineEquiv_of_cols' (coprime_of_ne hqp)
    (fun FA FB ψ h => by
      obtain ⟨u, hu0, hu⟩ := exists_mul_of_iff ψ h
      exact ⟨u, (Ne.isUnit hu0), hu⟩)
    isBCI_prime hAB f hf hred haff hA

end QPrime

end OrbitCover.PrimeProduct
