module

public import MusicConjectures.Chords.BCIPrime
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Index
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# A note clock with twice a prime number of notes is BCI

**On `2 p` notes, `p` an odd prime, two chords of one size with isomorphic shared-note webs are
affine images of each other** (`isBCI_twicePrime`).

This is known: A. Sattari, M. Arezoomand and M. A. Iranmanesh, "On BCI-groups and CI-groups",
arXiv:2003.06624, 2020, Theorem 5, p. 8. M. Arezoomand and B. Taeri ("Isomorphisms of finite
semi-Cayley graphs", Acta Math. Sin. (Engl. Ser.) 31 (2015), 715–730) proved the case where `p²`
does not divide the order of the automorphism group of the web (Example 4.5, p. 726), through
their criterion by conjugate regular subgroups (Theorem C, p. 718). Passing to the subgroup spanned
by the intervals of a chord is W. Jin and W. Liu's reduction ("A classification of nonabelian
simple 3-BCI-groups", European J. Combin. 31 (2010), 1257–1264, Lemma 2.8, p. 1259, with its
proof on p. 1260; connectedness, Lemma 2.7, p. 1259). The proof here is our own, in the style of
Babai's
(L. Babai, Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1). After passing to
complements, a chord has at most `p` notes. If its differences lie in a proper subgroup, it is a
pair `{a, a + p}` or lies among the even notes, where halving reduces to `isBCI_prime`. Otherwise
consider the bijections keeping its blocks and fixing `0`. If `p` does not divide their number,
the Sylow `p`-subgroups have order `p` and are conjugate, and the conjugating bijection is affine
(`exists_affine_of_not_dvd`). If `p` divides it, one of them has order `p`. That is impossible
with fewer than `p` notes (`eq_one_of_card_lt`) and, by counting fixed notes, with exactly `p`
(`false_of_card_eq`).
-/

@[expose] public section

open Finset

namespace OrbitCover.TwicePrime

/-! ### Families of sets and the bijections that keep them -/

section Family

variable {α : Type*} [DecidableEq α]

/-- The image of a family of subsets under a bijection of the points. -/
def permImg (g : Equiv.Perm α) (S : Finset (Finset α)) : Finset (Finset α) :=
  S.image fun s => s.map g.toEmbedding

theorem permImg_mul (g h : Equiv.Perm α) (S : Finset (Finset α)) :
    permImg (g * h) S = permImg g (permImg h S) := by
  simp only [permImg, image_image]
  refine image_congr fun s _ => ?_
  simp only [Function.comp_apply, map_map]
  rfl

theorem permImg_one (S : Finset (Finset α)) : permImg 1 S = S := by
  simp only [permImg]
  conv_rhs => rw [← image_id (s := S)]
  refine image_congr fun s _ => ?_
  ext x; simp [Equiv.Perm.one_def]

/-- The bijections keeping a family of subsets. -/
def keepGroup (S : Finset (Finset α)) : Subgroup (Equiv.Perm α) where
  carrier := {g | permImg g S = S}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at *
    rw [permImg_mul, hh, hg]
  one_mem' := permImg_one S
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg, ← permImg_mul, inv_mul_cancel, permImg_one]

theorem mem_keepGroup {S : Finset (Finset α)} {g : Equiv.Perm α} :
    g ∈ keepGroup S ↔ permImg g S = S := Iff.rfl

end Family

/-! ### Translations of `ZMod n` -/

section Translations

variable {n : ℕ}

theorem addRight_pow (c : ZMod n) (m : ℕ) :
    (Equiv.addRight c) ^ m = Equiv.addRight (m • c) := by
  induction m with
  | zero => ext x; simp
  | succ m ih =>
    rw [pow_succ, ih]; ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight, succ_nsmul]
    ring

theorem addRight_zpow (c : ZMod n) (j : ℤ) :
    (Equiv.addRight c) ^ j = Equiv.addRight (j • c) := by
  induction j using Int.induction_on with
  | zero => ext x; simp
  | succ i ih =>
    rw [zpow_add_one, ih]; ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight, add_zsmul, one_zsmul]
    ring
  | pred i ih =>
    rw [zpow_sub_one, ih]; ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight, Equiv.Perm.inv_def,
      Equiv.addRight_symm, sub_zsmul, one_zsmul]
    ring

/-- A map that commutes with adding `d` commutes with adding any multiple of `d`. -/
theorem step_nsmul {M : Type*} [AddCommMonoid M] (φ : M → M) (d : M) (h : ∀ x, φ (x + d) = φ x + d)
    (m : ℕ) (x : M) : φ (x + m • d) = φ x + m • d := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [succ_nsmul, ← add_assoc, h, ih, add_assoc]

/-- **A bijection of `ZMod n` that turns adding `c` into adding `1` is affine.** -/
theorem affine_of_step {n : ℕ} [NeZero n] (f : Equiv.Perm (ZMod n)) (c : ZMod n)
    (h : ∀ x, f (x + c) = f x + 1) : ∃ u v : ZMod n, u * v = 1 ∧ ∀ x, f x = u * x + f 0 := by
  have hk : ∀ k : ℕ, f (k • c) = f 0 + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, h, ih, Nat.cast_succ, add_assoc]
  have hinv : ∀ z, f.symm z = (z - f 0) * c := by
    intro z
    rw [Equiv.symm_apply_eq, ← ZMod.natCast_zmod_val (z - f 0), ← nsmul_eq_mul, hk,
      ZMod.natCast_zmod_val, add_sub_cancel]
  have h1 := hinv (f 1)
  rw [Equiv.symm_apply_apply] at h1
  refine ⟨f 1 - f 0, c, h1.symm, fun x => ?_⟩
  have hx := hinv (f x)
  rw [Equiv.symm_apply_apply] at hx
  conv_rhs => rw [hx]
  linear_combination (f x - f 0) * h1

/-- An affine bijection carrying the blocks of one chord onto those of another carries the chord
itself, up to a transposition. -/
theorem affineEquiv_of_blocks {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} (f : Equiv.Perm (ZMod n))
    (hf : permImg f (blocks A) = blocks B) (u v b : ZMod n) (huv : u * v = 1)
    (hfx : ∀ x, f x = u * x + b) : AffineEquiv A B := by
  have hmem : B.image (fun x => 0 - x) ∈ blocks B := mem_image.mpr ⟨0, mem_univ _, rfl⟩
  rw [← hf] at hmem
  obtain ⟨s, hs, hse⟩ := mem_image.mp hmem
  obtain ⟨y, -, rfl⟩ := mem_image.mp hs
  have hB : B = (B.image fun x => 0 - x).image fun x => 0 - x := by
    rw [image_image]; simp
  refine ⟨u, v, -(u * y + b), huv, ?_⟩
  rw [hB, ← hse, map_eq_image, image_image, image_image]
  refine image_congr fun a _ => ?_
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, hfx]
  ring

end Translations

/-! ### Twice a prime: parity and the residue modulo `p` -/

variable {p : ℕ} [hp : Fact p.Prime]

instance : NeZero (2 * p) := ⟨Nat.mul_ne_zero two_ne_zero hp.out.ne_zero⟩

/-- The parity of a note of `ZMod (2 p)`. -/
def par : ZMod (2 * p) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 p) (ZMod 2)

/-- The residue modulo `p` of a note of `ZMod (2 p)`. -/
def red : ZMod (2 * p) →+* ZMod p := ZMod.castHom (dvd_mul_left p 2) (ZMod p)

/-- A note of `ZMod (2 p)` is fixed by its parity and its residue modulo `p` (`p` odd). -/
theorem eq_of_par_red (hp2 : p ≠ 2) {x y : ZMod (2 * p)} (h1 : par x = par y)
    (h2 : red x = red y) : x = y := by
  rw [← sub_eq_zero]
  set z := x - y
  have h1' : par z = 0 := by rw [map_sub, h1, sub_self]
  have h2' : red z = 0 := by rw [map_sub, h2, sub_self]
  rw [← ZMod.natCast_zmod_val z] at h1' h2' ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h1' h2'
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2)
  rw [ZMod.natCast_eq_zero_iff]
  exact hcop.mul_dvd_of_dvd_of_dvd h1' h2'

theorem par_p (hp2 : p ≠ 2) : par (p : ZMod (2 * p)) = 1 := by
  rw [map_natCast, ZMod.natCast_eq_one_iff_odd]
  exact hp.out.odd_of_ne_two hp2

theorem red_p : red (p : ZMod (2 * p)) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

omit hp in
theorem par_two : par (2 : ZMod (2 * p)) = 0 := by
  rw [map_ofNat]; rfl

omit hp in
theorem par_eq_zero_or_one (x : ZMod (2 * p)) : par x = 0 ∨ par x = 1 := by
  generalize par x = y
  revert y; decide

theorem two_ne_zero_p (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)

/-- `p x = 0` exactly for the even notes. -/
theorem p_nsmul_eq_zero_iff (hp2 : p ≠ 2) (x : ZMod (2 * p)) : p • x = 0 ↔ par x = 0 := by
  constructor
  · intro h
    have := congrArg par h
    rwa [nsmul_eq_mul, map_mul, par_p hp2, one_mul, map_zero] at this
  · intro h
    refine eq_of_par_red hp2 ?_ ?_
    · rw [nsmul_eq_mul, map_mul, h, mul_zero, map_zero]
    · rw [nsmul_eq_mul, map_mul, red_p, zero_mul, map_zero]

/-- An even note is a multiple of `2`. -/
theorem exists_nsmul_two (hp2 : p ≠ 2) {x : ZMod (2 * p)} (hx : par x = 0) :
    ∃ m : ℕ, x = m • (2 : ZMod (2 * p)) := by
  refine ⟨(red x * (2 : ZMod p)⁻¹).val, eq_of_par_red hp2 ?_ ?_⟩
  · rw [nsmul_eq_mul, map_mul, par_two, mul_zero, hx]
  · rw [nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_zmod_val, map_ofNat, mul_assoc,
      inv_mul_cancel₀ (two_ne_zero_p hp2), mul_one]

/-- An even note other than `0` is a generator of the even notes. -/
theorem exists_nsmul_eq (hp2 : p ≠ 2) {d x : ZMod (2 * p)} (hd : par d = 0) (hd0 : d ≠ 0)
    (hx : par x = 0) : ∃ m : ℕ, x = m • d := by
  have hr : red d ≠ 0 := fun h => hd0 (eq_of_par_red hp2 (by rw [hd, map_zero])
    (by rw [h, map_zero]))
  refine ⟨(red x * (red d)⁻¹).val, eq_of_par_red hp2 ?_ ?_⟩
  · rw [nsmul_eq_mul, map_mul, hd, mul_zero, hx]
  · rw [nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_zmod_val, mul_assoc,
      inv_mul_cancel₀ hr, mul_one]

/-! ### Orbits of a bijection of order `p` -/

section Period

variable {α : Type*} {p : ℕ}

/-- A point of a map whose `p`-th iterate is the identity has period `1` or `p`. -/
theorem _root_.Function.minimalPeriod_eq_one_or_eq_of_iterate_prime [hp : Fact p.Prime] (f : α → α)
    (hf : ∀ x, f^[p] x = x) (x : α) :
    Function.minimalPeriod f x = 1 ∨ Function.minimalPeriod f x = p :=
  (Nat.dvd_prime hp.out).mp (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (hf x))

/-- A point of period `p` has `p` distinct iterates in any set it cannot leave. -/
theorem _root_.Function.card_le_of_minimalPeriod_eq [DecidableEq α] (f : α → α) (X : Finset α)
    (x : α)
    (hX : ∀ i, f^[i] x ∈ X) (hper : Function.minimalPeriod f x = p) : p ≤ X.card := by
  have hinj : Set.InjOn (fun i => f^[i] x) (range p : Set ℕ) := by
    intro i hi j hj hij
    have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
    rw [hper] at this
    exact this (by simpa using hi) (by simpa using hj) hij
  calc p = ((range p).image fun i => f^[i] x).card := by
        rw [card_image_of_injOn hinj, card_range]
    _ ≤ X.card := card_le_card fun y hy => by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hy; exact hX i

/-- **A map of order dividing `p` keeping a set of fewer than `p` points fixes each of them.** -/
theorem _root_.Function.isFixedPt_of_card_lt [Fact p.Prime] [DecidableEq α] (f : α → α)
    (hf : ∀ x, f^[p] x = x) (X : Finset α)
    (hX : ∀ y ∈ X, f y ∈ X) (hcard : X.card < p) {x : α} (hx : x ∈ X) : f x = x := by
  have hit : ∀ i, f^[i] x ∈ X := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact hX _ ih
  rcases Function.minimalPeriod_eq_one_or_eq_of_iterate_prime f hf x with h | h
  · exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp h
  · exact absurd (Function.card_le_of_minimalPeriod_eq f X x hit h) (not_le.mpr hcard)

end Period

/-! ### Bijections acting on sets of notes -/

section Act

variable {α : Type*} [DecidableEq α]

/-- The map a bijection induces on finite sets. -/
def act (g : Equiv.Perm α) (s : Finset α) : Finset α := s.map g.toEmbedding

omit [DecidableEq α] in
theorem act_iterate (g : Equiv.Perm α) (i : ℕ) (s : Finset α) : (act g)^[i] s = act (g ^ i) s := by
  induction i generalizing s with
  | zero => ext; simp [act]; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, act, act, map_map, pow_succ]
    rfl

omit [DecidableEq α] in
theorem perm_iterate (g : Equiv.Perm α) (i : ℕ) (x : α) : (⇑g)^[i] x = (g ^ i) x := by
  rw [Equiv.Perm.iterate_eq_pow]

omit [DecidableEq α] in
theorem mem_act {g : Equiv.Perm α} {s : Finset α} {y : α} : y ∈ act g s ↔ g.symm y ∈ s := by
  simp only [act, mem_map_equiv]

end Act

/-! ### The Sylow step -/

section Sylow

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem natCast_mul_two_eq_zero : (p : ZMod (2 * p)) * 2 = 0 := by
  rw [show (p : ZMod (2 * p)) * 2 = ((2 * p : ℕ) : ZMod (2 * p)) by push_cast; ring,
    ZMod.natCast_self]

theorem two_ne_zero_twice (hp2 : p ≠ 2) : (2 : ZMod (2 * p)) ≠ 0 := by
  intro h
  have := congrArg red h
  rw [map_ofNat, map_zero] at this
  exact two_ne_zero_p hp2 this

omit hp in
/-- The bijections keeping a family that every transposition keeps: `2 p` times the bijections
among them that fix `0`. -/
theorem card_keepGroup {S : Finset (Finset (ZMod (2 * p)))}
    (hS : ∀ c, permImg (Equiv.addRight c) S = S) :
    Nat.card (keepGroup S) =
      Nat.card (MulAction.stabilizer (keepGroup S) (0 : ZMod (2 * p))) * (2 * p) := by
  have : MulAction.IsPretransitive (keepGroup S) (ZMod (2 * p)) :=
    ⟨fun x y => ⟨⟨Equiv.addRight (y - x), hS _⟩, by
      simp [Subgroup.smul_def, Equiv.Perm.smul_def]⟩⟩
  rw [← Subgroup.card_mul_index (MulAction.stabilizer (keepGroup S) (0 : ZMod (2 * p))),
    MulAction.index_stabilizer_of_transitive, Nat.card_zmod]

/-- **The Sylow step.** Two families of sets of notes of `ZMod (2 p)` kept by the transpositions,
carried onto each other by a bijection, are carried onto each other by an affine bijection,
provided `p` does not divide the number of bijections keeping the first family and fixing `0`. -/
theorem exists_affine_of_not_dvd (hp2 : p ≠ 2) (S S' : Finset (Finset (ZMod (2 * p))))
    (hS : ∀ c, permImg (Equiv.addRight c) S = S) (hS' : ∀ c, permImg (Equiv.addRight c) S' = S')
    (e : Equiv.Perm (ZMod (2 * p))) (he : permImg e S = S')
    (hst : ¬ p ∣ Nat.card (MulAction.stabilizer (keepGroup S) (0 : ZMod (2 * p)))) :
    ∃ f : Equiv.Perm (ZMod (2 * p)), permImg f S = S' ∧
      ∃ u v : ZMod (2 * p), u * v = 1 ∧ ∀ x, f x = u * x + f 0 := by
  set G := keepGroup S
  set τ := Equiv.addRight (1 : ZMod (2 * p))
  set τ2 := Equiv.addRight (2 : ZMod (2 * p))
  have heinv : permImg e⁻¹ S' = S := by
    rw [← he, ← permImg_mul, inv_mul_cancel, permImg_one]
  have hconjmem : ∀ c, e⁻¹ * Equiv.addRight c * e ∈ G := by
    intro c
    change permImg _ S = S
    rw [permImg_mul, permImg_mul, he, hS' c, heinv]
  have hτ2 : τ2 ∈ G := hS 2
  have hτ2p : orderOf τ2 = p := by
    refine orderOf_eq_prime ?_ ?_
    · rw [addRight_pow]; ext x
      simp [natCast_mul_two_eq_zero]
    · intro h
      have := congrArg (fun f : Equiv.Perm (ZMod (2 * p)) => f 0) h
      simp only [τ2, Equiv.coe_addRight, zero_add, Equiv.Perm.coe_one, id_eq] at this
      exact two_ne_zero_twice hp2 this
  have hσp : orderOf (e⁻¹ * τ2 * e) = p := by
    have : e⁻¹ * τ2 * e = MulAut.conj e⁻¹ τ2 := by simp
    rw [this, MulEquiv.orderOf_eq, hτ2p]
  set P := Subgroup.zpowers (⟨τ2, hτ2⟩ : G)
  set Q := Subgroup.zpowers (⟨e⁻¹ * τ2 * e, hconjmem 2⟩ : G)
  have hcardP : Nat.card P = p := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hτ2p]
  have hcardQ : Nat.card Q = p := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hσp]
  have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card G).factorization p = 1 := by
    have h1' := Subgroup.card_subgroup_dvd_card P
    rw [hcardP] at h1'
    have h1 : p ^ 1 ∣ Nat.card G := by rwa [pow_one]
    have h2 : ¬ p ^ 2 ∣ Nat.card G := by
      intro h
      rw [card_keepGroup hS, pow_two, ← mul_assoc] at h
      have h3 := Nat.dvd_of_mul_dvd_mul_right hp.out.pos h
      rcases (Nat.Prime.dvd_mul hp.out).mp h3 with h4 | h4
      · exact hst h4
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h4)
    rw [hp.out.pow_dvd_iff_le_factorization hG0] at h1 h2
    omega
  let P' : Sylow p G := Sylow.ofCard P (by rw [hcardP, hfac, pow_one])
  let Q' : Sylow p G := Sylow.ofCard Q (by rw [hcardQ, hfac, pow_one])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P' Q'
  have hmem : (⟨e⁻¹ * τ2 * e, hconjmem 2⟩ : G) ∈ ((g • P' : Sylow p G) : Subgroup G) := by
    rw [hg]; exact Subgroup.mem_zpowers _
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨m, hm, hgm⟩ := hmem
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
  have hconj : (g : Equiv.Perm (ZMod (2 * p))) * τ2 ^ j * (g : Equiv.Perm (ZMod (2 * p)))⁻¹ =
      e⁻¹ * τ2 * e := by
    have := congrArg Subtype.val hgm
    simpa [MulAut.smul_def] using this
  set f : Equiv.Perm (ZMod (2 * p)) := e * g with hf
  have hfτ : f * τ2 ^ j = τ2 * f := by
    have h2 : (g : Equiv.Perm (ZMod (2 * p))) * τ2 ^ j = e⁻¹ * τ2 * e * g :=
      mul_inv_eq_iff_eq_mul.mp hconj
    rw [hf, mul_assoc, h2]
    group
  have hfS : permImg f S = S' := by
    rw [hf, permImg_mul, show permImg (g : Equiv.Perm (ZMod (2 * p))) S = S from g.2, he]
  refine ⟨f, hfS, ?_⟩
  -- `f` turns adding `d` into adding `2`
  set d : ZMod (2 * p) := j • (2 : ZMod (2 * p)) with hd_def
  have hd : ∀ x, f (x + d) = f x + 2 := by
    intro x
    have := congrArg (fun φ : Equiv.Perm (ZMod (2 * p)) => φ x) hfτ
    simpa [τ2, addRight_zpow, d] using this
  -- the conjugate of the unit transposition
  set σ : Equiv.Perm (ZMod (2 * p)) := f⁻¹ * τ * f with hσ_def
  have hσG : σ ∈ G := by
    have : σ = (g : Equiv.Perm (ZMod (2 * p)))⁻¹ * (e⁻¹ * τ * e) * g := by
      rw [hσ_def, hf]; group
    rw [this]
    exact G.mul_mem (G.mul_mem (G.inv_mem g.2) (hconjmem 1)) g.2
  have hfσ : ∀ y, f (σ y) = f y + 1 := by
    intro y
    simp [σ, τ, Equiv.Perm.mul_apply]
  have hσd : ∀ x, σ (x + d) = σ x + d := by
    intro x
    apply f.injective
    rw [hfσ, hd, hd, hfσ]
    ring
  have hd0 : d ≠ 0 := by
    intro h0
    have := hd 0
    rw [h0, add_zero] at this
    exact two_ne_zero_twice hp2 (add_eq_left.mp this.symm)
  have hdpar : par d = 0 := by
    rw [hd_def, map_zsmul, par_two, zsmul_zero]
  obtain ⟨m, hm⟩ := exists_nsmul_eq hp2 hdpar hd0 par_two
  have hσ2 : ∀ x, σ (x + 2) = σ x + 2 := by
    intro x
    rw [hm]
    exact step_nsmul σ d hσd m x
  -- remove the transposition of `σ`
  set δ : Equiv.Perm (ZMod (2 * p)) := Equiv.addRight (-(σ 0)) * σ with hδ_def
  have hδ : ∀ x, δ x = σ x - σ 0 := by
    intro x; simp [δ, sub_eq_add_neg]
  have hδG : δ ∈ G := G.mul_mem (hS _) hσG
  have hδ2 : ∀ x, δ (x + 2) = δ x + 2 := by
    intro x; rw [hδ, hδ, hσ2]; ring
  have h0 : δ 0 = 0 := by rw [hδ, sub_self]
  have hδev : ∀ x, par x = 0 → δ x = x := by
    intro x hx
    obtain ⟨m, rfl⟩ := exists_nsmul_two hp2 hx
    have := step_nsmul δ 2 hδ2 m 0
    rwa [zero_add, h0, zero_add] at this
  have hpar1 : par (1 : ZMod (2 * p)) = 1 := map_one _
  have hδ1 : par (δ 1) = 1 := by
    rcases par_eq_zero_or_one (δ 1) with h | h
    · exfalso
      have h1 := δ.injective (hδev _ h)
      rw [h1, hpar1] at h
      exact one_ne_zero h
    · exact h
  have hd1par : par (δ 1 - 1) = 0 := by rw [map_sub, hδ1, hpar1, sub_self]
  have hδodd : ∀ x, par x = 1 → δ x = x + (δ 1 - 1) := by
    intro x hx
    have hx' : par (x - 1) = 0 := by rw [map_sub, hx, hpar1, sub_self]
    obtain ⟨m, hm⟩ := exists_nsmul_two hp2 hx'
    have := step_nsmul δ 2 hδ2 m 1
    rw [← hm, add_sub_cancel] at this
    rw [this]; ring
  by_cases hd1 : δ 1 - 1 = 0
  · have hδid : ∀ x, δ x = x := by
      intro x
      rcases par_eq_zero_or_one x with h | h
      · exact hδev x h
      · rw [hδodd x h, hd1, add_zero]
    have hσx : ∀ x, σ x = x + σ 0 := by
      intro x
      have := hδid x
      rw [hδ] at this
      linear_combination this
    have hstep : ∀ x, f (x + σ 0) = f x + 1 := by
      intro x; rw [← hσx, hfσ]
    exact affine_of_step f (σ 0) hstep
  · exfalso
    have hpar_odd : ∀ x, par x = 1 → par (δ x) = 1 := by
      intro x hx; rw [hδodd x hx, map_add, hx, hd1par, add_zero]
    have hev_k : ∀ k : ℕ, ∀ x, par x = 0 → (δ ^ k) x = x := by
      intro k
      induction k with
      | zero => intro x _; rfl
      | succ k ih =>
        intro x hx
        rw [pow_succ, Equiv.Perm.mul_apply, hδev x hx, ih x hx]
    have hodd_k : ∀ k : ℕ, ∀ x, par x = 1 → (δ ^ k) x = x + k • (δ 1 - 1) := by
      intro k
      induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        rw [pow_succ, Equiv.Perm.mul_apply, ih _ (hpar_odd x hx), hδodd x hx, succ_nsmul]
        ring
    have hδp : δ ^ p = 1 := by
      refine Equiv.ext fun x => ?_
      rw [Equiv.Perm.one_apply]
      rcases par_eq_zero_or_one x with h | h
      · exact hev_k p x h
      · rw [hodd_k p x h, (p_nsmul_eq_zero_iff hp2 _).mpr hd1par, add_zero]
    have hδne : δ ≠ 1 := by
      intro h; apply hd1; rw [h, Equiv.Perm.one_apply, sub_self]
    have hord : orderOf δ = p := orderOf_eq_prime hδp hδne
    let δ' : MulAction.stabilizer G (0 : ZMod (2 * p)) :=
      ⟨⟨δ, hδG⟩, by rw [MulAction.mem_stabilizer_iff]; exact h0⟩
    have hord' : orderOf δ' = p := by
      rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, hord]
    have hdvd := orderOf_dvd_natCard δ'
    rw [hord'] at hdvd
    exact hst hdvd

end Sylow

/-! ### Blocks and differences -/

section Rigid

variable {n : ℕ}

/-- The block of a chord at `x`: the notes `x - a`. -/
def blk (A : Finset (ZMod n)) (x : ZMod n) : Finset (ZMod n) := A.image (x - ·)

theorem mem_blk {A : Finset (ZMod n)} {x y : ZMod n} : y ∈ blk A x ↔ x - y ∈ A := by
  simp only [blk, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; rwa [sub_sub_cancel]
  · intro h; exact ⟨x - y, h, sub_sub_cancel x y⟩

theorem card_blk (A : Finset (ZMod n)) (x : ZMod n) : (blk A x).card = A.card :=
  card_image_of_injective _ sub_right_injective

/-- The differences of two notes of a chord. -/
def diffs (A : Finset (ZMod n)) : Set (ZMod n) := {d | ∃ a ∈ A, ∃ a' ∈ A, a - a' = d}

/-- The subgroup the differences of a chord generate. -/
def span (A : Finset (ZMod n)) : AddSubgroup (ZMod n) := AddSubgroup.closure (diffs A)

variable [NeZero n]

theorem keep_blk {A : Finset (ZMod n)} {g : Equiv.Perm (ZMod n)} (hg : g ∈ keepGroup (blocks A))
    (x : ZMod n) : ∃ x', act g (blk A x) = blk A x' := by
  have hmem : act g (blk A x) ∈ permImg g (blocks A) :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))
  rw [mem_keepGroup.mp hg] at hmem
  obtain ⟨x', -, hx'⟩ := mem_image.mp hmem
  exact ⟨x', hx'.symm⟩

/-- The blocks through `y`. -/
def thru (A : Finset (ZMod n)) (y : ZMod n) : Finset (Finset (ZMod n)) :=
  A.image fun c => blk A (y + c)

omit [NeZero n] in
theorem blk_mem_thru {A : Finset (ZMod n)} {x y : ZMod n} (h : y ∈ blk A x) :
    blk A x ∈ thru A y :=
  mem_image.mpr ⟨x - y, mem_blk.mp h, by rw [add_sub_cancel]⟩

omit [NeZero n] in
theorem mem_of_mem_thru {A : Finset (ZMod n)} {y : ZMod n} {s : Finset (ZMod n)}
    (hs : s ∈ thru A y) : ∃ x, s = blk A x ∧ y ∈ s := by
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
  exact ⟨y + c, rfl, mem_blk.mpr (by rwa [add_sub_cancel_left])⟩

theorem act_mem_thru {A : Finset (ZMod n)} {g : Equiv.Perm (ZMod n)}
    (hg : g ∈ keepGroup (blocks A)) {y : ZMod n} (hy : g y = y) {s : Finset (ZMod n)}
    (hs : s ∈ thru A y) : act g s ∈ thru A y := by
  obtain ⟨x, rfl, hys⟩ := mem_of_mem_thru hs
  obtain ⟨x', hx'⟩ := keep_blk hg x
  have : y ∈ act g (blk A x) := by
    rw [mem_act, (Equiv.symm_apply_eq g).mpr hy.symm]; exact hys
  rw [hx'] at this ⊢
  exact blk_mem_thru this

omit [NeZero n] in
theorem act_one (s : Finset (ZMod n)) : act 1 s = s := by
  ext; simp [act]; rfl

/-- The iterates of a point a map moves are moved too. -/
theorem _root_.Function.iterate_apply_ne {α : Type*} {f : α → α} (hf : Function.Injective f) {x : α}
    (hx : f x ≠ x)
    (i : ℕ) : f (f^[i] x) ≠ f^[i] x := by
  rw [← Function.iterate_succ_apply' f i x, Function.iterate_succ_apply]
  exact fun h => hx (hf.iterate i h)

/-- **On fewer than `p` notes, a bijection of order `p` that keeps the blocks of a chord whose
differences generate everything and fixes a note is the identity.** -/
theorem eq_one_of_card_lt {p : ℕ} [Fact p.Prime] {A : Finset (ZMod n)}
    {g : Equiv.Perm (ZMod n)} (hg : g ∈ keepGroup (blocks A)) (hgp : g ^ p = 1)
    (hA : A.card < p) (hspan : span A = ⊤) {y₀ : ZMod n} (hy₀ : g y₀ = y₀) : g = 1 := by
  have hit : ∀ x, (⇑g)^[p] x = x := fun x => by rw [perm_iterate, hgp]; rfl
  have hitA : ∀ s, (act g)^[p] s = s := fun s => by rw [act_iterate, hgp, act_one]
  have key : ∀ y, g y = y → ∀ a ∈ A, ∀ a' ∈ A, g (y + (a - a')) = y + (a - a') := by
    intro y hy a ha a' ha'
    have hb := Function.isFixedPt_of_card_lt (act g) hitA (thru A y)
      (fun s hs => act_mem_thru hg hy hs)
      (card_image_le.trans_lt hA) (mem_image_of_mem _ ha)
    have hbinv : ∀ z ∈ blk A (y + a), g z ∈ blk A (y + a) := by
      intro z hz
      rw [← hb, mem_act, Equiv.symm_apply_apply]; exact hz
    refine Function.isFixedPt_of_card_lt g hit _ hbinv (by rw [card_blk]; exact hA) ?_
    rw [mem_blk]; convert ha' using 1; ring
  have hD : ∀ d ∈ span A, ∀ y, g y = y → g (y + d) = y + d := by
    intro d hd
    refine AddSubgroup.closure_induction'' ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨a, ha, a', ha', rfl⟩ y hy
      exact key y hy a ha a' ha'
    · rintro _ ⟨a, ha, a', ha', rfl⟩ y hy
      rw [neg_sub]; exact key y hy a' ha' a ha
    · intro y hy; rwa [add_zero]
    · intro d d' _ _ ih ih' y hy
      rw [← add_assoc]; exact ih' _ (ih y hy)
  refine Equiv.ext fun x => ?_
  have := hD (x - y₀) (hspan ▸ AddSubgroup.mem_top _) y₀ hy₀
  rwa [add_sub_cancel] at this

end Rigid

/-! ### A chord of `p` notes on `2 p` notes -/

section Equal

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- A point of period `p` reaches every point of a set of at most `p` points it cannot leave. -/
theorem _root_.Function.exists_iterate_eq_of_minimalPeriod_eq {α : Type*} [DecidableEq α]
    (f : α → α) (X : Finset α) (x : α)
    (hX : ∀ i, f^[i] x ∈ X) (hper : Function.minimalPeriod f x = p) (hcard : X.card ≤ p)
    {w : α} (hw : w ∈ X) : ∃ i, f^[i] x = w := by
  have hinj : Set.InjOn (fun i => f^[i] x) (range p : Set ℕ) := by
    intro i hi j hj hij
    have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
    rw [hper] at this
    exact this (by simpa using hi) (by simpa using hj) hij
  have hO : (range p).image (fun i => f^[i] x) = X := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hy; exact hX i
    · rw [card_image_of_injOn hinj, card_range]; exact hcard
  rw [← hO] at hw
  obtain ⟨i, -, hi⟩ := mem_image.mp hw
  exact ⟨i, hi⟩

theorem _root_.Function.minimalPeriod_eq_prime_of_ne {α : Type*} (f : α → α) (hf : ∀ x, f^[p] x = x)
    {x : α}
    (hx : f x ≠ x) : Function.minimalPeriod f x = p :=
  (Function.minimalPeriod_eq_one_or_eq_of_iterate_prime f hf x).resolve_left
    fun h => hx (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)

omit hp in
theorem _root_.Function.iterate_mem_of_forall_mem {α : Type*} {f : α → α} {X : Finset α}
    (hX : ∀ y ∈ X, f y ∈ X) {x : α}
    (hx : x ∈ X) (i : ℕ) : f^[i] x ∈ X := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact hX _ ih

/-- **On `2 p` notes, no bijection of order `p` fixing a note keeps the blocks of a chord of `p`
notes with no period.** Its fixed notes number `p`; a block it keeps would be its fixed notes, so
it keeps none of the `p` blocks through a fixed note; then two fixed notes never differ by a
difference of the chord, which leaves room for at most `2` fixed notes. -/
theorem false_of_card_eq (hp2 : p ≠ 2) {A : Finset (ZMod (2 * p))}
    {g : Equiv.Perm (ZMod (2 * p))} (hg : g ∈ keepGroup (blocks A)) (hgp : g ^ p = 1)
    (hg1 : g ≠ 1) (h0 : g 0 = 0) (hA : A.card = p)
    (hper : ∀ d, A.image (· + d) = A → d = 0) : False := by
  have hit : ∀ x, (⇑g)^[p] x = x := fun x => by rw [perm_iterate, hgp]; rfl
  have hitA : ∀ s, (act g)^[p] s = s := fun s => by rw [act_iterate, hgp, act_one]
  have hactinj : Function.Injective (act g) := fun s t h => by
    simpa [act] using h
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  -- no period
  have hcardimg : ∀ k : ZMod (2 * p), (A.image (· + k)).card = A.card := fun k =>
    card_image_of_injective _ (add_left_injective k)
  have hshift : ∀ c c', A.image (· + c) = A.image (· + c') → c = c' := by
    intro c c' h
    have hsub : A.image (· + (c - c')) ⊆ A := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      have : a + c ∈ A.image (· + c') := h ▸ mem_image_of_mem _ ha
      obtain ⟨a', ha', he⟩ := mem_image.mp this
      convert ha' using 1
      linear_combination -he
    exact sub_eq_zero.mp (hper _ (eq_of_subset_of_card_le hsub (by rw [hcardimg])))
  have hblkinj : Function.Injective (blk A) := by
    intro x x' h
    have hsub : A.image (· + (x' - x)) ⊆ A := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      have : x - a ∈ blk A x' := h ▸ mem_blk.mpr (by rwa [sub_sub_cancel])
      rw [mem_blk] at this
      convert this using 1; ring
    exact (sub_eq_zero.mp (hper _ (eq_of_subset_of_card_le hsub (by rw [hcardimg])))).symm
  -- the fixed notes
  set F := univ.filter fun x => g x = x with hF
  have hFle : F.card ≤ p := by
    obtain ⟨z, hz⟩ : ∃ z, g z ≠ z := by
      by_contra h; push Not at h; exact hg1 (Equiv.ext h)
    set X := univ.filter fun x => ¬ g x = x
    have hX : p ≤ X.card := Function.card_le_of_minimalPeriod_eq g X z
      (fun i => by
        simp only [X, mem_filter, mem_univ, true_and]
        exact Function.iterate_apply_ne g.injective hz i)
      (Function.minimalPeriod_eq_prime_of_ne g hit hz)
    have hsum : F.card + X.card = 2 * p := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (2 * p))))
        (fun x => g x = x)
      rw [card_univ, ZMod.card] at this
      exact this
    omega
  have hFge : p ≤ F.card := by
    have hmod := Equiv.Perm.card_compl_supportFinset_modEq (p := p) (n := 1) (σ := g)
      (by rw [pow_one, hgp])
    have hsupp : g.supportFinsetᶜ = F := by
      ext x; simp [F, Equiv.Perm.mem_supportFinset_iff]
    rw [hsupp, ZMod.card] at hmod
    have hdvd : p ∣ F.card := by
      have h := hmod
      unfold Nat.ModEq at h
      rw [Nat.mul_mod_left] at h
      exact Nat.dvd_of_mod_eq_zero h
    have hpos : 0 < F.card := card_pos.mpr ⟨0, by simp [F, h0]⟩
    exact Nat.le_of_dvd hpos hdvd
  -- the blocks through a fixed note
  have hthru_card : ∀ y, (thru A y).card = p := by
    intro y
    rw [thru, card_image_of_injective _ (fun c c' h => add_right_injective y (hblkinj h)), hA]
  have hfixF : ∀ y, g y = y → ∀ s ∈ thru A y, act g s = s → s = F := by
    intro y hy s hs hfix
    obtain ⟨x, rfl, hys⟩ := mem_of_mem_thru hs
    have hinv : ∀ w ∈ blk A x, g w ∈ blk A x := fun w hw => by
      rw [← hfix, mem_act, Equiv.symm_apply_apply]; exact hw
    have hsub : blk A x ⊆ F := by
      intro z hz
      simp only [F, mem_filter, mem_univ, true_and]
      by_contra hzF
      have hle := Function.card_le_of_minimalPeriod_eq g ((blk A x).erase y) z
        (fun i => mem_erase.mpr ⟨fun h => Function.iterate_apply_ne g.injective hzF i 
          (by rw [h]; exact hy),
          Function.iterate_mem_of_forall_mem hinv hz i⟩)
        (Function.minimalPeriod_eq_prime_of_ne g hit hzF)
      rw [card_erase_of_mem hys, card_blk, hA] at hle
      omega
    exact eq_of_subset_of_card_le hsub (by rw [card_blk, hA]; exact hFle)
  have hnofix : ∀ y, g y = y → ∀ s ∈ thru A y, act g s ≠ s := by
    intro y hy s hs hfix
    have hsF := hfixF y hy s hs hfix
    obtain ⟨b, hb, hbF⟩ := exists_mem_ne (s := thru A y) (by rw [hthru_card]; omega) F
    have hbmov : act g b ≠ b := fun h => hbF (hfixF y hy b hb h)
    have hFfix : act g F = F := hsF ▸ hfix
    have hle := Function.card_le_of_minimalPeriod_eq (act g) ((thru A y).erase F) b
      (fun i => mem_erase.mpr ⟨fun h => Function.iterate_apply_ne hactinj hbmov i 
        (by rw [h]; exact hFfix),
        Function.iterate_mem_of_forall_mem (fun t ht => act_mem_thru hg hy ht) hb i⟩)
      (Function.minimalPeriod_eq_prime_of_ne (act g) hitA hbmov)
    rw [card_erase_of_mem (hsF ▸ hs), hthru_card] at hle
    omega
  -- two fixed notes never differ by a difference of the chord
  have hdiff : ∀ y z, g y = y → g z = z → ∀ a ∈ A, ∀ a' ∈ A, z = y + (a - a') → z = y := by
    intro y z hy hz a ha a' ha' hzy
    have hb : blk A (y + a) ∈ thru A y := mem_image_of_mem _ ha
    have hzb : z ∈ blk A (y + a) := mem_blk.mpr (by rw [hzy]; convert ha' using 1; ring)
    have hbmov := hnofix y hy _ hb
    have hall : ∀ s ∈ thru A y, z ∈ s := by
      intro s hs
      obtain ⟨i, hi⟩ := Function.exists_iterate_eq_of_minimalPeriod_eq (act g) (thru A y)
        (blk A (y + a))
        (fun i => Function.iterate_mem_of_forall_mem (fun t ht => act_mem_thru hg hy ht) hb i)
        (Function.minimalPeriod_eq_prime_of_ne (act g) hitA hbmov) (by rw [hthru_card]) hs
      rw [← hi, act_iterate, mem_act]
      have : (g ^ i).symm z = z := by
        rw [Equiv.symm_apply_eq, ← perm_iterate]; exact (Function.iterate_fixed hz i).symm
      rw [this]; exact hzb
    have hsub : thru A y ⊆ thru A z := by
      intro s hs
      obtain ⟨x, rfl, -⟩ := mem_of_mem_thru hs
      exact blk_mem_thru (hall _ hs)
    have heq := eq_of_subset_of_card_le hsub (by rw [hthru_card, hthru_card])
    have h1 : thru A y = (A.image (y + ·)).image (blk A) := by rw [thru, image_image]; rfl
    have h2 : thru A z = (A.image (z + ·)).image (blk A) := by rw [thru, image_image]; rfl
    rw [h1, h2] at heq
    have himg := image_injective hblkinj heq
    exact (hshift y z (by simpa [add_comm] using himg)).symm
  -- so the sums of a fixed note and a note of the chord are all distinct
  have hinj : Set.InjOn (fun q : ZMod (2 * p) × ZMod (2 * p) => q.1 + q.2)
      ((F ×ˢ A : Finset _) : Set (ZMod (2 * p) × ZMod (2 * p))) := by
    rintro ⟨f, a⟩ hq ⟨f', a'⟩ hq' h
    simp only [coe_product, Set.mem_prod, mem_coe, F, mem_filter, mem_univ, true_and] at hq hq'
    simp only at h
    have hff : f' = f := hdiff f f' hq.1 hq'.1 a hq.2 a' hq'.2 (by linear_combination -h)
    subst hff
    simp only [Prod.mk.injEq, true_and]
    exact add_left_cancel h
  have hle := card_le_univ ((F ×ˢ A).image fun q : ZMod (2 * p) × ZMod (2 * p) => q.1 + q.2)
  rw [card_image_of_injOn hinj, card_product, hA, ZMod.card] at hle
  have h3 : p * p ≤ 2 * p := le_trans (Nat.mul_le_mul_right p hFge) hle
  have := Nat.le_of_mul_le_mul_right h3 hp.out.pos
  omega

end Equal

/-! ### The differences of two chords with isomorphic webs -/

section Span

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- A bijection that carries the differences of `A` between two notes to differences of `B`
carries the cosets of the subgroup the differences of `A` generate into cosets of the one for
`B`. -/
theorem span_map {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ x y, (∃ a ∈ A, ∃ a' ∈ A, a - a' = y - x) → ∃ b ∈ B, ∃ b' ∈ B, b - b' = e y - e x)
    {d : ZMod n} (hd : d ∈ span A) (x : ZMod n) : e (x + d) - e x ∈ span B := by
  have hgen : ∀ d ∈ diffs A, ∀ x, e (x + d) - e x ∈ span B := by
    rintro _ ⟨a, ha, a', ha', rfl⟩ x
    obtain ⟨b, hb, b', hb', hbb⟩ := h x (x + (a - a')) ⟨a, ha, a', ha', by ring⟩
    exact AddSubgroup.subset_closure ⟨b, hb, b', hb', hbb⟩
  refine AddSubgroup.closure_induction'' (p := fun d _ => ∀ x, e (x + d) - e x ∈ span B)
    (fun d hd x => hgen d hd x) ?_ ?_ ?_ hd x
  · rintro _ ⟨a, ha, a', ha', rfl⟩ x
    rw [neg_sub]; exact hgen _ ⟨a', ha', a, ha, rfl⟩ x
  · intro x; rw [add_zero, sub_self]; exact zero_mem _
  · intro d d' _ _ ih ih' x
    have := add_mem (ih' (x + d)) (ih x)
    rwa [sub_add_sub_cancel, add_assoc] at this

theorem card_span_le {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ x y, (∃ a ∈ A, ∃ a' ∈ A, a - a' = y - x) → ∃ b ∈ B, ∃ b' ∈ B, b - b' = e y - e x) :
    Nat.card (span A) ≤ Nat.card (span B) := by
  refine Nat.card_le_card_of_injective
    (fun d : span A => (⟨e (0 + d) - e 0, span_map e h d.2 0⟩ : span B)) ?_
  intro d d' hdd
  have := congrArg Subtype.val hdd
  simp only [zero_add, sub_left_inj] at this
  exact Subtype.ext (e.injective this)

/-- **Two chords with isomorphic webs have differences generating subgroups of one size.** -/
theorem NerveIso.card_span {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (he : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) :
    Nat.card (span A) = Nat.card (span B) := by
  refine le_antisymm (card_span_le e fun x y => (NerveIso.sub_mem_iff e he x y).mp)
    (card_span_le e.symm fun x y hxy => ?_)
  have := (NerveIso.sub_mem_iff e he (e.symm x) (e.symm y)).mpr (by simpa using hxy)
  exact this

omit [NeZero n] in
theorem nsmul_card_span (A : Finset (ZMod n)) {d : ZMod n} (hd : d ∈ span A) :
    Nat.card (span A) • d = 0 := by
  have h := card_nsmul_eq_zero' (x := (⟨d, hd⟩ : span A))
  exact congrArg Subtype.val h

end Span

/-! ### Chords on `2 p` notes by the size of their differences -/

section Cases

variable {p : ℕ} [hp : Fact p.Prime]

theorem card_span_cases (A : Finset (ZMod (2 * p))) :
    Nat.card (span A) = 1 ∨ Nat.card (span A) = 2 ∨ Nat.card (span A) = p ∨
      Nat.card (span A) = 2 * p := by
  have hdvd := AddSubgroup.card_addSubgroup_dvd_card (span A)
  rw [Nat.card_zmod] at hdvd
  obtain ⟨c₁, c₂, h₁, h₂, hc⟩ := Nat.dvd_mul.mp hdvd
  rw [← hc]
  rcases (Nat.dvd_prime Nat.prime_two).mp h₁ with rfl | rfl <;>
    rcases (Nat.dvd_prime hp.out).mp h₂ with rfl | rfl <;> simp

theorem two_nsmul_eq_zero_iff (hp2 : p ≠ 2) (z : ZMod (2 * p)) :
    2 • z = 0 ↔ z = 0 ∨ z = p := by
  constructor
  · intro h
    have hr : red z = 0 := by
      have := congrArg red h
      rw [map_nsmul, map_zero, nsmul_eq_mul, Nat.cast_ofNat] at this
      exact (mul_eq_zero.mp this).resolve_left (two_ne_zero_p hp2)
    rcases par_eq_zero_or_one z with h1 | h1
    · left; exact eq_of_par_red hp2 (by rw [h1, map_zero]) (by rw [hr, map_zero])
    · right; exact eq_of_par_red hp2 (by rw [h1, par_p hp2]) (by rw [hr, red_p])
  · rintro (rfl | rfl)
    · simp
    · rw [nsmul_eq_mul, Nat.cast_ofNat]; exact (mul_comm _ _).trans natCast_mul_two_eq_zero

/-- **A chord of an odd number of notes on `2 p` notes whose differences generate everything has
no period.** A period `d` would give, through `2 d`, a period among the even notes (and then the
chord would lie in one class of notes modulo `2`), unless `d = p`, which pairs the notes of the
chord. -/
theorem period_eq_zero (hp2 : p ≠ 2) {A : Finset (ZMod (2 * p))} (hspan : span A = ⊤)
    (hodd : A.card % 2 = 1) (d : ZMod (2 * p)) (hd : A.image (· + d) = A) : d = 0 := by
  have hmem : ∀ m : ℕ, ∀ x ∈ A, x + m • d ∈ A := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      rw [succ_nsmul, ← add_assoc, ← hd]
      exact mem_image_of_mem _ (ih x hx)
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := card_pos.mp (by omega)
  -- a period among the even notes puts the chord in one class modulo `2`
  have heven : ∀ c : ZMod (2 * p), par c = 0 → c ≠ 0 → (∀ x ∈ A, x + c ∈ A) → False := by
    intro c hc hc0 hcA
    have hcm : ∀ m : ℕ, ∀ x ∈ A, x + m • c ∈ A := by
      intro m
      induction m with
      | zero => intro x hx; simpa using hx
      | succ m ih =>
        intro x hx
        rw [succ_nsmul, ← add_assoc]
        exact hcA _ (ih x hx)
    have hcov : ∀ a ∈ A, ∀ y, par (y - a) = 0 → y ∈ A := by
      intro a ha y hy
      obtain ⟨m, hm⟩ := exists_nsmul_eq hp2 hc hc0 hy
      rw [show y = a + m • c by rw [← hm]; ring]
      exact hcm m a ha
    by_cases hall : ∀ x ∈ A, par (x - a₀) = 0
    · have hle : span A ≤ (par : ZMod (2 * p) →+* ZMod 2).toAddMonoidHom.ker := by
        rw [span, AddSubgroup.closure_le]
        rintro _ ⟨a, ha, a', ha', rfl⟩
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass, show a - a' = (a - a₀) - (a' - a₀) by ring, map_sub,
          hall a ha, hall a' ha', sub_self]
      have h1 := hle (hspan ▸ AddSubgroup.mem_top (1 : ZMod (2 * p)))
      rw [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
        map_one] at h1
      exact one_ne_zero h1
    · push Not at hall
      obtain ⟨x, hx, hxpar⟩ := hall
      have hx1 : par (x - a₀) = 1 := (par_eq_zero_or_one _).resolve_left hxpar
      have huniv : A = univ := eq_univ_of_forall fun y => by
        rcases par_eq_zero_or_one (y - a₀) with h | h
        · exact hcov a₀ ha₀ y h
        · refine hcov x hx y ?_
          rw [show y - x = (y - a₀) - (x - a₀) by ring, map_sub, h, hx1, sub_self]
      rw [huniv, card_univ, ZMod.card] at hodd
      omega
  by_contra hd0
  rcases par_eq_zero_or_one d with h | h
  · exact heven d h hd0 fun x hx => by simpa using hmem 1 x hx
  · by_cases h2 : 2 • d = 0
    · rcases (two_nsmul_eq_zero_iff hp2 d).mp h2 with h3 | h3
      · exact hd0 h3
      -- `d = p` pairs the notes of the chord
      subst h3
      have hpp : (p : ZMod (2 * p)) + p = 0 := by
        rw [← two_mul]; exact (mul_comm _ _).trans natCast_mul_two_eq_zero
      have hp0 : (p : ZMod (2 * p)) ≠ 0 := fun h => by
        have := par_p (p := p) hp2; rw [h, map_zero] at this; exact zero_ne_one this
      let σ : Equiv.Perm A :=
        { toFun := fun x => ⟨x + p, by simpa using hmem 1 x x.2⟩
          invFun := fun x => ⟨x + p, by simpa using hmem 1 x x.2⟩
          left_inv := fun x => Subtype.ext (by simp [add_assoc, hpp])
          right_inv := fun x => Subtype.ext (by simp [add_assoc, hpp]) }
      have hσ2 : σ ^ 2 ^ 1 = 1 := by
        ext x; simp [σ, sq, add_assoc, hpp]
      have hmod := Equiv.Perm.card_compl_supportFinset_modEq (p := 2) hσ2
      have hsupp : σ.supportFinsetᶜ = ∅ := by
        ext x
        simp only [mem_compl, Equiv.Perm.mem_supportFinset_iff, ne_eq, not_not, notMem_empty, iff_false]
        intro hx
        have := congrArg Subtype.val hx
        simp only [σ, Equiv.coe_fn_mk] at this
        exact hp0 (add_eq_left.mp this)
      rw [hsupp, card_empty, Fintype.card_coe] at hmod
      have := hmod.symm
      unfold Nat.ModEq at this
      omega
    · exact heven (2 • d) (by rw [map_nsmul, h]; rfl) h2 fun x hx => hmem 2 x hx

end Cases

/-! ### Chords among the even notes: the prime case -/

section Even

variable {p : ℕ} [hp : Fact p.Prime]

/-- The note `2 j` of `ZMod (2 p)`, for `j` in `ZMod p`. -/
def dbl (j : ZMod p) : ZMod (2 * p) := 2 * (j.val : ZMod (2 * p))

/-- Half the residue modulo `p` of a note of `ZMod (2 p)`. -/
def half (x : ZMod (2 * p)) : ZMod p := (2 : ZMod p)⁻¹ * red x

omit hp in
theorem par_dbl (j : ZMod p) : par (dbl j) = 0 := by
  rw [dbl, map_mul, par_two, zero_mul]

theorem red_dbl (j : ZMod p) : red (dbl j) = 2 * j := by
  rw [dbl, map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val]

theorem half_dbl (hp2 : p ≠ 2) (j : ZMod p) : half (dbl j) = j := by
  rw [half, red_dbl, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero_p hp2), one_mul]

theorem dbl_half (hp2 : p ≠ 2) {x : ZMod (2 * p)} (hx : par x = 0) : dbl (half x) = x :=
  eq_of_par_red hp2 (by rw [par_dbl, hx])
    (by rw [red_dbl, half, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero_p hp2), one_mul])

theorem dbl_sub (hp2 : p ≠ 2) (i j : ZMod p) : dbl (i - j) = dbl i - dbl j :=
  eq_of_par_red hp2 (by rw [map_sub, par_dbl, par_dbl, par_dbl, sub_self])
    (by rw [map_sub, red_dbl, red_dbl, red_dbl]; ring)

theorem half_sub (x y : ZMod (2 * p)) : half (x - y) = half x - half y := by
  rw [half, half, half, map_sub]; ring

/-- A note of `ZMod (2 p)` that is odd and has residue `j` modulo `p`. -/
def oddLift (j : ZMod p) : ZMod (2 * p) := (j.val : ZMod (2 * p)) * (1 - p) + p

theorem par_oddLift (hp2 : p ≠ 2) (j : ZMod p) : par (oddLift j) = 1 := by
  rw [oddLift, map_add, map_mul, map_sub, map_one, par_p hp2, sub_self, mul_zero, zero_add]

theorem red_oddLift (j : ZMod p) : red (oddLift j) = j := by
  rw [oddLift, map_add, map_mul, map_sub, map_one, red_p, sub_zero, mul_one, add_zero,
    map_natCast, ZMod.natCast_zmod_val]

theorem act_addRight_blk {n : ℕ} (B : Finset (ZMod n)) (c y : ZMod n) :
    act (Equiv.addRight c) (blk B y) = blk B (y + c) := by
  ext z
  rw [mem_act, mem_blk, mem_blk, Equiv.addRight_symm, Equiv.coe_addRight]
  ring_nf

/-- **Two chords of at least two notes inside the even notes of `ZMod (2 p)`, both holding `0`,
with isomorphic webs, are affine images of each other.** Halving carries them to `ZMod p`, where
`isBCI_prime` applies. -/
theorem affineEquiv_of_even (hp2 : p ≠ 2) {A B : Finset (ZMod (2 * p))} (hAB : A.card = B.card)
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B) (hAev : ∀ x ∈ A, par x = 0) (hBev : ∀ x ∈ B, par x = 0)
    (h2 : 2 ≤ A.card) (h : NerveIso A B) : AffineEquiv A B := by
  obtain ⟨e, he⟩ := h
  -- the bijection, moved so that it fixes `0`
  set e₁ : Equiv.Perm (ZMod (2 * p)) := Equiv.addRight (-(e 0)) * e with he₁
  have he₁x : ∀ x, e₁ x = e x - e 0 := fun x => by simp [e₁, sub_eq_add_neg]
  have hblk : ∀ x, ∃ y, act e₁ (blk A x) = blk B y := by
    intro x
    obtain ⟨y, hy⟩ := blocks_of_nerveIso hAB e he x
    refine ⟨y + -(e 0), ?_⟩
    rw [he₁, show act (Equiv.addRight (-(e 0)) * e) (blk A x) =
      act (Equiv.addRight (-(e 0))) (act e (blk A x)) by simp [act, map_map]; rfl]
    rw [show act e (blk A x) = blk B y from hy, act_addRight_blk]
  have hblk' : ∀ y, ∃ x, act e₁ (blk A x) = blk B y := by
    intro y
    obtain ⟨x, hx⟩ := blocks_of_nerveIso_symm hAB e he (y + e 0)
    refine ⟨x, ?_⟩
    rw [he₁, show act (Equiv.addRight (-(e 0)) * e) (blk A x) =
      act (Equiv.addRight (-(e 0))) (act e (blk A x)) by simp [act, map_map]; rfl]
    rw [show act e (blk A x) = blk B (y + e 0) from hx, act_addRight_blk, add_neg_cancel_right]
  -- even notes go to even notes, both ways
  have hspan_even : ∀ (C : Finset (ZMod (2 * p))), (∀ x ∈ C, par x = 0) →
      ∀ d ∈ span C, par d = 0 := by
    intro C hC d hd
    have hle : span C ≤ (par : ZMod (2 * p) →+* ZMod 2).toAddMonoidHom.ker := by
      rw [span, AddSubgroup.closure_le]
      rintro _ ⟨a, ha, a', ha', rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, map_sub, hC a ha, hC a' ha', sub_self]
    have := hle hd
    rwa [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at this
  have heven_span : ∀ (C : Finset (ZMod (2 * p))), 0 ∈ C → (∀ x ∈ C, par x = 0) →
      2 ≤ C.card → ∀ x, par x = 0 → x ∈ span C := by
    intro C hC0 hC hC2 x hx
    obtain ⟨a, ha, ha0⟩ := exists_mem_ne (s := C) (by omega) 0
    obtain ⟨m, rfl⟩ := exists_nsmul_eq hp2 (hC a ha) ha0 hx
    have hmem : a ∈ span C := AddSubgroup.subset_closure ⟨a, ha, 0, hC0, sub_zero a⟩
    exact nsmul_mem hmem m
  have hsubA := fun x y => (NerveIso.sub_mem_iff e he x y).mp
  have hsubB : ∀ x y, (∃ b ∈ B, ∃ b' ∈ B, b - b' = y - x) →
      ∃ a ∈ A, ∃ a' ∈ A, a - a' = e.symm y - e.symm x := fun x y hxy =>
    (NerveIso.sub_mem_iff e he (e.symm x) (e.symm y)).mpr (by simpa using hxy)
  have hpar1 : ∀ x, par x = 0 → par (e₁ x) = 0 := by
    intro x hx
    have := span_map e hsubA (heven_span A hA0 hAev h2 x hx) 0
    rw [zero_add] at this
    rw [he₁x]
    exact hspan_even B hBev _ this
  have hpar1' : ∀ x, par (e₁ x) = 0 → par x = 0 := by
    intro x hx
    rw [he₁x] at hx
    have := span_map e.symm hsubB (heven_span B hB0 hBev (hAB ▸ h2) _ hx) (e 0)
    rw [add_sub_cancel, Equiv.symm_apply_apply, Equiv.symm_apply_apply, sub_zero] at this
    exact hspan_even A hAev _ this
  -- the halved bijection
  let e' : Equiv.Perm (ZMod p) :=
    { toFun := fun j => half (e₁ (dbl j))
      invFun := fun j => half (e₁.symm (dbl j))
      left_inv := fun j => by
        simp only
        rw [dbl_half hp2 (hpar1 _ (par_dbl j)), Equiv.symm_apply_apply, half_dbl hp2]
      right_inv := fun j => by
        simp only
        have hev : par (e₁.symm (dbl j)) = 0 :=
          hpar1' _ (by rw [Equiv.apply_symm_apply]; exact par_dbl j)
        rw [dbl_half hp2 hev, Equiv.apply_symm_apply, half_dbl hp2] }
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (ZMod p), A' = A.image half := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Finset (ZMod p), B' = B.image half := ⟨_, rfl⟩
  have hA : A = A'.image dbl := by
    rw [hA', image_image]
    conv_lhs => rw [← image_id (s := A)]
    exact (image_congr fun x hx => (dbl_half hp2 (hAev x hx)).symm)
  have hB : B = B'.image dbl := by
    rw [hB', image_image]
    conv_lhs => rw [← image_id (s := B)]
    exact (image_congr fun x hx => (dbl_half hp2 (hBev x hx)).symm)
  have hdblinj : Function.Injective (dbl : ZMod p → ZMod (2 * p)) := fun i j hij => by
    rw [← half_dbl hp2 i, hij, half_dbl hp2]
  have hcard : A'.card = B'.card := by
    have h1 := card_image_of_injective A' hdblinj
    have h2 := card_image_of_injective B' hdblinj
    rw [← hA] at h1; rw [← hB] at h2
    omega
  have key : ∀ x' y, act e₁ (blk A (dbl x')) = blk B y → act e' (blk A' x') = blk B' (half y) := by
    intro x' y hy
    have hl : act e' (blk A' x') = (act e₁ (blk A (dbl x'))).image half := by
      rw [hA']
      simp only [act, blk, map_eq_image, image_image]
      refine image_congr fun a ha => ?_
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, e']
      rw [dbl_sub hp2, dbl_half hp2 (hAev a ha)]
    rw [hl, hy]
    rw [hB']
    simp only [blk, image_image]
    refine image_congr fun b _ => ?_
    simp only [Function.comp_apply, half_sub]
  have hyev : ∀ x y, par x = 0 → act e₁ (blk A x) = blk B y → par y = 0 := by
    intro x y hx hxy
    have : y ∈ act e₁ (blk A x) := by rw [hxy, mem_blk, sub_self]; exact hB0
    rw [mem_act, mem_blk] at this
    have hev : par (e₁.symm y) = 0 := by
      rw [show e₁.symm y = x - (x - e₁.symm y) by ring, map_sub, hx, hAev _ this, sub_self]
    have := hpar1 _ hev
    rwa [Equiv.apply_symm_apply] at this
  have h1' : ∀ x', ∃ y', act e' (blk A' x') = blk B' y' := fun x' => by
    obtain ⟨y, hy⟩ := hblk (dbl x')
    exact ⟨_, key x' y hy⟩
  have h2' : ∀ y', ∃ x', act e' (blk A' x') = blk B' y' := fun y' => by
    obtain ⟨x, hx⟩ := hblk' (dbl y')
    have hxev : par x = 0 := by
      have : e₁ x ∈ act e₁ (blk A x) := by
        rw [mem_act, Equiv.symm_apply_apply, mem_blk, sub_self]; exact hA0
      rw [hx, mem_blk] at this
      refine hpar1' _ ?_
      rw [show e₁ x = dbl y' - (dbl y' - e₁ x) by ring, map_sub, par_dbl, hBev _ this, sub_self]
    refine ⟨half x, ?_⟩
    have := key (half x) (dbl y') (by rw [dbl_half hp2 hxev]; exact hx)
    rwa [half_dbl hp2] at this
  have hN : NerveIso A' B' := nerveIso_of_blocks e' h1' h2'
  obtain ⟨u, v, b, huv, himg⟩ := isBCI_prime A' B' hcard hN
  refine ⟨oddLift u, oddLift v, dbl b, ?_, ?_⟩
  · exact eq_of_par_red hp2
      (by rw [map_mul, par_oddLift hp2, par_oddLift hp2, map_one, one_mul])
      (by rw [map_mul, red_oddLift, red_oddLift, huv, map_one])
  · have hlin : ∀ x, oddLift u * dbl x + dbl b = dbl (u * x + b) := by
      intro x
      refine eq_of_par_red hp2 ?_ ?_
      · rw [map_add, map_mul, par_dbl, par_dbl, par_oddLift hp2, par_dbl]; ring
      · rw [map_add, map_mul, red_dbl, red_dbl, red_oddLift, red_dbl]; ring
    calc A.image (fun x => oddLift u * x + dbl b)
        = (A'.image dbl).image (fun x => oddLift u * x + dbl b) := by rw [← hA]
      _ = (A'.image (fun x => u * x + b)).image dbl := by
          rw [image_image, image_image]
          exact image_congr fun x _ => hlin x
      _ = B := by rw [himg, ← hB]

end Even

/-! ### The theorem -/

section Main

variable {p : ℕ} [hp : Fact p.Prime]

theorem affineEquiv_of_card_le_one {n : ℕ} {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h1 : A.card ≤ 1) : AffineEquiv A B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0
  · have hB0 : B.card = 0 := hAB ▸ h0
    rw [card_eq_zero.mp h0, card_eq_zero.mp hB0]
    exact AffineEquiv.refl _
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h0
    have hB1 : B.card = 1 := hAB ▸ h0
    obtain ⟨b, rfl⟩ := card_eq_one.mp hB1
    exact ⟨1, 1, b - a, mul_one 1, by simp⟩

/-- A chord whose differences are all `0` or `p`, with at least two notes, is `{a, a + p}`. -/
theorem eq_pair (hp2 : p ≠ 2) {A : Finset (ZMod (2 * p))}
    (h : ∀ d ∈ span A, 2 • d = 0) (h2 : 2 ≤ A.card) {a : ZMod (2 * p)} (ha : a ∈ A) :
    A = {a, a + p} := by
  have hsub : A ⊆ {a, a + p} := by
    intro x hx
    have := h (x - a) (AddSubgroup.subset_closure ⟨x, hx, a, ha, rfl⟩)
    rcases (two_nsmul_eq_zero_iff hp2 _).mp this with h' | h'
    · rw [sub_eq_zero] at h'; simp [h']
    · rw [sub_eq_iff_eq_add] at h'; simp [h', add_comm]
  exact eq_of_subset_of_card_le hsub ((card_insert_le _ _).trans (by simpa using h2))

/-- **A note clock of `2 p` notes, `p` an odd prime, is BCI.** -/
theorem isBCI_twicePrime (hp2 : p ≠ 2) : IsBCI (2 * p) := by
  have hsmall : ∀ A B : Finset (ZMod (2 * p)), A.card = B.card → A.card ≤ p → NerveIso A B →
      AffineEquiv A B := by
    intro A B hAB hAp h
    by_cases hA1 : A.card ≤ 1
    · exact affineEquiv_of_card_le_one hAB hA1
    push Not at hA1
    obtain ⟨e, he⟩ := h
    have hcs := NerveIso.card_span e he
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨b, hb⟩ : B.Nonempty := card_pos.mp (by omega)
    rcases card_span_cases A with hc | hc | hc | hc
    · -- all differences vanish: at most one note
      exfalso
      have : A.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        have := nsmul_card_span A (AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩)
        rwa [hc, one_nsmul, sub_eq_zero] at this
      omega
    · -- differences `0` or `p`: two pairs `{a, a + p}`
      have hA := eq_pair hp2 (fun d hd => by
        have := nsmul_card_span A hd; rwa [hc] at this) hA1 ha
      have hB := eq_pair hp2 (fun d hd => by
        have := nsmul_card_span B hd; rwa [← hcs, hc] at this) (hAB ▸ hA1) hb
      refine ⟨1, 1, b - a, mul_one 1, ?_⟩
      rw [hA, hB, image_insert, image_singleton]
      congr 1 <;> ring_nf
    · -- differences among the even notes: the prime case
      have hevA : ∀ d ∈ span A, par d = 0 := fun d hd =>
        (p_nsmul_eq_zero_iff hp2 d).mp (by have := nsmul_card_span A hd; rwa [hc] at this)
      have hevB : ∀ d ∈ span B, par d = 0 := fun d hd =>
        (p_nsmul_eq_zero_iff hp2 d).mp (by
          have := nsmul_card_span B hd; rwa [← hcs, hc] at this)
      have hA₀ : AffineEquiv A (A.image fun x => 1 * x + -a) := ⟨1, 1, -a, mul_one 1, rfl⟩
      have hB₀ : AffineEquiv B (B.image fun x => 1 * x + -b) := ⟨1, 1, -b, mul_one 1, rfl⟩
      have hinj : ∀ c : ZMod (2 * p), Function.Injective fun x : ZMod (2 * p) => 1 * x + c :=
        fun c x y hxy => by simpa using hxy
      have hev : ∀ (C : Finset (ZMod (2 * p))) (c : ZMod (2 * p)), c ∈ C →
          (∀ d ∈ span C, par d = 0) → ∀ x ∈ C.image (fun x => 1 * x + -c), par x = 0 := by
        intro C c hc hC x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        rw [one_mul, ← sub_eq_add_neg]
        exact hC _ (AddSubgroup.subset_closure ⟨y, hy, c, hc, rfl⟩)
      have hmid := affineEquiv_of_even hp2
        (by rw [card_image_of_injective _ (hinj _), card_image_of_injective _ (hinj _), hAB])
        (mem_image.mpr ⟨a, ha, by ring⟩) (mem_image.mpr ⟨b, hb, by ring⟩)
        (hev A a ha hevA) (hev B b hb hevB)
        (by rw [card_image_of_injective _ (hinj _)]; exact hA1)
        ((hA₀.symm.nerveIso.trans ⟨e, he⟩).trans hB₀.nerveIso |>.symm.symm)
      exact hA₀.trans (hmid.trans hB₀.symm)
    · -- differences generating everything: Sylow, or a bijection of order `p` fixing `0`
      have hspan : span A = ⊤ := AddSubgroup.eq_top_of_card_eq _ (by rw [hc, Nat.card_zmod])
      by_cases hst : p ∣ Nat.card (MulAction.stabilizer (keepGroup (blocks A)) (0 : ZMod (2 * p)))
      · exfalso
        obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hst
        set g₀ : Equiv.Perm (ZMod (2 * p)) := (g : keepGroup (blocks A)).1
        have hord : orderOf g₀ = p := by
          exact (Subgroup.orderOf_coe _).trans ((Subgroup.orderOf_coe _).trans hg)
        have hgG : g₀ ∈ keepGroup (blocks A) := (g : keepGroup (blocks A)).2
        have hg0 : g₀ 0 = 0 := g.2
        have hgp : g₀ ^ p = 1 := by
          have h := pow_orderOf_eq_one g₀; rwa [hord] at h
        have hg1 : g₀ ≠ 1 := fun h => by
          rw [h, orderOf_one] at hord; exact hp.out.one_lt.ne hord
        rcases lt_or_eq_of_le hAp with hlt | heq
        · exact hg1 (eq_one_of_card_lt hgG hgp hlt hspan hg0)
        · refine false_of_card_eq hp2 hgG hgp hg1 hg0 heq (period_eq_zero hp2 hspan ?_)
          rw [heq]; exact Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
      · obtain ⟨f, hf, u, v, huv, hfx⟩ := exists_affine_of_not_dvd hp2 (blocks A) (blocks B)
          (blocks_image_add A) (blocks_image_add B) e (NerveIso.blocks_image hAB e he) hst
        exact affineEquiv_of_blocks f hf u v (f 0) huv hfx
  intro A B hAB h
  by_cases hAp : A.card ≤ p
  · exact hsmall A B hAB hAp h
  · have hc := hsmall Aᶜ Bᶜ (by rw [card_compl, card_compl, hAB])
      (by rw [card_compl, ZMod.card]; omega) (NerveIso.compl hAB h)
    have := AffineEquiv.compl hc
    rwa [compl_compl, compl_compl] at this

end Main

end OrbitCover.TwicePrime
