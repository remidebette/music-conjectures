module

public import MusicConjectures.Chords.BCIPrimeProduct

/-!
# Four times a prime: the Sylow step

Let `p` be an odd prime and `n = 4 p`. **Two families of sets of notes of `ZMod n` kept by the
transpositions, carried onto each other by a bijection, are carried onto each other by an affine
bijection, provided `p²` does not divide the number of bijections keeping the first family**
(`exists_affine_four_of_not_sq_dvd`).

This is Babai's argument (L. Babai, "Isomorphism problem for a class of point-symmetric
structures", Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1) in the two steps of
`BCIPrimeProduct.lean`, with `q = 4`. The first step, Sylow `p`, is the same
(`exists_affine_of_conj`). The second step needs another argument, as `4` is not a prime, and is
our own (`conj_four`):

* let `C` be the bijections of the group that commute with adding `4`; they permute the four
  classes modulo `4`, and those fixing every class have `p`-th power the identity;
* adding `p` and its renaming `s` have order `4` and lie in Sylow `2`-subgroups of `C`, conjugate
  in `C`: after a conjugation both lie in one `2`-subgroup `P`;
* on the classes, both act as cycles of length `4`. Two such cycles that generate different
  subgroups have a product, `a b` or `a b³`, of order `3` (a finite check, `four_cycles`), which
  cannot happen in the image of the `2`-group `P`. So `s` acts on the classes as a power of adding
  `p`, and the quotient, in `P` and fixing every class, is the identity.
-/

@[expose] public section

namespace OrbitCover.PrimeProduct

open TwicePrime

/-- **Two cycles of length four on four points generate the same subgroup, or one of `a b`,
`a b³` has order `3`.** A finite check. -/
theorem four_cycles : ∀ a b : Equiv.Perm (ZMod 4), a ^ 2 ≠ 1 → a ^ 4 = 1 → b ^ 2 ≠ 1 →
    b ^ 4 = 1 → b = a ∨ b = a ^ 3 ∨ ((a * b) ^ 3 = 1 ∧ a * b ≠ 1) ∨
      ((a * b ^ 3) ^ 3 = 1 ∧ a * b ^ 3 ≠ 1) := by
  decide +kernel

/-- An element whose order divides a power of `2` and an odd number is the identity. -/
theorem eq_one_of_pow_two_pow {G : Type*} [Group G] {z : G} {k m : ℕ} (h1 : z ^ (2 ^ k) = 1)
    (h2 : z ^ m = 1) (hm : Odd m) : z = 1 := by
  rw [← orderOf_eq_one_iff]
  have hcop : Nat.Coprime (2 ^ k) m :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm)
  have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rwa [hcop.gcd_eq_one, Nat.dvd_one] at this

variable {p : ℕ} [hp : Fact p.Prime]

/-- Adding `p` twice is not the identity on `ZMod (4 p)`. -/
theorem addRight_p_sq_ne_one :
    Equiv.addRight (p : ZMod (4 * p)) ^ 2 ≠ 1 := by
  intro h
  have := congrArg (fun φ : Equiv.Perm (ZMod (4 * p)) => φ 0) h
  simp only [Equiv.nsmul_addRight, Equiv.coe_addRight, zero_add, Equiv.Perm.coe_one, id_eq,
    nsmul_eq_mul] at this
  rw [show ((2 : ℕ) : ZMod (4 * p)) * p = ((2 * p : ℕ) : ZMod (4 * p)) by push_cast; ring,
    ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by have := hp.out.pos; omega) this
  nlinarith [hp.out.two_le]

omit hp in
/-- Adding `p` four times is the identity on `ZMod (4 p)`. -/
theorem addRight_p_pow_four : Equiv.addRight (p : ZMod (4 * p)) ^ 4 = 1 := by
  rw [Equiv.nsmul_addRight]; ext x
  simp only [Equiv.coe_addRight, nsmul_eq_mul, Equiv.Perm.coe_one, id_eq]
  rw [show ((4 : ℕ) : ZMod (4 * p)) * p = ((4 * p : ℕ) : ZMod (4 * p)) by push_cast; ring,
    ZMod.natCast_self, add_zero]

/-- **The second conjugation for `q = 4`.** -/
theorem conj_four (hp2 : p ≠ 2) (C : Subgroup (Equiv.Perm (ZMod (4 * p))))
    (hCc : C ≤ Subgroup.centralizer {Equiv.addRight ((4 : ℕ) : ZMod (4 * p))})
    (hτpC : Equiv.addRight (p : ZMod (4 * p)) ∈ C) (s : Equiv.Perm (ZMod (4 * p))) (hs : s ∈ C)
    (f : Equiv.Perm (ZMod (4 * p))) (hsf : s = f⁻¹ * Equiv.addRight (p : ZMod (4 * p)) * f) :
    ∃ c ∈ C, ∃ i : ℤ, c * Equiv.addRight (p : ZMod (4 * p)) ^ i * c⁻¹ = s := by
  have hpodd : Odd p := hp.out.odd_of_ne_two hp2
  let _inst : MulAction C (ZMod 4) := classAction C hCc
  set π := MulAction.toPermHom C (ZMod 4)
  -- the kernel: bijections fixing every class
  have hker : ∀ g : C, π g = 1 → g ^ p = 1 := by
    intro g hg
    have hfix : ∀ x, red (((g : C) : Equiv.Perm (ZMod (4 * p))) x) = red x := by
      intro x
      have hi := congrArg (fun φ : Equiv.Perm (ZMod 4) => φ (red x)) hg
      change red (((g : C) : Equiv.Perm (ZMod (4 * p))) (lift (red x))) = red x at hi
      rw [← hi]
      exact red_apply_eq (hCc g.2) (by rw [red_lift])
    apply Subtype.ext
    simpa using pow_p_eq_one (hCc g.2) hfix
  -- an element of order four acts as a cycle of length four
  have hcyc : ∀ w : C, w ^ 4 = 1 → w ^ 2 ≠ 1 → π w ^ 2 ≠ 1 := by
    intro w h4 h2 hπ
    apply h2
    refine eq_one_of_pow_two_pow (k := 1) (m := p) ?_ ?_ hpodd
    · rw [← pow_mul]; exact h4
    · rw [← map_pow] at hπ; exact hker _ hπ
  set x : C := ⟨Equiv.addRight (p : ZMod (4 * p)), hτpC⟩ with hx
  have hx4 : x ^ 4 = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one]; exact addRight_p_pow_four)
  have hx2 : x ^ 2 ≠ 1 := fun h => addRight_p_sq_ne_one (p := p) (by
    have := congrArg Subtype.val h
    rw [Subgroup.coe_pow, Subgroup.coe_one] at this; exact this)
  set s' : C := ⟨s, hs⟩
  have hsconj : ∀ m : ℕ, s ^ m = f⁻¹ * Equiv.addRight (p : ZMod (4 * p)) ^ m * f := by
    intro m
    rw [hsf, show f⁻¹ * Equiv.addRight (p : ZMod (4 * p)) * f =
      f⁻¹ * Equiv.addRight (p : ZMod (4 * p)) * f⁻¹⁻¹ by rw [inv_inv], conj_pow, inv_inv]
  have hs4 : s' ^ 4 = 1 := Subtype.ext (by
    change s ^ 4 = 1
    rw [hsconj, addRight_p_pow_four]; group)
  have hs2 : s' ^ 2 ≠ 1 := by
    intro h
    have h' : s ^ 2 = 1 := by simpa using congrArg Subtype.val h
    rw [hsconj] at h'
    apply addRight_p_sq_ne_one (p := p)
    have := congrArg (fun φ => f * φ * f⁻¹) h'
    simpa [mul_assoc] using this
  -- Sylow `2`-subgroups through `x` and `s'`
  have h2grp : ∀ w : C, w ^ 4 = 1 → IsPGroup 2 (Subgroup.zpowers w) := by
    intro w hw
    refine IsPGroup.of_card_dvd_pow (n := 2) ?_
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one (by simpa using hw)
  have hF2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP⟩ := (h2grp x hx4).exists_le_sylow
  obtain ⟨P', hP'⟩ := (h2grp s' hs4).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq C P' P
  set y : C := g * s' * g⁻¹ with hy
  have hxP : x ∈ (P : Subgroup C) := hP (Subgroup.mem_zpowers x)
  have hyP : y ∈ (P : Subgroup C) := by
    rw [← hg, Sylow.coe_subgroup_smul]
    have := Subgroup.smul_mem_pointwise_smul s' (MulAut.conj g) (P' : Subgroup C)
      (hP' (Subgroup.mem_zpowers s'))
    simpa [MulAut.smul_def] using this
  have hy4 : y ^ 4 = 1 := by rw [hy, conj_pow, hs4]; group
  have hy2 : y ^ 2 ≠ 1 := by
    intro h; apply hs2
    rw [hy, conj_pow] at h
    have := congrArg (fun φ => g⁻¹ * φ * g) h
    simpa [mul_assoc] using this
  -- elements of `P`
  have hPw : ∀ w ∈ (P : Subgroup C), π w ^ 3 = 1 → π w = 1 := by
    intro w hw h3
    obtain ⟨k, hk⟩ := (P.isPGroup ⟨w, hw⟩)
    have hk' : w ^ (2 ^ k) = 1 := by simpa using congrArg Subtype.val hk
    refine eq_one_of_pow_two_pow (k := k) (m := 3) ?_ h3 (by decide)
    rw [← map_pow, hk', map_one]
  have hPker : ∀ w ∈ (P : Subgroup C), π w = 1 → w = 1 := by
    intro w hw h1
    obtain ⟨k, hk⟩ := (P.isPGroup ⟨w, hw⟩)
    have hk' : w ^ (2 ^ k) = 1 := by simpa using congrArg Subtype.val hk
    exact eq_one_of_pow_two_pow hk' (hker w h1) hpodd
  have hpow : ∀ i : ℕ, π y = π x ^ i → y = x ^ i := by
    intro i hi
    have hmem : y * (x ^ i)⁻¹ ∈ (P : Subgroup C) :=
      Subgroup.mul_mem _ hyP (Subgroup.inv_mem _ (Subgroup.pow_mem _ hxP i))
    have := hPker _ hmem (by rw [map_mul, map_inv, map_pow, hi, mul_inv_cancel])
    exact mul_inv_eq_one.mp this
  have hfin : ∃ i : ℕ, y = x ^ i := by
    rcases four_cycles (π x) (π y) (hcyc x hx4 hx2)
      (by rw [← map_pow, hx4, map_one]) (hcyc y hy4 hy2)
      (by rw [← map_pow, hy4, map_one]) with h | h | ⟨h3, h1⟩ | ⟨h3, h1⟩
    · exact ⟨1, hpow 1 (by rw [h, pow_one])⟩
    · exact ⟨3, hpow 3 h⟩
    · exact absurd (hPw (x * y) (Subgroup.mul_mem _ hxP hyP) (by rw [map_mul]; exact h3))
        (by rw [map_mul]; exact h1)
    · exact absurd (hPw (x * y ^ 3) (Subgroup.mul_mem _ hxP (Subgroup.pow_mem _ hyP 3))
        (by rw [map_mul, map_pow]; exact h3)) (by rw [map_mul, map_pow]; exact h1)
  obtain ⟨i, hi⟩ := hfin
  refine ⟨(g⁻¹ : C), (g⁻¹ : C).2, i, ?_⟩
  have h1 : (g⁻¹ : C) * x ^ i * (g⁻¹ : C)⁻¹ = s' := by rw [← hi, hy]; group
  have h2 := congrArg Subtype.val h1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, inv_inv] at h2
  simp only [Subgroup.coe_inv, inv_inv, zpow_natCast]
  exact h2

/-- **The Sylow step for four times a prime.** -/
theorem exists_affine_four_of_not_sq_dvd (hp2 : p ≠ 2)
    (S S' : Finset (Finset (ZMod (4 * p))))
    (hS : ∀ c, permImg (Equiv.addRight c) S = S) (hS' : ∀ c, permImg (Equiv.addRight c) S' = S')
    (e : Equiv.Perm (ZMod (4 * p))) (he : permImg e S = S')
    (hsq : ¬ p ^ 2 ∣ Nat.card (keepGroup S)) :
    ∃ f : Equiv.Perm (ZMod (4 * p)), permImg f S = S' ∧
      ∃ u v : ZMod (4 * p), u * v = 1 ∧ ∀ x, f x = u * x + f 0 := by
  have hcop : Nat.Coprime 4 p := by
    show Nat.Coprime (2 ^ 2) p
    exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2))
  exact exists_affine_of_conj (Nat.isCoprime_iff_coprime.mpr hcop)
    (fun C hCc hτpC s hs f hsf => conj_four hp2 C hCc hτpC s hs f hsf) S S' hS hS' e he hsq

end OrbitCover.PrimeProduct
