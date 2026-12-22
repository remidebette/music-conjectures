module

public import MusicConjectures.Chords.BCITwicePrime

/-!
# Two primes: the Sylow step

Let `q` and `p` be distinct primes and `n = q p`. **Two families of sets of notes of `ZMod n`
kept by the transpositions, carried onto each other by a bijection, are carried onto each other by
an affine bijection, provided `p²` does not divide the number of bijections keeping the first
family** (`exists_affine_of_not_sq_dvd`).

The argument is Babai's (L. Babai, "Isomorphism problem for a class of point-symmetric
structures", Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1): it is enough to
conjugate the renamed transpositions `σ = f⁻¹ τ f` (`τ : x ↦ x + 1`) back into the transpositions
inside the group `G` of bijections keeping the family. Here in two Sylow steps, our own.

1. Adding `q` generates a subgroup of order `p` of `G`; so does `σ^q`. As `p²` does not divide
   `|G|`, both are Sylow subgroups, and after a conjugation `σ^q` is a power of adding `q`.
2. Let `C` be the bijections of `G` that commute with adding `q`; `τ` and `σ` lie in `C`. Each
   element of `C` permutes the classes modulo `q`. One that fixes every class moves each class by a
   multiple of `q` of its own, so its `p`-th power is the identity: the bijections of `C` fixing
   every class form a group of order prime to `q`, and the rest of `C` embeds in the bijections of
   the `q` classes, whose number `q!` has a single factor `q`. So `τ^p` and `σ^p` generate Sylow
   `q`-subgroups of `C`, and are conjugate there by some `c`, which fixes `σ^q` (a power of adding
   `q`). Writing `1 = a q + b p`, `σ = (σ^q)^a (σ^p)^b`, so `c⁻¹ σ c` is a transposition: the
   renaming `f c` turns a transposition into adding `1`, and is affine (`affine_of_step`).

When `p²` divides `|G|`, see `BCIPrimeProductSpecial.lean`.
-/

@[expose] public section

open Finset

namespace OrbitCover.PrimeProduct

open TwicePrime

variable {q p : ℕ} [NeZero q] [hp : Fact p.Prime]

instance : NeZero (q * p) := ⟨Nat.mul_ne_zero (NeZero.ne q) hp.out.ne_zero⟩

/-! ### Residues modulo `q` -/

/-- The class modulo `q` of a note of `ZMod (q p)`. -/
def red : ZMod (q * p) →+* ZMod q := ZMod.castHom (dvd_mul_right q p) (ZMod q)

/-- A note in the class `i`. -/
def lift (i : ZMod q) : ZMod (q * p) := (i.val : ZMod (q * p))

omit hp in
theorem red_lift (i : ZMod q) : red (p := p) (lift i) = i := by
  rw [lift, map_natCast, ZMod.natCast_zmod_val]

/-- Two notes in one class differ by a multiple of `q`. -/
theorem exists_nsmul_of_red_eq {x y : ZMod (q * p)} (h : red y = red x) :
    ∃ m : ℕ, y = x + m • (q : ZMod (q * p)) := by
  have h0 : red (y - x) = 0 := by rw [map_sub, h, sub_self]
  have hval : ((y - x).val : ZMod (q * p)) = y - x := ZMod.natCast_zmod_val _
  rw [← hval, map_natCast, ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  refine ⟨m, ?_⟩
  have h2 := congrArg (Nat.cast : ℕ → ZMod (q * p)) hm
  rw [hval] at h2
  rw [nsmul_eq_mul, ← sub_eq_iff_eq_add', h2]
  push_cast; ring

omit [NeZero q] hp in
theorem red_q : red (p := p) (q : ZMod (q * p)) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

/-! ### Bijections commuting with adding `q` -/

omit [NeZero q] hp in
/-- A bijection that commutes with adding `q`. -/
theorem step_q {g : Equiv.Perm (ZMod (q * p))}
    (hg : g ∈ Subgroup.centralizer {Equiv.addRight (q : ZMod (q * p))}) (x : ZMod (q * p)) :
    g (x + q) = g x + q := by
  have := congrArg (fun φ : Equiv.Perm (ZMod (q * p)) => φ x)
    (Subgroup.mem_centralizer_iff.mp hg _ rfl)
  simpa using this.symm

/-- Such a bijection permutes the classes modulo `q`. -/
theorem red_apply_eq {g : Equiv.Perm (ZMod (q * p))}
    (hg : g ∈ Subgroup.centralizer {Equiv.addRight (q : ZMod (q * p))}) {x y : ZMod (q * p)}
    (h : red y = red x) : red (g y) = red (g x) := by
  obtain ⟨m, rfl⟩ := exists_nsmul_of_red_eq h
  rw [step_nsmul g _ (step_q hg) m x, map_add, map_nsmul, red_q, smul_zero, add_zero]

/-- A bijection commuting with adding `q` and fixing every class has `p`-th power the
identity. -/
theorem pow_p_eq_one {g : Equiv.Perm (ZMod (q * p))}
    (hg : g ∈ Subgroup.centralizer {Equiv.addRight (q : ZMod (q * p))})
    (hfix : ∀ x, red (g x) = red x) : g ^ p = 1 := by
  have hk : ∀ (k : ℕ) x, (g ^ k) x = x + k • (g x - x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      obtain ⟨m, hm⟩ := exists_nsmul_of_red_eq (hfix x)
      have hd : g x - x = m • (q : ZMod (q * p)) := by rw [hm]; ring
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hd, ← mul_nsmul',
        step_nsmul g _ (step_q hg) (k * m) x, succ_nsmul, mul_nsmul', ← hd]
      ring
  refine Equiv.ext fun x => ?_
  rw [hk, Equiv.Perm.one_apply]
  obtain ⟨m, hm⟩ := exists_nsmul_of_red_eq (hfix x)
  have hd : g x - x = m • (q : ZMod (q * p)) := by rw [hm]; ring
  have h0 : (p : ZMod (q * p)) * m * q = 0 := by
    rw [show (p : ZMod (q * p)) * m * q = ((q * p : ℕ) : ZMod (q * p)) * m by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  rw [hd, smul_smul, nsmul_eq_mul, Nat.cast_mul, h0, add_zero]

/-- The bijections of a subgroup `C` commuting with adding `q` act on the classes modulo `q`. -/
abbrev classAction (C : Subgroup (Equiv.Perm (ZMod (q * p))))
    (hC : C ≤ Subgroup.centralizer {Equiv.addRight (q : ZMod (q * p))}) :
    MulAction C (ZMod q) where
  smul c i := red ((c : Equiv.Perm (ZMod (q * p))) (lift i))
  one_smul i := by
    change red (((1 : C) : Equiv.Perm (ZMod (q * p))) (lift i)) = i
    rw [Subgroup.coe_one, Equiv.Perm.one_apply, red_lift]
  mul_smul c d i := by
    change red (((c * d : C) : Equiv.Perm (ZMod (q * p))) (lift i)) =
      red ((c : Equiv.Perm (ZMod (q * p)))
        (lift (red ((d : Equiv.Perm (ZMod (q * p))) (lift i)))))
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    exact red_apply_eq (hC c.2) (by rw [red_lift])

/-! ### The Sylow step -/

/-- Adding `q` has order `p`. -/
theorem orderOf_addRight_q : orderOf (Equiv.addRight (q : ZMod (q * p))) = p := by
  refine orderOf_eq_prime ?_ ?_
  · rw [Equiv.nsmul_addRight]; ext x
    simp only [Equiv.coe_addRight, nsmul_eq_mul, Equiv.Perm.coe_one, id_eq]
    rw [show (p : ZMod (q * p)) * q = ((q * p : ℕ) : ZMod (q * p)) by push_cast; ring,
      ZMod.natCast_self, add_zero]
  · intro h
    have := congrArg (fun f : Equiv.Perm (ZMod (q * p)) => f 0) h
    simp only [Equiv.coe_addRight, zero_add, Equiv.Perm.coe_one, id_eq] at this
    rw [ZMod.natCast_eq_zero_iff] at this
    have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have := Nat.le_of_dvd hq0 this
    nlinarith [hp.out.two_le]

/-- In a group whose order has `r` exactly once, two elements of order `r` generate conjugate
subgroups. -/
theorem exists_conj_of_orderOf {G : Type*} [Group G] [Finite G] {r : ℕ} [Fact r.Prime]
    (hr : ¬ r ^ 2 ∣ Nat.card G) {a b : G} (ha : orderOf a = r) (hb : orderOf b = r) :
    ∃ g : G, ∃ j : ℤ, g * a ^ j * g⁻¹ = b := by
  have hr' : r.Prime := Fact.out
  have hcardA : Nat.card (Subgroup.zpowers a) = r := by rw [Nat.card_zpowers, ha]
  have hcardB : Nat.card (Subgroup.zpowers b) = r := by rw [Nat.card_zpowers, hb]
  have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card G).factorization r = 1 := by
    have h1' := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers a)
    rw [hcardA] at h1'
    have h1 : r ^ 1 ∣ Nat.card G := by rwa [pow_one]
    rw [hr'.pow_dvd_iff_le_factorization hG0] at h1 hr
    omega
  let P : Sylow r G := Sylow.ofCard (Subgroup.zpowers a) (by rw [hcardA, hfac, pow_one])
  let Q : Sylow r G := Sylow.ofCard (Subgroup.zpowers b) (by rw [hcardB, hfac, pow_one])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  have hmem : b ∈ ((g • P : Sylow r G) : Subgroup G) := by
    rw [hg]; exact Subgroup.mem_zpowers _
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨m, hm, hgm⟩ := hmem
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
  exact ⟨g, j, by simpa [MulAut.smul_def] using hgm⟩

/-- **The Sylow step**, given the second conjugation: Babai's argument with the Sylow step
for `p` done, provided every bijection of a group `C` commuting with adding `q`, containing
adding `p`, that is a renamed adding `p`, is conjugate in `C` to a power of adding `p`. -/
theorem exists_affine_of_conj (hcop : IsCoprime (q : ℤ) (p : ℤ))
    (H2 : ∀ C : Subgroup (Equiv.Perm (ZMod (q * p))),
      C ≤ Subgroup.centralizer {Equiv.addRight (q : ZMod (q * p))} →
      Equiv.addRight (p : ZMod (q * p)) ∈ C → ∀ s ∈ C, ∀ f : Equiv.Perm (ZMod (q * p)),
      s = f⁻¹ * Equiv.addRight (p : ZMod (q * p)) * f →
      ∃ c ∈ C, ∃ i : ℤ, c * Equiv.addRight (p : ZMod (q * p)) ^ i * c⁻¹ = s)
    (S S' : Finset (Finset (ZMod (q * p))))
    (hS : ∀ c, permImg (Equiv.addRight c) S = S) (hS' : ∀ c, permImg (Equiv.addRight c) S' = S')
    (e : Equiv.Perm (ZMod (q * p))) (he : permImg e S = S')
    (hsq : ¬ p ^ 2 ∣ Nat.card (keepGroup S)) :
    ∃ f : Equiv.Perm (ZMod (q * p)), permImg f S = S' ∧
      ∃ u v : ZMod (q * p), u * v = 1 ∧ ∀ x, f x = u * x + f 0 := by
  set G := keepGroup S
  set τ := Equiv.addRight (1 : ZMod (q * p))
  set τq := Equiv.addRight (q : ZMod (q * p))
  set τp := Equiv.addRight (p : ZMod (q * p))
  have hτq : τq = τ ^ q := by rw [Equiv.nsmul_addRight]; simp [τq]
  have hτp : τp = τ ^ p := by rw [Equiv.nsmul_addRight]; simp [τp]
  have heinv : permImg e⁻¹ S' = S := by
    rw [← he, ← permImg_mul, inv_mul_cancel, permImg_one]
  have hconjmem : ∀ c, e⁻¹ * Equiv.addRight c * e ∈ G := by
    intro c
    change permImg _ S = S
    rw [permImg_mul, permImg_mul, he, hS' c, heinv]
  -- step 1: Sylow `p` in `G`
  have hτqG : τq ∈ G := hS _
  have hoq : orderOf (⟨τq, hτqG⟩ : G) = p := by
    rw [Subgroup.orderOf_mk]; exact orderOf_addRight_q
  have hoσq : orderOf (⟨e⁻¹ * τq * e, hconjmem _⟩ : G) = p := by
    rw [Subgroup.orderOf_mk,
      show e⁻¹ * τq * e = MulAut.conj e⁻¹ τq by simp, MulEquiv.orderOf_eq]
    exact orderOf_addRight_q
  obtain ⟨g, j, hgj⟩ := exists_conj_of_orderOf hsq hoq hoσq
  have hgj' : (g : Equiv.Perm (ZMod (q * p))) * τq ^ j * (g : Equiv.Perm (ZMod (q * p)))⁻¹ =
      e⁻¹ * τq * e := by
    simpa using congrArg Subtype.val hgj
  set f₁ : Equiv.Perm (ZMod (q * p)) := e * g with hf₁
  have hf₁S : permImg f₁ S = S' := by
    rw [hf₁, permImg_mul, show permImg (g : Equiv.Perm (ZMod (q * p))) S = S from g.2, he]
  set σ : Equiv.Perm (ZMod (q * p)) := f₁⁻¹ * τ * f₁ with hσ
  have hσG : σ ∈ G := by
    have : σ = (g : Equiv.Perm (ZMod (q * p)))⁻¹ * (e⁻¹ * τ * e) * g := by
      rw [hσ, hf₁]; group
    rw [this]
    exact G.mul_mem (G.mul_mem (G.inv_mem g.2) (hconjmem 1)) g.2
  have hσconj : ∀ m : ℕ, σ ^ m = f₁⁻¹ * τ ^ m * f₁ := by
    intro m
    rw [hσ, show f₁⁻¹ * τ * f₁ = f₁⁻¹ * τ * f₁⁻¹⁻¹ by rw [inv_inv], conj_pow, inv_inv]
  have hσq : σ ^ q = τq ^ j := by
    rw [hσconj, ← hτq, hf₁,
      show (e * (g : Equiv.Perm (ZMod (q * p))))⁻¹ * τq * (e * g) =
        (g : Equiv.Perm (ZMod (q * p)))⁻¹ * (e⁻¹ * τq * e) * g by group, ← hgj']
    group
  -- `σ` commutes with adding `q`
  have hσqord : orderOf (σ ^ q) = p := by
    rw [hσconj, ← hτq, show f₁⁻¹ * τq * f₁ = MulAut.conj f₁⁻¹ τq by simp, MulEquiv.orderOf_eq]
    exact orderOf_addRight_q
  have hzp : Subgroup.zpowers (σ ^ q) = Subgroup.zpowers τq := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rw [hσq, Subgroup.zpowers_le]; exact zpow_mem (Subgroup.mem_zpowers _) _
    · rw [Nat.card_zpowers, Nat.card_zpowers, hσqord, orderOf_addRight_q]
  have hτqσ : τq * σ = σ * τq := by
    have hmem : τq ∈ Subgroup.zpowers (σ ^ q) := by rw [hzp]; exact Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [← hk, ← zpow_natCast, ← zpow_mul]
    exact (Commute.zpow_self σ _).eq
  -- step 2: Sylow `q` among the bijections of `G` commuting with adding `q`
  set C : Subgroup (Equiv.Perm (ZMod (q * p))) := G ⊓ Subgroup.centralizer {τq} with hCdef
  have hCc : C ≤ Subgroup.centralizer {τq} := inf_le_right
  have hσC : σ ∈ C := ⟨hσG, Subgroup.mem_centralizer_iff.mpr fun h hh => by
    rw [Set.mem_singleton_iff.mp hh]; exact hτqσ⟩
  have hτpG : τp ∈ G := hS _
  have hτpC : τp ∈ C := ⟨hτpG, Subgroup.mem_centralizer_iff.mpr fun h hh => by
    rw [Set.mem_singleton_iff.mp hh]; ext x; simp [τq, τp]; ring⟩
  have hσpC : σ ^ p ∈ C := C.pow_mem hσC p
  obtain ⟨c'', hc''C, i, hci'⟩ := H2 C hCc hτpC (σ ^ p) hσpC f₁
    (by rw [hσconj, ← hτp])
  set c' : Equiv.Perm (ZMod (q * p)) := c'' with hc'
  have hcq : τq * c' = c' * τq :=
    Subgroup.mem_centralizer_iff.mp (hCc hc''C) τq rfl
  set ρ : Equiv.Perm (ZMod (q * p)) := c'⁻¹ * σ * c' with hρ
  have hρconj : ∀ m : ℕ, ρ ^ m = c'⁻¹ * σ ^ m * c' := by
    intro m
    rw [hρ, show c'⁻¹ * σ * c' = c'⁻¹ * σ * c'⁻¹⁻¹ by rw [inv_inv], conj_pow, inv_inv]
  have hρp : ρ ^ p = τp ^ i := by
    rw [hρconj, ← hci']; group
  have hcqj : c'⁻¹ * τq ^ j * c' = τq ^ j := by
    have hc : Commute τq c' := hcq
    have : Commute c' (τq ^ j) := hc.symm.zpow_right j
    rw [mul_assoc, ← this.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  have hρq : ρ ^ q = τq ^ j := by
    rw [hρconj, hσq, hcqj]
  -- Bezout
  obtain ⟨a, b, hab⟩ := hcop
  have hρ1 : ρ = τq ^ (j * a) * τp ^ (i * b) := by
    calc ρ = ρ ^ ((a * q + b * p : ℤ)) := by rw [hab, zpow_one]
      _ = (ρ ^ q) ^ a * (ρ ^ p) ^ b := by
        rw [zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = τq ^ (j * a) * τp ^ (i * b) := by rw [hρq, hρp, ← zpow_mul, ← zpow_mul]
  set k : ZMod (q * p) := (j * a) • (q : ZMod (q * p)) + (i * b) • (p : ZMod (q * p))
  have hρx : ∀ x, ρ x = x + k := by
    intro x
    rw [hρ1, Equiv.Perm.mul_apply, Equiv.zsmul_addRight, Equiv.zsmul_addRight]
    simp only [Equiv.coe_addRight, k]
    ring
  set f₂ : Equiv.Perm (ZMod (q * p)) := f₁ * c' with hf₂
  have hf₂S : permImg f₂ S = S' := by
    rw [hf₂, permImg_mul, show permImg c' S = S from (inf_le_left : C ≤ G) hc''C, hf₁S]
  have hstep : ∀ x, f₂ (x + k) = f₂ x + 1 := by
    intro x
    have h1 : f₂ * ρ = τ * f₂ := by rw [hf₂, hρ, hσ]; group
    have := congrArg (fun φ : Equiv.Perm (ZMod (q * p)) => φ x) h1
    simpa [Equiv.Perm.mul_apply, hρx, τ] using this
  exact ⟨f₂, hf₂S, affine_of_step f₂ k hstep⟩

section QPrime

variable [hq : Fact q.Prime]

/-! ### Counting -/

omit [NeZero q] in
/-- `q²` does not divide `q!`. -/
theorem not_sq_dvd_factorial' : ¬ q ^ 2 ∣ q.factorial := by
  intro h
  have hq1 : q = (q - 1) + 1 := (Nat.succ_pred_eq_of_pos hq.out.pos).symm
  rw [hq1, Nat.factorial_succ, ← hq1, pow_two] at h
  have := Nat.dvd_of_mul_dvd_mul_left hq.out.pos h
  have := (Nat.Prime.dvd_factorial hq.out).mp this
  omega

/-- **The `q`-part of a group of bijections commuting with adding `q` is at most `q`.** -/
theorem not_sq_dvd_card (hqp : q ≠ p) (C : Subgroup (Equiv.Perm (ZMod (q * p))))
    (hC : C ≤ Subgroup.centralizer {Equiv.addRight (q : ZMod (q * p))}) :
    ¬ q ^ 2 ∣ Nat.card C := by
  let _inst : MulAction C (ZMod q) := classAction C hC
  set π := MulAction.toPermHom C (ZMod q)
  have hcard : Nat.card C = Nat.card (C ⧸ π.ker) * Nat.card π.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv] at hcard
  have hrange : Nat.card π.range ∣ q.factorial := by
    have := Subgroup.card_subgroup_dvd_card π.range
    rwa [Nat.card_perm, Nat.card_zmod] at this
  have hker : ¬ q ∣ Nat.card π.ker := by
    intro h
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q h
    have hfix : ∀ x, red (((g : C) : Equiv.Perm (ZMod (q * p))) x) = red x := by
      intro x
      have hπ : π (g : C) = 1 := g.2
      have hi := congrArg (fun φ : Equiv.Perm (ZMod q) => φ (red x)) hπ
      change red (((g : C) : Equiv.Perm (ZMod (q * p))) (lift (red x))) = red x at hi
      rw [← hi]
      exact red_apply_eq (hC (g : C).2) (by rw [red_lift])
    have hpow := pow_p_eq_one (hC (g : C).2) hfix
    have hgp : g ^ p = 1 := by
      apply Subtype.ext; apply Subtype.ext
      simpa using hpow
    have := orderOf_dvd_of_pow_eq_one hgp
    rw [hg] at this
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp this)
  intro h
  rw [hcard] at h
  have hcop : Nat.Coprime (q ^ 2) (Nat.card π.ker) :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq.out).mpr hker)
  exact not_sq_dvd_factorial' (hcop.dvd_of_dvd_mul_right h |>.trans hrange)

omit [NeZero q] in
/-- Adding `p` has order `q`. -/
theorem orderOf_addRight_p : orderOf (Equiv.addRight (p : ZMod (q * p))) = q := by
  refine orderOf_eq_prime ?_ ?_
  · rw [Equiv.nsmul_addRight]; ext x
    simp only [Equiv.coe_addRight, nsmul_eq_mul, Equiv.Perm.coe_one, id_eq]
    rw [show (q : ZMod (q * p)) * p = ((q * p : ℕ) : ZMod (q * p)) by push_cast; ring,
      ZMod.natCast_self, add_zero]
  · intro h
    have := congrArg (fun f : Equiv.Perm (ZMod (q * p)) => f 0) h
    simp only [Equiv.coe_addRight, zero_add, Equiv.Perm.coe_one, id_eq] at this
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd hp.out.pos this
    nlinarith [hp.out.two_le, hq.out.two_le]

/-- **The Sylow step for two primes.** -/
theorem exists_affine_of_not_sq_dvd (hqp : q ≠ p) (S S' : Finset (Finset (ZMod (q * p))))
    (hS : ∀ c, permImg (Equiv.addRight c) S = S) (hS' : ∀ c, permImg (Equiv.addRight c) S' = S')
    (e : Equiv.Perm (ZMod (q * p))) (he : permImg e S = S')
    (hsq : ¬ p ^ 2 ∣ Nat.card (keepGroup S)) :
    ∃ f : Equiv.Perm (ZMod (q * p)), permImg f S = S' ∧
      ∃ u v : ZMod (q * p), u * v = 1 ∧ ∀ x, f x = u * x + f 0 := by
  refine exists_affine_of_conj
    (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq.out hp.out).mpr hqp)) ?_
    S S' hS hS' e he hsq
  intro C hCc hτpC s hs f hsf
  have hop : orderOf (⟨_, hτpC⟩ : C) = q := by
    rw [Subgroup.orderOf_mk]; exact orderOf_addRight_p
  have hos : orderOf (⟨s, hs⟩ : C) = q := by
    rw [Subgroup.orderOf_mk, hsf,
      show f⁻¹ * Equiv.addRight (p : ZMod (q * p)) * f =
        MulAut.conj f⁻¹ (Equiv.addRight (p : ZMod (q * p))) by simp, MulEquiv.orderOf_eq]
    exact orderOf_addRight_p
  obtain ⟨c, i, hci⟩ := exists_conj_of_orderOf (not_sq_dvd_card hqp C hCc) hop hos
  exact ⟨c, c.2, i, by simpa using congrArg Subtype.val hci⟩

end QPrime

end OrbitCover.PrimeProduct
