module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoDigits

/-!
# A spectral set with two base-`p` digits tiles, with a common complement

Let `p` be an odd prime and `b` prime to `p`, and let `A` be a spectral set of `ℤ/p² b` of size
`p c`, with `p ∤ c` and `b < p c`. Suppose that for each set `Y₀` of `ℤ/b` there is a set `D` with
`|D| c = b` that is a common complement of every set `X` of size `c` with spectrum `Y₀`. Then `A`
tiles (`TilingCanons.exists_isTiling_of_twoDigits`), with a complement `C_J × D`: `C_J` is the
set of the residues modulo `p ^ 2` with one base-`p` digit free, the digit that is not a level of
the spectrum.

If Fuglede's conjecture holds on `ℤ/b`, then `c` divides `b` (`TilingCanons.card_dvd_of_twoDigits`):
the erasure of a digit gives a spectral set of size `c` of `ℤ/b`, which tiles.

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, Proposition 7 pp. 7-8, for `n = 2` and
`v = 1`. The steps are in `SpectralTwoDigits.lean`; this file goes back to the cycle.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow TwoDigits

/-- **A tiling from injective sums.** If `|A| |T| = M` and `a + t` determines `a`, then `A ⊕ T`. -/
theorem isTiling_of_card_of_inj {M : ℕ} [NeZero M] {A T : Finset (ZMod M)}
    (hcard : A.card * T.card = M)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, ∀ t ∈ T, ∀ t' ∈ T, a + t = a' + t' → a = a') : IsTiling A T := by
  classical
  have hinj2 : Set.InjOn (fun q : ZMod M × ZMod M => q.1 + q.2) (A ×ˢ T : Finset _) := by
    rintro ⟨a, t⟩ hat ⟨a', t'⟩ hat' heq
    obtain ⟨ha, ht⟩ := Finset.mem_product.1 hat
    obtain ⟨ha', ht'⟩ := Finset.mem_product.1 hat'
    have h1 := hinj a ha a' ha' t ht t' ht' heq
    simp only at heq
    subst h1
    exact Prod.ext rfl (add_left_cancel heq)
  have himg : (A ×ˢ T).image (fun q : ZMod M × ZMod M => q.1 + q.2) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj2, Finset.card_product, hcard, ZMod.card]
  rw [isTiling_iff_existsUnique]
  intro s
  have hs : s ∈ (A ×ˢ T).image (fun q : ZMod M × ZMod M => q.1 + q.2) := himg ▸ Finset.mem_univ s
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
  exact ⟨q, ⟨hq, rfl⟩, fun q' ⟨hq', hsum⟩ => hinj2 hq' hq hsum⟩

/-- The pairs of residues: `t ↦ (t mod P, t mod b)` is a bijection of `ℤ/P b`. -/
theorem card_filter_modP_modB {P b : ℕ} [NeZero P] [NeZero b] (hPb : P.Coprime b)
    (C : Finset (ZMod P)) (D : Finset (ZMod b)) :
    (Finset.univ.filter fun t : ZMod (P * b) => modP P b t ∈ C ∧ modB P b t ∈ D).card =
      C.card * D.card := by
  classical
  set φ : ZMod (P * b) → ZMod P × ZMod b := fun t => (modP P b t, modB P b t)
  have hφ : Function.Injective φ := fun t t' h =>
    (eq_iff_modP_modB hPb).2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2
    ⟨hφ, by simp [ZMod.card]⟩
  rw [← Finset.card_product, ← Finset.card_image_of_injective _ hφ]
  congr 1
  ext q
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hq
    obtain ⟨t, rfl⟩ := hbij.2 q
    exact ⟨t, hq, rfl⟩

section

variable {p b c : ℕ} [hp : Fact p.Prime] [NeZero b]

/-- **A spectral set with two base-`p` digits tiles**, given common complements in `ℤ/b`. -/
theorem exists_isTiling_of_twoDigits (hpb : p.Coprime b) (hp2 : p ≠ 2)
    {A B : Finset (ZMod (p ^ (1 + 1) * b))} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c)
    (hD : ∀ Y₀ : Finset (ZMod b), ∃ D : Finset (ZMod b), D.card * c = b ∧
      ∀ X : Finset (ZMod b), ZMod.IsSpectralPair X Y₀ → X.card = c →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂) :
    ∃ T, IsTiling A T := by
  classical
  have hpb' : (p ^ (1 + 1)).Coprime b := hpb.pow_left _
  have hB : B.card = p * c := by rw [← h.card_eq, hA]
  set z := modP (p ^ (1 + 1)) b
  set x := modB (p ^ (1 + 1)) b
  set w : ZMod (p ^ (1 + 1) * b) → ZMod (p ^ (1 + 1)) := fun t =>
    modP (p ^ (1 + 1)) b t * (invB p (1 + 1) b : ZMod (p ^ (1 + 1)))
  set y : ZMod (p ^ (1 + 1) * b) → ZMod b := fun t =>
    modB (p ^ (1 + 1)) b t * (invP (p ^ (1 + 1)) b : ZMod b)
  have hrow : RowOrth A B x y (1 + 1) z w := rowOrth_coords hpb fun s hs s' hs' hne =>
    h.symm.sum_stdAddChar_sub_eq_zero hs hs' hne
  have hcol : RowOrth B A y x (1 + 1) w z := rowOrth_coords' hpb fun s hs s' hs' hne =>
    h.sum_stdAddChar_sub_eq_zero hs hs' hne
  have hlt : ∀ s < p, s < p ^ (1 + 1) := fun s hs =>
    lt_of_lt_of_le hs (Nat.le_self_pow (by norm_num) p)
  have hval : ∀ s < p, ((s : ℕ) : ZMod (p ^ (1 + 1))).val = s := fun s hs => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt s hs)]
  -- the complement, from the levels
  have hmain : ∀ (C : Finset (ZMod (p ^ (1 + 1)))) (Y₀ : Finset (ZMod b)), C.card = p →
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → z a - z a' ∈ (C ×ˢ C).image (fun q => q.1 - q.2) →
        ∃ X : Finset (ZMod b), X.card = c ∧ x a ∈ X ∧ x a' ∈ X ∧ x a ≠ x a' ∧
          ZMod.IsSpectralPair X Y₀) → ∃ T, IsTiling A T := by
    intro C Y₀ hC hcoll
    obtain ⟨D, hDc, hDp⟩ := hD Y₀
    refine ⟨Finset.univ.filter fun t => z t ∈ C ∧ x t ∈ D, isTiling_of_card_of_inj ?_ ?_⟩
    · rw [card_filter_modP_modB hpb', hC, hA]
      calc p * c * (p * D.card) = p ^ (1 + 1) * (D.card * c) := by ring
        _ = p ^ (1 + 1) * b := by rw [hDc]
    · intro a ha a' ha' t ht t' ht' heq
      by_contra haa
      obtain ⟨htC, htD⟩ := (Finset.mem_filter.1 ht).2
      obtain ⟨ht'C, ht'D⟩ := (Finset.mem_filter.1 ht').2
      have hd : a - a' = t' - t := by linear_combination heq
      have hz : z a - z a' = z t' - z t := by rw [← map_sub, ← map_sub, hd]
      have hx : x a - x a' = x t' - x t := by rw [← map_sub, ← map_sub, hd]
      obtain ⟨X, hXc, hxa, hxa', hxx, hX⟩ := hcoll a ha a' ha' haa (by
        rw [hz]
        exact Finset.mem_image.2 ⟨(z t', z t), Finset.mem_product.2 ⟨ht'C, htC⟩, rfl⟩)
      exact hxx (hDp X hX hXc _ hxa _ hxa' _ ht'D _ htD hx)
  by_cases hpB : PureOne B w
  · -- level 1 in the columns: one free digit, the low one
    refine hmain ((Finset.range p).image fun s => ((s : ℕ) : ZMod (p ^ (1 + 1))))
      ((B.filter fun β => (w β).val % p = 0).image y) ?_ ?_
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro s hs s' hs' hss
      have := congrArg ZMod.val hss
      rwa [hval s (Finset.mem_range.1 hs), hval s' (Finset.mem_range.1 hs')] at this
    · intro a ha a' ha' haa hmem
      refine exists_isSpectralPair_of_pureOne_right hrow hcol hA hB hc hb hp2 hpB ha ha' haa ?_
      obtain ⟨⟨c₁, c₂⟩, hq, hcd⟩ := Finset.mem_image.1 hmem
      obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.1 hq
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hc₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.1 hc₂
      by_cases hss : s₁ = s₂
      · left
        subst hss
        simp only [sub_self] at hcd
        exact sub_eq_zero.1 hcd.symm
      · right
        simp only at hcd
        rw [Ne, mod_eq_iff_dvd, ← hcd, ← mod_eq_iff_dvd, hval s₁ (Finset.mem_range.1 hs₁),
          hval s₂ (Finset.mem_range.1 hs₂), Nat.mod_eq_of_lt (Finset.mem_range.1 hs₁),
          Nat.mod_eq_of_lt (Finset.mem_range.1 hs₂)]
        exact hss
  · -- level 1 in the rows: one free digit, the high one
    have hpA : PureOne A z := (pureOne_iff_not_pureOne hrow hcol hA hB hc hb).2 hpB
    refine hmain ((Finset.range p).image fun s => ((p * s : ℕ) : ZMod (p ^ (1 + 1))))
      ((keptRows B w (fun α => ((α : ℕ) : ZMod (p ^ (1 + 1))))).image y) ?_ ?_
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro s hs s' hs' hss
      have h1 := congrArg ZMod.val hss
      have hl : ∀ s < p, p * s < p ^ (1 + 1) := fun s hs => by
        rw [show p ^ (1 + 1) = p * p by ring]; exact Nat.mul_lt_mul_of_pos_left hs hp.out.pos
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hl s (Finset.mem_range.1 hs)),
        Nat.mod_eq_of_lt (hl s' (Finset.mem_range.1 hs'))] at h1
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos h1
    · intro a ha a' ha' haa hmem
      refine exists_isSpectralPair_of_pureOne_left hrow hcol hA hB hc hb hp2 hpA ha ha' haa ?_
      obtain ⟨⟨c₁, c₂⟩, hq, hcd⟩ := Finset.mem_image.1 hmem
      obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.1 hq
      obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.1 hc₁
      obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.1 hc₂
      rw [mod_eq_iff_dvd]
      simp only at hcd
      rw [← hcd, ← mod_eq_iff_dvd, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : 1 + 1 ≠ 0)),
        Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : 1 + 1 ≠ 0)), Nat.mul_mod_right,
        Nat.mul_mod_right]

end

/-- **Two-digit size obstruction.** If `A` is spectral of size `p c` in `ℤ/p² b` (`p` odd,
`p ∤ c`, `b < p c`) and `FugledeOnClock b` holds, then `c ∣ b`. -/
theorem card_dvd_of_twoDigits {N p b c : ℕ} [NeZero N] [hp : Fact p.Prime] [NeZero b]
    (hN : N = p ^ (1 + 1) * b) (hpb : p.Coprime b) (hp2 : p ≠ 2)
    {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c)
    (hFug : FugledeOnClock b) : c ∣ b := by
  subst hN
  classical
  have hB : B.card = p * c := by rw [← h.card_eq, hA]
  set z := modP (p ^ (1 + 1)) b
  set x := modB (p ^ (1 + 1)) b
  set w : ZMod (p ^ (1 + 1) * b) → ZMod (p ^ (1 + 1)) := fun t =>
    modP (p ^ (1 + 1)) b t * (invB p (1 + 1) b : ZMod (p ^ (1 + 1)))
  set y : ZMod (p ^ (1 + 1) * b) → ZMod b := fun t =>
    modB (p ^ (1 + 1)) b t * (invP (p ^ (1 + 1)) b : ZMod b)
  have hrow : RowOrth A B x y (1 + 1) z w := rowOrth_coords hpb fun s hs s' hs' hne =>
    h.symm.sum_stdAddChar_sub_eq_zero hs hs' hne
  have hcol : RowOrth B A y x (1 + 1) w z := rowOrth_coords' hpb fun s hs s' hs' hne =>
    h.sum_stdAddChar_sub_eq_zero hs hs' hne
  have hρ : ∀ α < p, (((α : ℕ) : ZMod (p ^ (1 + 1)))).val % p = α := fun α hα => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hα (Nat.le_self_pow (by norm_num) p)),
      Nat.mod_eq_of_lt hα]
  have hclose : ∀ {X : Finset (ZMod b)} {Y : Finset (ZMod b)},
      X.card = c → ZMod.IsSpectralPair X Y → c ∣ b := by
    intro X Y hXc hXY
    have hc_pos : 0 < c := by
      by_contra h0
      have : c = 0 := by omega
      subst this; exact absurd hb (by simp)
    have hne : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨T, hT⟩ := (hFug X hne).2 ((isSpectral_iff_zmod_isSpectral X).2 (ZMod.isSpectral_iff.2 ⟨Y, hXY⟩))
    have hmul : X.card * T.card = b := by
      have := Fintype.card_of_bijective hT
      simpa [ZMod.card] using this
    exact ⟨T.card, by rw [← hXc]; exact hmul.symm⟩
  by_cases hpB : PureOne B w
  · obtain ⟨hcA, hcB, hrow'⟩ := erasure hrow hcol hA hB hc hb hp2 hpB hρ hp.out.pos
    obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 hcA hcB hc hrow'
    exact hclose (by rw [Finset.card_image_of_injOn hinj, hcA]) hsp
  · have hpA : PureOne A z := (pureOne_iff_not_pureOne hrow hcol hA hB hc hb).2 hpB
    obtain ⟨hcB, hcA, hrow'⟩ := erasure hcol hrow hB hA hc hb hp2 hpA hρ hp.out.pos
    obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 hcB hcA hc hrow'
    exact hclose (by rw [Finset.card_image_of_injOn hinj, hcB]) hsp

end TilingCanons
