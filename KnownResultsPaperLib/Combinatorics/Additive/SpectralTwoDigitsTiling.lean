module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralTwoDigits

/-!
# A spectrum with two base-`p` digits has a common complement

Let `p` be an odd prime and `b` prime to `p`, and let `ℤ/b` have common complements
(`TilingCanons.HasCommonComplements`). In `ℤ/p² b` all the sets with one spectrum `Λ` of size `p c`,
with `p ∤ c` and `b < p c`, have a complement in common
(`TilingCanons.hasCommonComplement_of_twoDigits`). It is `C_J × D`: `C_J` is the set of the residues
modulo `p ^ 2` with one base-`p` digit free, the digit that is not a level of the spectrum, and `D` is
the common complement for a set of `ℤ/b` read off `Λ`.

The number `c` divides `b` (`TilingCanons.card_dvd_of_twoDigits`): the erasure of a digit gives a
spectral set of size `c` of `ℤ/b`, which tiles.

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, Proposition 7 pp. 7-8, for `n = 2` and
`v = 1`. The steps are in `SpectralTwoDigits.lean`; this file goes back to the cycle.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow TwoDigits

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

/-- **The sets with a spectrum with two base-`p` digits have a common complement**, given common
complements in `ℤ/b`. -/
theorem hasCommonComplement_of_twoDigits_aux (hpb : p.Coprime b) (hp2 : p ≠ 2)
    {B : Finset (ZMod (p ^ (1 + 1) * b))} (hB : B.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c)
    (hD : ∀ Y₀ : Finset (ZMod b), ∃ D : Finset (ZMod b), D.card * c = b ∧
      ∀ X : Finset (ZMod b), ZMod.IsSpectralPair X Y₀ → X.card = c →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂) :
    HasCommonComplement B := by
  classical
  have hpb' : (p ^ (1 + 1)).Coprime b := hpb.pow_left _
  set z := modP (p ^ (1 + 1)) b
  set x := modB (p ^ (1 + 1)) b
  set w : ZMod (p ^ (1 + 1) * b) → ZMod (p ^ (1 + 1)) := fun t =>
    modP (p ^ (1 + 1)) b t * (invB p (1 + 1) b : ZMod (p ^ (1 + 1)))
  set y : ZMod (p ^ (1 + 1) * b) → ZMod b := fun t =>
    modB (p ^ (1 + 1)) b t * (invP (p ^ (1 + 1)) b : ZMod b)
  have horth : ∀ A : Finset (ZMod (p ^ (1 + 1) * b)), ZMod.IsSpectralPair A B →
      RowOrth A B x y (1 + 1) z w ∧ RowOrth B A y x (1 + 1) w z :=
    fun A h => rowOrth_of_isSpectralPair hpb h
  have hval : ∀ s < p, ((s : ℕ) : ZMod (p ^ (1 + 1))).val % p = s := fun _ => val_natCast_mod
  -- the complement, from the levels of the spectrum
  have hmain : ∀ (C : Finset (ZMod (p ^ (1 + 1)))) (Y₀ : Finset (ZMod b)), C.card = p →
      (∀ A : Finset (ZMod (p ^ (1 + 1) * b)), ZMod.IsSpectralPair A B → ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
        z a - z a' ∈ (C ×ˢ C).image (fun q => q.1 - q.2) →
        ∃ X : Finset (ZMod b), X.card = c ∧ x a ∈ X ∧ x a' ∈ X ∧ x a ≠ x a' ∧
          ZMod.IsSpectralPair X Y₀) → HasCommonComplement B := by
    intro C Y₀ hC hcoll
    obtain ⟨D, hDc, hDp⟩ := hD Y₀
    refine ⟨Finset.univ.filter fun t => z t ∈ C ∧ x t ∈ D, fun A _ h =>
      isTiling_of_card_of_inj ?_ ?_⟩
    · rw [card_filter_modP_modB hpb', hC, h.card_eq, hB]
      calc p * c * (p * D.card) = p ^ (1 + 1) * (D.card * c) := by ring
        _ = p ^ (1 + 1) * b := by rw [hDc]
    · intro a ha a' ha' t ht t' ht' heq
      by_contra haa
      obtain ⟨htC, htD⟩ := (Finset.mem_filter.1 ht).2
      obtain ⟨ht'C, ht'D⟩ := (Finset.mem_filter.1 ht').2
      have hd : a - a' = t' - t := by linear_combination heq
      have hz : z a - z a' = z t' - z t := by rw [← map_sub, ← map_sub, hd]
      have hx : x a - x a' = x t' - x t := by rw [← map_sub, ← map_sub, hd]
      obtain ⟨X, hXc, hxa, hxa', hxx, hX⟩ := hcoll A h a ha a' ha' haa (by
        rw [hz]
        exact Finset.mem_image.2 ⟨(z t', z t), Finset.mem_product.2 ⟨ht'C, htC⟩, rfl⟩)
      exact hxx (hDp X hX hXc _ hxa _ hxa' _ ht'D _ htD hx)
  by_cases hpB : PureOne B w
  · -- level 1 in the columns: one free digit, the low one
    refine hmain ((Finset.range p).image fun s => ((s : ℕ) : ZMod (p ^ (1 + 1))))
      ((B.filter fun β => (w β).val % p = 0).image y) ?_ ?_
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro s hs s' hs' hss
      have := congrArg (fun t => t.val % p) hss
      dsimp only at this
      rwa [hval s (Finset.mem_range.1 hs), hval s' (Finset.mem_range.1 hs')] at this
    · intro A h a ha a' ha' haa hmem
      obtain ⟨hrow, hcol⟩ := horth A h
      refine exists_isSpectralPair_of_pureOne_right hrow hcol (h.card_eq.trans hB) hB hc hb hp2 hpB ha ha' haa ?_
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
          hval s₂ (Finset.mem_range.1 hs₂)]
        exact hss
  · -- level 1 in the rows: one free digit, the high one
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
    · intro A h a ha a' ha' haa hmem
      obtain ⟨hrow, hcol⟩ := horth A h
      have hA := h.card_eq.trans hB
      have hpA : PureOne A z := (pureOne_iff_not_pureOne hrow hcol hA hB hc hb).2 hpB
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
`p ∤ c`, `b < p c`) and `ℤ/b` has common complements, then `c ∣ b`. -/
theorem card_dvd_of_twoDigits {N p b c : ℕ} [NeZero N] [hp : Fact p.Prime] [NeZero b]
    (hN : N = p ^ (1 + 1) * b) (hpb : p.Coprime b) (hp2 : p ≠ 2)
    {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c)
    (hF : HasCommonComplements b) : c ∣ b := by
  subst hN
  classical
  have hB : B.card = p * c := by rw [← h.card_eq, hA]
  obtain ⟨hrow, hcol⟩ := rowOrth_of_isSpectralPair (e := 1 + 1) hpb h
  have hρ : ∀ α < p, ((α : ℕ) : ZMod (p ^ (1 + 1))).val % p = α := fun _ => val_natCast_mod
  have hclose : ∀ {X : Finset (ZMod b)} {Y : Finset (ZMod b)},
      X.card = c → ZMod.IsSpectralPair X Y → c ∣ b := by
    intro X Y hXc hXY
    have hne : X.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => hc (by
      rw [← hXc, h0]; exact dvd_zero p))
    obtain ⟨T, hT⟩ := (hF Y).exists_isTiling hne hXY
    exact ⟨T.card, by rw [← hXc, hT.card_mul_card]⟩
  by_cases hpB : PureOne B
      fun t => modP (p ^ (1 + 1)) b t * (invB p (1 + 1) b : ZMod (p ^ (1 + 1)))
  · obtain ⟨hcA, hcB, hrow'⟩ := erasure hrow hcol hA hB hc hb hp2 hpB hρ hp.out.pos
    obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 hcA hcB hc hrow'
    exact hclose (by rw [Finset.card_image_of_injOn hinj, hcA]) hsp
  · have hpA := (pureOne_iff_not_pureOne hrow hcol hA hB hc hb).2 hpB
    obtain ⟨hcB, hcA, hrow'⟩ := erasure hcol hrow hB hA hc hb hp2 hpA hρ hp.out.pos
    obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 hcB hcA hc hrow'
    exact hclose (by rw [Finset.card_image_of_injOn hinj, hcB]) hsp

/-- **Two digits in base `p`.** On `n = p ^ 2 * b` pulses, `p` an odd prime prime to `b`, let `ℤ/b`
have common complements. A spectrum of size `p c`, with `p ∤ c` and `b < p c`, has a common
complement. -/
theorem hasCommonComplement_of_twoDigits {n p b c : ℕ} [NeZero n] [NeZero b] (hn : n = p ^ 2 * b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b) (hF : HasCommonComplements b)
    {Λ : Finset (ZMod n)} (hΛ : Λ.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c) :
    HasCommonComplement Λ := by
  have := Fact.mk hp
  subst hn
  refine hasCommonComplement_of_imp fun A hA h => ?_
  obtain ⟨d, hd⟩ := card_dvd_of_twoDigits rfl hpb hp2 h (h.card_eq.trans hΛ) hc hb hF
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => hc (h0 ▸ dvd_zero p)
  refine hasCommonComplement_of_twoDigits_aux hpb hp2 hΛ hc hb fun Y₀ => ?_
  by_cases h0 : ∃ X : Finset (ZMod b), ZMod.IsSpectralPair X Y₀ ∧ X.card = c
  · obtain ⟨X₀, hX₀, hXc⟩ := h0
    obtain ⟨D, hD⟩ := hF Y₀
    have hne : ∀ X : Finset (ZMod b), X.card = c → X.Nonempty := fun X hX =>
      Finset.card_pos.1 (hX ▸ hc0)
    refine ⟨D, by rw [← hXc, mul_comm, (hD X₀ (hne X₀ hXc) hX₀).card_mul_card], ?_⟩
    intro X hX hXc x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ he
    have h1 := (hD X (hne X hXc) hX).injective (a₁ := (⟨x₁, hx₁⟩, ⟨d₂, hd₂⟩))
      (a₂ := (⟨x₂, hx₂⟩, ⟨d₁, hd₁⟩)) (by linear_combination he)
    exact congrArg (fun u => (u.1 : ZMod b)) h1
  · obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (ZMod b)))
      (n := d) (by
        rw [Finset.card_univ, ZMod.card]
        exact Nat.le_of_dvd (NeZero.pos b) ⟨c, by rw [mul_comm]; exact hd⟩)
    exact ⟨D, by rw [hD, mul_comm]; exact hd.symm, fun X hX hXc => absurd ⟨X, hX, hXc⟩ h0⟩

end TilingCanons
