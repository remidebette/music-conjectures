module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCoprimeFactor
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Two reductions of Fuglede's conjecture to a shorter pulse cycle

Let `N = l M`, and let Fuglede's conjecture hold on `ℤ/M`. A nonempty spectral set `A` of `ℤ/N`
tiles in two cases:

* one of its spectra lies in one class modulo `l` (`exists_isTiling_of_spectrum_class`): then `A`
  is sent one to one to a spectral set of `ℤ/M`;
* `A` is a union of classes modulo `M` (`exists_isTiling_of_periodic`): then its image in `ℤ/M` is
  spectral, its spectrum being taken in a class of the spectrum of `A` modulo `l` that is large
  enough.

In both cases a tiling of `ℤ/M` by the image is lifted to `ℤ/N`.

**Source.** G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, *On the discrete Fuglede and Pompeiu
problems*, Analysis & PDE 13 (2020), arXiv:1807.02844v3:
Lemma 4.4 p. 12 (the first case) and Proposition 4.8 p. 13 (the second).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

variable {N M l : ℕ} [NeZero N] [NeZero M]

omit [NeZero M] in
/-- A tiling of `ℤ/M` lifts to `ℤ/N`, for `M ∣ N`: a set that `ℤ/N → ℤ/M` maps one to one onto a
tile is a tile, with the whole preimage of the partner. -/
theorem isTiling_of_image_castHom (hM : M ∣ N) {X : Finset (ZMod N)} {T : Finset (ZMod M)}
    (hinj : Set.InjOn (ZMod.castHom hM (ZMod M)) X)
    (h : IsTiling (X.image (ZMod.castHom hM (ZMod M))) T) :
    IsTiling X (Finset.univ.filter fun x => ZMod.castHom hM (ZMod M) x ∈ T) := by
  classical
  rw [isTiling_iff_existsUnique] at h ⊢
  intro x
  obtain ⟨⟨a', t⟩, ⟨hmem, hsum⟩, huniq⟩ := h (ZMod.castHom hM (ZMod M) x)
  obtain ⟨ha', ht⟩ := Finset.mem_product.1 hmem
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
  refine ⟨(a, x - a), ⟨Finset.mem_product.2 ⟨ha, ?_⟩, by simp⟩, ?_⟩
  · rw [Finset.mem_filter, map_sub, ← hsum]
    exact ⟨Finset.mem_univ _, by simpa using ht⟩
  · rintro ⟨b, c⟩ ⟨hbc, hs⟩
    obtain ⟨hb, hc⟩ := Finset.mem_product.1 hbc
    have h1 := huniq (ZMod.castHom hM (ZMod M) b, ZMod.castHom hM (ZMod M) c)
      ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb, (Finset.mem_filter.1 hc).2⟩, by
        rw [← hs, map_add]⟩
    have h2 : b = a := hinj hb ha (congrArg Prod.fst h1)
    subst h2
    rw [← hs]
    simp

/-- The preimage in `ℤ/N` of a tile of `ℤ/M` is a tile. -/
theorem exists_isTiling_preimage (hM : M ∣ N) {A' T : Finset (ZMod M)} (h : IsTiling A' T) :
    ∃ C, IsTiling (Finset.univ.filter fun x : ZMod N => ZMod.castHom hM (ZMod M) x ∈ A') C := by
  classical
  have hsec : ∀ t : ZMod M, ZMod.castHom hM (ZMod M) ((t.val : ℕ) : ZMod N) = t := fun t => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨T.image fun t => ((t.val : ℕ) : ZMod N), (isTiling_of_image_castHom hM ?_ ?_).symm⟩
  · intro x hx y hy hxy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [hsec, hsec] at hxy
    rw [hxy]
  · have h1 : (T.image fun t => ((t.val : ℕ) : ZMod N)).image (ZMod.castHom hM (ZMod M)) = T := by
      ext x
      simp only [Finset.mem_image, exists_exists_and_eq_and, hsec, exists_eq_right]
    rw [h1]
    exact h.symm

/-- The character of `ℤ/l M` at a multiple of `l` is a character of `ℤ/M`. -/
theorem stdAddChar_mul_mul (hN : N = l * M) (hM : M ∣ N) (a : ZMod N) (t : ℤ) :
    stdAddChar (a * ((l * t : ℤ) : ZMod N)) =
      stdAddChar (ZMod.castHom hM (ZMod M) a * (t : ZMod M)) := by
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective a
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => NeZero.ne N (by rw [hN, h0, zero_mul])
  rw [map_intCast, ← Int.cast_mul, ← Int.cast_mul, stdAddChar_coe, stdAddChar_coe]
  congr 1
  rw [hN]
  push_cast
  field_simp

theorem eq_intCast_mul_of_dvd {x : ZMod N} (h : l ∣ x.val) :
    x = ((l * ((x.val / l : ℕ) : ℤ) : ℤ) : ZMod N) := by
  rw [← Nat.cast_mul, Nat.mul_div_cancel' h, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Frequencies of `ℤ/l M` that agree modulo `l` give frequencies of `ℤ/M`. -/
theorem isSpectral_of_dvd_sub {A' : Finset (ZMod M)} (hA' : A'.Nonempty) {B : Finset (ZMod N)}
    (hcard : A'.card = B.card) (hB : ∀ b ∈ B, ∀ b' ∈ B, l ∣ (b - b').val)
    (h : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ∀ t : ℤ, b - b' = ((l * t : ℤ) : ZMod N) →
      ∑ a ∈ A', stdAddChar (a * (t : ZMod M)) = 0) : TilingCanons.IsSpectral A' := by
  classical
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.1 (hcard ▸ hA'.card_pos)
  set c : ZMod N → ℤ := fun b => ((b - b₀).val / l : ℕ) with hc
  have hdiff : ∀ b ∈ B, ∀ b' ∈ B, b - b' = ((l * (c b - c b') : ℤ) : ZMod N) := by
    intro b hb b' hb'
    rw [mul_sub, Int.cast_sub, hc, ← eq_intCast_mul_of_dvd (hB b hb b₀ hb₀),
      ← eq_intCast_mul_of_dvd (hB b' hb' b₀ hb₀)]
    ring
  have hsum : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      ∑ a ∈ A', stdAddChar (a * ((c b : ZMod M) - (c b' : ZMod M))) = 0 := by
    intro b hb b' hb' hne
    rw [← Int.cast_sub]
    exact h b hb b' hb' hne _ (hdiff b hb b' hb')
  have hinj : Set.InjOn (fun b => (c b : ZMod M)) B := by
    intro b hb b' hb' hbb
    by_contra hne
    have := hsum b hb b' hb' hne
    simp only at hbb
    rw [hbb, sub_self] at this
    simp [hA'.ne_empty] at this
  refine ⟨B.image fun b => (c b : ZMod M), by rw [Finset.card_image_of_injOn hinj, hcard], ?_⟩
  intro x hx y hy hxy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
  exact hsum b hb b' hb' fun he => hxy (by rw [he])

/-- **First reduction.** A spectral set of `ℤ/l M` with a spectrum inside one class modulo `l`
tiles, if Fuglede's conjecture holds on `ℤ/M`. -/
theorem exists_isTiling_of_spectrum_class (hN : N = l * M) (hF : FugledeOnClock M)
    {A B : Finset (ZMod N)} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hB : ∀ b ∈ B, ∀ b' ∈ B, l ∣ (b - b').val) : ∃ C, IsTiling A C := by
  classical
  have hM : M ∣ N := ⟨l, by rw [hN, mul_comm]⟩
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.1 (h.card_eq ▸ hA.card_pos)
  have hinj : Set.InjOn (ZMod.castHom hM (ZMod M)) A := by
    intro a ha a' ha' haa
    by_contra hne
    have h1 := h.symm.sum_stdAddChar_sub_eq_zero ha ha' hne
    have h2 : ∀ b ∈ B, stdAddChar (b * (a - a')) = stdAddChar (b₀ * (a - a')) := by
      intro b hb
      have h3 : stdAddChar ((a - a') * (b - b₀)) = (1 : ℂ) := by
        rw [eq_intCast_mul_of_dvd (hB b hb b₀ hb₀), stdAddChar_mul_mul hN hM, map_sub, haa,
          sub_self, zero_mul, AddChar.map_zero_eq_one]
      rw [show b * (a - a') = b₀ * (a - a') + (a - a') * (b - b₀) by ring,
        AddChar.map_add_eq_mul, h3, mul_one]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact (Finset.card_pos.2 ⟨b₀, hb₀⟩).ne' h1
    · have := AddChar.norm_apply (stdAddChar (N := N)) (b₀ * (a - a'))
      rw [h1, norm_zero] at this
      exact zero_ne_one this
  have hspec : TilingCanons.IsSpectral (A.image (ZMod.castHom hM (ZMod M))) := by
    refine isSpectral_of_dvd_sub (l := l) (B := B) (hA.image _)
      (by rw [Finset.card_image_of_injOn hinj, h.card_eq]) hB fun b hb b' hb' hne t ht => ?_
    rw [Finset.sum_image hinj, ← h.sum_stdAddChar_sub_eq_zero hb hb' hne]
    exact Finset.sum_congr rfl fun a _ => by rw [ht, stdAddChar_mul_mul hN hM]
  obtain ⟨T, hT⟩ := (hF _ (hA.image _)).2 hspec
  exact ⟨_, isTiling_of_image_castHom hM hinj hT⟩

/-- **Second reduction.** A spectral set of `ℤ/l M` that is a union of classes modulo `M` tiles, if
Fuglede's conjecture holds on `ℤ/M`. -/
theorem exists_isTiling_of_periodic (hN : N = l * M) (hF : FugledeOnClock M)
    {A B : Finset (ZMod N)} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hper : ∀ a ∈ A, ∀ x : ZMod N, x.val % M = a.val % M → x ∈ A) : ∃ C, IsTiling A C := by
  classical
  have hM : M ∣ N := ⟨l, by rw [hN, mul_comm]⟩
  have hl : 0 < l := Nat.pos_of_ne_zero fun h0 => NeZero.ne N (by rw [hN, h0, zero_mul])
  set π := ZMod.castHom hM (ZMod M) with hπ
  have hcast : ∀ x y : ZMod N, π x = π y ↔ x.val % M = y.val % M := by
    intro x y
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast,
      ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hA' : A = Finset.univ.filter fun x => π x ∈ A.image π := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun hx => ⟨Finset.mem_univ _, x, hx, rfl⟩, fun ⟨_, a, ha, hax⟩ => ?_⟩
    exact hper a ha x ((hcast x a).1 hax.symm)
  have hfib : ∀ a' ∈ A.image π, (A.filter fun a => π a = a').card = l := by
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    have h1 : (A.filter fun x => π x = π a) = grid a M := by
      ext x
      rw [Finset.mem_filter, mem_grid_iff_mod_eq hM, hcast]
      exact ⟨fun hx => hx.2, fun hx => ⟨hper a ha x hx, hx⟩⟩
    rw [h1, card_grid _ hM, hN, Nat.mul_div_cancel _ (NeZero.pos M)]
  have hcard : A.card = l * (A.image π).card := by
    rw [Finset.card_eq_sum_card_image π A, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul, mul_comm]
  -- one class of the spectrum modulo `l` is large enough
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := B)
    (t := Finset.range l) (f := fun b => b.val % l) (n := (A.image π).card)
    (fun b _ => Finset.mem_range.2 (Nat.mod_lt _ hl)) ⟨0, Finset.mem_range.2 hl⟩
    (by rw [Finset.card_range, ← hcard, h.card_eq])
  obtain ⟨B₁, hB₁, hB₁card⟩ := Finset.exists_subset_card_eq hy
  have hspec : TilingCanons.IsSpectral (A.image π) := by
    refine isSpectral_of_dvd_sub (l := l) (B := B₁) (hA.image _) hB₁card.symm ?_ ?_
    · intro b hb b' hb'
      exact (dvd_val_sub_iff ⟨M, hN⟩ b b').2 ((Finset.mem_filter.1 (hB₁ hb)).2.trans
        (Finset.mem_filter.1 (hB₁ hb')).2.symm)
    · intro b hb b' hb' hne t ht
      have h1 := h.sum_stdAddChar_sub_eq_zero (Finset.mem_filter.1 (hB₁ hb)).1
        (Finset.mem_filter.1 (hB₁ hb')).1 hne
      rw [ht, ← Finset.sum_fiberwise_of_maps_to (s := A) (t := A.image π) (g := π)
        (fun a ha => Finset.mem_image_of_mem _ ha)] at h1
      rw [Finset.sum_congr rfl (g := fun a' => (l : ℂ) * stdAddChar (a' * (t : ZMod M)))] at h1
      · rw [← Finset.mul_sum] at h1
        exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hl.ne')
      · intro a' ha'
        rw [Finset.sum_congr rfl (g := fun _ => stdAddChar (a' * (t : ZMod M))),
          Finset.sum_const, hfib a' ha', nsmul_eq_mul]
        intro a ha
        rw [stdAddChar_mul_mul hN hM, ← (Finset.mem_filter.1 ha).2]
  obtain ⟨T, hT⟩ := (hF _ (hA.image _)).2 hspec
  rw [hA']
  exact exists_isTiling_preimage hM hT

end TilingCanons
