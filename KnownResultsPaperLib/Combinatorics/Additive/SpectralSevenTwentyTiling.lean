module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyFullClasses

/-!
# Full classes modulo 80 or 144 imply tiling for 60 onsets on 720 pulses

We prove that for a spectral pair `(A, B)` of size `60` on `ℤ/720`:

1. **Order-`p` full-class tiling** (`TilingCanons.isTiling_of_full_B_ord_p`,
   `TilingCanons.isTiling_of_full_A_ord_p`): covers
   - `B` full mod `144` (size `5`, order `5`),
   - `A` full mod `144` (size `5`, order `5`),
   - `B` full mod `80` (size `3`, order `3`),
   - `A` full mod `80` (size `3`, order `3`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

/-- **Full classes of `B` mod `m` of order `p` imply `A` tiles.**
When `n = p^e * m` (`p` odd prime, `p ∤ m`, `m.primeFactors.card ≤ 2`), `|A| = |B| = p * c`
with `p ∤ c`, and every nonempty class of `B` modulo `m` has size `p` and lies in one class
modulo `p^(e-1) * m`, `A` tiles `ℤ/n`. -/
theorem isTiling_of_full_B_ord_p {p e m c : ℕ} [NeZero m] [NeZero (p ^ e * m)]
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpm : ¬ p ∣ m)
    (hm2 : m.primeFactors.card ≤ 2) {A B : Finset (ZMod (p ^ e * m))}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = p * c) (hc : ¬ p ∣ c)
    (hB_full : ∀ r : ℕ, (B.filter fun b => b.val % m = r % m).card = 0 ∨
      (B.filter fun b => b.val % m = r % m).card = p)
    (hB_mod : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁.val % m = b₂.val % m →
      b₁.val % (p ^ (e - 1) * m) = b₂.val % (p ^ (e - 1) * m)) :
    ∃ T : Finset (ZMod (p ^ e * m)), IsTiling A T := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : 0 < m := NeZero.pos m
  have hp0 : 0 < p := hp.pos
  have hpe : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  set M := p ^ (e - 1) * m with hM_def
  have hM0 : 0 < M := Nat.mul_pos (pow_pos hp0 _) hm0
  have hn_eq : p ^ e * m = p * M := by rw [hpe, mul_assoc, hM_def]
  have hmdvd : m ∣ p ^ e * m := dvd_mul_left m (p ^ e)
  have hcop_pm : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.2 hpm).pow_left e
  -- Pick the unique representative of each nonempty class of `B` mod `m` with `val < M`.
  let B' : Finset (ZMod (p ^ e * m)) := B.filter fun b => b.val < M
  have hB_shift : ∀ b ∈ B, ∀ k : ℕ, k < p → b + ((k * M : ℕ) : ZMod (p ^ e * m)) ∈ B := by
    intro b hb k hk
    have hcl := hB_full b.val
    have hpos : (B.filter fun x => x.val % m = b.val % m).card ≠ 0 :=
      (Finset.card_pos.2 ⟨b, (Finset.mem_filter (p := fun x => x.val % m = b.val % m)).2 ⟨hb, rfl⟩⟩).ne'
    have hcard_p : (B.filter fun x => x.val % m = b.val % m).card = p := hcl.resolve_left hpos
    let G : Finset (ZMod (p ^ e * m)) :=
      (Finset.range p).image fun j => ((b.val % M + j * M : ℕ) : ZMod (p ^ e * m))
    have hG_card : G.card = p := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : b.val % M + j₁ * M < p ^ e * m :=
        calc b.val % M + j₁ * M < M + j₁ * M := Nat.add_lt_add_right (Nat.mod_lt b.val hM0) _
          _ = (j₁ + 1) * M := by ring
          _ ≤ p * M := Nat.mul_le_mul_right M (Nat.lt_iff_add_one_le.1 (Finset.mem_range.1 hj₁))
          _ = p ^ e * m := hn_eq.symm
      have h2 : b.val % M + j₂ * M < p ^ e * m :=
        calc b.val % M + j₂ * M < M + j₂ * M := Nat.add_lt_add_right (Nat.mod_lt b.val hM0) _
          _ = (j₂ + 1) * M := by ring
          _ ≤ p * M := Nat.mul_le_mul_right M (Nat.lt_iff_add_one_le.1 (Finset.mem_range.1 hj₂))
          _ = p ^ e * m := hn_eq.symm
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      exact Nat.eq_of_mul_eq_mul_right hM0 (Nat.add_left_cancel hval)
    have hsub : (B.filter fun x => x.val % m = b.val % m) ⊆ G := by
      intro x hx
      have hxB := (Finset.mem_filter.1 hx).1
      have hxm := (Finset.mem_filter.1 hx).2
      have hxM := hB_mod x hxB b hb hxm
      refine Finset.mem_image.2 ⟨x.val / M, Finset.mem_range.2 ?_, ?_⟩
      · have hlt : x.val < p * M := hn_eq ▸ x.val_lt
        exact (Nat.div_lt_iff_lt_mul hM0).2 hlt
      · rw [← hxM, mul_comm (x.val / M) M, Nat.mod_add_div, ZMod.natCast_zmod_val]
    have heq_G : (B.filter fun x => x.val % m = b.val % m) = G :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_p, hG_card])
    let t := (b.val / M + k) % p
    have hmem : ((b.val % M + t * M : ℕ) : ZMod (p ^ e * m)) ∈ G :=
      Finset.mem_image.2 ⟨t, Finset.mem_range.2 (Nat.mod_lt _ hp0), rfl⟩
    have hcast_eq : ((b.val % M + t * M : ℕ) : ZMod (p ^ e * m)) = b + ((k * M : ℕ) : ZMod (p ^ e * m)) := by
      have hdiv : ((t * M : ℕ) : ZMod (p ^ e * m)) = (((b.val / M + k) * M : ℕ) : ZMod (p ^ e * m)) := by
        rw [ZMod.natCast_eq_natCast_iff']
        have hmod : (b.val / M + k) % p * M = ((b.val / M + k) * M) % (p * M) :=
          (Nat.mul_mod_mul_right _ _ _).symm
        rw [← hn_eq] at hmod
        rw [hmod, Nat.mod_mod]
      rw [Nat.cast_add, hdiv, add_mul, Nat.cast_add, ← add_assoc, ← Nat.cast_add,
        mul_comm (b.val / M) M, Nat.mod_add_div, ZMod.natCast_zmod_val]
    rw [hcast_eq, ← heq_G] at hmem
    exact (Finset.mem_filter.1 hmem).1
  have hbi : B = (Finset.range p).biUnion fun k => B'.image fun b => b + ((k * M : ℕ) : ZMod (p ^ e * m)) := by
    ext x
    constructor
    · intro hx
      let j := (p - x.val / M) % p
      let b := x + ((j * M : ℕ) : ZMod (p ^ e * m))
      have hbB : b ∈ B := hB_shift x hx j (Nat.mod_lt _ hp0)
      have hb_lt : b.val < M := by
        have h1 : b.val = (x.val + j * M) % (p ^ e * m) := by
          dsimp [b]; conv_lhs => rw [← ZMod.natCast_zmod_val x]
          rw [← Nat.cast_add, ZMod.val_natCast]
        have h2 : x.val = x.val % M + (x.val / M) * M := by
          linarith [Nat.div_add_mod x.val M]
        have h3 : (x.val + j * M) % (p ^ e * m) = x.val % M := by
          have hq_lt : x.val / M < p := (Nat.div_lt_iff_lt_mul hM0).2 (hn_eq ▸ x.val_lt)
          have hj_dv : p ∣ x.val / M + j := by
            dsimp [j]
            by_cases hz : x.val / M = 0
            · simp [hz]
            · rw [Nat.mod_eq_of_lt (Nat.sub_lt hp0 (Nat.pos_of_ne_zero hz))]
              exact ⟨1, by omega⟩
          obtain ⟨q, hq⟩ := hj_dv
          have harg : x.val + j * M = x.val % M + q * (p * M) := by
            calc x.val + j * M = x.val % M + (x.val / M + j) * M := by rw [add_mul, ← add_assoc, ← h2]
              _ = x.val % M + q * (p * M) := by rw [hq]; ring
          calc (x.val + j * M) % (p ^ e * m)
              = (x.val % M + q * (p * M)) % (p * M) := by
                rw [harg]; exact congrArg ((x.val % M + q * (p * M)) % ·) hn_eq
            _ = x.val % M := by
                rw [Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt x.val hM0) (Nat.le_mul_of_pos_left M hp0))]
        rw [h1, h3]; exact Nat.mod_lt x.val hM0
      refine Finset.mem_biUnion.2 ⟨x.val / M, Finset.mem_range.2
        ((Nat.div_lt_iff_lt_mul hM0).2 (hn_eq ▸ x.val_lt)),
        Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hbB, hb_lt⟩, ?_⟩⟩
      dsimp [b]
      rw [add_assoc, ← Nat.cast_add, ← add_mul]
      have hq_lt : x.val / M < p := (Nat.div_lt_iff_lt_mul hM0).2 (hn_eq ▸ x.val_lt)
      have hsum_dv : p ∣ j + x.val / M := by
        dsimp [j]
        by_cases hz : x.val / M = 0
        · simp [hz]
        · have hsub_lt : p - x.val / M < p := Nat.sub_lt hp0 (Nat.pos_of_ne_zero hz)
          rw [Nat.mod_eq_of_lt hsub_lt]
          exact ⟨1, by omega⟩
      obtain ⟨q, hq⟩ := hsum_dv
      rw [hq, show p * q * M = q * (p * M) by ring, ← hn_eq, Nat.cast_mul, ZMod.natCast_self,
        mul_zero, add_zero]
    · intro hx
      obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hmem
      exact hB_shift b (Finset.mem_filter.1 hb).1 k (Finset.mem_range.1 hk)
  have hval_add : ∀ {b : ZMod (p ^ e * m)} {k : ℕ}, b.val < M → k < p →
      (b + ((k * M : ℕ) : ZMod (p ^ e * m))).val = b.val + k * M := by
    intro b k hb hk
    have hlt : b.val + k * M < p ^ e * m :=
      calc b.val + k * M < M + k * M := Nat.add_lt_add_right hb _
        _ = (k + 1) * M := by ring
        _ ≤ p * M := Nat.mul_le_mul_right M (Nat.lt_iff_add_one_le.1 hk)
        _ = p ^ e * m := hn_eq.symm
    conv_lhs => rw [← ZMod.natCast_zmod_val b]
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
  have hdisj : Set.PairwiseDisjoint (Finset.range p : Set ℕ) fun k =>
      B'.image fun b => b + ((k * M : ℕ) : ZMod (p ^ e * m)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    refine Finset.disjoint_left.2 fun x hx₁ hx₂ => hne ?_
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨b₂, hb₂, heq⟩ := Finset.mem_image.1 hx₂
    have hval := congrArg ZMod.val heq
    rw [hval_add (Finset.mem_filter.1 hb₂).2 (Finset.mem_range.1 hk₂),
        hval_add (Finset.mem_filter.1 hb₁).2 (Finset.mem_range.1 hk₁)] at hval
    have hdiv1 : (b₁.val + k₁ * M) / M = k₁ := by
      rw [Nat.add_mul_div_right _ _ hM0, Nat.div_eq_of_lt (Finset.mem_filter.1 hb₁).2, zero_add]
    have hdiv2 : (b₂.val + k₂ * M) / M = k₂ := by
      rw [Nat.add_mul_div_right _ _ hM0, Nat.div_eq_of_lt (Finset.mem_filter.1 hb₂).2, zero_add]
    rw [hval] at hdiv2; exact hdiv1.symm.trans hdiv2
  have hB'_card : B'.card = c := by
    have hcard_sum : B.card = p * B'.card := by
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion hdisj]
      rw [Finset.sum_congr rfl fun k _ => Finset.card_image_of_injective _ (add_left_injective _)]
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [← h.card_eq, hA] at hcard_sum
    exact Nat.eq_of_mul_eq_mul_left hp0 hcard_sum.symm
  -- Each class `A_s` modulo `p` is orthogonal under `B'`, hence has size `= c`.
  let As : ℕ → Finset (ZMod (p ^ e * m)) := fun s => A.filter fun a => a.val % p = s
  have hAs_orth : ∀ s : ℕ, ∀ a₁ ∈ As s, ∀ a₂ ∈ As s, a₁ ≠ a₂ →
      ∑ b ∈ B', stdAddChar ((a₁ - a₂) * b) = 0 := by
    intro s a₁ ha₁ a₂ ha₂ hne
    have h1 := (Finset.mem_filter.1 ha₁).2
    have h2 := (Finset.mem_filter.1 ha₂).2
    have hpdv : p ∣ (a₁ - a₂).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hpdn : p ∣ p ^ e * m := ⟨M, hn_eq⟩
      have hcast : ((a₁ - a₂).val : ZMod p) = (a₁.val : ZMod p) - (a₂.val : ZMod p) := by
        have h0 : ZMod.castHom hpdn (ZMod p) (a₁ - a₂) = ((a₁ - a₂).val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (a₁ - a₂)]
          exact map_natCast _ _
        rw [← h0, map_sub]
        conv_lhs => rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂]
        simp only [map_natCast]
      rw [hcast, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
      exact h1.trans h2.symm
    have h0 := h.symm.sum_stdAddChar_sub_eq_zero (Finset.mem_filter.1 ha₁).1 (Finset.mem_filter.1 ha₂).1 hne
    rw [hbi, Finset.sum_biUnion hdisj] at h0
    have hterm : ∀ k ∈ Finset.range p,
        ∑ b ∈ B'.image (fun b => b + ((k * M : ℕ) : ZMod (p ^ e * m))), stdAddChar (b * (a₁ - a₂)) =
          ∑ b ∈ B', stdAddChar ((a₁ - a₂) * b) := by
      intro k _
      rw [Finset.sum_image (fun x _ y _ heq => add_right_cancel heq)]
      refine Finset.sum_congr rfl fun b _ => ?_
      obtain ⟨q, hq⟩ := hpdv
      have hzero : (a₁ - a₂) * ((k * M : ℕ) : ZMod (p ^ e * m)) = 0 := by
        rw [← ZMod.natCast_zmod_val (a₁ - a₂), hq, ← Nat.cast_mul,
          show p * q * (k * M) = q * k * (p * M) by ring, ← hn_eq, Nat.cast_mul,
          ZMod.natCast_self, mul_zero]
      rw [mul_comm (b + _), mul_add, hzero, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 hp0.ne')
  have hAs_le : ∀ s : ℕ, (As s).card ≤ c := by
    intro s
    let v : As s → B' → ℂ := fun a b => stdAddChar (a.1 * b.1)
    have hli : LinearIndependent ℂ v := by
      refine Fintype.linearIndependent_iff.2 fun f hf a => ?_
      have hdot : ∑ b : B', (∑ a' : As s, f a' * stdAddChar (a'.1 * b.1)) *
          starRingEnd ℂ (stdAddChar (a.1 * b.1)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hfb := congrFun hf b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hfb
        rw [hfb, zero_mul]
      simp_rw [Finset.sum_mul] at hdot
      rw [Finset.sum_comm] at hdot
      have hinner : ∀ a' : As s, ∑ b : B', f a' * stdAddChar (a'.1 * b.1) *
            starRingEnd ℂ (stdAddChar (a.1 * b.1)) =
          if a' = a then f a * (B'.card : ℂ) else 0 := by
        intro a'
        have hsimp : ∑ b : B', f a' * stdAddChar (a'.1 * b.1) *
              starRingEnd ℂ (stdAddChar (a.1 * b.1)) =
            f a' * ∑ b ∈ B', stdAddChar ((a'.1 - a.1) * b) := by
          rw [← Finset.sum_coe_sort B', Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
        rw [hsimp]
        by_cases haa : a' = a
        · subst haa; simp
        · rw [ite_eq_right haa, hAs_orth s a'.1 a'.2 a.1 a.2 (fun h => haa (Subtype.ext h)), mul_zero]
      rw [Finset.sum_congr rfl fun a' _ => hinner a', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)] at hdot
      have hc0 : (B'.card : ℂ) ≠ 0 := by
        rw [hB'_card]; exact Nat.cast_ne_zero.2 (fun h0 => hc (h0 ▸ dvd_zero p))
      exact (mul_eq_zero.1 hdot).resolve_right hc0
    have hcard_le := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at hcard_le
    rwa [hB'_card] at hcard_le
  have hAs_eq : ∀ s < p, (As s).card = c := by
    intro s hs
    have hsum : ∑ t ∈ Finset.range p, (As t).card = p * c := by
      rw [← hA, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range p)
        (g := fun a : ZMod (p ^ e * m) => a.val % p) (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hp0)) (fun _ => 1)]
      exact Finset.sum_congr rfl fun t _ => by simp [As]
    by_contra hne
    have hlt : (As s).card < c := lt_of_le_of_ne (hAs_le s) hne
    have : ∑ t ∈ Finset.range p, (As t).card < ∑ _t ∈ Finset.range p, c :=
      Finset.sum_lt_sum (fun t _ => hAs_le t) ⟨s, Finset.mem_range.2 hs, hlt⟩
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    exact lt_irrefl _ this
  -- Apply common complement on `ℤ/m` to `B' mod m`.
  have hcc_m : HasCommonComplements m := hasCommonComplements_of_card_primeFactors_le_two hm2
  let Y₀ : Finset (ZMod m) := B'.image fun β =>
    UnusedPrime.modB (p ^ e) m β * (UnusedPrime.invP (p ^ e) m : ZMod m)
  obtain ⟨D, hD⟩ := hcc_m Y₀
  have hAs_tile : ∀ s < p,
      Set.InjOn (UnusedPrime.modB (p ^ e) m) (As s) ∧
        IsTiling ((As s).image (UnusedPrime.modB (p ^ e) m)) D := by
    intro s hs
    have hA_ne : (As s).Nonempty := Finset.card_pos.1 (by
      rw [hAs_eq s hs]; exact Nat.pos_of_ne_zero fun h0 => hc (h0 ▸ dvd_zero p))
    have hspec : ZMod.IsSpectralPair (As s) B' :=
      (ZMod.isSpectralPair_iff.2 ⟨by rw [hAs_eq s hs, hB'_card], fun a₁ ha₁ a₂ ha₂ hne => by
        simpa [mul_comm] using hAs_orth s a₁ ha₁ a₂ ha₂ hne⟩).symm
    obtain ⟨hinj, hsp⟩ := UnusedPrimePow.isSpectralPair_image_modB_pow hp2
      (hp.coprime_iff_not_dvd.2 hpm) hspec (by rw [hAs_eq s hs]; exact hc)
    exact ⟨hinj, hD _ (hA_ne.image _) hsp⟩
  -- Build the tiling partner `T` in `ℤ/(p^e * m)`.
  let T : Finset (ZMod (p ^ e * m)) := Finset.univ.filter fun t =>
    ZMod.castHom hmdvd (ZMod m) t ∈ D ∧ t.val % p ^ e ∈ (Finset.range (p ^ (e - 1))).image (· * p)
  have hT_card : T.card = D.card * p ^ (e - 1) := by
    let φ : ZMod (p ^ e * m) ≃+* ZMod (p ^ e) × ZMod m := ZMod.chineseRemainder hcop_pm
    let S_p : Finset (ZMod (p ^ e)) :=
      (Finset.range (p ^ (e - 1))).image fun k => ((k * p : ℕ) : ZMod (p ^ e))
    have hS_card : S_p.card = p ^ (e - 1) := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ * p < p ^ e := by
        rw [hpe, mul_comm p]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hk₁) hp0
      have h2 : k₂ * p < p ^ e := by
        rw [hpe, mul_comm p]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hk₂) hp0
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      exact Nat.eq_of_mul_eq_mul_right hp0 hv
    have himg : T.image φ = S_p ×ˢ D := by
      ext ⟨u, v⟩
      simp only [Finset.mem_image, Finset.mem_product, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ⟨htD, htp⟩, hφ⟩
        have hu' : u = (φ t).1 := (congrArg Prod.fst hφ).symm
        have hv' : v = (φ t).2 := (congrArg Prod.snd hφ).symm
        refine ⟨?_, ?_⟩
        · obtain ⟨k, hk, hkp⟩ := htp
          refine Finset.mem_image.2 ⟨k, hk, ?_⟩
          have : (φ t).1 = ((t.val % p ^ e : ℕ) : ZMod (p ^ e)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val t]
            simp [φ, ZMod.chineseRemainder]
          rw [hu', this, ← hkp]
        · rw [hv']
          have : (φ t).2 = ZMod.castHom hmdvd (ZMod m) t := by
            conv_lhs => rw [← ZMod.natCast_zmod_val t]
            simp [φ, ZMod.chineseRemainder]
          rwa [this]
      · rintro ⟨hu, hv⟩
        refine ⟨φ.symm (u, v), ⟨?_, ?_⟩, φ.apply_symm_apply _⟩
        · have : ZMod.castHom hmdvd (ZMod m) (φ.symm (u, v)) = (φ (φ.symm (u, v))).2 := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (φ.symm (u, v))]
            simp [φ, ZMod.chineseRemainder]
          rw [this, φ.apply_symm_apply]; exact hv
        · obtain ⟨k, hk, hkp⟩ := Finset.mem_image.1 hu
          refine ⟨k, hk, ?_⟩
          have hk_lt : k * p < p ^ e := by
            rw [hpe, mul_comm p]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hk) hp0
          have hv1 : (φ (φ.symm (u, v))).1.val = (φ.symm (u, v)).val % p ^ e := by
            have := congrArg ZMod.val (show (φ (φ.symm (u, v))).1 =
              (((φ.symm (u, v)).val : ℕ) : ZMod (p ^ e)) by
              conv_lhs => rw [← ZMod.natCast_zmod_val (φ.symm (u, v))]
              simp [φ, ZMod.chineseRemainder])
            rw [this, ZMod.val_natCast]
          rw [φ.apply_symm_apply] at hv1
          rw [← hv1, ← hkp, ZMod.val_natCast_of_lt hk_lt]
    rw [← Finset.card_image_of_injective T φ.injective, himg, Finset.card_product, hS_card, mul_comm]
  have hD_card : D.card * c = m := by
    have h0 := (hAs_tile 0 hp0).2.card_mul_card
    rw [Finset.card_image_of_injOn (hAs_tile 0 hp0).1, hAs_eq 0 hp0, mul_comm] at h0
    exact h0
  have hAT_card : A.card * T.card = p ^ e * m := by
    rw [hA, hT_card, hpe]
    calc p * c * (D.card * p ^ (e - 1)) = p * p ^ (e - 1) * (D.card * c) := by ring
      _ = p * p ^ (e - 1) * m := by rw [hD_card]
  refine ⟨T, isTiling_of_card_of_inj hAT_card ?_⟩
  intro a₁ ha₁ a₂ ha₂ t₁ ht₁ t₂ ht₂ heq
  have ht1_p : p ∣ t₁.val % p ^ e := by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ht₁).2.2
    exact hk ▸ dvd_mul_left p k
  have ht2_p : p ∣ t₂.val % p ^ e := by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ht₂).2.2
    exact hk ▸ dvd_mul_left p k
  have hp_dv_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
  have ht1_mod : t₁.val % p = 0 := by
    rw [← Nat.mod_mod_of_dvd t₁.val hp_dv_pe]; exact Nat.mod_eq_zero_of_dvd ht1_p
  have ht2_mod : t₂.val % p = 0 := by
    rw [← Nat.mod_mod_of_dvd t₂.val hp_dv_pe]; exact Nat.mod_eq_zero_of_dvd ht2_p
  have ha_mod : a₁.val % p = a₂.val % p := by
    have hpdn : p ∣ p ^ e * m := ⟨M, hn_eq⟩
    have hc' := congrArg (ZMod.castHom hpdn (ZMod p)) heq
    rw [map_add, map_add] at hc'
    have hcast : ∀ x : ZMod (p ^ e * m), ZMod.castHom hpdn (ZMod p) x = (x.val : ZMod p) := fun x => by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast _ _
    rw [hcast, hcast, hcast, hcast] at hc'
    have h1 : (t₁.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero ht1_mod)
    have h2 : (t₂.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero ht2_mod)
    rw [h1, h2, add_zero, add_zero] at hc'
    exact (ZMod.natCast_eq_natCast_iff' a₁.val a₂.val p).1 hc'
  set s := a₁.val % p
  have hs : s < p := Nat.mod_lt _ hp0
  have ha₁s : a₁ ∈ As s := Finset.mem_filter.2 ⟨ha₁, rfl⟩
  have ha₂s : a₂ ∈ As s := Finset.mem_filter.2 ⟨ha₂, ha_mod.symm⟩
  obtain ⟨hinj_s, htile_s⟩ := hAs_tile s hs
  have heq_m := congrArg (ZMod.castHom hmdvd (ZMod m)) heq
  simp only [map_add] at heq_m
  have ha_m : ZMod.castHom hmdvd (ZMod m) a₁ = ZMod.castHom hmdvd (ZMod m) a₂ := by
    have hu := (isTiling_iff_existsUnique.1 htile_s) (ZMod.castHom hmdvd (ZMod m) (a₁ + t₁))
    have h1 := hu.unique (y₁ := (ZMod.castHom hmdvd (ZMod m) a₁, ZMod.castHom hmdvd (ZMod m) t₁))
      (y₂ := (ZMod.castHom hmdvd (ZMod m) a₂, ZMod.castHom hmdvd (ZMod m) t₂))
      ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha₁s, (Finset.mem_filter.1 ht₁).2.1⟩, (map_add _ a₁ t₁).symm⟩
      ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha₂s, (Finset.mem_filter.1 ht₂).2.1⟩, by
        simpa [map_add] using heq_m.symm⟩
    exact congrArg Prod.fst h1
  exact hinj_s ha₁s ha₂s ha_m

/-- **Full classes of `A` mod `m` of order `p` imply `A` tiles.**
If every nonempty class of `A` modulo `m` has size `p` and lies in one class modulo
`M = p^(e-1) * m`, then `A` is periodic modulo `M`; when Fuglede holds on `ℤ/M`, `A` tiles. -/
theorem isTiling_of_full_A_ord_p {p e m : ℕ} [NeZero m] [NeZero (p ^ e * m)]
    [NeZero (p ^ (e - 1) * m)]
    (hp : p.Prime) (he : 1 ≤ e) {A B : Finset (ZMod (p ^ e * m))}
    (hA_ne : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hF : FugledeOnClock (p ^ (e - 1) * m))
    (hA_full : ∀ r : ℕ, (A.filter fun a => a.val % m = r % m).card = 0 ∨
      (A.filter fun a => a.val % m = r % m).card = p)
    (hA_mod : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁.val % m = a₂.val % m →
      a₁.val % (p ^ (e - 1) * m) = a₂.val % (p ^ (e - 1) * m)) :
    ∃ T : Finset (ZMod (p ^ e * m)), IsTiling A T := by
  classical
  have hm0 : 0 < m := NeZero.pos m
  have hp0 : 0 < p := hp.pos
  have hpe : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  set M := p ^ (e - 1) * m with hM_def
  have hM0 : 0 < M := Nat.mul_pos (pow_pos hp0 _) hm0
  have : NeZero M := ⟨hM0.ne'⟩
  have hn_eq : p ^ e * m = p * M := by rw [hpe, mul_assoc, hM_def]
  refine exists_isTiling_of_periodic hn_eq hF hA_ne h ?_
  intro a ha x hxM
  have hpos : (A.filter fun y => y.val % m = a.val % m).card ≠ 0 :=
    (Finset.card_pos.2 ⟨a, (Finset.mem_filter (p := fun y => y.val % m = a.val % m)).2 ⟨ha, rfl⟩⟩).ne'
  have hcard_p : (A.filter fun y => y.val % m = a.val % m).card = p :=
    (hA_full a.val).resolve_left hpos
  let G : Finset (ZMod (p ^ e * m)) :=
    (Finset.range p).image fun j => ((a.val % M + j * M : ℕ) : ZMod (p ^ e * m))
  have hG_card : G.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : a.val % M + j₁ * M < p ^ e * m :=
      calc a.val % M + j₁ * M < M + j₁ * M := Nat.add_lt_add_right (Nat.mod_lt a.val hM0) _
        _ = (j₁ + 1) * M := by ring
        _ ≤ p * M := Nat.mul_le_mul_right M (Nat.lt_iff_add_one_le.1 (Finset.mem_range.1 hj₁))
        _ = p ^ e * m := hn_eq.symm
    have h2 : a.val % M + j₂ * M < p ^ e * m :=
      calc a.val % M + j₂ * M < M + j₂ * M := Nat.add_lt_add_right (Nat.mod_lt a.val hM0) _
        _ = (j₂ + 1) * M := by ring
        _ ≤ p * M := Nat.mul_le_mul_right M (Nat.lt_iff_add_one_le.1 (Finset.mem_range.1 hj₂))
        _ = p ^ e * m := hn_eq.symm
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact Nat.eq_of_mul_eq_mul_right hM0 (Nat.add_left_cancel hval)
  have hsub : (A.filter fun y => y.val % m = a.val % m) ⊆ G := by
    intro y hy
    have hyM := hA_mod y (Finset.mem_filter.1 hy).1 a ha (Finset.mem_filter.1 hy).2
    refine Finset.mem_image.2 ⟨y.val / M, Finset.mem_range.2
      ((Nat.div_lt_iff_lt_mul hM0).2 (hn_eq ▸ y.val_lt)), ?_⟩
    rw [← hyM, mul_comm (y.val / M) M, Nat.mod_add_div, ZMod.natCast_zmod_val]
  have heq_G : (A.filter fun y => y.val % m = a.val % m) = G :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_p, hG_card])
  have hxG : x ∈ G := Finset.mem_image.2 ⟨x.val / M, Finset.mem_range.2
    ((Nat.div_lt_iff_lt_mul hM0).2 (hn_eq ▸ x.val_lt)), by
    rw [← hxM, mul_comm (x.val / M) M, Nat.mod_add_div, ZMod.natCast_zmod_val]⟩
  rw [← heq_G] at hxG
  exact (Finset.mem_filter.1 hxG).1

/-- **Full classes modulo `144` (size `5`) imply `A` tiles (for `60` onsets on `720` pulses).** -/
theorem isTiling_of_full_144_720 {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hfull : (∀ r : ℕ, (B.filter fun b => b.val % 144 = r % 144).card = 0 ∨
        (B.filter fun b => b.val % 144 = r % 144).card = 5) ∨
      (∀ r : ℕ, (A.filter fun a => a.val % 144 = r % 144).card = 0 ∨
        (A.filter fun a => a.val % 144 = r % 144).card = 5)) :
    ∃ T : Finset (ZMod 720), IsTiling A T := by
  have : NeZero (5 ^ 1 * 144) := ⟨by norm_num⟩
  have h144_pf : (144 : ℕ).primeFactors.card ≤ 2 := by
    have : (144 : ℕ).primeFactors = {2, 3} := by
      ext q; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hd, -⟩
        have hq' : q ∣ 2 ^ 4 * 3 ^ 2 := by simpa using hd
        rcases hq.dvd_mul.1 hq' with h2 | h3
        · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h2)
        · right; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h3)
      · rintro (rfl | rfl) <;> refine ⟨by decide, by norm_num, by norm_num⟩
    rw [this]; decide
  let e : ZMod (5 ^ 1 * 144) ≃+* ZMod 720 := ZMod.ringEquivCongr (by norm_num)
  have hval_e : ∀ x : ZMod 720, (e.symm x).val = x.val := fun x => by
    have : e.symm x = ((x.val : ℕ) : ZMod (5 ^ 1 * 144)) := by simp [e]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq x.val_lt (by norm_num))]
  have hsp' : ZMod.IsSpectralPair (A.image e.symm) (B.image e.symm) := by
    refine ZMod.isSpectralPair_iff.2 ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.symm.injective,
          Finset.card_image_of_injective _ e.symm.injective, h.card_eq]
    · intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 hb₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 hb₂
      have hne0 : x₁ ≠ x₂ := fun heq => hne (by rw [heq])
      rw [Finset.sum_image e.symm.injective.injOn]
      have h0 := h.sum_stdAddChar_sub_eq_zero hx₁ hx₂ hne0
      simpa [e, map_sub] using h0
  have hcard' : (A.image e.symm).card = 5 * 12 := by
    rw [Finset.card_image_of_injective _ e.symm.injective, hA]
  have hfilt : ∀ (S : Finset (ZMod 720)) (r : ℕ),
      ((S.image e.symm).filter fun x => x.val % 144 = r % 144).card =
        (S.filter fun x => x.val % 144 = r % 144).card := fun S r => by
    rw [← Finset.card_image_of_injective _ e.injective]
    congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨⟨z, hz, rfl⟩, hmod⟩, rfl⟩
      exact ⟨hz, by rwa [hval_e] at hmod⟩
    · rintro ⟨hx, hmod⟩
      exact ⟨e.symm x, ⟨⟨x, hx, rfl⟩, by rwa [hval_e]⟩, e.apply_symm_apply x⟩
  have hlift : (∃ T', IsTiling (A.image e.symm) T') → ∃ T, IsTiling A T := by
    rintro ⟨T', hT'⟩
    refine ⟨T'.image e, ?_⟩
    have hA_eq : (A.image e.symm).image e = A := by ext x; simp
    rw [← hA_eq]
    rw [isTiling_iff_existsUnique] at hT' ⊢
    intro x
    obtain ⟨⟨a, t⟩, ⟨hmem, hsum⟩, huniq⟩ := hT' (e.symm x)
    obtain ⟨ha, ht⟩ := Finset.mem_product.1 hmem
    refine ⟨(e a, e t), ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha,
      Finset.mem_image_of_mem _ ht⟩, by rw [← map_add, hsum, e.apply_symm_apply]⟩, ?_⟩
    rintro ⟨a', t'⟩ ⟨hmem', hsum'⟩
    obtain ⟨ha', ht'⟩ := Finset.mem_product.1 hmem'
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 ht'
    have h1 := huniq (a₀, t₀) ⟨Finset.mem_product.2 ⟨ha₀, ht₀⟩, by
      apply e.injective; rw [map_add, e.apply_symm_apply, hsum']⟩
    cases h1; rfl
  apply hlift
  rcases hfull with hB | hA'
  · exact isTiling_of_full_B_ord_p (p := 5) (e := 1) (m := 144) (c := 12)
      (by decide) (by norm_num) (by norm_num) (by norm_num) h144_pf hsp' hcard' (by norm_num)
      (fun r => by rw [hfilt]; exact hB r)
      (fun b₁ _ b₂ _ hm => by simpa using hm)
  · have : NeZero (5 ^ (1 - 1) * 144) := ⟨by norm_num⟩
    have hF144 : FugledeOnClock (5 ^ (1 - 1) * 144) := by
      simpa using fugledeOnClock_of_card_primeFactors_le_two h144_pf
    have hAne : (A.image e.symm).Nonempty := Finset.card_pos.1 (by rw [hcard']; norm_num)
    exact isTiling_of_full_A_ord_p (p := 5) (e := 1) (m := 144)
      (by decide) (by norm_num) hAne hsp' hF144
      (fun r => by rw [hfilt]; exact hA' r)
      (fun a₁ _ a₂ _ hm => by simpa using hm)

/-- **Corollary: if `A` (60 onsets on 720 pulses) does not tile, then both `A` and `B` miss an order
`d > 1` dividing `144` (no difference of order `d` or `5 * d`).** -/
theorem exists_missing_order_144_of_not_tiling {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hnt : ¬ ∃ T : Finset (ZMod 720), IsTiling A T) :
    (∃ d ∈ (144 : ℕ).divisors, 1 < d ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → diffOrd 720 (a₁ - a₂) ≠ d ∧ diffOrd 720 (a₁ - a₂) ≠ 5 * d) := by
  have hnotfull : ∃ r : ℕ, (B.filter fun b => b.val % 144 = r % 144).card ≠ 0 ∧
      (B.filter fun b => b.val % 144 = r % 144).card ≠ 5 := by
    by_contra hall
    push Not at hall
    exact hnt (isTiling_of_full_144_720 h hA (Or.inl fun r => by
      by_cases hz : (B.filter fun b => b.val % 144 = r % 144).card = 0
      · exact Or.inl hz
      · exact Or.inr (hall r hz)))
  exact exists_missing_order_144_of_not_full h hA hnotfull

end TilingCanons
