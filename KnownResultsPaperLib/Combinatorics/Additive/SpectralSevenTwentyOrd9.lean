module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyTiling
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigitBlocks

/-!
# Full classes modulo 80 of order 9 (and all of mod 80) for 60 onsets on 720 pulses

We complete the modulo-`80` full-class lemmas from `notes/problems/fuglede-720.md`:

1. `TilingCanons.isSpectralPair_choice_of_full_80_ord9`: if every nonempty class of `B` mod `80`
   has size `3` with distinct residues mod `3`, then `B' = {b ∈ B | b.val % 3 = 0}` has size `20`
   and for any choice `c : Fin 3 → Fin 3` of one child `A_{s, c s}` mod `9` in each class `A_s`
   mod `3`, `(X_c, B')` is a spectral pair of size `20` in `ℤ/720`.
2. `TilingCanons.isTiling_of_full_80_B_ord9`: `A` tiles with `D × {0, 1, 2}` (where `D ⊆ ℤ/80`
   is the common complement of `B' mod 80`).
3. `TilingCanons.isTiling_of_full_80_A_ord9`: `A` tiles with `D × {0, 3, 6}` (where `D ⊆ ℤ/80`
   is a complement of `A' mod 80`).
4. `TilingCanons.isTiling_of_full_80_720`: full classes of `A` or `B` mod `80` (size `3`)
   imply `A` tiles.
5. `TilingCanons.exists_missing_order_80_of_not_tiling`: if `A` (60 onsets on 720 pulses)
   does not tile, then `A` misses an order `d > 1` dividing `80` (no difference of order
   `d`, `3 * d`, or `9 * d`).
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow LevelMatching Digits

/-- Helper: `80.primeFactors.card ≤ 2`. -/
private theorem primeFactors_80_le_two : (80 : ℕ).primeFactors.card ≤ 2 := by
  have : (80 : ℕ).primeFactors = {2, 5} := by
    ext q; simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hd, -⟩
      have hq' : q ∣ 2 ^ 4 * 5 := by simpa using hd
      rcases hq.dvd_mul.1 hq' with h2 | h5
      · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h2)
      · right; exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).1 h5
    · rintro (rfl | rfl) <;> refine ⟨by decide, by norm_num, by norm_num⟩
  rw [this]; decide

/-- If every nonempty class of `B` mod `80` has size `3` with distinct residues mod `3`, then
`B' = {b ∈ B | b.val % 3 = 0}` has size `20`, and for every choice `c : Fin 3 → Fin 3` of one
child mod `9` in each class mod `3`, `(X_c, B')` is a spectral pair of size `20` in `ℤ/720`. -/
theorem isSpectralPair_choice_of_full_80_ord9 {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hB_full : ∀ r : ℕ, (B.filter fun b => b.val % 80 = r % 80).card = 0 ∨
      (B.filter fun b => b.val % 80 = r % 80).card = 3)
    (hB_mod3 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁.val % 80 = b₂.val % 80 →
      b₁.val % 3 ≠ b₂.val % 3) :
    let B' := B.filter fun b => b.val % 3 = 0
    B'.card = 20 ∧
      ∀ c : Fin 3 → Fin 3,
        let Xc := A.filter fun a => a.val % 9 = a.val % 3 + 3 * (c ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val
        Xc.card = 20 ∧ ZMod.IsSpectralPair Xc B' := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero 80 := ⟨by norm_num⟩
  have hcop : Nat.Coprime 3 80 := by norm_num
  have hAB : A.card = B.card := h.card_eq
  -- Each nonempty class of `B` mod `80` hits all 3 residues mod `3`.
  have hB_triple : ∀ b ∈ B, ∀ s : Fin 3,
      ∃ b' ∈ B, b'.val % 80 = b.val % 80 ∧ b'.val % 3 = s.val := by
    intro b hb s
    set C := B.filter fun x => x.val % 80 = b.val % 80
    have hC_pos : C.card ≠ 0 :=
      (Finset.card_pos.2 ⟨b, (Finset.mem_filter (p := fun x => x.val % 80 = b.val % 80)).2 ⟨hb, rfl⟩⟩).ne'
    have hC_card : C.card = 3 := (hB_full b.val).resolve_left hC_pos
    have hinj : Set.InjOn (fun x : ZMod 720 => x.val % 3) C := by
      intro x hx y hy hxy
      by_contra hne
      exact hB_mod3 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
        ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hxy
    have hsub : C.image (fun x : ZMod 720 => x.val % 3) ⊆ Finset.range 3 := by
      intro k hk; obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))
    have heq : C.image (fun x : ZMod 720 => x.val % 3) = Finset.range 3 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hC_card, Finset.card_range])
    have hs_mem : s.val ∈ C.image (fun x : ZMod 720 => x.val % 3) := by
      rw [heq]; exact Finset.mem_range.2 s.isLt
    obtain ⟨b', hb', hbmod⟩ := Finset.mem_image.1 hs_mem
    exact ⟨b', (Finset.mem_filter.1 hb').1, (Finset.mem_filter.1 hb').2, hbmod⟩
  set B' := B.filter fun b => b.val % 3 = 0
  have hB'_card : B'.card = 20 := by
    have hpart : ∀ s : Fin 3, (B.filter fun b => b.val % 3 = s.val).card = B'.card := by
      intro s
      have hinj : ∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁.val % 80 = b₂.val % 80 → b₁ = b₂ := by
        intro b₁ hb₁ b₂ hb₂ hm
        by_contra hne
        exact hB_mod3 b₁ (Finset.mem_filter.1 hb₁).1 b₂ (Finset.mem_filter.1 hb₂).1 hne hm
          ((Finset.mem_filter.1 hb₁).2.trans (Finset.mem_filter.1 hb₂).2.symm)
      have hcard_eq : (B.filter fun b => b.val % 3 = s.val).card =
          ((B.filter fun b => b.val % 3 = s.val).image fun b => b.val % 80).card :=
        (Finset.card_image_of_injOn fun x hx y hy hm => by
          by_contra hne
          exact hB_mod3 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne hm
            ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)).symm
      rw [hcard_eq, show B'.card = (B'.image fun b => b.val % 80).card from
        (Finset.card_image_of_injOn hinj).symm]
      congr 1; ext r
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨b, ⟨hb, -⟩, rfl⟩
        obtain ⟨b', hb', hm, h0⟩ := hB_triple b hb 0
        exact ⟨b', Finset.mem_filter.2 ⟨hb', h0⟩, hm⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨b', hb', hm, hs'⟩ := hB_triple b (Finset.mem_filter.1 hb).1 s
        exact ⟨b', ⟨hb', hs'⟩, hm⟩
    have hsum : ∑ s : Fin 3, (B.filter fun b => b.val % 3 = s.val).card = B.card := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (B.filter fun b => b.val % 3 = k).card) 3,
        Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := B) (t := Finset.range 3)
          (g := fun b : ZMod 720 => b.val % 3)
          (fun b _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (fun _ => 1)]
      exact Finset.sum_congr rfl fun k _ => by simp
    simp_rw [hpart] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  refine ⟨hB'_card, fun c => ?_⟩
  -- Transfer to coordinates `(3^(1+1)) * 80` and use `mul_Qj_eq_of_mod` at `j = 2`.
  let e : ZMod (3 ^ (1 + 1) * 80) ≃+* ZMod 720 := ZMod.ringEquivCongr (by norm_num)
  let A' : Finset (ZMod (3 ^ (1 + 1) * 80)) := A.image e.symm
  let B'' : Finset (ZMod (3 ^ (1 + 1) * 80)) := B.image e.symm
  let y : ZMod (3 ^ (1 + 1) * 80) → ZMod 80 := modB (3 ^ (1 + 1)) 80
  let x : ZMod (3 ^ (1 + 1) * 80) → ZMod 80 := fun α =>
    modB (3 ^ (1 + 1)) 80 α * (invP (3 ^ (1 + 1)) 80 : ZMod 80)
  let w : ZMod (3 ^ (1 + 1) * 80) → ZMod (3 ^ (1 + 1)) := modP (3 ^ (1 + 1)) 80
  let z : ZMod (3 ^ (1 + 1) * 80) → ZMod (3 ^ (1 + 1)) := fun α =>
    modP (3 ^ (1 + 1)) 80 α * (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))
  have hval_e : ∀ a : ZMod 720, (e.symm a).val = a.val := fun a => by
    have : e.symm a = ((a.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by simp [e]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq a.val_lt (by norm_num))]
  have hrow : RowOrth B'' A' y x (1 + 1) w z :=
    rowOrth_coords hcop fun b₁ hb₁ b₂ hb₂ hne => by
      have h1 : e b₁ ∈ B := by obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hb₁; simpa using hx0
      have h2 : e b₂ ∈ B := by obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hb₂; simpa using hx0
      have hne0 : e b₁ ≠ e b₂ := fun heq => hne (e.injective heq)
      have h0 := h.sum_stdAddChar_sub_eq_zero h1 h2 hne0
      change ∑ a ∈ A.image e.symm, stdAddChar (a * (b₁ - b₂)) = 0
      rw [Finset.sum_image e.symm.injective.injOn]
      simpa [e, map_sub, mul_comm] using h0
  have hmodP_val : ∀ a : ZMod 720, (modP (3 ^ (1 + 1)) 80 (e.symm a)).val = a.val % 9 := fun a => by
    have hcast : e.symm a = ((a.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by simp [e]
    simp only [modP, hcast, map_natCast, ZMod.val_natCast]; norm_num
  have hmodB_val : ∀ a : ZMod 720, (modB (3 ^ (1 + 1)) 80 (e.symm a)).val = a.val % 80 := fun a => by
    have hcast : e.symm a = ((a.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by simp [e]
    simp only [modB, hcast, map_natCast, ZMod.val_natCast]
  have hinvB_cop : (invB 3 (1 + 1) 80 * 80) % 9 = 1 := by
    have h1 : ((80 : ZMod (3 ^ (1 + 1))) * (80 : ZMod (3 ^ (1 + 1)))⁻¹) = 1 :=
      ZMod.coe_mul_inv_eq_one 80 (by norm_num)
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_mul, show (80 : ZMod (3 ^ (1 + 1))).val = 8 by decide,
      show (1 : ZMod (3 ^ (1 + 1))).val = 1 by decide] at h2
    have h3 : (invB 3 (1 + 1) 80 * 80) % 9 = (8 * invB 3 (1 + 1) 80) % 9 := by omega
    rw [h3]; simpa [invB] using h2
  have hmul3 : (invB 3 (1 + 1) 80 * 80) % 3 = 1 := by
    have := congrArg (· % 3) hinvB_cop
    simpa [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)] using this
  have hinv_mod3 : invB 3 (1 + 1) 80 % 3 = 2 := by
    rw [Nat.mul_mod, show 80 % 3 = 2 by norm_num] at hmul3; omega
  have hz_mod3 : ∀ a : ZMod 720, (z (e.symm a)).val % 3 = (a.val * 2) % 3 := fun a => by
    simp only [z, ZMod.val_mul, hmodP_val, ZMod.val_natCast, show (3 : ℕ) ^ (1 + 1) = 9 by norm_num]
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), Nat.mul_mod,
      Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9),
      Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), hinv_mod3, Nat.mod_mul_mod]
  -- Core consequence of `mul_Qj_eq_of_mod`: for any `b₁, b₂ ∈ B` with `b₁ ≢ b₂ (mod 3)`,
  -- and any class mod `3` and child mod `9` of `A`, the sum of `cc y x (e.symm b₁) (e.symm b₂)`
  -- over the child is `1/3` of the sum over the parent class mod `3`.
  have hchild_eq : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁.val % 3 ≠ b₂.val % 3 →
      ∀ s : Fin 3, ∀ u : Fin 3,
      (3 : ℂ) * ∑ a ∈ A.filter (fun a => a.val % 9 = s.val + 3 * u.val),
          cc y x (e.symm b₁) (e.symm b₂) (e.symm a) =
        ∑ a ∈ A.filter (fun a => a.val % 3 = s.val),
          cc y x (e.symm b₁) (e.symm b₂) (e.symm a) := by
    intro b₁ hb₁ b₂ hb₂ hbne s u
    have h0 : (w (e.symm b₁)).val % 3 ^ 0 = (w (e.symm b₂)).val % 3 ^ 0 := by simp [Nat.mod_one]
    have h1 : (w (e.symm b₁)).val % 3 ^ 1 ≠ (w (e.symm b₂)).val % 3 ^ 1 := by
      simp only [w, hmodP_val, pow_one, Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)]
      exact hbne
    let u₀ : ZMod (3 ^ (1 + 1)) := ((s.val + 3 * u.val : ℕ) : ZMod (3 ^ (1 + 1))) *
      (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))
    have hu₀_val : u₀.val = ((s.val + 3 * u.val) * invB 3 (1 + 1) 80) % 9 := by
      simp only [u₀, ZMod.val_mul, ZMod.val_natCast, show (3 : ℕ) ^ (1 + 1) = 9 by norm_num]
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hinv_u : ∀ a : ZMod 720,
        (z (e.symm a)).val % 9 = u₀.val % 9 ↔ a.val % 9 = s.val + 3 * u.val := fun a => by
      have hz_v : (z (e.symm a)).val % 9 = (a.val * invB 3 (1 + 1) 80) % 9 := by
        simp only [z, ZMod.val_mul, hmodP_val, ZMod.val_natCast, show (3 : ℕ) ^ (1 + 1) = 9 by norm_num]
        rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hz_v, hu₀_val, Nat.mod_mod]
      have hs_lt := s.isLt; have hu_lt := u.isLt
      constructor
      · intro heq
        have hmul := congrArg (fun k => (k * 80) % 9) heq
        have h80_1 : ∀ t : ℕ, (t * invB 3 (1 + 1) 80) % 9 * 80 % 9 = t % 9 := fun t => by
          rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, hinvB_cop, mul_one, Nat.mod_mod]
        rw [h80_1, h80_1, Nat.mod_eq_of_lt (by omega : s.val + 3 * u.val < 9)] at hmul
        exact hmul
      · intro heq; rw [Nat.mul_mod, heq, Nat.mul_mod_mod]
    have hinv_s : ∀ a : ZMod 720,
        (z (e.symm a)).val % 3 = u₀.val % 3 ↔ a.val % 3 = s.val := fun a => by
      have hs_lt := s.isLt; have hu_lt := u.isLt
      have hu₀_3 : u₀.val % 3 = (s.val * 2) % 3 := by
        rw [hu₀_val, Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), Nat.mul_mod, hinv_mod3,
          show (s.val + 3 * u.val) % 3 = s.val by omega]
      rw [hz_mod3, hu₀_3]; omega
    have hmq := mul_Qj_eq_of_mod (p := 3) (n := 1) (j := 2) hrow (by norm_num) (by norm_num)
      (Finset.mem_image_of_mem _ hb₁) (Finset.mem_image_of_mem _ hb₂) h0 h1 u₀
    have hcl2 : (A'.filter fun β => (z β).val % 9 = u₀.val % 9) =
        (A.filter fun a => a.val % 9 = s.val + 3 * u.val).image e.symm := by
      ext α; simp only [Finset.mem_filter, Finset.mem_image, A']
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hmod⟩; exact ⟨a, ⟨ha, (hinv_u a).1 hmod⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hmod⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, (hinv_u a).2 hmod⟩
    have hcl1 : (A'.filter fun β => (z β).val % 3 = u₀.val % 3) =
        (A.filter fun a => a.val % 3 = s.val).image e.symm := by
      ext α; simp only [Finset.mem_filter, Finset.mem_image, A']
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hmod⟩; exact ⟨a, ⟨ha, (hinv_s a).1 hmod⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hmod⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, (hinv_s a).2 hmod⟩
    dsimp [Qj, cl] at hmq
    have hsum2 : ∑ β ∈ A'.filter (fun β => (z β).val % 9 = u₀.val % 9),
          cc y x (e.symm b₁) (e.symm b₂) β =
        ∑ a ∈ A.filter (fun a => a.val % 9 = s.val + 3 * u.val),
          cc y x (e.symm b₁) (e.symm b₂) (e.symm a) := by
      rw [← Finset.sum_image e.symm.injective.injOn]; refine Finset.sum_congr ?_ fun _ _ => rfl
      exact hcl2
    have hsum1 : ∑ β ∈ A'.filter (fun β => (z β).val % 3 = u₀.val % 3),
          cc y x (e.symm b₁) (e.symm b₂) β =
        ∑ a ∈ A.filter (fun a => a.val % 3 = s.val),
          cc y x (e.symm b₁) (e.symm b₂) (e.symm a) := by
      rw [← Finset.sum_image e.symm.injective.injOn]; refine Finset.sum_congr ?_ fun _ _ => rfl
      exact hcl1
    rw [← hsum2, ← hsum1]
    exact hmq
  -- 1. Every child `A_{s, u}` has size `|A_s| / 3`, so `|X_c| = 20`.
  set Xc := A.filter fun a => a.val % 9 = a.val % 3 + 3 * (c ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val
  have hXc_card : Xc.card = 20 := by
    have hB_ne : B.Nonempty := Finset.card_pos.1 (by rw [← hAB, hA]; norm_num)
    obtain ⟨b₁, hb₁⟩ := hB_ne
    obtain ⟨b₂, hb₂, hmod80, hmod3⟩ := hB_triple b₁ hb₁ ⟨(b₁.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
    have hcc_one : ∀ a : ZMod 720, cc y x (e.symm b₁) (e.symm b₂) (e.symm a) = 1 := fun a => by
      have hy_eq : y (e.symm b₁) = y (e.symm b₂) := by
        apply ZMod.val_injective; change (modB (3 ^ (1 + 1)) 80 (e.symm b₁)).val = _
        rw [hmodB_val, hmodB_val, hmod80]
      simp [cc, hy_eq]
    have hch_card : ∀ s u : Fin 3,
        3 * (A.filter fun a => a.val % 9 = s.val + 3 * u.val).card =
          (A.filter fun a => a.val % 3 = s.val).card := fun s u => by
      have hne3 : b₁.val % 3 ≠ b₂.val % 3 := by rw [hmod3]; dsimp; omega
      have hce := hchild_eq b₁ hb₁ b₂ hb₂ hne3 s u
      simp_rw [hcc_one] at hce
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hce
      exact_mod_cast hce
    have hsplit : Xc.card = ∑ s : Fin 3, (A.filter fun a => a.val % 9 = s.val + 3 * (c s).val).card := by
      have hcongr : ∑ s : Fin 3, (A.filter fun a => a.val % 9 = s.val + 3 * (c s).val).card =
          ∑ s ∈ Finset.range 3, (A.filter fun a => a.val % 9 = s + 3 * (c ⟨s % 3, Nat.mod_lt _ (by norm_num)⟩).val).card := by
        rw [← Fin.sum_univ_eq_sum_range (fun s => (A.filter fun a => a.val % 9 = s + 3 * (c ⟨s % 3, Nat.mod_lt _ (by norm_num)⟩).val).card) 3]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hs_eq : (⟨s.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
        simp only [hs_eq]
      rw [hcongr,
        Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := Xc) (t := Finset.range 3)
          (g := fun a : ZMod 720 => a.val % 3)
          (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (fun _ => 1)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.1 hs
      have hfeq : (Xc.filter fun a => a.val % 3 = s) =
          A.filter fun a => a.val % 9 = s + 3 * (c ⟨s % 3, Nat.mod_lt _ (by norm_num)⟩).val := by
        ext a; simp only [Finset.mem_filter, Xc]
        constructor
        · rintro ⟨⟨ha, h9⟩, h3⟩; refine ⟨ha, ?_⟩
          simpa [h3, Nat.mod_eq_of_lt hs'] using h9
        · rintro ⟨ha, h9⟩
          have hc_lt := (c ⟨s % 3, Nat.mod_lt _ (by norm_num)⟩).isLt
          have h3 : a.val % 3 = s := by
            have := congrArg (· % 3) h9
            rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)] at this; omega
          refine ⟨⟨ha, ?_⟩, h3⟩
          simpa [h3, Nat.mod_eq_of_lt hs'] using h9
      simp [hfeq]
    have hsumA : ∑ s : Fin 3, (A.filter fun a => a.val % 3 = s.val).card = 60 := by
      rw [← hA, Fin.sum_univ_eq_sum_range (fun k => (A.filter fun a => a.val % 3 = k).card) 3,
        Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range 3)
          (g := fun a : ZMod 720 => a.val % 3)
          (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (fun _ => 1)]
      exact Finset.sum_congr rfl fun k _ => by simp
    have h3X : 3 * Xc.card = 60 := by
      rw [hsplit, Finset.mul_sum, Finset.sum_congr rfl fun s _ => hch_card s (c s), hsumA]
    omega
  -- 2. `(Xc, B')` is a spectral pair.
  refine ⟨hXc_card, ZMod.isSpectralPair_iff.2 ⟨by rw [hXc_card, hB'_card], ?_⟩⟩
  intro b₁ hb₁ b₂ hb₂ hne
  have hb₁B := (Finset.mem_filter.1 hb₁).1
  have hb₂B := (Finset.mem_filter.1 hb₂).1
  have hb₁0 := (Finset.mem_filter.1 hb₁).2
  have hb₂0 := (Finset.mem_filter.1 hb₂).2
  obtain ⟨b₁', hb₁'B, hmod80, hmod3⟩ := hB_triple b₁ hb₁B 1
  have hne3 : b₁'.val % 3 ≠ b₂.val % 3 := by rw [hmod3, hb₂0]; simp
  have hy_eq : y (e.symm b₁') = y (e.symm b₁) := by
    apply ZMod.val_injective; change (modB (3 ^ (1 + 1)) 80 (e.symm b₁')).val = _
    rw [hmodB_val, hmodB_val, hmod80]
  have hsum_s : ∀ s : Fin 3,
      (3 : ℂ) * ∑ a ∈ A.filter (fun a => a.val % 9 = s.val + 3 * (c s).val),
          stdAddChar (a * (b₁ - b₂)) =
        ∑ a ∈ A.filter (fun a => a.val % 3 = s.val),
          stdAddChar (a * (b₁ - b₂)) := by
    intro s
    have hphase : ∀ a : ZMod 720, a.val % 3 = s.val →
        stdAddChar (a * (b₁ - b₂)) =
          stdAddChar (w (e.symm b₁ - e.symm b₂) * z (e.symm ((s.val : ℕ) : ZMod 720))) *
            cc y x (e.symm b₁') (e.symm b₂) (e.symm a) := by
      intro a ha
      have hcrt := stdAddChar_eq_mul (p := 3) (e := 1 + 1) (b := 80) hcop
        ((e.symm b₁ - e.symm b₂) * e.symm a)
      have h0 : stdAddChar (a * (b₁ - b₂)) = stdAddChar ((e.symm b₁ - e.symm b₂) * e.symm a) := by
        simp [e, mul_comm]
      rw [h0, hcrt, map_mul (modP (3 ^ (1 + 1)) 80), map_mul (modB (3 ^ (1 + 1)) 80)]
      have hcc_eq : stdAddChar (modB (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂) *
            modB (3 ^ (1 + 1)) 80 (e.symm a) * (invP (3 ^ (1 + 1)) 80 : ZMod 80)) =
          cc y x (e.symm b₁') (e.symm b₂) (e.symm a) := by
        simp only [cc, y, x, map_sub, hy_eq]; congr 1; ring
      have hw_eq : stdAddChar (modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂) *
            modP (3 ^ (1 + 1)) 80 (e.symm a) * (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))) =
          stdAddChar (w (e.symm b₁ - e.symm b₂) * z (e.symm ((s.val : ℕ) : ZMod 720))) := by
        congr 1
        simp only [w, z]
        have h3dvd : (3 : ZMod (3 ^ (1 + 1))) ∣ modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂) := by
          have hdv : 3 ∣ (modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂)).val := by
            have : (modP (3 ^ (1 + 1)) 80 (e.symm (b₁ - b₂))).val = (b₁ - b₂).val % 9 := hmodP_val _
            rw [← map_sub, this, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)]
            have h3sub : (b₁ - b₂).val % 3 = 0 := by
              have hcast : ((b₁ - b₂).val : ZMod 3) = (b₁.val : ZMod 3) - (b₂.val : ZMod 3) := by
                have h0' : ZMod.castHom (by norm_num : 3 ∣ 720) (ZMod 3) (b₁ - b₂) = ((b₁ - b₂).val : ZMod 3) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val (b₁ - b₂)]; exact map_natCast _ _
                rw [← h0', map_sub]
                conv_lhs => rw [← ZMod.natCast_zmod_val b₁, ← ZMod.natCast_zmod_val b₂]
                simp only [map_natCast]
              have hbz : ((b₁ - b₂).val : ZMod 3) = 0 := by
                rw [hcast, sub_eq_zero, ZMod.natCast_eq_natCast_iff']; exact hb₁0.trans hb₂0.symm
              exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 hbz)
            exact h3sub
          obtain ⟨q, hq⟩ := hdv
          exact ⟨(q : ZMod (3 ^ (1 + 1))), by
            conv_lhs => rw [← ZMod.natCast_zmod_val (modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂))]
            rw [hq, Nat.cast_mul]; rfl⟩
        have ha_s : (3 : ZMod (3 ^ (1 + 1))) ∣
            (modP (3 ^ (1 + 1)) 80 (e.symm a) - modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720))) := by
          have hdv : 3 ∣ (modP (3 ^ (1 + 1)) 80 (e.symm a) -
              modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720))).val := by
            have hcast : ∀ t : ZMod 720,
                ZMod.castHom (by norm_num : 3 ∣ 3 ^ (1 + 1)) (ZMod 3) (modP (3 ^ (1 + 1)) 80 (e.symm t)) =
                  (t.val : ZMod 3) := fun t => by
              conv_lhs => rw [← ZMod.natCast_zmod_val (modP (3 ^ (1 + 1)) 80 (e.symm t))]
              rw [map_natCast, hmodP_val, ZMod.natCast_eq_natCast_iff']
              exact Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)
            rw [← ZMod.natCast_eq_zero_iff]
            have h0' : ZMod.castHom (by norm_num : 3 ∣ 3 ^ (1 + 1)) (ZMod 3)
                (modP (3 ^ (1 + 1)) 80 (e.symm a) - modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720))) =
                ((modP (3 ^ (1 + 1)) 80 (e.symm a) -
                  modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720))).val : ZMod 3) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val (modP (3 ^ (1 + 1)) 80 (e.symm a) -
                modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720)))]
              exact map_natCast _ _
            rw [← h0', map_sub, hcast, hcast, sub_eq_zero, ZMod.natCast_eq_natCast_iff', ha,
              ZMod.val_natCast_of_lt (lt_trans s.isLt (by norm_num)), Nat.mod_eq_of_lt s.isLt]
          obtain ⟨q, hq⟩ := hdv
          exact ⟨(q : ZMod (3 ^ (1 + 1))), by
            conv_lhs => rw [← ZMod.natCast_zmod_val (modP (3 ^ (1 + 1)) 80 (e.symm a) -
              modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720)))]
            rw [hq, Nat.cast_mul]; rfl⟩
        obtain ⟨q₁, hq₁⟩ := h3dvd
        obtain ⟨q₂, hq₂⟩ := ha_s
        have hdiff_zero : modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂) *
            (modP (3 ^ (1 + 1)) 80 (e.symm a) - modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720))) = 0 := by
          rw [hq₁, hq₂, show (3 : ZMod (3 ^ (1 + 1))) * q₁ * ((3 : ZMod (3 ^ (1 + 1))) * q₂) =
            (9 : ZMod (3 ^ (1 + 1))) * (q₁ * q₂) by ring,
            show (9 : ZMod (3 ^ (1 + 1))) = 0 by decide, zero_mul]
        have heq_p : modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂) * modP (3 ^ (1 + 1)) 80 (e.symm a) =
            modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂) *
              modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720)) := by
          linear_combination hdiff_zero
        calc modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂) * modP (3 ^ (1 + 1)) 80 (e.symm a) *
              (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))
            = modP (3 ^ (1 + 1)) 80 (e.symm b₁ - e.symm b₂) *
              modP (3 ^ (1 + 1)) 80 (e.symm ((s.val : ℕ) : ZMod 720)) *
              (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1))) := by rw [heq_p]
          _ = _ := by ring
      rw [hcc_eq, hw_eq, mul_comm]
    have hlhs : ∑ a ∈ A.filter (fun a => a.val % 9 = s.val + 3 * (c s).val),
          stdAddChar (a * (b₁ - b₂)) =
        stdAddChar (w (e.symm b₁ - e.symm b₂) * z (e.symm ((s.val : ℕ) : ZMod 720))) *
          ∑ a ∈ A.filter (fun a => a.val % 9 = s.val + 3 * (c s).val),
            cc y x (e.symm b₁') (e.symm b₂) (e.symm a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => hphase a ?_
      have h9 := (Finset.mem_filter.1 ha).2
      have hs_lt := s.isLt
      rw [← Nat.mod_mod_of_dvd a.val (by norm_num : 3 ∣ 9), h9]; omega
    have hrhs : ∑ a ∈ A.filter (fun a => a.val % 3 = s.val), stdAddChar (a * (b₁ - b₂)) =
        stdAddChar (w (e.symm b₁ - e.symm b₂) * z (e.symm ((s.val : ℕ) : ZMod 720))) *
          ∑ a ∈ A.filter (fun a => a.val % 3 = s.val),
            cc y x (e.symm b₁') (e.symm b₂) (e.symm a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha => hphase a (Finset.mem_filter.1 ha).2
    rw [hlhs, hrhs, mul_left_comm, hchild_eq b₁' hb₁'B b₂ hb₂B hne3 s (c s)]
  have h3sum : (3 : ℂ) * ∑ a ∈ Xc, stdAddChar (a * (b₁ - b₂)) = ∑ a ∈ A, stdAddChar (a * (b₁ - b₂)) := by
    have hsplit_X : ∑ a ∈ Xc, stdAddChar (a * (b₁ - b₂)) =
        ∑ s : Fin 3, ∑ a ∈ A.filter (fun a => a.val % 9 = s.val + 3 * (c s).val),
          stdAddChar (a * (b₁ - b₂)) := by
      have hcongr : ∑ s : Fin 3, ∑ a ∈ A.filter (fun a => a.val % 9 = s.val + 3 * (c s).val),
            stdAddChar (a * (b₁ - b₂)) =
          ∑ s ∈ Finset.range 3, ∑ a ∈ A.filter (fun a => a.val % 9 = s + 3 * (c ⟨s % 3, Nat.mod_lt _ (by norm_num)⟩).val),
            stdAddChar (a * (b₁ - b₂)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun s => ∑ a ∈ A.filter (fun a => a.val % 9 = s + 3 * (c ⟨s % 3, Nat.mod_lt _ (by norm_num)⟩).val), stdAddChar (a * (b₁ - b₂))) 3]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hs_eq : (⟨s.val % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
        simp only [hs_eq]
      rw [hcongr,
        ← Finset.sum_fiberwise_of_maps_to (s := Xc) (t := Finset.range 3)
          (g := fun a : ZMod 720 => a.val % 3)
          (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))]
      refine Finset.sum_congr rfl fun s hs => Finset.sum_congr ?_ fun _ _ => rfl
      have hs' := Finset.mem_range.1 hs
      ext a; simp only [Finset.mem_filter, Xc]
      constructor
      · rintro ⟨⟨ha, h9⟩, h3⟩; refine ⟨ha, ?_⟩
        simpa [h3, Nat.mod_eq_of_lt hs'] using h9
      · rintro ⟨ha, h9⟩
        have h3 : a.val % 3 = s := by
          have := congrArg (· % 3) h9
          rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)] at this; omega
        refine ⟨⟨ha, ?_⟩, h3⟩
        simpa [h3, Nat.mod_eq_of_lt hs'] using h9
    have hsplit_A : ∑ a ∈ A, stdAddChar (a * (b₁ - b₂)) =
        ∑ s : Fin 3, ∑ a ∈ A.filter (fun a => a.val % 3 = s.val),
          stdAddChar (a * (b₁ - b₂)) := by
      rw [Fin.sum_univ_eq_sum_range (fun s => ∑ a ∈ A.filter (fun a => a.val % 3 = s), stdAddChar (a * (b₁ - b₂))) 3,
        ← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range 3)
          (g := fun a : ZMod 720 => a.val % 3)
          (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))]
    rw [hsplit_X, hsplit_A, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hsum_s s
  rw [h.sum_stdAddChar_sub_eq_zero hb₁B hb₂B hne] at h3sum
  exact (mul_eq_zero.1 h3sum).resolve_left (by norm_num)

/-- **Helper: transport a spectral pair between `ZMod (3^2 * 80)` and `ZMod 720`**, and reduce
modulo `80` when `3 ∤ |X|`. -/
private theorem image_mod80_spectral {X Y : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair X Y) (hX : X.card = 20) :
    Set.InjOn (ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80)) X ∧
      ZMod.IsSpectralPair (X.image (ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80)))
        (Y.image fun β => ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80) β *
          (invP (3 ^ 2) 80 : ZMod 80)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero 80 := ⟨by norm_num⟩
  let e : ZMod (3 ^ 2 * 80) ≃+* ZMod 720 := ZMod.ringEquivCongr (by norm_num)
  have hcast_e : ∀ x : ZMod 720,
      modB (3 ^ 2) 80 (e.symm x) = ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80) x := fun x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    simp [e, modB]
  have hsp' : ZMod.IsSpectralPair (X.image e.symm) (Y.image e.symm) := by
    refine ZMod.isSpectralPair_iff.2 ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.symm.injective,
          Finset.card_image_of_injective _ e.symm.injective, h.card_eq]
    · intro b₁ hb₁ b₂ hb₂ hne
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 hb₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 hb₂
      have hne0 : x₁ ≠ x₂ := fun heq => hne (by rw [heq])
      rw [Finset.sum_image e.symm.injective.injOn]
      simpa [e, mul_comm] using h.sum_stdAddChar_sub_eq_zero hx₁ hx₂ hne0
  obtain ⟨hinj, hsp80⟩ := isSpectralPair_image_modB_pow (p := 3) (e := 2) (b := 80)
    (by norm_num) (by norm_num) hsp' (by rw [Finset.card_image_of_injective _ e.symm.injective, hX]; norm_num)
  refine ⟨?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have := hinj (Finset.mem_image_of_mem _ ha₁) (Finset.mem_image_of_mem _ ha₂)
      (by rwa [hcast_e, hcast_e])
    exact e.symm.injective this
  · have hXeq : (X.image e.symm).image (modB (3 ^ 2) 80) =
        X.image (ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80)) := by
      rw [Finset.image_image]; exact Finset.image_congr fun x _ => hcast_e x
    have hYeq : (Y.image e.symm).image (fun β => modB (3 ^ 2) 80 β * (invP (3 ^ 2) 80 : ZMod 80)) =
        Y.image (fun β => ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80) β * (invP (3 ^ 2) 80 : ZMod 80)) := by
      rw [Finset.image_image]; exact Finset.image_congr fun x _ =>
        congrArg (· * (invP (3 ^ 2) 80 : ZMod 80)) (hcast_e x)
    rwa [hXeq, hYeq] at hsp80

/-- **Helper:** `|{t ∈ ℤ/720 | t mod 80 ∈ D ∧ t mod 9 ∈ S}| = |S| * |D|`. -/
private theorem card_filter_mod9_mod80 (D : Finset (ZMod 80)) (S : Finset (ZMod 9)) :
    (Finset.univ.filter fun t : ZMod 720 =>
      ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80) t ∈ D ∧
      ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) t ∈ S).card = S.card * D.card := by
  let φ : ZMod 720 ≃+* ZMod 9 × ZMod 80 :=
    (ZMod.ringEquivCongr (by norm_num : 720 = 9 * 80)).trans (ZMod.chineseRemainder (by norm_num : Nat.Coprime 9 80))
  have hφ1 : ∀ t : ZMod 720, (φ t).1 = ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) t := fun t => by
    conv_lhs => rw [← ZMod.natCast_zmod_val t]
    conv_rhs => rw [← ZMod.natCast_zmod_val t]
    rw [map_natCast, map_natCast]; rfl
  have hφ2 : ∀ t : ZMod 720, (φ t).2 = ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80) t := fun t => by
    conv_lhs => rw [← ZMod.natCast_zmod_val t]
    conv_rhs => rw [← ZMod.natCast_zmod_val t]
    rw [map_natCast, map_natCast]; rfl
  have himg : (Finset.univ.filter fun t : ZMod 720 =>
      ZMod.castHom (by norm_num : 80 ∣ 720) (ZMod 80) t ∈ D ∧
      ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) t ∈ S).image φ = S ×ˢ D := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨htD, htS⟩, hφ⟩
      have hu : u = (φ t).1 := (congrArg Prod.fst hφ).symm
      have hv : v = (φ t).2 := (congrArg Prod.snd hφ).symm
      exact ⟨by rw [hu, hφ1]; exact htS, by rw [hv, hφ2]; exact htD⟩
    · rintro ⟨hu, hv⟩
      refine ⟨φ.symm (u, v), ⟨?_, ?_⟩, φ.apply_symm_apply _⟩
      · rw [← hφ2, φ.apply_symm_apply]; exact hv
      · rw [← hφ1, φ.apply_symm_apply]; exact hu
  rw [← Finset.card_image_of_injective _ φ.injective, himg, Finset.card_product]

/-- **One child in each class.** Let `A` have 60 onsets on 720 pulses. If one set `B'` is a spectrum
of all the sets of 20 onsets made of one class modulo `9` of `A` in each class modulo `3`, then `A`
tiles. -/
theorem isTiling_of_forall_choice {A B' : Finset (ZMod 720)} (hA : A.card = 60)
    (hchoice : ∀ c : Fin 3 → Fin 3,
      let Xc := A.filter fun a => a.val % 9 = a.val % 3 + 3 * (c ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val
      Xc.card = 20 ∧ ZMod.IsSpectralPair Xc B') :
    ∃ T : Finset (ZMod 720), IsTiling A T := by
  classical
  have h80dvd : 80 ∣ 720 := by norm_num
  have hcop : Nat.Coprime 9 80 := by norm_num
  let Y₀ : Finset (ZMod 80) := B'.image fun β =>
    ZMod.castHom h80dvd (ZMod 80) β * (invP (3 ^ 2) 80 : ZMod 80)
  obtain ⟨D, hD⟩ := hasCommonComplements_of_card_primeFactors_le_two primeFactors_80_le_two Y₀
  have hXc_tile : ∀ c : Fin 3 → Fin 3,
      let Xc := A.filter fun a => a.val % 9 = a.val % 3 + 3 * (c ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val
      Set.InjOn (ZMod.castHom h80dvd (ZMod 80)) Xc ∧
        IsTiling (Xc.image (ZMod.castHom h80dvd (ZMod 80))) D := by
    intro c
    obtain ⟨hXc_card, hXc_sp⟩ := hchoice c
    obtain ⟨hinj, hsp80⟩ := image_mod80_spectral hXc_sp hXc_card
    have hne : ((A.filter fun a => a.val % 9 = a.val % 3 + 3 * (c ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val).image
        (ZMod.castHom h80dvd (ZMod 80))).Nonempty :=
      (Finset.card_pos.1 (by omega)).image _
    exact ⟨hinj, hD _ hne hsp80⟩
  have hD_card : D.card = 4 := by
    obtain ⟨hinj0, ht0⟩ := hXc_tile (fun _ => 0)
    have h0 := ht0.card_mul_card
    rw [Finset.card_image_of_injOn hinj0, (hchoice (fun _ => 0)).1] at h0
    omega
  let S3 : Finset (ZMod 9) := {0, 1, 2}
  let T : Finset (ZMod 720) := Finset.univ.filter fun t =>
    ZMod.castHom h80dvd (ZMod 80) t ∈ D ∧
    ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) t ∈ S3
  have hT_card : T.card = 12 := by
    rw [card_filter_mod9_mod80, show S3.card = 3 by decide, hD_card]
  refine ⟨T, isTiling_of_card_of_inj (by rw [hA, hT_card]) ?_⟩
  intro a₁ ha₁ a₂ ha₂ t₁ ht₁ t₂ ht₂ heq
  have hval_S3 : ∀ t ∈ T, t.val % 9 < 3 := fun t ht => by
    have hmem := (Finset.mem_filter.1 ht).2.2
    have hcast9 : ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) t = (t.val : ZMod 9) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t]; exact map_natCast _ _
    rw [hcast9] at hmem
    have : (t.val : ZMod 9) = 0 ∨ (t.val : ZMod 9) = 1 ∨ (t.val : ZMod 9) = 2 := by
      simpa [S3] using hmem
    rcases this with h0 | h1 | h2
    · have := congrArg ZMod.val h0; rw [ZMod.val_natCast] at this; change t.val % 9 = 0 at this; omega
    · have := congrArg ZMod.val h1; rw [ZMod.val_natCast] at this; change t.val % 9 = 1 at this; omega
    · have := congrArg ZMod.val h2; rw [ZMod.val_natCast] at this; change t.val % 9 = 2 at this; omega
  have ht1_lt : t₁.val % 9 < 3 := hval_S3 t₁ ht₁
  have ht2_lt : t₂.val % 9 < 3 := hval_S3 t₂ ht₂
  -- If `a₁ ≡ a₂ (mod 3)`, then `t₂ - t₁ = a₁ - a₂ ≡ 0 (mod 3)`, forcing `t₁ ≡ t₂ (mod 9)` and `a₁ ≡ a₂ (mod 9)`.
  have hsame9 : a₁.val % 3 = a₂.val % 3 → a₁.val % 9 = a₂.val % 9 := by
    intro h3
    have hcast9 : ∀ x : ZMod 720, ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) x = (x.val : ZMod 9) := fun x => by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact map_natCast _ _
    have h9eq := congrArg (ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9)) heq
    rw [map_add, map_add, hcast9, hcast9, hcast9, hcast9] at h9eq
    have hval9 : (a₁.val + t₁.val) % 9 = (a₂.val + t₂.val) % 9 := by
      rw [← Nat.cast_add, ← Nat.cast_add] at h9eq
      exact (ZMod.natCast_eq_natCast_iff' _ _ 9).1 h9eq
    omega
  -- Choose `c : Fin 3 → Fin 3` putting both `a₁` and `a₂` into `X_c`.
  let s₁ : Fin 3 := ⟨a₁.val % 3, Nat.mod_lt _ (by norm_num)⟩
  let s₂ : Fin 3 := ⟨a₂.val % 3, Nat.mod_lt _ (by norm_num)⟩
  let u₁ : Fin 3 := ⟨a₁.val % 9 / 3, by omega⟩
  let u₂ : Fin 3 := ⟨a₂.val % 9 / 3, by omega⟩
  let c : Fin 3 → Fin 3 := fun s => if s = s₁ then u₁ else u₂
  have ha₁_Xc : a₁ ∈ A.filter (fun a => a.val % 9 = a.val % 3 + 3 * (c ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val) :=
    Finset.mem_filter.2 ⟨ha₁, by
      change a₁.val % 9 = s₁.val + 3 * (c s₁).val
      simp only [c, ite_true, s₁, u₁]; omega⟩
  have ha₂_Xc : a₂ ∈ A.filter (fun a => a.val % 9 = a.val % 3 + 3 * (c ⟨a.val % 3, Nat.mod_lt _ (by norm_num)⟩).val) :=
    Finset.mem_filter.2 ⟨ha₂, by
      change a₂.val % 9 = s₂.val + 3 * (c s₂).val
      by_cases hs : s₂ = s₁
      · have h3 : a₁.val % 3 = a₂.val % 3 := (congrArg Fin.val hs).symm
        have h9 := hsame9 h3
        simp only [c, ite_eq_left hs, s₂, u₁]; omega
      · simp only [c, ite_eq_right hs, s₂, u₂]; omega⟩
  obtain ⟨hinj_c, htile_c⟩ := hXc_tile c
  have heq_80 := congrArg (ZMod.castHom h80dvd (ZMod 80)) heq
  rw [map_add, map_add] at heq_80
  have hu := (isTiling_iff_existsUnique.1 htile_c) (ZMod.castHom h80dvd (ZMod 80) (a₁ + t₁))
  have h1 := hu.unique (y₁ := (ZMod.castHom h80dvd (ZMod 80) a₁, ZMod.castHom h80dvd (ZMod 80) t₁))
    (y₂ := (ZMod.castHom h80dvd (ZMod 80) a₂, ZMod.castHom h80dvd (ZMod 80) t₂))
    ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha₁_Xc, (Finset.mem_filter.1 ht₁).2.1⟩, (map_add _ a₁ t₁).symm⟩
    ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha₂_Xc, (Finset.mem_filter.1 ht₂).2.1⟩, by
      simpa [map_add] using heq_80.symm⟩
  exact hinj_c ha₁_Xc ha₂_Xc (congrArg Prod.fst h1)

/-- **Full classes of `B` mod `80` of order `9` imply `A` tiles.** -/
theorem isTiling_of_full_80_B_ord9 {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hB_full : ∀ r : ℕ, (B.filter fun b => b.val % 80 = r % 80).card = 0 ∨
      (B.filter fun b => b.val % 80 = r % 80).card = 3)
    (hB_mod3 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁.val % 80 = b₂.val % 80 →
      b₁.val % 3 ≠ b₂.val % 3) :
    ∃ T : Finset (ZMod 720), IsTiling A T := by
  exact isTiling_of_forall_choice hA (isSpectralPair_choice_of_full_80_ord9 h hA hB_full hB_mod3).2

/-- **Full classes of `A` mod `80` of order `9` imply `A` tiles.** -/
theorem isTiling_of_full_80_A_ord9 {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hA_full : ∀ r : ℕ, (A.filter fun a => a.val % 80 = r % 80).card = 0 ∨
      (A.filter fun a => a.val % 80 = r % 80).card = 3)
    (hA_mod3 : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → a₁.val % 80 = a₂.val % 80 →
      a₁.val % 3 ≠ a₂.val % 3) :
    ∃ T : Finset (ZMod 720), IsTiling A T := by
  classical
  have hB_card : B.card = 60 := by rw [← h.card_eq, hA]
  obtain ⟨hA'_card, hchoice⟩ := isSpectralPair_choice_of_full_80_ord9 h.symm hB_card hA_full hA_mod3
  set A' := A.filter fun a => a.val % 3 = 0
  obtain ⟨hX_card, hX_sp⟩ := hchoice (fun _ => 0)
  have h80dvd : 80 ∣ 720 := by norm_num
  have hcop : Nat.Coprime 9 80 := by norm_num
  obtain ⟨hinjA', hsp80⟩ := image_mod80_spectral hX_sp.symm hA'_card
  have hA'ne : (A'.image (ZMod.castHom h80dvd (ZMod 80))).Nonempty :=
    (Finset.card_pos.1 (by omega)).image _
  obtain ⟨D, hD⟩ := (fugledeOnClock_of_card_primeFactors_le_two primeFactors_80_le_two
    (A'.image (ZMod.castHom h80dvd (ZMod 80))) hA'ne).2
    ((isSpectral_iff_zmod_isSpectral _).2 (ZMod.isSpectral_iff.2 ⟨_, hsp80⟩))
  have hD_card : D.card = 4 := by
    have h0 := hD.card_mul_card
    rw [Finset.card_image_of_injOn hinjA', hA'_card] at h0
    omega
  -- Every `A_s` maps injectively into `A'.image (castHom 80)`.
  have hA_triple : ∀ a ∈ A, ∀ s : Fin 3,
      ∃ a' ∈ A, a'.val % 80 = a.val % 80 ∧ a'.val % 3 = s.val := by
    intro a ha s
    set C := A.filter fun x => x.val % 80 = a.val % 80
    have hC_pos : C.card ≠ 0 :=
      (Finset.card_pos.2 ⟨a, (Finset.mem_filter (p := fun x => x.val % 80 = a.val % 80)).2 ⟨ha, rfl⟩⟩).ne'
    have hC_card : C.card = 3 := (hA_full a.val).resolve_left hC_pos
    have hinj : Set.InjOn (fun x : ZMod 720 => x.val % 3) C := by
      intro x hx y hy hxy; by_contra hne
      exact hA_mod3 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
        ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hxy
    have hsub : C.image (fun x : ZMod 720 => x.val % 3) ⊆ Finset.range 3 := by
      intro k hk; obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))
    have heq : C.image (fun x : ZMod 720 => x.val % 3) = Finset.range 3 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hC_card, Finset.card_range])
    obtain ⟨a', ha', hmod⟩ := Finset.mem_image.1 (heq ▸ Finset.mem_range.2 s.isLt)
    exact ⟨a', (Finset.mem_filter.1 ha').1, (Finset.mem_filter.1 ha').2, hmod⟩
  let S3 : Finset (ZMod 9) := {0, 3, 6}
  let T : Finset (ZMod 720) := Finset.univ.filter fun t =>
    ZMod.castHom h80dvd (ZMod 80) t ∈ D ∧
    ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) t ∈ S3
  have hT_card : T.card = 12 := by
    rw [card_filter_mod9_mod80, show S3.card = 3 by decide, hD_card]
  refine ⟨T, isTiling_of_card_of_inj (by rw [hA, hT_card]) ?_⟩
  intro a₁ ha₁ a₂ ha₂ t₁ ht₁ t₂ ht₂ heq
  have hval_S3 : ∀ t ∈ T, t.val % 3 = 0 := fun t ht => by
    have hmem := (Finset.mem_filter.1 ht).2.2
    have hcast9 : ZMod.castHom (by norm_num : 9 ∣ 720) (ZMod 9) t = (t.val : ZMod 9) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t]; exact map_natCast _ _
    rw [hcast9] at hmem
    have : (t.val : ZMod 9) = 0 ∨ (t.val : ZMod 9) = 3 ∨ (t.val : ZMod 9) = 6 := by
      simpa [S3] using hmem
    rcases this with h0 | h3 | h6
    · have := congrArg ZMod.val h0; rw [ZMod.val_natCast] at this; change t.val % 9 = 0 at this; omega
    · have := congrArg ZMod.val h3; rw [ZMod.val_natCast] at this; change t.val % 9 = 3 at this; omega
    · have := congrArg ZMod.val h6; rw [ZMod.val_natCast] at this; change t.val % 9 = 6 at this; omega
  have ha_mod3 : a₁.val % 3 = a₂.val % 3 := by
    have hcast3 : ∀ x : ZMod 720, ZMod.castHom (by norm_num : 3 ∣ 720) (ZMod 3) x = (x.val : ZMod 3) := fun x => by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact map_natCast _ _
    have h3eq := congrArg (ZMod.castHom (by norm_num : 3 ∣ 720) (ZMod 3)) heq
    rw [map_add, map_add, hcast3, hcast3, hcast3, hcast3] at h3eq
    have h1 : (t₁.val : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero (hval_S3 t₁ ht₁))
    have h2 : (t₂.val : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero (hval_S3 t₂ ht₂))
    rw [h1, h2, add_zero, add_zero] at h3eq
    exact (ZMod.natCast_eq_natCast_iff' _ _ 3).1 h3eq
  obtain ⟨a₁', ha₁'A, hm₁, h0₁⟩ := hA_triple a₁ ha₁ 0
  obtain ⟨a₂', ha₂'A, hm₂, h0₂⟩ := hA_triple a₂ ha₂ 0
  have hcast80_val : ∀ x : ZMod 720, (ZMod.castHom h80dvd (ZMod 80) x).val = x.val % 80 := fun x => by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast, ZMod.val_natCast]
  have ha₁'_mem : ZMod.castHom h80dvd (ZMod 80) a₁ ∈ A'.image (ZMod.castHom h80dvd (ZMod 80)) :=
    Finset.mem_image.2 ⟨a₁', Finset.mem_filter.2 ⟨ha₁'A, h0₁⟩,
      ZMod.val_injective 80 (by rw [hcast80_val, hcast80_val, hm₁])⟩
  have ha₂'_mem : ZMod.castHom h80dvd (ZMod 80) a₂ ∈ A'.image (ZMod.castHom h80dvd (ZMod 80)) :=
    Finset.mem_image.2 ⟨a₂', Finset.mem_filter.2 ⟨ha₂'A, h0₂⟩,
      ZMod.val_injective 80 (by rw [hcast80_val, hcast80_val, hm₂])⟩
  have heq_80 := congrArg (ZMod.castHom h80dvd (ZMod 80)) heq
  rw [map_add, map_add] at heq_80
  have hu := (isTiling_iff_existsUnique.1 hD) (ZMod.castHom h80dvd (ZMod 80) (a₁ + t₁))
  have h1 := hu.unique (y₁ := (ZMod.castHom h80dvd (ZMod 80) a₁, ZMod.castHom h80dvd (ZMod 80) t₁))
    (y₂ := (ZMod.castHom h80dvd (ZMod 80) a₂, ZMod.castHom h80dvd (ZMod 80) t₂))
    ⟨Finset.mem_product.2 ⟨ha₁'_mem, (Finset.mem_filter.1 ht₁).2.1⟩, (map_add _ a₁ t₁).symm⟩
    ⟨Finset.mem_product.2 ⟨ha₂'_mem, (Finset.mem_filter.1 ht₂).2.1⟩, by
      simpa [map_add] using heq_80.symm⟩
  have ha_mod80 : a₁.val % 80 = a₂.val % 80 := by
    have hv := congrArg ZMod.val (congrArg Prod.fst h1)
    rwa [hcast80_val, hcast80_val] at hv
  by_contra hne
  exact hA_mod3 a₁ ha₁ a₂ ha₂ hne ha_mod80 ha_mod3

/-- **Helper: `diffOrd 720 (x₁ - x₂) = 3` or `9` for distinct elements of a class mod `80`.** -/
private theorem diffOrd_mod80 {x₁ x₂ : ZMod 720} (hne : x₁ ≠ x₂) (hm : x₁.val % 80 = x₂.val % 80) :
    diffOrd 720 (x₁ - x₂) = 3 ∨ diffOrd 720 (x₁ - x₂) = 9 := by
  have h80 : 80 ∣ (x₁ - x₂).val := by
    have hval : (x₁ - x₂).val = (x₁.val + (720 - x₂.val)) % 720 := by
      rw [show x₁ - x₂ = ((x₁.val + (720 - x₂.val) : ℕ) : ZMod 720) by
        push_cast; rw [Nat.cast_sub x₂.val_lt.le, show ((720 : ℕ) : ZMod 720) = 0 from ZMod.natCast_self 720,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring]
      exact ZMod.val_natCast 720 _
    have hcast : ((x₁.val + (720 - x₂.val) : ℕ) : ZMod 80) = (x₁.val : ZMod 80) - (x₂.val : ZMod 80) := by
      push_cast; rw [Nat.cast_sub x₂.val_lt.le, show ((720 : ℕ) : ZMod 80) = 0 by decide]; ring
    rw [hval, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (by norm_num : 80 ∣ 720),
      ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hcast, sub_eq_zero]
    exact (ZMod.natCast_eq_natCast_iff' x₁.val x₂.val 80).2 hm
  have hg_dv : 80 ∣ Nat.gcd (x₁ - x₂).val 720 := Nat.dvd_gcd h80 (by norm_num)
  have hne_val : (x₁ - x₂).val ≠ 0 := fun hz => hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 hz))
  have hg_lt : Nat.gcd (x₁ - x₂).val 720 < 720 := by
    by_contra hge
    have := Nat.gcd_le_left 720 (Nat.pos_of_ne_zero hne_val); have := (x₁ - x₂).val_lt; omega
  have hq_dv : diffOrd 720 (x₁ - x₂) ∣ 9 := by
    obtain ⟨k, hk⟩ := hg_dv
    have hk_dv : k ∣ 9 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 80)
      (hk ▸ Nat.gcd_dvd_right (x₁ - x₂).val 720)
    dsimp [diffOrd]; rw [hk, show 720 = 80 * 9 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num)]
    exact Nat.div_dvd_of_dvd hk_dv
  have hq_ne1 : diffOrd 720 (x₁ - x₂) ≠ 1 := by
    dsimp [diffOrd]; intro h1
    have := Nat.div_mul_cancel (Nat.gcd_dvd_right (x₁ - x₂).val 720)
    rw [h1, one_mul] at this; omega
  have := Nat.le_of_dvd (by norm_num) hq_dv
  interval_cases hq : diffOrd 720 (x₁ - x₂) <;> norm_num at hq_dv <;> tauto

/-- **Full classes modulo `80` (size `3`) imply `A` tiles (for `60` onsets on `720` pulses).** -/
theorem isTiling_of_full_80_720 {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hfull : (∀ r : ℕ, (B.filter fun b => b.val % 80 = r % 80).card = 0 ∨
        (B.filter fun b => b.val % 80 = r % 80).card = 3) ∨
      (∀ r : ℕ, (A.filter fun a => a.val % 80 = r % 80).card = 0 ∨
        (A.filter fun a => a.val % 80 = r % 80).card = 3)) :
    ∃ T : Finset (ZMod 720), IsTiling A T := by
  have hmod240_of_ord3 : ∀ {x₁ x₂ : ZMod 720}, diffOrd 720 (x₁ - x₂) = 3 → x₁.val % 240 = x₂.val % 240 := by
    intro x₁ x₂ h3
    have hdv := Nat.gcd_dvd_right (x₁ - x₂).val 720
    have hg : Nat.gcd (x₁ - x₂).val 720 = 240 := by
      dsimp [diffOrd] at h3; have := Nat.div_mul_cancel hdv; rw [h3] at this; omega
    have h240 : 240 ∣ (x₁ - x₂).val := hg ▸ Nat.gcd_dvd_left _ _
    have hval : (x₁ - x₂).val = (x₁.val + (720 - x₂.val)) % 720 := by
      rw [show x₁ - x₂ = ((x₁.val + (720 - x₂.val) : ℕ) : ZMod 720) by
        push_cast; rw [Nat.cast_sub x₂.val_lt.le, show ((720 : ℕ) : ZMod 720) = 0 from ZMod.natCast_self 720,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring]
      exact ZMod.val_natCast 720 _
    have hcast : ((x₁.val + (720 - x₂.val) : ℕ) : ZMod 240) = (x₁.val : ZMod 240) - (x₂.val : ZMod 240) := by
      push_cast; rw [Nat.cast_sub x₂.val_lt.le, show ((720 : ℕ) : ZMod 240) = 0 by decide]; ring
    rw [hval, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (by norm_num : 240 ∣ 720),
      ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hcast, sub_eq_zero] at h240
    exact (ZMod.natCast_eq_natCast_iff' x₁.val x₂.val 240).1 h240
  have hmod3_ne_of_ord9 : ∀ {x₁ x₂ : ZMod 720}, diffOrd 720 (x₁ - x₂) = 9 → x₁.val % 80 = x₂.val % 80 →
      x₁.val % 3 ≠ x₂.val % 3 := by
    intro x₁ x₂ h9 hm h3
    have hdv := Nat.gcd_dvd_right (x₁ - x₂).val 720
    have hg : Nat.gcd (x₁ - x₂).val 720 = 80 := by
      dsimp [diffOrd] at h9; have := Nat.div_mul_cancel hdv; rw [h9] at this; omega
    have h3dv : 3 ∣ (x₁ - x₂).val := by
      have hval : (x₁ - x₂).val = (x₁.val + (720 - x₂.val)) % 720 := by
        rw [show x₁ - x₂ = ((x₁.val + (720 - x₂.val) : ℕ) : ZMod 720) by
          push_cast; rw [Nat.cast_sub x₂.val_lt.le, show ((720 : ℕ) : ZMod 720) = 0 from ZMod.natCast_self 720,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring]
        exact ZMod.val_natCast 720 _
      have hcast : ((x₁.val + (720 - x₂.val) : ℕ) : ZMod 3) = (x₁.val : ZMod 3) - (x₂.val : ZMod 3) := by
        push_cast; rw [Nat.cast_sub x₂.val_lt.le, show ((720 : ℕ) : ZMod 3) = 0 by decide]; ring
      rw [hval, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 720),
        ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hcast, sub_eq_zero]
      exact (ZMod.natCast_eq_natCast_iff' x₁.val x₂.val 3).2 h3
    have h80dv : 80 ∣ (x₁ - x₂).val := hg ▸ Nat.gcd_dvd_left _ _
    have h240 : 240 ∣ Nat.gcd (x₁ - x₂).val 720 :=
      Nat.dvd_gcd ((show Nat.Coprime 3 80 by norm_num).mul_dvd_of_dvd_of_dvd h3dv h80dv) (by norm_num)
    rw [hg] at h240; norm_num at h240
  rcases hfull with hB | hA'
  · by_cases h3 : ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ b₁.val % 80 = b₂.val % 80 ∧ diffOrd 720 (b₁ - b₂) = 3
    · obtain ⟨b₁, hb₁, b₂, hb₂, hne, -, h3d⟩ := h3
      have hcyc3 : Polynomial.cyclotomic 3 ℤ ∣ setMaskPoly A := h3d ▸ cyclotomic_diffOrd_dvd_of_isSpectralPair h.symm hb₁ hb₂ hne
      have hnb := not_both_three_nine_720 h.symm (by rw [← h.card_eq, hA])
      have hB_mod : ∀ x₁ ∈ B, ∀ x₂ ∈ B, x₁.val % 80 = x₂.val % 80 → x₁.val % 240 = x₂.val % 240 := by
        intro x₁ hx₁ x₂ hx₂ hm
        by_cases hxx : x₁ = x₂
        · rw [hxx]
        · rcases diffOrd_mod80 hxx hm with h' | h'
          · exact hmod240_of_ord3 h'
          · exfalso; exact hnb ⟨hcyc3, h' ▸ cyclotomic_diffOrd_dvd_of_isSpectralPair h.symm hx₁ hx₂ hxx⟩
      have : NeZero (3 ^ 2 * 80) := ⟨by norm_num⟩
      let e : ZMod (3 ^ 2 * 80) ≃+* ZMod 720 := ZMod.ringEquivCongr (by norm_num)
      have hval_e : ∀ x : ZMod 720, (e.symm x).val = x.val := fun x => by
        have : e.symm x = ((x.val : ℕ) : ZMod (3 ^ 2 * 80)) := by simp [e]
        rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq x.val_lt (by norm_num))]
      have hsp' : ZMod.IsSpectralPair (A.image e.symm) (B.image e.symm) :=
        ZMod.isSpectralPair_iff.2 ⟨by
          rw [Finset.card_image_of_injective _ e.symm.injective,
              Finset.card_image_of_injective _ e.symm.injective, h.card_eq],
          fun b₁' hb₁' b₂' hb₂' hne' => by
            obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 hb₁'
            obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 hb₂'
            rw [Finset.sum_image e.symm.injective.injOn]
            simpa [e] using h.sum_stdAddChar_sub_eq_zero hx₁ hx₂ (fun heq => hne' (by rw [heq]))⟩
      obtain ⟨T', hT'⟩ := isTiling_of_full_B_ord_p (p := 3) (e := 2) (m := 80) (c := 20)
        Nat.prime_three (by norm_num) (by norm_num) (by norm_num) primeFactors_80_le_two
        hsp' (by rw [Finset.card_image_of_injective _ e.symm.injective, hA]) (by norm_num)
        (fun r => by
          have hfilt : ((B.image e.symm).filter fun x => x.val % 80 = r % 80).card =
              (B.filter fun x => x.val % 80 = r % 80).card := by
            rw [← Finset.card_image_of_injective _ e.injective]; congr 1; ext x
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨y, ⟨⟨z, hz, rfl⟩, hm⟩, rfl⟩; exact ⟨hz, by rwa [hval_e] at hm⟩
            · rintro ⟨hx, hm⟩; exact ⟨e.symm x, ⟨⟨x, hx, rfl⟩, by rwa [hval_e]⟩, e.apply_symm_apply x⟩
          rw [hfilt]; exact hB r)
        (fun x₁ hx₁ x₂ hx₂ hm => by
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 hx₁
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 hx₂
          rw [hval_e, hval_e] at hm ⊢
          exact hB_mod y₁ hy₁ y₂ hy₂ hm)
      refine ⟨T'.image e, ?_⟩
      have hA_eq : (A.image e.symm).image e = A := by ext x; simp
      rw [isTiling_iff_existsUnique] at hT' ⊢
      intro x
      obtain ⟨⟨a, t⟩, ⟨hmem, hsum⟩, huniq⟩ := hT' (e.symm x)
      obtain ⟨ha, ht⟩ := Finset.mem_product.1 hmem
      refine ⟨(e a, e t), ⟨Finset.mem_product.2 ⟨hA_eq ▸ Finset.mem_image_of_mem _ ha,
        Finset.mem_image_of_mem _ ht⟩, by rw [← map_add, hsum, e.apply_symm_apply]⟩, ?_⟩
      rintro ⟨a', t'⟩ ⟨hmem', hsum'⟩
      obtain ⟨ha', ht'⟩ := Finset.mem_product.1 hmem'
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 (hA_eq.symm ▸ ha')
      obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.1 ht'
      have h1 := huniq (a₀, t₀) ⟨Finset.mem_product.2 ⟨ha₀, ht₀⟩, by
        apply e.injective; rw [map_add, e.apply_symm_apply, hsum']⟩
      cases h1; rfl
    · exact isTiling_of_full_80_B_ord9 h hA hB fun b₁ hb₁ b₂ hb₂ hne hm =>
        hmod3_ne_of_ord9 ((diffOrd_mod80 hne hm).resolve_left fun h3d => h3 ⟨b₁, hb₁, b₂, hb₂, hne, hm, h3d⟩) hm
  · by_cases h3 : ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ a₁.val % 80 = a₂.val % 80 ∧ diffOrd 720 (a₁ - a₂) = 3
    · obtain ⟨a₁, ha₁, a₂, ha₂, hne, -, h3d⟩ := h3
      have hcyc3 : Polynomial.cyclotomic 3 ℤ ∣ setMaskPoly B := h3d ▸ cyclotomic_diffOrd_dvd_of_isSpectralPair h ha₁ ha₂ hne
      have hnb := not_both_three_nine_720 h hA
      have hA_mod : ∀ x₁ ∈ A, ∀ x₂ ∈ A, x₁.val % 80 = x₂.val % 80 → x₁.val % 240 = x₂.val % 240 := by
        intro x₁ hx₁ x₂ hx₂ hm
        by_cases hxx : x₁ = x₂
        · rw [hxx]
        · rcases diffOrd_mod80 hxx hm with h' | h'
          · exact hmod240_of_ord3 h'
          · exfalso; exact hnb ⟨hcyc3, h' ▸ cyclotomic_diffOrd_dvd_of_isSpectralPair h hx₁ hx₂ hxx⟩
      -- `A` is periodic mod `240`, so `exists_isTiling_of_periodic` reduces to `ℤ/240` with size `20`,
      -- where `3 ∤ 20` drops `3` to `ℤ/80` (2 prime factors).
      have h240_per : ∀ a ∈ A, ∀ x : ZMod 720, x.val % 240 = a.val % 240 → x ∈ A := by
        intro a ha x hxM
        set C := A.filter fun y => y.val % 80 = a.val % 80
        have hC_pos : C.card ≠ 0 :=
          (Finset.card_pos.2 ⟨a, (Finset.mem_filter (p := fun y => y.val % 80 = a.val % 80)).2 ⟨ha, rfl⟩⟩).ne'
        have hC_card : C.card = 3 := (hA' a.val).resolve_left hC_pos
        let G : Finset (ZMod 720) := (Finset.range 3).image fun j => ((a.val % 240 + j * 240 : ℕ) : ZMod 720)
        have hG_card : G.card = 3 := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro j₁ hj₁ j₂ hj₂ heq
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by have := Finset.mem_range.1 hj₁; omega),
              ZMod.val_natCast_of_lt (by have := Finset.mem_range.1 hj₂; omega)] at hv
          omega
        have hsub : C ⊆ G := fun y hy => Finset.mem_image.2 ⟨y.val / 240,
          Finset.mem_range.2 (by have := y.val_lt; omega), by
            rw [← hA_mod y (Finset.mem_filter.1 hy).1 a ha (Finset.mem_filter.1 hy).2]
            have := Nat.div_add_mod y.val 240
            rw [show y.val % 240 + y.val / 240 * 240 = y.val by omega, ZMod.natCast_zmod_val]⟩
        have heq_G : C = G := Finset.eq_of_subset_of_card_le hsub (by rw [hC_card, hG_card])
        have hxG : x ∈ G := Finset.mem_image.2 ⟨x.val / 240,
          Finset.mem_range.2 (by have := x.val_lt; omega), by
            rw [← hxM]; have := Nat.div_add_mod x.val 240
            rw [show x.val % 240 + x.val / 240 * 240 = x.val by omega, ZMod.natCast_zmod_val]⟩
        rw [← heq_G] at hxG
        exact (Finset.mem_filter.1 hxG).1
      -- Show `A.image (castHom 240)` tiles `ℤ/240` (since `3 ∤ 20` reduces it to `ℤ/80`), then lift.
      have h240_dvd : 240 ∣ 720 := by norm_num
      have hA_img_card : (A.image (ZMod.castHom h240_dvd (ZMod 240))).card = 20 := by
        have hfib : ∀ a' ∈ A.image (ZMod.castHom h240_dvd (ZMod 240)),
            (A.filter fun a => ZMod.castHom h240_dvd (ZMod 240) a = a').card = 3 := by
          intro a' ha'
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
          have h1 : (A.filter fun x => ZMod.castHom h240_dvd (ZMod 240) x = ZMod.castHom h240_dvd (ZMod 240) a) =
              grid a 240 := by
            ext x; rw [Finset.mem_filter, mem_grid_iff_mod_eq h240_dvd]
            have hcast : ZMod.castHom h240_dvd (ZMod 240) x = ZMod.castHom h240_dvd (ZMod 240) a ↔
                x.val % 240 = a.val % 240 := by
              conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val a]
              simp only [map_natCast]; exact ZMod.natCast_eq_natCast_iff' x.val a.val 240
            rw [hcast]; exact ⟨fun hx => hx.2, fun hx => ⟨h240_per a ha x hx, hx⟩⟩
          rw [h1, card_grid _ h240_dvd]
        have hsum := Finset.card_eq_sum_card_image (ZMod.castHom h240_dvd (ZMod 240)) A
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hA] at hsum; omega
      have hA_eq : A = Finset.univ.filter fun x =>
          ZMod.castHom h240_dvd (ZMod 240) x ∈ A.image (ZMod.castHom h240_dvd (ZMod 240)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨a, ha, hax⟩ => h240_per a ha x ?_⟩
        conv_lhs at hax => rw [← ZMod.natCast_zmod_val a]
        conv_rhs at hax => rw [← ZMod.natCast_zmod_val x]
        simp only [map_natCast] at hax
        exact ((ZMod.natCast_eq_natCast_iff' a.val x.val 240).1 hax).symm
      -- Pick a class of `B` mod `3` of size `≥ 20` to give a spectrum of `A mod 240` in `ℤ/240`.
      obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := B)
        (t := Finset.range 3) (f := fun b => b.val % 3) (n := 20)
        (fun b _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) ⟨0, by simp⟩
        (by rw [Finset.card_range, ← h.card_eq, hA])
      obtain ⟨B₁, hB₁, hB₁card⟩ := Finset.exists_subset_card_eq hy
      have hspec240 : TilingCanons.IsSpectral (A.image (ZMod.castHom h240_dvd (ZMod 240))) := by
        refine isSpectral_of_dvd_sub (l := 3) (B := B₁)
          ((Finset.card_pos.1 (by omega : 0 < A.card)).image _)
          (by rw [hA_img_card, hB₁card]) ?_ ?_
        · intro b hb b' hb'
          exact (dvd_val_sub_iff ⟨240, by norm_num⟩ b b').2
            ((Finset.mem_filter.1 (hB₁ hb)).2.trans (Finset.mem_filter.1 (hB₁ hb')).2.symm)
        · intro b hb b' hb' hne t ht
          have h1 := h.sum_stdAddChar_sub_eq_zero (Finset.mem_filter.1 (hB₁ hb)).1
            (Finset.mem_filter.1 (hB₁ hb')).1 hne
          rw [ht, ← Finset.sum_fiberwise_of_maps_to (s := A)
            (t := A.image (ZMod.castHom h240_dvd (ZMod 240)))
            (g := ZMod.castHom h240_dvd (ZMod 240))
            (fun a ha => Finset.mem_image_of_mem _ ha)] at h1
          have hfib : ∀ a' ∈ A.image (ZMod.castHom h240_dvd (ZMod 240)),
              ∑ a ∈ A.filter (fun a => ZMod.castHom h240_dvd (ZMod 240) a = a'),
                stdAddChar (a * ((3 * t : ℤ) : ZMod 720)) =
              (3 : ℂ) * stdAddChar (a' * (t : ZMod 240)) := by
            intro a' ha'
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
            have hcard3 : (A.filter fun x => ZMod.castHom h240_dvd (ZMod 240) x =
                ZMod.castHom h240_dvd (ZMod 240) a).card = 3 := by
              have hgr : (A.filter fun x => ZMod.castHom h240_dvd (ZMod 240) x =
                  ZMod.castHom h240_dvd (ZMod 240) a) = grid a 240 := by
                ext x; rw [Finset.mem_filter, mem_grid_iff_mod_eq h240_dvd]
                have hcast : ZMod.castHom h240_dvd (ZMod 240) x = ZMod.castHom h240_dvd (ZMod 240) a ↔
                    x.val % 240 = a.val % 240 := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val a]
                  simp only [map_natCast]; exact ZMod.natCast_eq_natCast_iff' x.val a.val 240
                rw [hcast]; exact ⟨fun hx => hx.2, fun hx => ⟨h240_per a ha x hx, hx⟩⟩
              rw [hgr, card_grid _ h240_dvd]
            have hterm : ∀ x ∈ A.filter (fun x => ZMod.castHom h240_dvd (ZMod 240) x =
                ZMod.castHom h240_dvd (ZMod 240) a),
                stdAddChar (x * ((3 * t : ℤ) : ZMod 720)) =
                  stdAddChar (ZMod.castHom h240_dvd (ZMod 240) a * (t : ZMod 240)) := fun x hx => by
              have hstd := stdAddChar_mul_mul (l := 3) (M := 240) (by norm_num : 720 = 3 * 240) h240_dvd x t
              simpa [(Finset.mem_filter.1 hx).2] using hstd
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard3, nsmul_eq_mul]; norm_num
          rw [show (↑(3 : ℕ) * t : ℤ) = 3 * t by norm_num] at h1
          rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum] at h1
          exact (mul_eq_zero.1 h1).resolve_left (by norm_num)
      obtain ⟨Λ240, hΛ240⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral _).1 hspec240)
      have : NeZero (3 ^ 1 * 80) := ⟨by norm_num⟩
      have hF80 : FugledeOnClock 80 := fugledeOnClock_of_card_primeFactors_le_two primeFactors_80_le_two
      obtain ⟨T240, hT240⟩ := exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 1) (b := 80)
        (by norm_num) Nat.prime_three (by norm_num) (by norm_num) hF80
        ((Finset.card_pos.1 (by omega : 0 < A.card)).image _) hΛ240 (by rw [hA_img_card]; norm_num)
      rw [hA_eq]
      exact exists_isTiling_preimage h240_dvd hT240
    · exact isTiling_of_full_80_A_ord9 h hA hA' fun a₁ ha₁ a₂ ha₂ hne hm =>
        hmod3_ne_of_ord9 ((diffOrd_mod80 hne hm).resolve_left fun h3d => h3 ⟨a₁, ha₁, a₂, ha₂, hne, hm, h3d⟩) hm

/-- **Corollary: if `A` (60 onsets on 720 pulses) does not tile, then `A` misses an order
`d > 1` dividing `80` (no difference of order `d`, `3 * d`, or `9 * d`).** -/
theorem exists_missing_order_80_of_not_tiling {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60)
    (hnt : ¬ ∃ T : Finset (ZMod 720), IsTiling A T) :
    ∃ d ∈ (80 : ℕ).divisors, 1 < d ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
        diffOrd 720 (a₁ - a₂) ≠ d ∧ diffOrd 720 (a₁ - a₂) ≠ 3 * d ∧ diffOrd 720 (a₁ - a₂) ≠ 9 * d := by
  have hnotfull : ∃ r : ℕ, (B.filter fun b => b.val % 80 = r % 80).card ≠ 0 ∧
      (B.filter fun b => b.val % 80 = r % 80).card ≠ 3 := by
    by_contra hall
    push Not at hall
    exact hnt (isTiling_of_full_80_720 h hA (Or.inl fun r => by
      by_cases hz : (B.filter fun b => b.val % 80 = r % 80).card = 0
      · exact Or.inl hz
      · exact Or.inr (hall r hz)))
  exact exists_missing_order_80_of_not_full h hA hnotfull

end TilingCanons
