module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOneDigit
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSevenTwentyPatterns

/-!
# Linked places in base 3 for 60 onsets on 720 pulses

Let `(A, B)` be a spectral pair of size `60` in `ℤ/720`, `720 = 3² · 80`. There are two places in base 3,
and `Linked` (`SpectralLinks.lean`) says which of them tie the coordinate modulo 9 to the one modulo 80.

1. **One linked place is enough** (`exists_isTiling_of_linked_eq`): on `p ^ (n + 1) * b` pulses, a rhythm
   of `c p` onsets, `p ∤ c`, with a spectrum such that at most one place is linked tiles, if the sets of
   `c p` elements of `ℤ/pb` have common complements. It is `hasCommonComplement_of_linked` for one pair
   instead of all the pairs with that spectrum. On 720 pulses it reduces the question to 240 pulses.
2. **Both places are linked** (`linkedThree_of_not_isTiling`) for a pair of which one side does not tile.
3. **The classes** (`exists_card_class_eq`): with `m_s` as in `SpectralSevenTwentyClasses.lean`, a linked
   first place gives some `m_s ≠ 0`.

**Source.** The first point follows the proof of `transfer_test` in the Lean project
`Er1c0v0/fuglede-cyclic-lean`, like `SpectralOneDigit.lean`.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime UnusedPrimePow LevelMatching

namespace Digits

variable {p b n : ℕ} [hp : Fact p.Prime] [NeZero b]

/-- **One linked place is enough, for one pair.** On `p ^ (n + 1) * b` pulses, `p ∤ b`, let `(A, Λ)` be a
spectral pair of size `c p`, `p ∤ c`, with no two different linked places. If the sets of `c p` elements
of `ℤ/pb` have common complements, `A` tiles. -/
theorem exists_isTiling_of_linked_eq (hpb : p.Coprime b) {c j : ℕ} (hc : c ≠ 0)
    (hF : ∀ Λ : Finset (ZMod (p ^ 1 * b)), Λ.card = c * p → HasCommonComplement Λ)
    {A Λ : Finset (ZMod (p ^ (n + 1) * b))} (h : ZMod.IsSpectralPair A Λ) (hΛ : Λ.card = c * p)
    (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (hj : ∀ d, Linked A Λ (modB (p ^ (n + 1)) b)
      (fun t => modB (p ^ (n + 1)) b t * (invP (p ^ (n + 1)) b : ZMod b)) (modP (p ^ (n + 1)) b)
      (fun t => modP (p ^ (n + 1)) b t * (invB p (n + 1) b : ZMod (p ^ (n + 1)))) d → d = j) :
    ∃ T, IsTiling A T := by
  classical
  have hcp : c * p ≠ 0 := Nat.mul_ne_zero hc hp.out.ne_zero
  have hrow := (rowOrth_of_isSpectralPair (e := n + 1) hpb h).1
  set z := modP (p ^ (n + 1)) b
  set x := modB (p ^ (n + 1)) b
  set w : ZMod (p ^ (n + 1) * b) → ZMod (p ^ (n + 1)) := fun t =>
    modP (p ^ (n + 1)) b t * (invB p (n + 1) b : ZMod (p ^ (n + 1)))
  set y : ZMod (p ^ (n + 1) * b) → ZMod b := fun t =>
    modB (p ^ (n + 1)) b t * (invP (p ^ (n + 1)) b : ZMod b)
  have hA : A.Nonempty := Finset.card_pos.1 (by rw [h.card_eq, hΛ]; exact Nat.pos_of_ne_zero hcp)
  choose F hF1 hF2 using fun t => exists_modP_modB hpb (dig (n + 1 - j + 1) (z t)) (x t)
  choose G hG using exists_dual hpb (fun β => dig j (w β)) y
  have hcode : ∀ g, Set.InjOn (fun a => F g - F (g - a)) A ∧ Set.InjOn G Λ ∧
      ZMod.IsSpectralPair (A.image fun a => F g - F (g - a)) (Λ.image G) := fun g => by
    refine isSpectralPair_image_of_rowOrth hpb h.card_eq (hΛ ▸ hcp) (rowOrth_dig hrow hj1 hjn hj
      (δ := fun a => dig (n + 1 - j + 1) (z g) - dig (n + 1 - j + 1) (z (g - a)))
      fun a _ a' _ haa => ?_) (fun a _ a' _ => ?_) hG
    · have hsub : ∀ h ≤ n + 1, ((z (g - a)).val % p ^ h = (z (g - a')).val % p ^ h ↔
          (z a).val % p ^ h = (z a').val % p ^ h) := fun h hh => by
        rw [mod_eq_iff hh, eq_comm, mod_eq_iff hh, ← map_sub, ← map_sub]
        congr! 3
        ring
      rw [sub_right_inj, ← hsub _ (by lia), mod_pow_eq_iff (j := n + 1 - j + 1) (by lia),
        Nat.add_sub_cancel]
      exact ⟨fun h1 => ⟨(hsub _ (by lia)).2 haa, h1⟩, fun h1 => h1.2⟩
    · simp only [map_sub, hF1, hF2]
      refine ⟨trivial, ?_⟩
      ring
  obtain ⟨T, hT⟩ := hF (Λ.image G) (by rw [Finset.card_image_of_injOn (hcode 0).2.1, hΛ])
  exact ⟨_, isTiling_filter_of_sub fun g =>
    ⟨(hcode g).1, hT _ (hA.image _) (hcode g).2.2⟩⟩

end Digits

open Digits

/-- The first place in base 3 is linked for the rows of `A` over the columns of `B`, on 720 pulses. -/
def LinkedThree (A B : Finset (ZMod (3 ^ (1 + 1) * 80))) : Prop :=
  Linked A B (modB (3 ^ (1 + 1)) 80) (fun t => modB (3 ^ (1 + 1)) 80 t * (invP (3 ^ (1 + 1)) 80 : ZMod 80))
    (modP (3 ^ (1 + 1)) 80) (fun t => modP (3 ^ (1 + 1)) 80 t * (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))) 1

theorem val_modP_nine (a : ZMod (3 ^ (1 + 1) * 80)) : (modP (3 ^ (1 + 1)) 80 a).val = a.val % 9 := by
  have h : a = ((a.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by simp
  conv_lhs => rw [h, map_natCast, ZMod.val_natCast]
  rfl

/-- The linked places do not depend on which side carries the units. -/
theorem linkedThree_of_linked_swap {A B : Finset (ZMod (3 ^ (1 + 1) * 80))}
    (h : Linked B A (fun t => modB (3 ^ (1 + 1)) 80 t * (invP (3 ^ (1 + 1)) 80 : ZMod 80))
      (modB (3 ^ (1 + 1)) 80)
      (fun t => modP (3 ^ (1 + 1)) 80 t * (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1))))
      (modP (3 ^ (1 + 1)) 80) 1) : LinkedThree B A := by
  obtain ⟨a, ha, a', ha', ho, w₀, hne⟩ := h
  have hu : (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1))) * 80 = 1 := by
    rw [invB, ZMod.natCast_zmod_val, mul_comm]
    exact_mod_cast ZMod.coe_mul_inv_eq_one 80 (by norm_num : Nat.Coprime 80 (3 ^ (1 + 1)))
  have hdvd : ∀ (k : ℕ) (s : ZMod (3 ^ (1 + 1))), 3 ^ k ∣ 3 ^ (1 + 1) →
      (3 ^ k ∣ (s * (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))).val ↔ 3 ^ k ∣ s.val) := fun k s hk => by
    rw [dvd_val_iff hk, dvd_val_iff hk, map_mul]
    have hu' := congrArg (ZMod.castHom hk (ZMod (3 ^ k))) hu
    rw [map_mul, map_one] at hu'
    refine ⟨fun h0 => ?_, fun h0 => by rw [h0, zero_mul]⟩
    calc _ = ZMod.castHom hk (ZMod (3 ^ k)) s * (ZMod.castHom hk (ZMod (3 ^ k))
          (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1))) * ZMod.castHom hk (ZMod (3 ^ k)) 80) := by
          rw [hu', mul_one]
      _ = 0 := by rw [← mul_assoc, h0, zero_mul]
  refine ⟨a, ha, a', ha', ?_, 0, ?_⟩
  · rw [← sub_mul] at ho
    exact ⟨ho.1, ho.2.1, (hdvd _ _ (pow_dvd_pow 3 (by norm_num))).1 ho.2.2.1,
      fun h1 => ho.2.2.2 ((hdvd _ _ (pow_dvd_pow 3 (by norm_num))).2 h1)⟩
  · convert hne using 1
    simp only [Qj, Nat.sub_self, pow_zero, Nat.mod_one, cc]
    exact Finset.sum_congr rfl fun β _ => by congr 1; ring

/-- **Both places are linked** for a spectral pair of 60 onsets on 720 pulses whose first side does not
tile: otherwise the question is that of 60 onsets on 240 pulses, where 15 divides the size. -/
theorem linkedThree_of_not_isTiling {A B : Finset (ZMod (3 ^ (1 + 1) * 80))}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) (hT : ¬ ∃ T, IsTiling A T) :
    LinkedThree A B ∧ LinkedThree B A := by
  have hpb : Nat.Coprime 3 80 := by norm_num
  have hF : ∀ Λ : Finset (ZMod (3 ^ 1 * 80)), Λ.card = 20 * 3 → HasCommonComplement Λ := fun Λ hΛ =>
    hasCommonComplement_of_dvd_card (p := 2) (a := 4) (r := 15) (by norm_num) Nat.prime_two
      (by norm_num) (by rw [hΛ]; norm_num)
  have hB : B.card = 20 * 3 := h.card_eq.symm.trans hA
  constructor <;> by_contra hn
  · refine hT (exists_isTiling_of_linked_eq (j := 2) hpb (by norm_num) hF h hB (by norm_num)
      (by norm_num) fun d hd => ?_)
    have h1 := hd.one_le
    have h2 := hd.le
    have h3 : d ≠ 1 := by rintro rfl; exact hn hd
    lia
  · refine hT (exists_isTiling_of_linked_eq (j := 1) hpb (by norm_num) hF h hB (by norm_num)
      (by norm_num) fun d hd => ?_)
    have h1 := hd.one_le
    have h2 := hd.le
    have h3 : d ≠ 2 := by
      rintro rfl
      exact hn (linkedThree_of_linked_swap
        (hd.swap (rowOrth_of_isSpectralPair (e := 1 + 1) hpb h).1 h.card_eq))
    lia

/-- **The classes of a pair of 60 onsets on 720 pulses.** For each class `s` modulo 3 of `A` there is a
number `m s`, the same for its three classes modulo 9, with `|A_(s,u)| |B_t| = 20 m s + 60 r`; if the first
place is linked, some `m s` is not `0`. -/
theorem exists_card_class_eq {A B : Finset (ZMod (3 ^ (1 + 1) * 80))}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) (hl : LinkedThree A B) :
    ∃ m : Fin 3 → ℕ, (∃ s, m s ≠ 0) ∧ ∀ s u t : Fin 3, ∃ r : ℕ,
      (A.filter fun a => a.val % 9 = s.val + 3 * u.val).card *
        (B.filter fun b => b.val % 3 = t.val).card = 20 * m s + 60 * r := by
  have hpb : Nat.Coprime 3 80 := by norm_num
  have hrow := (rowOrth_of_isSpectralPair (e := 1 + 1) hpb h).1
  have hsum : ∀ a ∈ A, ∀ a' ∈ A, modP (3 ^ (1 + 1)) 80 a = modP (3 ^ (1 + 1)) 80 a' →
      ∑ β ∈ B, cc (modB (3 ^ (1 + 1)) 80)
        (fun t => modB (3 ^ (1 + 1)) 80 t * (invP (3 ^ (1 + 1)) 80 : ZMod 80)) a a' β =
          if a = a' then (A.card : ℂ) else 0 := fun a ha a' ha' hz => by
    by_cases haa : a = a'
    · subst haa; simp [cc, h.card_eq]
    · rw [ite_eq_right haa]
      have h1 := hrow 1 (by norm_num) a ha a' ha' haa
      simpa only [hz, sub_self, mul_zero, zero_mul, AddChar.map_zero_eq_one, one_mul] using h1
  choose m hm0 hm using fun s : Fin 3 => card_child_mul_card_eq_of_rowOrth_same_m hrow h.card_eq
    (c := 20) (by rw [hA]) (by norm_num) hsum ((s.val : ℕ) : ZMod (3 ^ (1 + 1)))
  have hs3 : ∀ s : Fin 3, (((s.val : ℕ) : ZMod (3 ^ (1 + 1))).val) % 3 ^ 1 = s.val := by decide
  refine ⟨m, ?_, fun s u t => ?_⟩
  · by_contra! hm1
    obtain ⟨a, ha, a', ha', ho, w₀, hne⟩ := hl
    refine hne ?_
    rw [Qj_congr (w₁ := 0) (by simp [Nat.mod_one])]
    let s : Fin 3 := ⟨(modP (3 ^ (1 + 1)) 80 a).val % 3, Nat.mod_lt _ (by norm_num)⟩
    have hs : (((s.val : ℕ) : ZMod (3 ^ (1 + 1))).val) % 3 ^ 1 = (modP (3 ^ (1 + 1)) 80 a).val % 3 ^ 1 := hs3 s
    exact hm0 s (hm1 s) a (mem_cl.2 ⟨ha, hs.symm⟩) a'
      (mem_cl.2 ⟨ha', (hs.trans ho.mod_eq).symm⟩) ho.mod_ne
  · -- the classes of `B` modulo 3 are numbered through a unit
    have hinv : invB 3 (1 + 1) 80 % 3 = 2 := by
      have h1 : ((80 : ZMod (3 ^ (1 + 1))) * (80 : ZMod (3 ^ (1 + 1)))⁻¹) = 1 :=
        ZMod.coe_mul_inv_eq_one 80 (by norm_num)
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_mul, show (80 : ZMod (3 ^ (1 + 1))).val = 8 by decide,
        show (1 : ZMod (3 ^ (1 + 1))).val = 1 by decide] at h2
      have h3 : (8 * invB 3 (1 + 1) 80) % 9 = 1 := by simpa [invB] using h2
      lia
    let v : Fin 3 := ⟨(t.val * 2) % 3, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨r, hr⟩ := hm s u v
    refine ⟨r, ?_⟩
    rw [hA] at hr
    rw [← hr]
    congr 2
    · refine Finset.filter_congr fun a _ => ?_
      have hc : (child 2 ((s.val : ℕ) : ZMod (3 ^ (1 + 1))) u.val).val = s.val + 3 * u.val := by
        rw [val_child (by norm_num) (by norm_num) _ u.isLt]
        rw [show (2 - 1 : ℕ) = 1 from rfl, hs3 s, pow_one]
      have := s.isLt
      have := u.isLt
      rw [val_modP_nine, hc]
      norm_num
      lia
    · refine Finset.filter_congr fun b' _ => ?_
      have hw : (modP (3 ^ (1 + 1)) 80 b' * (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))).val % 3 =
          (b'.val * 2) % 3 := by
        rw [ZMod.val_mul, val_modP_nine, ZMod.val_natCast]
        norm_num [Nat.mul_mod, hinv, Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)]
      have := t.isLt
      have hv := hs3 v
      rw [pow_one] at hv ⊢
      rw [hw, hv]
      change _ ↔ _ = (t.val * 2) % 3
      lia

/-- The sums over the classes modulo `9` and modulo `3`, numbered as in `exists_card_class_eq`. -/
theorem sum_child_eq {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (s : Fin 3) :
    ∑ u : Fin 3, (A.filter fun a => a.val % 9 = s.val + 3 * u.val).card =
      (A.filter fun a => a.val % 3 = s.val).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : ZMod n => a.val % 9 / 3)
    (t := Finset.range 3) fun a _ => by simp; lia, Finset.sum_range]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun a _ => ?_
  have := s.isLt
  have := u.isLt
  lia

/-- **The 38 patterns of a pair of 60 onsets on 720 pulses.** If the first side does not tile, the
numbers of differences divisible by `3` and by `9` of the two sides are within the bounds of one of
the patterns, in one of the two orders. -/
theorem exists_inPattern_of_not_isTiling {A B : Finset (ZMod (3 ^ (1 + 1) * 80))}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) (hT : ¬ ∃ T, IsTiling A T) :
    ∃ p ∈ patterns720,
      InPattern p (pairsDvd A 3) (pairsDvd A 9) (pairsDvd B 3) (pairsDvd B 9) ∨
      InPattern p (pairsDvd B 3) (pairsDvd B 9) (pairsDvd A 3) (pairsDvd A 9) := by
  have hB : B.card = 60 := h.card_eq.symm.trans hA
  obtain ⟨hl, hl'⟩ := linkedThree_of_not_isTiling h hA hT
  obtain ⟨m, hm, hc⟩ := exists_card_class_eq h hA hl
  obtain ⟨m', hm', hd⟩ := exists_card_class_eq h.symm hB hl'
  have h3 : ∀ S : Finset (ZMod (3 ^ (1 + 1) * 80)), S.card = 60 →
      ∑ s : Fin 3, (S.filter fun a => a.val % 3 = s.val).card = 60 := fun S hS => by
    rw [← Finset.sum_range fun s => (S.filter fun a => a.val % 3 = s).card,
      ← card_eq_sum_class_of_dvd (by norm_num) S, hS]
  have e3 : ∀ S : Finset (ZMod (3 ^ (1 + 1) * 80)), pairsDvd S 3 =
      ∑ s : Fin 3, (S.filter fun a => a.val % 3 = s.val).card ^ 2 := fun S => by
    rw [pairsDvd_eq_sum_sq (by norm_num), Finset.sum_range]
  have e9 : ∀ S : Finset (ZMod (3 ^ (1 + 1) * 80)), pairsDvd S 9 =
      ∑ s : Fin 3, ∑ u : Fin 3, (S.filter fun a => a.val % 9 = s.val + 3 * u.val).card ^ 2 :=
    fun S => by
      rw [pairsDvd_eq_sum_sq (by norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_three]
      norm_num
      ring
  have h20 : ∀ S T : Finset (ZMod (3 ^ (1 + 1) * 80)), ZMod.IsSpectralPair S T → S.card = 60 →
      ∀ s u : Fin 3, (T.filter fun a => a.val % 9 = s.val + 3 * u.val).card ≤ 20 :=
    fun S T hST hS s u => by
      have := card_class_9_le_20 (A := S) (B := T) hST hS (s.val + 3 * u.val)
      rwa [Nat.mod_eq_of_lt (by have := s.isLt; have := u.isLt; lia)] at this
  simp only [e3, e9]
  exact exists_inPattern (h3 A hA) (h3 B hB) (sum_child_eq A) (sum_child_eq B)
    (h20 B A h.symm hB) (h20 A B h hA) hc hm hd hm'

end TilingCanons
