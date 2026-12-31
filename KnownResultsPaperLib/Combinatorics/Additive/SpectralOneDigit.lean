module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLinks
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement

/-!
# Keeping one digit of a spectral pair

Let `n = p ^ a * b` with `p` an odd prime prime to `b`, and let `Λ` be a set of `c p` frequencies,
`p ∤ c`. If each set with spectrum `Λ` has at most one linked place (`SpectralLinks.lean`), and the sets
of `c p` frequencies on `p b` pulses have common complements, then `Λ` has one
(`hasCommonComplement_of_linked`). So `a - 1` of the `a` digits in base `p` are dropped.

**The case with small factors** (`hasCommonComplement_of_card_eq_mul_prime`). There is at most one
linked place when `c < p s` for every prime factor `s` of `c`: in particular when `c < p`, and when `c`
is a prime other than `p`.

**The proof.**

1. *One digit* (`rowOrth_dig`). Let `j` be the only linked place. Replace `w` by its digit at the
   place `j`, and `z` by any function to `ℤ/p` that tells apart exactly the classes modulo
   `p ^ (n + 2 - j)` in a class modulo `p ^ (n + 1 - j)`, for instance the digit of `z` at the
   complementary place. The rows stay orthogonal: this is a spectral pair of `ℤ/pb`.
2. *The place is read on `Λ`* (`dvd_card_cl_pred_and_not`). `p` divides the sizes of all the classes
   of columns modulo `p ^ (j - 1)`, and not those of all the classes modulo `p ^ j`. For the second
   claim, the image of the columns in `ℤ/pb` tiles, so its elements are equally distributed modulo
   `p`, and there are `c` of them in each class.
3. *The complement* (`isTiling_filter_of_sub`). Let `F` send a pulse to its residue modulo `b` and its
   digit, and let `T` be a complement on `p b` pulses for the image of `Λ`. For each `g`, step 1 applies
   to `a ↦ F g - F (g - a)`, so there is exactly one `a` in the set with `F (g - a) ∈ T`: the preimage
   of `T` under `F` is a complement. It depends only on `Λ`.

**Source.** The Lean project `Er1c0v0/fuglede-cyclic-lean`, `compact/Fuglede/CubicDigit.lean`
(`strip_to_digit`), `CubicEncode.lean` (`collapse`), `CubicLift.lean` (`pull`, `at_cut`) and
`CubicPosition.lean` (`position`, `transfer_test`). The proofs follow it, on the coordinates of this
repository. The case where `c` is a prime larger than `p` is covered by the statement of
`transfer_test`; it is not pointed out there.
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace Digits

open UnusedPrime UnusedPrimePow LevelMatching

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι} {B : Finset κ}
  {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (n + 1))} {w : κ → ZMod (p ^ (n + 1))}
  {j : ℕ}

/-! ### Digits -/

/-- The digit at the place `j`: `t` modulo `p ^ j` is given by `t` modulo `p ^ (j - 1)` and it. -/
def dig (j : ℕ) (t : ZMod (p ^ (n + 1))) : ZMod (p ^ 1) := ((t.val / p ^ (j - 1) : ℕ) : ZMod (p ^ 1))

omit hp in
theorem mod_pow_eq_iff (hj1 : 1 ≤ j) (t t' : ZMod (p ^ (n + 1))) :
    t.val % p ^ j = t'.val % p ^ j ↔
      t.val % p ^ (j - 1) = t'.val % p ^ (j - 1) ∧ dig j t = dig j t' := by
  have hpj : p ^ j = p ^ (j - 1) * p := by rw [← pow_succ]; congr 1; lia
  rw [dig, dig, ZMod.natCast_eq_natCast_iff', pow_one]
  constructor
  · refine fun h => ⟨mod_pow_of_le (Nat.sub_le _ _) h, ?_⟩
    rw [hpj] at h
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self t'.val, h]
  · rintro ⟨h1, h2⟩
    rw [hpj, Nat.mod_mul, Nat.mod_mul, h1, h2]

theorem dig_child (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (w₀ : ZMod (p ^ (n + 1))) {s : ℕ} (hs : s < p) :
    dig j (child j w₀ s) = (s : ZMod (p ^ 1)) := by
  rw [dig, val_child hj1 hjn w₀ hs, Nat.add_mul_div_left _ _ (pow_pos hp.out.pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos hp.out.pos _)), zero_add]

/-! ### One digit -/

/-- **One digit.** If no place but `j` is linked, the rows stay orthogonal with the digit of `w` at the
place `j`, and any function `δ` that tells apart the classes modulo `p ^ (n + 2 - j)` in each class
modulo `p ^ (n + 1 - j)`. -/
theorem rowOrth_dig (hrow : RowOrth A B x y (n + 1) z w) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (hlink : ∀ d, Linked A B x y z w d → d = j) {δ : ι → ZMod (p ^ 1)}
    (hδ : ∀ a ∈ A, ∀ a' ∈ A, (z a).val % p ^ (n + 1 - j) = (z a').val % p ^ (n + 1 - j) →
      (δ a = δ a' ↔ (z a).val % p ^ (n + 1 - j + 1) = (z a').val % p ^ (n + 1 - j + 1))) :
    RowOrth A B x y 1 δ (fun β => dig j (w β)) := by
  intro u hu a ha a' ha' haa
  set θ : ZMod (p ^ 1) := (u : ZMod (p ^ 1)) * (δ a - δ a')
  have hθ : δ a = δ a' → θ = 0 := fun h => by simp [θ, h]
  by_cases hz : z a = z a'
  · -- the same value of `z`
    have h := hrow.twist ha ha' haa 1 hp.out.not_dvd_one
    rw [hθ ((hδ a ha a' ha' (by rw [hz])).2 (by rw [hz]))]
    simpa [hz] using h
  obtain ⟨d, hd⟩ := exists_hasOrder (sub_ne_zero.2 hz)
  have hd1 := hd.1
  have hdn := hd.2.1
  -- the sum over each class modulo `p ^ (d - 1)` is zero
  suffices h : ∀ w₀, ∑ β ∈ cl B w (d - 1) w₀, stdAddChar (θ * dig j (w β)) * cc x y a a' β = 0 by
    have h1 := sum_filter_eq_zero_of_cl h (fun _ => True) fun _ _ _ => Iff.rfl
    simpa using h1
  intro w₀
  by_cases hdj : d = j
  · subst hdj
    have hθ0 : θ ≠ 0 := by
      have h1 : δ a - δ a' ≠ 0 := sub_ne_zero.2 fun h => hd.mod_ne ((hδ a ha a' ha' hd.mod_eq).1 h)
      have h2 : IsUnit (u : ZMod (p ^ 1)) := (ZMod.isUnit_iff_coprime _ _).2
        ((hp.out.coprime_iff_not_dvd.2 hu).symm.pow_right _)
      exact fun h => h1 (h2.mul_right_eq_zero.1 h)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have h1 : ∀ s ∈ Finset.range p, ∑ β ∈ cl B w d (child d w₀ s),
        stdAddChar (θ * dig d (w β)) * cc x y a a' β =
          stdAddChar (s • θ) * ((p : ℂ)⁻¹ * Qj B x y w (d - 1) w₀ a a') := fun s hs => by
      have hs' := Finset.mem_range.1 hs
      rw [show Qj B x y w (d - 1) w₀ a a' = Qj B x y w (d - 1) (child d w₀ s) a a' from
          Qj_congr (child_mod hj1 hjn w₀ hs').symm a a',
        ← mul_Qj_eq_of_mod hrow hj1 hjn ha ha' hd.mod_eq hd.mod_ne, inv_mul_cancel_left₀ hp0, Qj,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [((mod_pow_eq_iff hj1 _ _).1 (mem_cl.1 hβ).2).2, dig_child hj1 hjn w₀ hs', nsmul_eq_mul,
        mul_comm θ]
    rw [← sum_child hj1 hjn, Finset.sum_congr rfl h1, ← Finset.sum_mul,
      sum_range_stdAddChar_nsmul p (by
        rw [nsmul_eq_mul, show ((p : ℕ) : ZMod (p ^ 1)) = 0 by
          rw [ZMod.natCast_eq_zero_iff, pow_one], zero_mul]), ite_eq_right hθ0, zero_mul]
  · have hQ : Qj B x y w (d - 1) w₀ a a' = 0 := by
      by_contra h
      exact hdj (hlink d ⟨a, ha, a', ha', hd, w₀, h⟩)
    have h1 : ∀ β ∈ cl B w (d - 1) w₀,
        stdAddChar (θ * dig j (w β)) = stdAddChar (θ * dig j w₀) := fun β hβ => by
      rcases Nat.lt_or_ge j d with h | h
      · rw [((mod_pow_eq_iff hj1 _ _).1 (mod_pow_of_le (by lia) (mem_cl.1 hβ).2)).2]
      · rw [hθ ((hδ a ha a' ha' (mod_pow_of_le (by lia) hd.mod_eq)).2
          (mod_pow_of_le (by lia) hd.mod_eq)), zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun β hβ => by rw [h1 β hβ], ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ hQ

/-! ### Back to a cycle -/

/-- A residue modulo `p ^ m * b` with given coordinates. -/
theorem exists_modP_modB {m : ℕ} (hpb : p.Coprime b) (s : ZMod (p ^ m)) (t : ZMod b) :
    ∃ r : ZMod (p ^ m * b), modP (p ^ m) b r = s ∧ modB (p ^ m) b r = t := by
  have hφ : Function.Injective fun r : ZMod (p ^ m * b) => (modP (p ^ m) b r, modB (p ^ m) b r) :=
    fun r r' h => (eq_iff_modP_modB (hpb.pow_left m)).2
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨r, hr⟩ := ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hφ, by simp [ZMod.card]⟩).2 (s, t)
  exact ⟨r, congrArg Prod.fst hr, congrArg Prod.snd hr⟩

/-- The same for the columns, whose coordinates carry the inverses of `b` and `p`. -/
theorem exists_dual {κ : Type*} {m : ℕ} (hpb : p.Coprime b) (ε : κ → ZMod (p ^ m)) (y : κ → ZMod b) (β : κ) :
    ∃ r : ZMod (p ^ m * b), modP (p ^ m) b r * (invB p m b : ZMod (p ^ m)) = ε β ∧
      modB (p ^ m) b r * (invP (p ^ m) b : ZMod b) = y β := by
  have hpb' : (p ^ m).Coprime b := hpb.pow_left m
  obtain ⟨r, h1, h2⟩ := exists_modP_modB hpb (ε β * (b : ZMod (p ^ m))) (y β * ((p ^ m : ℕ) : ZMod b))
  refine ⟨r, ?_, ?_⟩
  · rw [h1, mul_assoc, invB, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one b hpb'.symm, mul_one]
  · rw [h2, mul_assoc, invP, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one _ hpb', mul_one]

/-- Rows and columns orthogonal in coordinates give a spectral pair of `ℤ/p^m b`. -/
theorem isSpectralPair_image_of_rowOrth {m : ℕ} (hpb : p.Coprime b) (hAB : A.card = B.card)
    (hB : B.card ≠ 0) {δ : ι → ZMod (p ^ m)} {ε : κ → ZMod (p ^ m)} (hrow : RowOrth A B x y m δ ε)
    {F : ι → ZMod (p ^ m * b)} {G : κ → ZMod (p ^ m * b)}
    (hF : ∀ a ∈ A, ∀ a' ∈ A, modP (p ^ m) b (F a - F a') = δ a - δ a' ∧
      modB (p ^ m) b (F a - F a') = x a - x a')
    (hG : ∀ β, modP (p ^ m) b (G β) * (invB p m b : ZMod (p ^ m)) = ε β ∧
      modB (p ^ m) b (G β) * (invP (p ^ m) b : ZMod b) = y β) :
    Set.InjOn F A ∧ Set.InjOn G B ∧
      ZMod.IsSpectralPair (A.image F) (B.image G) := by
  classical
  have hχ : ∀ a ∈ A, ∀ a' ∈ A, ∀ β, stdAddChar (G β * (F a - F a')) =
      stdAddChar ((δ a - δ a') * ε β) * cc x y a a' β := fun a ha a' ha' β => by
    rw [stdAddChar_eq_mul hpb, map_mul (modP _ _), map_mul (modB _ _), (hF a ha a' ha').1, (hF a ha a' ha').2, ← (hG β).1,
      cc, ← (hG β).2]
    congr 1 <;> congr 1 <;> ring
  have h1 : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∑ β ∈ B, stdAddChar (G β * (F a - F a')) = 0 :=
    fun a ha a' ha' haa => by
      rw [Finset.sum_congr rfl fun β _ => hχ a ha a' ha' β]
      simpa using hrow.twist ha ha' haa 1 hp.out.not_dvd_one
  have hFi : Set.InjOn F A := fun a ha a' ha' h => by
    by_contra haa
    have := h1 a ha a' ha' haa
    simp [h, hB] at this
  have hGi : Set.InjOn G B := fun β hβ β' hβ' h => by
    by_contra hbb
    have h2 := (rowOrth_swap hAB hrow).twist hβ hβ' hbb 1 hp.out.not_dvd_one
    rw [← (hG β).1, ← (hG β').1, h] at h2
    simp [cc, ← (hG β).2, ← (hG β').2, h, hAB, hB] at h2
  refine ⟨hFi, hGi, ZMod.IsSpectralPair.symm (ZMod.isSpectralPair_iff.2 ⟨?_, ?_⟩)⟩
  · rw [Finset.card_image_of_injOn hFi, Finset.card_image_of_injOn hGi, hAB]
  · intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl₁
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hl₂
    rw [Finset.sum_image hGi]
    exact h1 a ha a' ha' fun h => hne (by rw [h])

/-! ### The place, read on the columns -/

/-- A tile of `ℤ/pb`, `p ∤ b`, whose size is a multiple of `p` has a zero character sum at every
frequency of order `p`. -/
theorem sum_stdAddChar_eq_zero_of_isTiling (hpb : p.Coprime b) {X T : Finset (ZMod (p ^ 1 * b))}
    (h : IsTiling X T) (hX : p ∣ X.card) {ξ : ZMod (p ^ 1 * b)} (hξ : ξ ≠ 0)
    (hb : modB (p ^ 1) b ξ = 0) : ∑ t ∈ X, stdAddChar (t * ξ) = 0 := by
  have h1 : (∑ t ∈ X, stdAddChar (t * ξ)) * ∑ t ∈ T, stdAddChar (t * ξ) = 0 := by
    have h2 : ∑ t : ZMod (p ^ 1 * b), stdAddChar (t * ξ) = 0 := by
      simpa [hξ, mul_comm] using AddChar.sum_mulShift ξ (isPrimitive_stdAddChar (p ^ 1 * b))
    rw [← h2, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_coe_sort (X ×ˢ T)]
    refine Fintype.sum_bijective (fun q : (X ×ˢ T : Finset _) => q.1.1 + q.1.2) ?_ _ _ fun q => by
      rw [add_mul, AddChar.map_add_eq_mul]
    rw [isTiling_iff_existsUnique] at h
    refine ⟨fun q q' hq => ?_, fun r => ?_⟩
    · obtain ⟨_, _, hu⟩ := h (q.1.1 + q.1.2)
      exact Subtype.ext ((hu q.1 ⟨q.2, rfl⟩).trans (hu q'.1 ⟨q'.2, hq.symm⟩).symm)
    · obtain ⟨q, ⟨hq, hr⟩, _⟩ := h r
      exact ⟨⟨q, hq⟩, hr⟩
  refine (mul_eq_zero.1 h1).resolve_right fun hT => ?_
  have h3 := dvd_card_of_modB_eq_zero_pow hξ hb hT
  have h4 := mul_dvd_mul hX h3
  rw [h.card_mul_card, pow_one] at h4
  exact hp.out.coprime_iff_not_dvd.1 hpb (Nat.dvd_of_mul_dvd_mul_left hp.out.pos h4)

/-- The columns of the only linked place: `p` does not divide the sizes of all the classes modulo
`p ^ j`, when the image with one digit tiles. -/
theorem not_forall_dvd_card_cl (hpb : p.Coprime b) {c : ℕ} (hc : ¬ p ∣ c)
    (hB : B.card = c * p) (hj1 : 1 ≤ j) {G : κ → ZMod (p ^ 1 * b)}
    (hG : ∀ β, modP (p ^ 1) b (G β) * (invB p 1 b : ZMod (p ^ 1)) = dig j (w β)) (hGi : Set.InjOn G B)
    (hT : ∃ T, IsTiling (B.image G) T) : ¬ ∀ t, p ∣ (cl B w j t).card := by
  classical
  intro hd
  obtain ⟨T, hT⟩ := hT
  have hpure : Pure (n := 0) B (fun β => dig j (w β)) 1 := fun u hu => by
    obtain ⟨ξ, hξ1, hξ2⟩ := exists_modP_modB hpb (u : ZMod (p ^ 1)) (0 : ZMod b)
    have hξ : ξ ≠ 0 := fun h => by
      rw [h, map_zero] at hξ1
      exact hu (by simpa [ZMod.natCast_eq_zero_iff] using hξ1.symm)
    have h1 := sum_stdAddChar_eq_zero_of_isTiling hpb hT (by
      rw [Finset.card_image_of_injOn hGi, hB]; exact dvd_mul_left p c) hξ hξ2
    rw [Finset.sum_image hGi] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun β _ => ?_
    beta_reduce
    rw [stdAddChar_eq_mul hpb, map_mul (modP _ _), map_mul (modB _ _), hξ1, hξ2, ← hG β]
    simp only [mul_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, zero_add, Nat.sub_self,
      pow_zero, Nat.cast_one, one_mul]
    congr 1
    ring
  have h1 := hpure.mul_card le_rfl le_rfl 0
  rw [Nat.sub_self, cl_zero, hB, mul_comm c] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left hp.out.pos h1
  exact hc (h2 ▸ dvd_card_filter_of_cl hd _ fun β β' h => by
    beta_reduce
    rw [((mod_pow_eq_iff hj1 _ _).1 h).2])

/-- If `j` is the only linked place, `p` does not divide the sizes of all the classes of columns modulo
`p ^ j`. -/
theorem not_forall_dvd_of_linked (hpb : p.Coprime b) {c : ℕ} (hc : ¬ p ∣ c)
    (hF : ∀ Λ : Finset (ZMod (p ^ 1 * b)), Λ.card = c * p → HasCommonComplement Λ)
    (hrow : RowOrth A B x y (n + 1) z w) (hA : A.card = c * p) (hB : B.card = c * p) (hj1 : 1 ≤ j)
    (hjn : j ≤ n + 1) (hlink : ∀ d, Linked A B x y z w d → d = j) :
    ¬ ∀ t, p ∣ (cl B w j t).card := by
  classical
  have hcp : c * p ≠ 0 := Nat.mul_ne_zero (fun h => hc (h ▸ dvd_zero p)) hp.out.ne_zero
  have hr := rowOrth_dig hrow hj1 hjn hlink (δ := fun a => dig (n + 1 - j + 1) (z a))
    fun a _ a' _ h => by
      rw [mod_pow_eq_iff (j := n + 1 - j + 1) (by lia), Nat.add_sub_cancel]
      exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩
  choose F hF1 hF2 using fun a => exists_modP_modB hpb (dig (n + 1 - j + 1) (z a)) (x a)
  choose G hG using exists_dual hpb (fun β => dig j (w β)) y
  obtain ⟨-, hGi, hsp⟩ := isSpectralPair_image_of_rowOrth hpb (hA.trans hB.symm) (hB ▸ hcp) hr
    (F := F) (fun a _ a' _ => by simp only [map_sub, hF1, hF2, and_self]) hG
  have hcard : (B.image G).card = c * p := by rw [Finset.card_image_of_injOn hGi, hB]
  have hcard' : (A.image F).card = c * p := by rw [hsp.card_eq, hcard]
  exact not_forall_dvd_card_cl hpb hc hB hj1 (fun β => (hG β).1) hGi
    ((hF _ hcard').exists_isTiling (Finset.card_pos.1 (by lia)) hsp.symm)

/-- **The place is read on the columns.** If `j` is the only linked place, `p` divides the sizes of all
the classes of columns modulo `p ^ (j - 1)`, and not those of all the classes modulo `p ^ j`. -/
theorem dvd_card_cl_pred_and_not (hpb : p.Coprime b) {c : ℕ} (hc : ¬ p ∣ c)
    (hF : ∀ Λ : Finset (ZMod (p ^ 1 * b)), Λ.card = c * p → HasCommonComplement Λ)
    (hrow : RowOrth A B x y (n + 1) z w) (hA : A.card = c * p) (hB : B.card = c * p) (hj1 : 1 ≤ j)
    (hjn : j ≤ n + 1) (hlink : ∀ d, Linked A B x y z w d → d = j) :
    (∀ t, p ∣ (cl B w (j - 1) t).card) ∧ ¬ ∀ t, p ∣ (cl B w j t).card := by
  classical
  have hAB : A.card = B.card := hA.trans hB.symm
  have hcp : c * p ≠ 0 := Nat.mul_ne_zero (fun h => hc (h ▸ dvd_zero p)) hp.out.ne_zero
  refine ⟨fun t => ?_, not_forall_dvd_of_linked hpb hc hF hrow hA hB hj1 hjn hlink⟩
  -- the second claim for the rows, and the complementary cut
  have h1 := not_forall_dvd_of_linked hpb hc hF (j := n + 1 - j + 1) (rowOrth_swap hAB hrow) hB hA (by lia) (by lia) fun d hd => by
    have h2 := hlink _ (hd.swap (rowOrth_swap hAB hrow) hAB.symm)
    have := hd.one_le
    have := hd.le
    lia
  obtain ⟨t', ht'⟩ := not_forall.1 h1
  have h2 := card_dvd_card_mul_card hrow hAB (hA ▸ hcp) (h := n + 1 - j + 1) (by lia) t' t
  rw [show n + 1 - (n + 1 - j + 1) = j - 1 by lia, hA] at h2
  exact (hp.out.coprime_iff_not_dvd.2 ht').dvd_of_dvd_mul_left ((dvd_mul_left p c).trans h2)

/-! ### The complement -/

omit hp [NeZero b] in
/-- **A complement by preimage.** If for each `g` the map `a ↦ F g - F (g - a)` is one to one on `A` and
its image has the complement `T`, the preimage of `T` under `F` is a complement of `A`. -/
theorem isTiling_filter_of_sub {N M : ℕ} [NeZero N] {F : ZMod N → ZMod M} {A : Finset (ZMod N)}
    {T : Finset (ZMod M)} (h : ∀ g, Set.InjOn (fun a => F g - F (g - a)) A ∧
      IsTiling (A.image fun a => F g - F (g - a)) T) :
    IsTiling A (Finset.univ.filter fun t => F t ∈ T) := by
  classical
  rw [isTiling_iff_existsUnique]
  intro g
  obtain ⟨hi, hT⟩ := h g
  obtain ⟨⟨u, t⟩, ⟨hut, hsum⟩, huniq⟩ := isTiling_iff_existsUnique.1 hT (F g)
  obtain ⟨hu, ht⟩ := Finset.mem_product.1 hut
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
  obtain rfl : t = F (g - a) := by linear_combination hsum
  refine ⟨(a, g - a), ⟨Finset.mem_product.2 ⟨ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩,
    by simp⟩, ?_⟩
  rintro ⟨a', t'⟩ ⟨h', hs'⟩
  obtain ⟨ha', ht'⟩ := Finset.mem_product.1 h'
  obtain rfl : t' = g - a' := by linear_combination hs'
  have h1 := huniq (F g - F (g - a'), F (g - a'))
    ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha', (Finset.mem_filter.1 ht').2⟩, by simp⟩
  have h2 : a' = a := hi ha' ha (congrArg Prod.fst h1)
  rw [h2]

/-- **One digit is enough.** On `p ^ (n + 1) * b` pulses, `p ∤ b`, let `Λ` have `c p` elements, `p ∤ c`.
If a spectral pair of this size has at most one linked place, and the sets of `c p` elements of
`ℤ/pb` have common complements, `Λ` has a common complement. -/
theorem hasCommonComplement_of_linked (hpb : p.Coprime b) {c : ℕ} (hc : ¬ p ∣ c)
    (hF : ∀ Λ : Finset (ZMod (p ^ 1 * b)), Λ.card = c * p → HasCommonComplement Λ)
    {Λ : Finset (ZMod (p ^ (n + 1) * b))} (hΛ : Λ.card = c * p)
    (hU : ∀ (A : Finset (ZMod (p ^ (n + 1) * b))) (x y : ZMod (p ^ (n + 1) * b) → ZMod b)
      (z w : ZMod (p ^ (n + 1) * b) → ZMod (p ^ (n + 1))), A.card = c * p →
      RowOrth A Λ x y (n + 1) z w → ∀ d d', Linked A Λ x y z w d → Linked A Λ x y z w d' → d = d') :
    HasCommonComplement Λ := by
  classical
  have hcp : c * p ≠ 0 := Nat.mul_ne_zero (fun h => hc (h ▸ dvd_zero p)) hp.out.ne_zero
  set z := modP (p ^ (n + 1)) b
  set x := modB (p ^ (n + 1)) b
  set w : ZMod (p ^ (n + 1) * b) → ZMod (p ^ (n + 1)) := fun t =>
    modP (p ^ (n + 1)) b t * (invB p (n + 1) b : ZMod (p ^ (n + 1)))
  set y : ZMod (p ^ (n + 1) * b) → ZMod b := fun t =>
    modB (p ^ (n + 1)) b t * (invP (p ^ (n + 1)) b : ZMod b)
  -- each set with spectrum `Λ` has a place, the same for all by the sizes of the classes of `Λ`
  have hplace : ∀ A : Finset (ZMod (p ^ (n + 1) * b)), ZMod.IsSpectralPair A Λ → ∃ j, 1 ≤ j ∧
      j ≤ n + 1 ∧ (∀ d, Linked A Λ x y z w d → d = j) ∧ (∀ t, p ∣ (cl Λ w (j - 1) t).card) ∧
        ¬ ∀ t, p ∣ (cl Λ w j t).card := fun A h => by
    have hrow := (rowOrth_of_isSpectralPair (e := n + 1) hpb h).1
    have hA := h.card_eq.trans hΛ
    obtain ⟨j, hj1, hjn, hj⟩ : ∃ j, 1 ≤ j ∧ j ≤ n + 1 ∧ ∀ d, Linked A Λ x y z w d → d = j := by
      by_cases h0 : ∃ j, Linked A Λ x y z w j
      · obtain ⟨j, hj⟩ := h0
        exact ⟨j, hj.one_le, hj.le, fun d hd => hU A x y z w hA hrow d j hd hj⟩
      · exact ⟨1, le_rfl, by lia, fun d hd => absurd ⟨d, hd⟩ h0⟩
    exact ⟨j, hj1, hjn, hj, dvd_card_cl_pred_and_not hpb hc hF hrow hA hΛ hj1 hjn hj⟩
  refine hasCommonComplement_of_imp fun A₀ _ h₀ => ?_
  obtain ⟨j, hj1, hjn, -, hj2, hj3⟩ := hplace A₀ h₀
  choose F hF1 hF2 using fun t => exists_modP_modB hpb (dig (n + 1 - j + 1) (z t)) (x t)
  choose G hG using exists_dual hpb (fun β => dig j (w β)) y
  -- the code of the columns is one to one
  have hcode : ∀ A : Finset (ZMod (p ^ (n + 1) * b)), ZMod.IsSpectralPair A Λ → ∀ g,
      Set.InjOn (fun a => F g - F (g - a)) A ∧ Set.InjOn G Λ ∧
        ZMod.IsSpectralPair (A.image fun a => F g - F (g - a)) (Λ.image G) := fun A h g => by
    have hrow := (rowOrth_of_isSpectralPair (e := n + 1) hpb h).1
    have hA := h.card_eq.trans hΛ
    obtain ⟨j', hj1', hjn', hj', h2, h3⟩ := hplace A h
    obtain rfl : j = j' := by
      rcases lt_trichotomy j j' with hlt | rfl | hlt
      · exact absurd (dvd_card_cl_of_le (by lia) (by lia) h2) hj3
      · rfl
      · exact absurd (dvd_card_cl_of_le (by lia) (by lia) hj2) h3
    refine isSpectralPair_image_of_rowOrth hpb h.card_eq (hΛ ▸ hcp) (rowOrth_dig hrow hj1 hjn hj'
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
  obtain ⟨T, hT⟩ := hF (Λ.image G) (by
    rw [Finset.card_image_of_injOn (hcode A₀ h₀ 0).2.1, hΛ])
  exact ⟨_, fun A hA h => isTiling_filter_of_sub fun g =>
    ⟨(hcode A h g).1, hT _ (hA.image _) (hcode A h g).2.2⟩⟩

end Digits

/-- **Size `c p`, with small factors `c`.** On `n = p ^ a * b` pulses, `p` an odd prime prime to `b` and
`a ≥ 1`, let `Λ` have `c p` elements with `p ∤ c` and `c < p s` for each prime factor `s` of `c`. If the
sets of `c p` elements of `ℤ/pb` have common complements, `Λ` has one. -/
theorem hasCommonComplement_of_card_eq_mul_prime {n p a b c : ℕ} [NeZero n] (hn : n = p ^ a * b)
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0) (hpb : p.Coprime b) (hc : ¬ p ∣ c)
    (hs : ∀ s : ℕ, s.Prime → s ∣ c → c < p * s)
    (hF : ∀ [NeZero (p * b)] (Λ : Finset (ZMod (p * b))), Λ.card = c * p → HasCommonComplement Λ)
    {Λ : Finset (ZMod n)} (hΛ : Λ.card = c * p) : HasCommonComplement Λ := by
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  subst hn
  have : NeZero b := ⟨fun h => NeZero.ne (p ^ (m + 1) * b) (by rw [h, mul_zero])⟩
  have hF' : ∀ Λ : Finset (ZMod (p ^ 1 * b)), Λ.card = c * p → HasCommonComplement Λ := by
    have : NeZero (p * b) := ⟨Nat.mul_ne_zero hp.ne_zero (NeZero.ne b)⟩
    have h1 : ∀ N, N = p * b → ∀ [NeZero N] (Λ : Finset (ZMod N)), Λ.card = c * p →
        HasCommonComplement Λ := fun N hN => by
      subst hN
      exact hF
    exact h1 _ (by rw [pow_one])
  exact Digits.hasCommonComplement_of_linked hpb hc hF' hΛ fun A x y z w hA hrow d d' h h' =>
    h.eq hrow (hA.trans hΛ.symm) hp2 hA hc hs h'

end TilingCanons
