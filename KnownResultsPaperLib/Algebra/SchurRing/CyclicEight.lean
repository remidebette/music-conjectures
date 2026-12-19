module

public import KnownResultsPaperLib.Algebra.SchurRing.CyclicPeriodic

/-!
# Schur rings over a cyclic group: the elements of order 8 times an odd number

When the subgroup of order 2 is a union of basic sets, if the basic set of `u` is not periodic at
2, all its elements have order 8 times an odd number, and the basic set of `u ^ 2` is periodic at 2,
then `u ^ 8` lies in an `A`-subgroup of odd order (`Algebra.SchurRing.exists_odd_of_eight`). The
proof constructs an automorphism fixing odd-order elements and sending `b` of order 8 to `b ^ 3` or
`b ^ 7`, and counts product representations in the square of the basic set modulo 4.

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups", Israel J. Math. 106
(1998) 251–267, Proposition 2.7, pp. 256–258. The Lean rests on PaperLib's Schur rings
(`PaperLib/Algebra/SchurRing/`, release v4.36.0; PaperLib is AI-written and agent-reviewed).
-/

@[expose] public section

open Finset

namespace Algebra.SchurRing

/-- An involution of a finite set with exactly one fixed point: the set has an odd number of
elements. -/
theorem odd_card_of_involution {α : Type*} [DecidableEq α] {s : Finset α} (f : α → α)
    (hf : ∀ x ∈ s, f x ∈ s) (hff : ∀ x ∈ s, f (f x) = x) {a : α} (ha : a ∈ s)
    (hfix : ∀ x ∈ s, f x = x ↔ x = a) : Odd #s := by
  have h1 : ∑ _x ∈ s.erase a, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => f x) (fun _ _ => by decide) (fun x hx _ h => ?_)
      (fun x hx => ?_) fun x hx => hff x (mem_of_mem_erase hx)
    · exact ne_of_mem_erase hx ((hfix x (mem_of_mem_erase hx)).mp h)
    · refine mem_erase.mpr ⟨fun h => ne_of_mem_erase hx ?_, hf x (mem_of_mem_erase hx)⟩
      rw [← hff x (mem_of_mem_erase hx), h, (hfix a ha).mpr rfl]
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
  rw [← card_erase_add_one ha]
  exact (even_iff_two_dvd.mpr h1).add_one

/-- An involution of a finite set without fixed points: the set has an even number of elements. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] {s : Finset α} (f : α → α)
    (hf : ∀ x ∈ s, f x ∈ s) (hff : ∀ x ∈ s, f (f x) = x) (hfix : ∀ x ∈ s, f x ≠ x) :
    Even #s := by
  have h1 : ∑ _x ∈ s, (1 : ZMod 2) = 0 :=
    sum_involution (fun x _ => f x) (fun _ _ => by decide) (fun x hx _ h => hfix x hx h)
      hf hff
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
  exact even_iff_two_dvd.mpr h1

variable {F G : Type*} [Field F] [CharZero F] [CommGroup G] [Finite G] [IsCyclic G]

/-- **Orders 8 times an odd number.** Let the subgroup of order 2 be a union of basic sets. If the
basic set of `u` is not periodic at 2, all its elements have order 8 times an odd number, and the
basic set of `u ^ 2` is periodic at 2, then `u ^ 8` is in a subgroup of odd order that is a union of
basic sets. -/
theorem exists_odd_of_eight {A : SchurRing F G} {Q : Subgroup G} (hQA : A.IsASubgroup Q)
    (hQ : Nat.card Q = 2) {u : G} (hper : ¬ A.IsPeriodicAt 2 u)
    (h8 : ∀ v ∈ A.basicSet u, ∃ a b : G, ¬ 2 ∣ orderOf a ∧ orderOf b = 8 ∧ a * b = v)
    (hpow : A.IsPeriodicAt 2 (u ^ 2)) :
    ∃ J : Subgroup G, A.IsASubgroup J ∧ ¬ 2 ∣ Nat.card J ∧ u ^ 8 ∈ J := by
  classical
  have := Fintype.ofFinite G
  have h2p := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨h2p⟩
  set D := A.basicSet u with hD
  obtain ⟨a, b, ha, hb, hab⟩ := h8 u (A.mem_basicSet_self u)
  -- the element `z` of order 2
  set z := b ^ 4 with hz
  have hzo : orderOf z = 2 := by rw [hz, orderOf_pow_of_dvd (by decide) (hb ▸ by decide), hb]
  have hz2 : z ^ 2 = 1 := hzo ▸ pow_orderOf_eq_one z
  have hzz : z * z = 1 := by rw [← pow_two, hz2]
  have hz1 : z ≠ 1 := fun h => by rw [h, orderOf_one] at hzo; omega
  have hztwo : ∀ w : G, w ^ 2 = 1 → w = 1 ∨ w = z := by
    intro w hw
    have h1 : w ∈ Subgroup.zpowers z := by
      rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, hzo]
      exact orderOf_dvd_of_pow_eq_one hw
    obtain ⟨i, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr h1)
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · left; rw [pow_mul, hz2, one_pow]
    · right; rw [pow_succ, pow_mul, hz2, one_pow, one_mul]
  have hfree : ∀ v ∈ D, z * v ∉ D := by
    intro v hv h
    refine hper (IsPeriodicAt.of_mem hQA hQ (x := v) (fun w hw => ?_) (A.mem_basicSet_comm.mp hv))
    rw [A.basicSet_eq_of_mem (A.basicSet_mem u) hv]
    rcases hztwo w hw with rfl | rfl
    · rwa [one_mul]
    · exact h
  -- `{z}` is a basic set
  have hz_basic : ({z} : Finset G) ∈ A.basicSets := by
    have hzQ : z ∈ Q := IsCyclic.mem_of_orderOf_dvd_card (hQ ▸ hzo.dvd)
    have hbas : A.basicSet z = {z} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨A.mem_basicSet_self z, fun w hw => ?_⟩
      have hwQ : w ∈ Q := hQA z hzQ hw
      have hw2 : w ^ 2 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (hQ ▸ Subgroup.orderOf_dvd_natCard Q hwQ)
      have hwne : w ≠ 1 := fun h => hz1 (by
        rw [h, A.mem_basicSet_comm, A.basicSet_one, mem_singleton] at hw
        exact hw)
      exact (hztwo w hw2).resolve_left hwne
    rw [← hbas]
    exact A.basicSet_mem z
  -- helper: odd-order and 2-power-order components of a product determine each other
  have hsplit_eq : ∀ {x₁ x₂ y₁ y₂ : G}, ¬ 2 ∣ orderOf x₁ → ¬ 2 ∣ orderOf x₂ →
      y₁ ^ 8 = 1 → y₂ ^ 8 = 1 → x₁ * y₁ = x₂ * y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ heq
    have h1 : x₁ * x₂⁻¹ = y₂ * y₁⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq, heq, mul_comm]
    have hodd : ¬ 2 ∣ orderOf (x₁ * x₂⁻¹) := by
      intro h2
      have hd : orderOf (x₁ * x₂⁻¹) ∣ orderOf x₁ * orderOf x₂ := by
        simpa [orderOf_inv] using (Commute.all x₁ x₂⁻¹).orderOf_mul_dvd_mul_orderOf
      rcases h2p.dvd_mul.mp (h2.trans hd) with h | h
      · exact hx₁ h
      · exact hx₂ h
    have hpow8 : (y₂ * y₁⁻¹) ^ 8 = 1 := by
      rw [mul_pow, inv_pow, hy₂, hy₁, inv_one, mul_one]
    have hcop : (orderOf (x₁ * x₂⁻¹)).Coprime 8 :=
      ((h2p.coprime_iff_not_dvd.mpr hodd).symm).pow_right 3
    have ho1 : orderOf (x₁ * x₂⁻¹) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop dvd_rfl (h1 ▸ orderOf_dvd_of_pow_eq_one hpow8)
    have hxx : x₁ = x₂ := mul_inv_eq_one.mp (orderOf_eq_one_iff.mp ho1)
    exact ⟨hxx, (mul_left_cancel (hxx ▸ heq)).symm ▸ rfl⟩
  -- find `u' ∈ D` with `u' ^ 2 = z * u ^ 2`, and show `u' = a * b ^ r` with `r = 3` or `r = 7`
  have hE : A.IsASet {g | ∃ v ∈ D, v ^ 2 = g} := isASet_pow_of_not_isPeriodicAt h2p hQA hQ hper
  obtain ⟨u', hu', hu'2⟩ := hE (u ^ 2) ⟨u, A.mem_basicSet_self u, rfl⟩ (hpow z hz2)
  obtain ⟨a', b', ha', hb', hab'⟩ := h8 u' hu'
  have hb8 : b ^ 8 = 1 := hb ▸ pow_orderOf_eq_one b
  have hb'8 : b' ^ 8 = 1 := hb' ▸ pow_orderOf_eq_one b'
  have ha'a : a' = a := by
    have hpow_eq : a' ^ 2 * b' ^ 2 = a ^ 2 * (z * b ^ 2) := by
      rw [← mul_pow, hab', hu'2, ← hab, mul_pow]
      ac_rfl
    have ha'2 : ¬ 2 ∣ orderOf (a' ^ 2) := fun h => ha' (h.trans (orderOf_pow_dvd 2))
    have ha2 : ¬ 2 ∣ orderOf (a ^ 2) := fun h => ha (h.trans (orderOf_pow_dvd 2))
    have hzb8 : (z * b ^ 2) ^ 8 = 1 := by
      rw [mul_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul z 2 4, hz2, one_pow, one_mul,
        ← pow_mul, mul_comm 2 8, pow_mul, hb8, one_pow]
    have ha_sq : a' ^ 2 = a ^ 2 :=
      (hsplit_eq ha'2 ha2 (by rw [← pow_mul, mul_comm 2 8, pow_mul, hb'8, one_pow]) hzb8 hpow_eq).1
    have hodd : ¬ 2 ∣ orderOf (a' * a⁻¹) := fun h2 => by
      have hd : orderOf (a' * a⁻¹) ∣ orderOf a' * orderOf a := by
        simpa [orderOf_inv] using (Commute.all a' a⁻¹).orderOf_mul_dvd_mul_orderOf
      rcases h2p.dvd_mul.mp (h2.trans hd) with h | h
      · exact ha' h
      · exact ha h
    have h1 : (a' * a⁻¹) ^ 2 = 1 := by rw [mul_pow, inv_pow, ha_sq, mul_inv_cancel]
    exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (h2p.coprime_iff_not_dvd.mpr hodd).symm dvd_rfl
        (orderOf_dvd_of_pow_eq_one h1)))
  have hb'2 : b' ^ 2 = z * b ^ 2 := by
    have h1 : a ^ 2 * b' ^ 2 = a ^ 2 * (z * b ^ 2) := by
      calc a ^ 2 * b' ^ 2 = (a' * b') ^ 2 := by rw [ha'a, mul_pow]
        _ = z * (a * b) ^ 2 := by rw [hab', hu'2, hab]
        _ = a ^ 2 * (z * b ^ 2) := by rw [mul_pow]; ac_rfl
    exact mul_left_cancel h1
  have hb'37 : b' = b ^ 3 ∨ b' = b ^ 7 := by
    have hmem : b' ∈ Subgroup.zpowers b := by
      rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, hb, hb']
    obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hmem)
    have hmod : b ^ (n % 8) = b' := by
      calc b ^ (n % 8) = b ^ (8 * (n / 8) + n % 8) := by
            rw [pow_add, pow_mul, hb8, one_pow, one_mul]
        _ = b ^ n := by rw [Nat.div_add_mod]
        _ = b' := hn
    have h6 : b ^ (2 * (n % 8)) = b ^ 6 := by
      rw [mul_comm 2, pow_mul, hmod, hb'2, hz, ← pow_add]
    rw [pow_eq_pow_iff_modEq, hb] at h6
    have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
    change 2 * (n % 8) % 8 = 6 % 8 at h6
    rcases (by omega : n % 8 = 3 ∨ n % 8 = 7) with h3 | h7
    · left; rw [← hmod, h3]
    · right; rw [← hmod, h7]
  set r : ℕ := if b' = b ^ 3 then 3 else 7 with hr_def
  have hr : r = 3 ∨ r = 7 := by
    by_cases h : b' = b ^ 3 <;> simp [hr_def, h]
  have hb'r : b' = b ^ r := by
    rcases hb'37 with h3 | h7
    · simp [hr_def, h3]
    · by_cases h3 : b' = b ^ 3
      · simp [hr_def, h3]
      · simp [hr_def, h7]
  have hu'r : u' = a * b ^ r := by rw [← hab', ha'a, hb'r]
  -- construct `σ : MulAut G` fixing odd-order elements and sending 8-torsion `y ↦ y ^ r`
  obtain ⟨e, M, hM2, hGM⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne' 2 (by decide)
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
  have hg₀o : orderOf g₀ = 2 ^ e * M := (orderOf_eq_card_of_forall_mem_zpowers hg₀).trans hGM
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => hM2 (h ▸ dvd_zero 2)
  set K : Subgroup G := Subgroup.zpowers (g₀ ^ (2 ^ e)) with hK_def
  have hK_card : Nat.card K = M := by
    rw [hK_def, Nat.card_zpowers,
      orderOf_pow_of_dvd (pow_ne_zero e two_ne_zero) (hg₀o ▸ dvd_mul_right _ _), hg₀o,
      Nat.mul_div_cancel_left _ (pow_pos two_pos e)]
  set w₀ : G := g₀ ^ M with hw₀_def
  have hw₀o : orderOf w₀ = 2 ^ e := by
    rw [hw₀_def, orderOf_pow_of_dvd hM0.ne' (hg₀o ▸ dvd_mul_left _ _), hg₀o,
      Nat.mul_div_cancel _ hM0]
  have hr2 : ¬ 2 ∣ r := by rcases hr with h | h <;> simp [h]
  have hr_cop : (orderOf w₀).Coprime r := by
    rw [hw₀o]
    exact (h2p.coprime_iff_not_dvd.mpr hr2).pow_left e
  have hKM : (Nat.card K).Coprime (orderOf w₀) := by
    rw [hK_card, hw₀o]
    exact (h2p.coprime_iff_not_dvd.mpr hM2).symm.pow_right e
  obtain ⟨σ, hσK, hσw₀⟩ := IsCyclic.exists_mulAut_fix hKM (Nat.Coprime.orderOf_pow hr_cop).symm
  have hσ_odd : ∀ x : G, ¬ 2 ∣ orderOf x → σ x = x := by
    intro x hx
    have hxG : orderOf x ∣ 2 ^ e * M := hGM ▸ orderOf_dvd_natCard x
    have hxcop : (orderOf x).Coprime (2 ^ e) := (h2p.coprime_iff_not_dvd.mpr hx).symm.pow_right e
    have hxM : orderOf x ∣ M := hxcop.dvd_of_dvd_mul_left hxG
    exact hσK x (IsCyclic.mem_of_orderOf_dvd_card (hK_card ▸ hxM))
  have h8w₀ : 8 ∣ orderOf w₀ := by
    have hbG : 8 ∣ 2 ^ e * M := by rw [← hGM, ← hb]; exact orderOf_dvd_natCard b
    have h8M : Nat.Coprime 8 M := (h2p.coprime_iff_not_dvd.mpr hM2).pow_left 3
    rw [hw₀o]
    exact h8M.dvd_of_dvd_mul_right hbG
  have hσ_eight : ∀ y : G, y ^ 8 = 1 → σ y = y ^ r := by
    intro y hy
    have hyw : y ∈ Subgroup.zpowers w₀ := by
      rw [IsCyclic.mem_zpowers_iff_orderOf_dvd]
      exact (orderOf_dvd_of_pow_eq_one hy).trans h8w₀
    obtain ⟨i, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hyw)
    rw [map_pow, hσw₀, ← pow_mul, mul_comm r i, pow_mul]
  have hσu : σ u = u' := by
    rw [← hab, map_mul, hσ_odd a ha, hσ_eight b hb8, hu'r]
  have hσD : ∀ v, σ v ∈ D ↔ v ∈ D := fun v => by
    have h1 := A.mulAut_mem_basicSet_iff σ (g := u) (x := v)
    have h2 : A.basicSet (σ u) = D := A.basicSet_eq_of_mem (A.basicSet_mem u) (hσu ▸ hu')
    rwa [h2] at h1
  -- properties of `σ` on elements of `D`
  have hb_z : ∀ v ∈ D, ∀ av bv : G, ¬ 2 ∣ orderOf av → orderOf bv = 8 → av * bv = v →
      bv ^ 4 = z := by
    intro v _ av bv _ hbv _
    have hbv4 : orderOf (bv ^ 4) = 2 := by
      rw [orderOf_pow_of_dvd (by decide) (hbv ▸ by decide), hbv]
    have hbv4_sq : (bv ^ 4) ^ 2 = 1 := hbv4 ▸ pow_orderOf_eq_one _
    have hbv4_ne : bv ^ 4 ≠ 1 := fun h => by rw [h, orderOf_one] at hbv4; omega
    exact (hztwo (bv ^ 4) hbv4_sq).resolve_left hbv4_ne
  set wr : G := if r = 3 then z else 1 with hwr_def
  have hwr_eq : wr = z ∨ wr = 1 := by
    rcases hr with h | h <;> simp [hwr_def, h]
  have hwr2 : wr ^ 2 = 1 := by
    rcases hwr_eq with h | h <;> simp [h, hz2]
  have hσ_inv : ∀ v ∈ D, σ (σ v) = v := by
    intro v hv
    obtain ⟨av, bv, hav, hbv, rfl⟩ := h8 v hv
    have hbv8 : bv ^ 8 = 1 := hbv ▸ pow_orderOf_eq_one bv
    rw [map_mul, hσ_odd av hav, hσ_eight bv hbv8, map_mul, hσ_odd av hav, map_pow,
      hσ_eight bv hbv8, ← pow_mul]
    have hrr : r * r = 1 + 8 * (r * r / 8) := by rcases hr with h | h <;> simp [h]
    rw [hrr, pow_add, pow_one, pow_mul, hbv8, one_pow, mul_one]
  have hσ_ne : ∀ v ∈ D, σ v ≠ v := by
    intro v hv heq
    obtain ⟨av, bv, hav, hbv, rfl⟩ := h8 v hv
    have hbv8 : bv ^ 8 = 1 := hbv ▸ pow_orderOf_eq_one bv
    rw [map_mul, hσ_odd av hav, hσ_eight bv hbv8] at heq
    have hbv_eq : bv ^ r = bv := mul_left_cancel heq
    rcases hr with h3 | h7
    · rw [h3, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, mul_eq_right] at hbv_eq
      have hdv := orderOf_dvd_of_pow_eq_one hbv_eq
      rw [hbv] at hdv
      omega
    · rw [h7, show (7 : ℕ) = 6 + 1 by rfl, pow_add, pow_one, mul_eq_right] at hbv_eq
      have hdv := orderOf_dvd_of_pow_eq_one hbv_eq
      rw [hbv] at hdv
      omega
  have hmul_σ : ∀ v ∈ D, ∃ av : G, ¬ 2 ∣ orderOf av ∧ v * σ v = av ^ 2 * wr := by
    intro v hv
    obtain ⟨av, bv, hav, hbv, rfl⟩ := h8 v hv
    have hbv8 : bv ^ 8 = 1 := hbv ▸ pow_orderOf_eq_one bv
    have hbv4 : bv ^ 4 = z := hb_z (av * bv) hv av bv hav hbv rfl
    refine ⟨av, hav, ?_⟩
    rw [map_mul, hσ_odd av hav, hσ_eight bv hbv8]
    have hbr1 : bv * bv ^ r = wr := by
      rcases hr with h3 | h7
      · rw [hwr_def, h3]; simp [← pow_succ', hbv4]
      · rw [hwr_def, h7]; simp [← pow_succ', hbv8]
    calc (av * bv) * (av * bv ^ r) = (av * av) * (bv * bv ^ r) := by ac_rfl
      _ = av ^ 2 * wr := by rw [← pow_two, hbr1]
  -- product counts `c g`
  let c : G → ℕ := fun g => #{p ∈ D ×ˢ D | p.1 * p.2 = g}
  have hconst : ∀ g h : G, h ∈ A.basicSet g → c h = c g := by
    intro g h hh
    have hm : simpleQuantity F D * simpleQuantity F D ∈ A :=
      A.mul_mem (A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem u))
        (A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem u))
    have hc := A.mem_iff_coeff_eq_basicSet.mp hm g h hh
    rw [simpleQuantity_mul_coeff, simpleQuantity_mul_coeff] at hc
    exact Nat.cast_injective hc
  have hconst_z : ∀ g h : G, h ∈ A.basicSet g → c (z * h) = c (z * g) := by
    intro g h hh
    refine hconst (z * g) (z * h) ?_
    rw [A.basicSet_mul_left_of_singleton hz_basic g]
    exact mem_map.mpr ⟨h, hh, rfl⟩
  have hc_σ : ∀ g : G, c (σ g) = c g := by
    intro g
    symm
    refine card_bij (fun p _ => (σ p.1, σ p.2)) (fun p hp => ?_) (fun p₁ _ p₂ _ heq => ?_)
      (fun p hp => ?_)
    · obtain ⟨hpD, hpg⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpD
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(hσD _).mpr hp1, (hσD _).mpr hp2⟩, by
        rw [← map_mul, hpg]⟩
    · exact Prod.ext (σ.injective (Prod.ext_iff.mp heq).1) (σ.injective (Prod.ext_iff.mp heq).2)
    · obtain ⟨hpD, hpg⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpD
      refine ⟨(σ.symm p.1, σ.symm p.2), mem_filter.mpr ⟨mem_product.mpr
        ⟨(hσD _).mp (by simpa using hp1), (hσD _).mp (by simpa using hp2)⟩, ?_⟩,
        Prod.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _)⟩
      exact σ.injective (by rw [map_mul, σ.apply_symm_apply, σ.apply_symm_apply, hpg])
  -- Count modulo 4 for `g = go * gt` with `go` odd order and `gt ^ 4 = 1`:
  have hc_ne_sq : ∀ {go gt : G}, ¬ 2 ∣ orderOf go → gt ^ 4 = 1 → gt ^ 2 ≠ 1 →
      c (z * (go * gt)) = c (go * gt) := by
    intro go gt hgo hgt4 hgt2
    have hgt_sq_z : gt ^ 2 = z := (hztwo (gt ^ 2) (by rw [← pow_mul, hgt4])).resolve_left hgt2
    have hgt8 : gt ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hgt4, one_pow]
    have hgtr : gt ^ r = z * gt := by
      rcases hr with h3 | h7
      · rw [h3, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hgt_sq_z]
      · rw [h7, show (7 : ℕ) = 4 + 2 + 1 by rfl, pow_add, pow_add, pow_one, hgt4, one_mul,
          hgt_sq_z]
    have hσg : σ (go * gt) = z * (go * gt) := by
      rw [map_mul, hσ_odd go hgo, hσ_eight gt hgt8, hgtr]
      ac_rfl
    rw [← hσg, hc_σ]
  -- When `gt ^ 2 = 1`: `c (go * gt) = 2 * #(P (go * gt))`
  let P : G → Finset (Finset G) := fun g =>
    (D.powersetCard 2).filter (fun s => s.prod _root_.id = g)
  have hP_card : ∀ {go gt : G}, ¬ 2 ∣ orderOf go → gt ^ 2 = 1 →
      c (go * gt) = 2 * #(P (go * gt)) := by
    intro go gt hgo hgt2
    have hgt8 : gt ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hgt2, one_pow]
    have hno_diag : ∀ x ∈ D, x * x ≠ go * gt := by
      intro x hx heq
      obtain ⟨ax, bx, hax, hbx, rfl⟩ := h8 x hx
      have hax2 : ¬ 2 ∣ orderOf (ax ^ 2) := fun h => hax (h.trans (orderOf_pow_dvd 2))
      have hbx8 : bx ^ 8 = 1 := hbx ▸ pow_orderOf_eq_one bx
      have hbx28 : (bx ^ 2) ^ 8 = 1 := by
        rw [← pow_mul, mul_comm 2 8, pow_mul, hbx8, one_pow]
      have heq' : ax ^ 2 * bx ^ 2 = go * gt := by
        rw [← pow_two, mul_pow] at heq
        exact heq
      have hbx_eq : bx ^ 2 = gt := (hsplit_eq hax2 hgo hbx28 hgt8 heq').2
      have hbx4 : bx ^ 4 = z := hb_z (ax * bx) hx ax bx hax hbx rfl
      have hcontra : z = 1 := by
        rw [← hbx4, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hbx_eq, hgt2]
      exact hz1 hcontra
    have hfib : c (go * gt) = ∑ s ∈ P (go * gt),
        #{p ∈ (D ×ˢ D).filter (fun p => p.1 * p.2 = go * gt) | ({p.1, p.2} : Finset G) = s} := by
      refine card_eq_sum_card_fiberwise fun p hp => ?_
      obtain ⟨hpD, hpg⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hp1, hp2⟩ := mem_product.mp hpD
      have hne : p.1 ≠ p.2 := fun h => hno_diag p.1 hp1 (by rw [← h] at hpg; exact hpg)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, ?_⟩)
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hp1
        · rw [mem_singleton.mp hx]; exact hp2
      · rw [prod_pair hne]; exact hpg
    rw [hfib]
    have h2 : ∀ s ∈ P (go * gt),
        #{p ∈ (D ×ˢ D).filter (fun p => p.1 * p.2 = go * gt) |
          ({p.1, p.2} : Finset G) = s} = 2 := by
      intro s hs
      obtain ⟨hsD, hsp⟩ := mem_filter.mp hs
      obtain ⟨hs_sub, hs2⟩ := mem_powersetCard.mp hsD
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs2
      have hxD : x ∈ D := hs_sub (mem_insert_self x {y})
      have hyD : y ∈ D := hs_sub (mem_insert_of_mem (mem_singleton_self y))
      have hprod : x * y = go * gt := by rwa [prod_pair hxy] at hsp
      have heq_set : ({p ∈ (D ×ˢ D).filter (fun p => p.1 * p.2 = go * gt) |
          ({p.1, p.2} : Finset G) = {x, y}} : Finset (G × G)) = {(x, y), (y, x)} := by
        ext ⟨a₁, a₂⟩
        simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.ext_iff]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _⟩, hset⟩
          have ha₁ : a₁ ∈ ({x, y} : Finset G) := hset ▸ mem_insert_self a₁ {a₂}
          have ha₂ : a₂ ∈ ({x, y} : Finset G) := hset ▸ mem_insert_of_mem (mem_singleton_self a₂)
          have hne : a₁ ≠ a₂ := by
            intro h
            rw [h, pair_eq_singleton] at hset
            have := congrArg Finset.card hset
            rw [card_singleton, card_pair hxy] at this
            omega
          rcases mem_insert.mp ha₁ with rfl | h1 <;> rcases mem_insert.mp ha₂ with h2 | h2
          · exact absurd h2.symm hne
          · rw [mem_singleton.mp h2]; exact Or.inl ⟨rfl, rfl⟩
          · rw [mem_singleton.mp h1, h2]; exact Or.inr ⟨rfl, rfl⟩
          · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne
            exact absurd rfl hne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hxD, hyD⟩, hprod⟩, rfl⟩
          · refine ⟨⟨⟨hyD, hxD⟩, by rw [mul_comm, hprod]⟩, ?_⟩
            ext w; simp [or_comm]
      rw [heq_set, card_pair (fun h => hxy (Prod.ext_iff.mp h).1)]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hP_σ : ∀ {go gt : G}, ¬ 2 ∣ orderOf go → gt ^ 2 = 1 →
      (∀ s ∈ P (go * gt), s.image σ ∈ P (go * gt)) ∧
      (∀ s ∈ P (go * gt), (s.image σ).image σ = s) ∧
      (∀ s ∈ P (go * gt), s.image σ = s ↔ ∃ x ∈ D, s = {x, σ x} ∧ x * σ x = go * gt) := by
    intro go gt hgo hgt2
    have hgt8 : gt ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hgt2, one_pow]
    have hσg : σ (go * gt) = go * gt := by
      rw [map_mul, hσ_odd go hgo, hσ_eight gt hgt8]
      have hgtr : gt ^ r = gt := by
        rcases hr with h3 | h7
        · rw [h3, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hgt2, one_mul]
        · rw [h7, show (7 : ℕ) = 2 * 3 + 1 by rfl, pow_add, pow_mul, hgt2, one_pow, one_mul,
            pow_one]
      rw [hgtr]
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨hsD, hsp⟩ := mem_filter.mp hs
      obtain ⟨hs_sub, hs2⟩ := mem_powersetCard.mp hsD
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact (hσD x).mpr (hs_sub hx)
      · rw [card_image_of_injective _ σ.injective, hs2]
      · rw [prod_image fun x _ y _ h => σ.injective h]
        calc ∏ x ∈ s, σ x = σ (∏ x ∈ s, x) := (map_prod σ _root_.id s).symm
          _ = σ (go * gt) := by rw [← hsp]; rfl
          _ = go * gt := hσg
    · intro s hs
      have hs_sub := (mem_powersetCard.mp (mem_filter.mp hs).1).1
      rw [image_image]
      conv_rhs => rw [← image_id (s := s)]
      exact image_congr fun x hx => hσ_inv x (hs_sub hx)
    · intro s hs
      obtain ⟨hsD, hsp⟩ := mem_filter.mp hs
      obtain ⟨hs_sub, hs2⟩ := mem_powersetCard.mp hsD
      constructor
      · intro hfix
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs2
        have hxD : x ∈ D := hs_sub (mem_insert_self x {y})
        have hσx_mem : σ x ∈ ({x, y} : Finset G) := by
          rw [← hfix]
          exact mem_image_of_mem σ (mem_insert_self x {y})
        rcases mem_insert.mp hσx_mem with h1 | h1
        · exact absurd h1 (hσ_ne x hxD)
        · have hy_eq : y = σ x := (mem_singleton.mp h1).symm
          refine ⟨x, hxD, by rw [hy_eq], ?_⟩
          rw [← hsp, prod_pair hxy, hy_eq]
          rfl
      · rintro ⟨x, hxD, rfl, -⟩
        rw [image_insert, image_singleton, hσ_inv x hxD]
        ext w; simp [or_comm]
  have hc_even : ∀ {go gt : G}, ¬ 2 ∣ orderOf go → gt ^ 2 = 1 → gt ≠ wr →
      c (go * gt) % 4 = 0 := by
    intro go gt hgo hgt2 hne
    have hc2 := hP_card hgo hgt2
    obtain ⟨hf1, hf2, hf3⟩ := hP_σ hgo hgt2
    have hfix : ∀ s ∈ P (go * gt), s.image σ ≠ s := by
      intro s hs hfix
      obtain ⟨x, hxD, -, hxσ⟩ := (hf3 s hs).mp hfix
      obtain ⟨ax, hax, hmul⟩ := hmul_σ x hxD
      have hax2 : ¬ 2 ∣ orderOf (ax ^ 2) := fun h => hax (h.trans (orderOf_pow_dvd 2))
      have hwr8 : wr ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hwr2, one_pow]
      have hgt8 : gt ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hgt2, one_pow]
      exact hne (hsplit_eq hax2 hgo hwr8 hgt8 (hmul.symm.trans hxσ)).2.symm
    obtain ⟨m, hm⟩ := even_card_of_involution (fun s : Finset G => s.image σ) hf1 hf2 hfix
    rw [hc2, hm]
    omega
  have hc_two : c (a ^ 2 * wr) % 4 = 2 := by
    have ha2 : ¬ 2 ∣ orderOf (a ^ 2) := fun h => ha (h.trans (orderOf_pow_dvd 2))
    have hc2 := hP_card ha2 hwr2
    obtain ⟨hf1, hf2, hf3⟩ := hP_σ ha2 hwr2
    obtain ⟨au, hau, hu_eq⟩ := hmul_σ u (A.mem_basicSet_self u)
    have hau_eq : au = a := by
      have h1 : au ^ 2 * wr = a ^ 2 * wr := by
        rw [← hu_eq, hσu, ← hab, hu'r]
        have hbr : b * b ^ r = wr := by
          rcases hr with h3 | h7
          · rw [hwr_def, h3]; simp [← pow_succ', ← hz]
          · rw [hwr_def, h7]; simp [← pow_succ', hb8]
        calc (a * b) * (a * b ^ r) = (a * a) * (b * b ^ r) := by ac_rfl
          _ = a ^ 2 * wr := by rw [← pow_two, hbr]
      have h2 : au ^ 2 = a ^ 2 := mul_right_cancel h1
      have hodd : ¬ 2 ∣ orderOf (au * a⁻¹) := fun h2' => by
        have hd : orderOf (au * a⁻¹) ∣ orderOf au * orderOf a := by
          simpa [orderOf_inv] using (Commute.all au a⁻¹).orderOf_mul_dvd_mul_orderOf
        rcases h2p.dvd_mul.mp (h2'.trans hd) with h | h
        · exact hau h
        · exact ha h
      have h3 : (au * a⁻¹) ^ 2 = 1 := by rw [mul_pow, inv_pow, h2, mul_inv_cancel]
      exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes (h2p.coprime_iff_not_dvd.mpr hodd).symm dvd_rfl
          (orderOf_dvd_of_pow_eq_one h3)))
    have hsu : ({u, σ u} : Finset G) ∈ P (a ^ 2 * wr) := by
      have hne : u ≠ σ u := (hσ_ne u (A.mem_basicSet_self u)).symm
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with h1 | h1
        · rw [h1]; exact A.mem_basicSet_self u
        · rw [mem_singleton.mp h1]; exact (hσD u).mpr (A.mem_basicSet_self u)
      · rw [prod_pair hne, id_eq, id_eq, hu_eq, hau_eq]
    have huniq : ∀ s ∈ P (a ^ 2 * wr), s.image σ = s ↔ s = {u, σ u} := by
      intro s hs
      constructor
      · intro hfix
        obtain ⟨x, hxD, rfl, hxσ⟩ := (hf3 s hs).mp hfix
        obtain ⟨ax, bx, hax, hbx, rfl⟩ := h8 x hxD
        obtain ⟨ax', hax', hmul⟩ := hmul_σ (ax * bx) hxD
        have hbx8 : bx ^ 8 = 1 := hbx ▸ pow_orderOf_eq_one bx
        have hax_eq : ax' = ax := by
          have hbx4 : bx ^ 4 = z := hb_z (ax * bx) hxD ax bx hax hbx rfl
          have hbr : bx * bx ^ r = wr := by
            rcases hr with h3 | h7
            · rw [hwr_def, h3]; simp [← pow_succ', hbx4]
            · rw [hwr_def, h7]; simp [← pow_succ', hbx8]
          have h1 : ax' ^ 2 * wr = ax ^ 2 * wr := by
            rw [← hmul, map_mul, hσ_odd ax hax, hσ_eight bx hbx8]
            calc (ax * bx) * (ax * bx ^ r) = (ax * ax) * (bx * bx ^ r) := by ac_rfl
              _ = ax ^ 2 * wr := by rw [← pow_two, hbr]
          have h2 : ax' ^ 2 = ax ^ 2 := mul_right_cancel h1
          have hodd : ¬ 2 ∣ orderOf (ax' * ax⁻¹) := fun h2' => by
            have hd : orderOf (ax' * ax⁻¹) ∣ orderOf ax' * orderOf ax := by
              simpa [orderOf_inv] using (Commute.all ax' ax⁻¹).orderOf_mul_dvd_mul_orderOf
            rcases h2p.dvd_mul.mp (h2'.trans hd) with h | h
            · exact hax' h
            · exact hax h
          have h3 : (ax' * ax⁻¹) ^ 2 = 1 := by rw [mul_pow, inv_pow, h2, mul_inv_cancel]
          exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp
            (Nat.eq_one_of_dvd_coprimes (h2p.coprime_iff_not_dvd.mpr hodd).symm dvd_rfl
              (orderOf_dvd_of_pow_eq_one h3)))
        have hwr8 : wr ^ 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, hwr2, one_pow]
        have hax'2 : ¬ 2 ∣ orderOf (ax' ^ 2) := fun h => hax' (h.trans (orderOf_pow_dvd 2))
        have hax2_eq : ax ^ 2 = a ^ 2 := by
          rw [← hax_eq]
          exact (hsplit_eq hax'2 ha2 hwr8 hwr8 (hmul.symm.trans hxσ)).1
        have hax_a : ax = a := by
          have hodd : ¬ 2 ∣ orderOf (ax * a⁻¹) := fun h2' => by
            have hd : orderOf (ax * a⁻¹) ∣ orderOf ax * orderOf a := by
              simpa [orderOf_inv] using (Commute.all ax a⁻¹).orderOf_mul_dvd_mul_orderOf
            rcases h2p.dvd_mul.mp (h2'.trans hd) with h | h
            · exact hax h
            · exact ha h
          have h3 : (ax * a⁻¹) ^ 2 = 1 := by rw [mul_pow, inv_pow, hax2_eq, mul_inv_cancel]
          exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp
            (Nat.eq_one_of_dvd_coprimes (h2p.coprime_iff_not_dvd.mpr hodd).symm dvd_rfl
              (orderOf_dvd_of_pow_eq_one h3)))
        have hmem : bx ∈ Subgroup.zpowers b := by
          rw [IsCyclic.mem_zpowers_iff_orderOf_dvd, hb, hbx]
        obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hmem)
        have hmod : b ^ (n % 8) = bx := by
          calc b ^ (n % 8) = b ^ (8 * (n / 8) + n % 8) := by
                rw [pow_add, pow_mul, hb8, one_pow, one_mul]
            _ = b ^ n := by rw [Nat.div_add_mod]
            _ = bx := hn
        have hodd_i : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
          have h8o : orderOf (b ^ (n % 8)) = 8 := by rw [hmod, hbx]
          rw [(isOfFinOrder_of_finite b).orderOf_pow, hb] at h8o
          have hcop : Nat.Coprime 8 (n % 8) := by
            rcases Nat.div_eq_self.mp h8o with h | h
            · omega
            · exact h
          have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
          have h2nd : ¬ 2 ∣ n % 8 := fun h => by
            have := Nat.dvd_gcd (by decide : 2 ∣ 8) h
            rw [hcop] at this
            omega
          omega
        have h5_bad : bx ≠ b ^ 5 := fun h5 => by
          refine hfree u (A.mem_basicSet_self u) ?_
          rw [← hab, hz]
          convert hxD using 1
          calc b ^ 4 * (a * b) = a * (b ^ 4 * b) := by ac_rfl
            _ = a * b ^ 5 := by rw [← pow_succ]
            _ = ax * bx := by rw [hax_a, h5]
        have h37_cases : bx = b ∨ bx = b ^ r := by
          rcases hodd_i with h1 | h3 | h5 | h7
          · left; rw [← hmod, h1, pow_one]
          · rcases hr with hr3 | hr7
            · right; rw [← hmod, h3, hr3]
            · exfalso
              refine hfree u' hu' ?_
              rw [hu'r, hr7, hz]
              convert hxD using 1
              calc b ^ 4 * (a * b ^ 7) = a * (b ^ 4 * b ^ 7) := by ac_rfl
                _ = a * (b ^ 8 * b ^ 3) := by
                    rw [← pow_add, show (4 + 7 : ℕ) = 8 + 3 by rfl, pow_add]
                _ = ax * bx := by rw [hb8, one_mul, hax_a, ← hmod, h3]
          · exact absurd (hmod ▸ h5 ▸ rfl) h5_bad
          · rcases hr with hr3 | hr7
            · exfalso
              refine hfree u' hu' ?_
              rw [hu'r, hr3, hz]
              convert hxD using 1
              calc b ^ 4 * (a * b ^ 3) = a * (b ^ 4 * b ^ 3) := by ac_rfl
                _ = ax * bx := by rw [← pow_add, hax_a, ← hmod, h7]
            · right; rw [← hmod, h7, hr7]
        rcases h37_cases with rfl | rfl
        · rw [hax_a, hab, hσu]
        · rw [hax_a, ← hu'r, ← hσu, hσ_inv u (A.mem_basicSet_self u)]
          ext w; simp [or_comm]
      · rintro rfl
        exact (hf3 _ hsu).mpr ⟨u, A.mem_basicSet_self u, rfl, by rw [hu_eq, hau_eq]⟩
    obtain ⟨m, hm⟩ := odd_card_of_involution (fun s : Finset G => s.image σ) hf1 hf2 hsu huniq
    rw [hc2, hm]
    omega
  -- build `T` and `J := Subgroup.closure T`
  let T : Set G := {g : G | c (wr * g) % 4 = 2 ∧ c (z * wr * g) % 4 = 0}
  have hTA : A.IsASet T := by
    intro g ⟨hg1, hg2⟩ h hh
    change c (wr * h) % 4 = 2 ∧ c (z * wr * h) % 4 = 0
    rcases hwr_eq with hwr | hwr
    · have h1 := hconst_z g h hh
      have h2 := hconst g h hh
      rw [hwr] at hg1 hg2 ⊢
      rw [hzz, one_mul] at hg2 ⊢
      exact ⟨h1 ▸ hg1, h2 ▸ hg2⟩
    · have h1 := hconst g h hh
      have h2 := hconst_z g h hh
      rw [hwr] at hg1 hg2 ⊢
      rw [one_mul] at hg1 ⊢
      rw [mul_one] at hg2 ⊢
      exact ⟨h1 ▸ hg1, h2 ▸ hg2⟩
  have ha2T : a ^ 2 ∈ T := by
    refine ⟨?_, ?_⟩
    · rw [mul_comm wr (a ^ 2)]
      exact hc_two
    · have ha2o : ¬ 2 ∣ orderOf (a ^ 2) := fun h => ha (h.trans (orderOf_pow_dvd 2))
      have hzw2 : (z * wr) ^ 2 = 1 := by rw [mul_pow, hz2, hwr2, one_mul]
      have hzwne : z * wr ≠ wr := fun h => hz1 (by simpa using h)
      rw [mul_assoc, ← mul_assoc, mul_comm (z * wr) (a ^ 2)]
      exact hc_even ha2o hzw2 hzwne
  have hTK : T ⊆ (K : Set G) := by
    intro g ⟨hg1, hg2⟩
    have hcpos : 0 < c (wr * g) := by omega
    obtain ⟨p, hp⟩ := card_pos.mp hcpos
    obtain ⟨hpD, hpg⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hpD
    obtain ⟨ax, bx, hax, hbx, hp1_eq⟩ := h8 p.1 hp1
    obtain ⟨ay, by_, hay, hby, hp2_eq⟩ := h8 p.2 hp2
    have haxy_odd : ¬ 2 ∣ orderOf (ax * ay) := fun h2 => by
      have hd : orderOf (ax * ay) ∣ orderOf ax * orderOf ay :=
        (Commute.all ax ay).orderOf_mul_dvd_mul_orderOf
      rcases h2p.dvd_mul.mp (h2.trans hd) with h | h
      · exact hax h
      · exact hay h
    have hbxy4 : (bx * by_) ^ 4 = 1 := by
      have hbx4 : bx ^ 4 = z := hb_z p.1 hp1 ax bx hax hbx hp1_eq
      have hby4 : by_ ^ 4 = z := hb_z p.2 hp2 ay by_ hay hby hp2_eq
      rw [mul_pow, hbx4, hby4, hzz]
    have hwg : wr * g = (ax * ay) * (bx * by_) := by
      rw [← hpg, ← hp1_eq, ← hp2_eq]
      ac_rfl
    have hbxy2 : (bx * by_) ^ 2 = 1 := by
      by_contra hne
      have h1 := hc_ne_sq haxy_odd hbxy4 hne
      rw [← hwg, ← mul_assoc] at h1
      omega
    have hbxy_wr : bx * by_ = wr := by
      by_contra hne
      have h1 := hc_even haxy_odd hbxy2 hne
      rw [← hwg] at h1
      omega
    have hg_eq : g = ax * ay := by
      have h1 : wr * g = wr * (ax * ay) := by
        rw [hwg, hbxy_wr, mul_comm]
      exact mul_left_cancel h1
    rw [SetLike.mem_coe, hg_eq]
    have hax_K : ax ∈ K := by
      have hxcop : (orderOf ax).Coprime (2 ^ e) :=
        (h2p.coprime_iff_not_dvd.mpr hax).symm.pow_right e
      exact IsCyclic.mem_of_orderOf_dvd_card
        (hK_card ▸ hxcop.dvd_of_dvd_mul_left (hGM ▸ orderOf_dvd_natCard ax))
    have hay_K : ay ∈ K := by
      have hycop : (orderOf ay).Coprime (2 ^ e) :=
        (h2p.coprime_iff_not_dvd.mpr hay).symm.pow_right e
      exact IsCyclic.mem_of_orderOf_dvd_card
        (hK_card ▸ hycop.dvd_of_dvd_mul_left (hGM ▸ orderOf_dvd_natCard ay))
    exact K.mul_mem hax_K hay_K
  refine ⟨Subgroup.closure T, A.isASubgroup_closure_of_isASet hTA, ?_, ?_⟩
  · have hJK : Subgroup.closure T ≤ K := (Subgroup.closure_le _).mpr hTK
    have hdvd : Nat.card (Subgroup.closure T) ∣ M :=
      hK_card ▸ Subgroup.card_dvd_of_le hJK
    exact fun h => hM2 (h.trans hdvd)
  · have hu8 : u ^ 8 = (a ^ 2) ^ 4 := by
      rw [← hab, mul_pow, hb8, mul_one, ← pow_mul]
    rw [hu8]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure ha2T) 4

end Algebra.SchurRing
