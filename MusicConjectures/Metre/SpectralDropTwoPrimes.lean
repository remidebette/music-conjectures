module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrime
public import MusicConjectures.Metre.SpectralClassLevels

/-!
# Dropping a prime that does not divide the size, on `p ^ a q ^ b` pulses

Let `A` be a rhythm with spectrum `L` on `p ^ a q ^ b` pulses, `p` and `q` two primes, and suppose that `p` does not divide the size.
Then `A` and `L`, read modulo `q ^ b`, are a spectral pair of the same size (`isSpectralPair_image_modB_of_two_primes`).
For `p` odd this is known for any number of pulses (`isSpectralPair_image_modB_pow`, with its source). The prime 2 is the new
case: there the argument for odd primes fails, and for other groups than the cycle the statement is false
(`notes/problems/fuglede-single-prime.md`).

**The proof.** The rhythm tiles, so its size is `q ^ s`, with `s` the number of levels: the `i` from 1 to `b` such that
`Φ_{q^i}` divides the mask of `A`. At a level, each class modulo `q ^ (i - 1)` splits into `q` equal parts. So the `s`
levels give `q ^ s` classes that are not empty, and no class splits elsewhere (`mod_pow_eq_of_not_mem_levels`). Suppose
that two frequencies differ by an element of order `p ^ j q ^ t`, `t` not a level. By `card_class_modEq_pow`, the `q` parts
of a class modulo `q ^ (t - 1)` have the same size modulo `p`. All the parts but one are empty, so `p` divides the size
of each class, and the size of `A`. This is excluded, so `t` is a level, and `Φ_{q^t}` gives the orthogonality modulo `q ^ b`.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime Polynomial

variable {n p q b : ℕ} {A : Finset (ZMod n)}

/-- **No class splits outside the levels**, when the size of `A` is at most `q ^ s`, `s` the number of levels. -/
theorem mod_pow_eq_of_not_mem_levels (hq : q.Prime) (hA : A.card ≤ q ^ (levels q b A).card) (hne : A.Nonempty) {t : ℕ}
    (htb : t + 1 ≤ b) (ht : t + 1 ∉ levels q b A) {x y : ZMod n} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x.val % q ^ t = y.val % q ^ t) : x.val % q ^ (t + 1) = y.val % q ^ (t + 1) := by
  classical
  by_contra hsplit
  let c : ℕ → ℕ := fun i => (A.image fun a => a.val % q ^ i).card
  let s : ℕ → ℕ := fun i => ((levels q b A).filter (· ≤ i)).card
  have hmod : ∀ i (a : ZMod n), a.val % q ^ (i + 1) % q ^ i = a.val % q ^ i := fun i a =>
    Nat.mod_mod_of_dvd _ (pow_dvd_pow q (Nat.le_succ i))
  have himg : ∀ i, (A.image fun a => a.val % q ^ (i + 1)).image (· % q ^ i) = A.image fun a => a.val % q ^ i :=
    fun i => by rw [Finset.image_image]; exact Finset.image_congr fun a _ => hmod i a
  have hle : ∀ i, c i ≤ c (i + 1) := fun i => by
    change (A.image _).card ≤ _
    rw [← himg i]
    exact Finset.card_image_le
  have hlt : c t < c (t + 1) := by
    refine lt_of_le_of_ne (hle t) fun he => hsplit ?_
    have h1 : Set.InjOn (· % q ^ t) (A.image fun a => a.val % q ^ (t + 1)) :=
      Finset.card_image_iff.1 (by rw [himg t]; exact he)
    exact h1 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
      (by simpa only [hmod] using hxy)
  -- at a level, each class splits into `q` classes
  have hlev : ∀ i, i + 1 ∈ levels q b A → q * c i ≤ c (i + 1) := fun i hi => by
    have h1 : ∀ u ∈ A.image (fun a => a.val % q ^ i), q ≤
        ((A.image fun a => a.val % q ^ (i + 1)).filter fun w => w % q ^ i = u).card := fun u hu => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      have hqi := pow_pos hq.pos i
      have h2 : ∀ k < q, a.val % q ^ i + q ^ i * k < q ^ (i + 1) := fun k hk => by
        have := Nat.mul_le_mul_left (q ^ i) (Nat.succ_le_of_lt hk)
        have := Nat.mod_lt a.val hqi
        rw [pow_succ]
        lia
      refine (Finset.card_range q).ge.trans ?_
      refine Finset.card_le_card_of_injOn (fun k => a.val % q ^ i + q ^ i * k) (fun k hk => ?_) fun k _ k' _ h =>
        Nat.eq_of_mul_eq_mul_left hqi (Nat.add_left_cancel h)
      have hk' := h2 k (Finset.mem_range.1 (Finset.mem_coe.1 hk))
      have h3 : (a.val % q ^ i + q ^ i * k) % q ^ i = a.val % q ^ i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, h3⟩)
      have h4 := card_class_eq_of_cyclotomic_dvd hq (mem_levels.1 hi).2 hk'
        (Nat.mod_lt a.val (pow_pos hq.pos (i + 1))) (h3.trans (hmod i a).symm)
      have h5 : 0 < (A.filter fun x => x.val % q ^ (i + 1) = a.val % q ^ (i + 1)).card :=
        Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (h4 ▸ h5)
      exact Finset.mem_image.2 ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
    have h2 := Finset.card_nsmul_le_sum _ _ _ h1
    rw [smul_eq_mul, mul_comm] at h2
    refine h2.trans (Finset.card_eq_sum_card_fiberwise fun w hw => ?_).ge
    rw [← himg i]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hw))
  have hs : ∀ i, s (i + 1) = s i + if i + 1 ∈ levels q b A then 1 else 0 := fun i => by
    have h1 : (levels q b A).filter (· ≤ i + 1) =
        (levels q b A).filter (· ≤ i) ∪ (levels q b A).filter (· = i + 1) := by
      rw [← Finset.filter_or]
      exact Finset.filter_congr fun _ _ => Nat.le_succ_iff
    simp only [s]
    rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h2 h3 => by lia), Finset.filter_eq']
    split_ifs <;> simp
  have hind : ∀ i, q ^ s i + (if t + 1 ≤ i then 1 else 0) ≤ c i := fun i => by
    induction i with
    | zero =>
      have h1 : s 0 = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i hi => by
        have := (mem_levels.1 hi).1.1
        lia)
      rw [h1, ite_eq_right (Nat.not_succ_le_zero t)]
      exact Finset.card_pos.2 (hne.image _)
    | succ i ih =>
      rw [hs]
      by_cases hi : i + 1 ∈ levels q b A
      · have h1 : i ≠ t := fun h => ht (h ▸ hi)
        have h2 := Nat.mul_le_mul_left q ih
        have h3 := hlev i hi
        have h4 := hq.pos
        rw [ite_eq_left hi, pow_succ]
        rw [mul_add] at h2
        split_ifs at h2 ⊢ <;> lia
      · rw [ite_eq_right hi, add_zero]
        obtain rfl | h1 := eq_or_ne i t
        · simp at ih ⊢
          lia
        · have h2 := hle i
          split_ifs at ih ⊢ <;> lia
  have h1 := hind b
  rw [ite_eq_left htb, show s b = (levels q b A).card from
    congrArg Finset.card (Finset.filter_true_of_mem fun i hi => (mem_levels.1 hi).1.2)] at h1
  have h2 : c b ≤ A.card := Finset.card_image_le
  lia

/-- Then no `Φ_{p^j q^t}`, `t` not a level, divides the mask, for a prime `p` that does not divide the size. -/
theorem not_cyclotomic_dvd_of_not_mem_levels (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpA : ¬ p ∣ A.card)
    (hA : A.card ≤ q ^ (levels q b A).card) {j t : ℕ} (htb : t + 1 ≤ b) (ht : t + 1 ∉ levels q b A) :
    ¬ cyclotomic (p ^ (j + 1) * q ^ (t + 1)) ℤ ∣ setMaskPoly A := by
  classical
  intro h
  have hne : A.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h0 => hpA (by simp [h0])
  have hpq' : ¬ p ∣ q ^ (t + 1) := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hd))
  set S := q ^ (t + 1) * p ^ j with hS
  have hqS : q ^ (t + 1) ∣ S := dvd_mul_right _ _
  -- the classes modulo `S` have sizes that `p` divides
  have key : ∀ u < S, p ∣ (A.filter fun a => a.val % S = u).card := fun u hu => by
    obtain h0 | ⟨x, hx⟩ := (A.filter fun a => a.val % S = u).eq_empty_or_nonempty
    · simp [h0]
    obtain ⟨hxA, hxu⟩ := Finset.mem_filter.1 hx
    -- a class that agrees with it modulo `q ^ t p ^ j`, and is empty
    set v := (u + q ^ t * p ^ j) % S with hv
    have hdvd : q ^ t * p ^ j ∣ S := ⟨q, by rw [hS, pow_succ]; ring⟩
    have hSpos : 0 < S := Nat.mul_pos (pow_pos hq.pos _) (pow_pos hp.pos _)
    have huv : u % (q ^ t * p ^ j) = v % (q ^ t * p ^ j) := by
      rw [hv, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
    have h1 := card_class_modEq_pow (k := j) (T := {j + 1}) hp hpq' (pow_dvd_pow q (Nat.le_succ t)) (by simp)
      (fun i hi d hd hdt => by
        obtain rfl := Finset.mem_singleton.1 hi
        obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hq).1 hd
        obtain rfl : e = t + 1 := by
          by_contra hne'
          exact hdt (pow_dvd_pow q (by lia))
        exact h) hu (Nat.mod_lt _ hSpos) huv
    have h2 : (A.filter fun a => a.val % S = v) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun y hyA hyv => ?_
      have h3 : x.val % q ^ t = y.val % q ^ t := by
        have hqt : q ^ t ∣ q ^ t * p ^ j := dvd_mul_right _ _
        rw [← Nat.mod_mod_of_dvd x.val (hqt.trans hdvd), ← Nat.mod_mod_of_dvd y.val (hqt.trans hdvd), hxu, hyv,
          ← Nat.mod_mod_of_dvd u hqt, ← Nat.mod_mod_of_dvd v hqt, huv]
      have h4 := mod_pow_eq_of_not_mem_levels hq hA hne htb ht hxA hyA h3
      rw [← Nat.mod_mod_of_dvd x.val hqS, ← Nat.mod_mod_of_dvd y.val hqS, hxu, hyv, hv, Nat.mod_mod_of_dvd _ hqS] at h4
      have h5 : q ^ (t + 1) ∣ q ^ t * p ^ j :=
        (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' u (by simpa [Nat.ModEq] using h4.symm))
      rw [pow_succ] at h5
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1
        (hq.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos t) h5))).symm
    rw [h2, Finset.card_empty, Finset.card_singleton, pow_one] at h1
    exact (Nat.modEq_zero_iff_dvd).1 h1
  refine hpA ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => a.val % S) (t := Finset.range S) fun a _ =>
    Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hp.pos _))))]
  exact Finset.dvd_sum fun u hu => key u (Finset.mem_range.1 hu)

section Pair

variable {a : ℕ} [NeZero (q ^ b)] [NeZero (p ^ a * q ^ b)]

private theorem sum_modB_eq_zero (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {A L : Finset (ZMod (p ^ a * q ^ b))}
    (h : IsSpectralPair A L) (hpA : ¬ p ∣ A.card) {l l' : ZMod (p ^ a * q ^ b)} (hl : l ∈ L) (hl' : l' ∈ L)
    (hne : l ≠ l') : ∑ x ∈ A, stdAddChar (modB (p ^ a) (q ^ b) x * (modB (p ^ a) (q ^ b) l - modB (p ^ a) (q ^ b) l')) = 0 := by
  classical
  have hA : A.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h0 => hpA (by simp [h0])
  have hcop : (p ^ a).Coprime (q ^ b) := ((Nat.coprime_primes hp hq).2 hpq).pow a b
  -- the size is `q` to the number of levels
  have hpf : (p ^ a * q ^ b).primeFactors.card ≤ 2 := by
    refine (Finset.card_le_card (t := {p, q}) fun r hr => ?_).trans Finset.card_le_two
    have h1 := Nat.prime_of_mem_primeFactors hr
    obtain h2 | h2 := (Nat.Prime.dvd_mul h1).1 (Nat.dvd_of_mem_primeFactors hr)
    · simp [(Nat.prime_dvd_prime_iff_eq h1 hp).1 (h1.dvd_of_dvd_pow h2)]
    · simp [(Nat.prime_dvd_prime_iff_eq h1 hq).1 (h1.dvd_of_dvd_pow h2)]
  have hC : HasCommonComplements (p ^ a * q ^ b) := hasCommonComplements_of_card_primeFactors_le_two hpf
  have hlevels : A.card ≤ q ^ (levels q b A).card := by
    obtain ⟨C, hAC⟩ := (hC L).exists_isTiling hA h
    have h1 : A.card ∣ q ^ b := by
      refine Nat.Coprime.dvd_of_dvd_mul_left (k := A.card) (m := p ^ a) ?_ ⟨C.card, hAC.card_mul_card.symm⟩
      exact ((hp.coprime_iff_not_dvd.2 hpA).pow_left a).symm
    obtain ⟨v, -, hv⟩ := (Nat.dvd_prime_pow hq).1 h1
    rw [hv]
    refine Nat.pow_le_pow_right hq.pos (le_card_levels_of_satisfiesT1 hq (fun h2 => ?_)
      (hC.satisfiesT1_and_satisfiesT2 ((Finset.card_le_card (Finset.filter_subset _ _)).trans hpf) hA h).1 hv.symm.dvd)
    have h3 := Nat.Coprime.dvd_of_dvd_mul_left (((Nat.coprime_primes hq hp).2 hpq.symm).pow (b + 1) a) h2
    exact absurd ((Nat.pow_dvd_pow_iff_le_right hq.one_lt).1 h3) (by lia)
  -- the order of `l - l'`
  have hn0 : p ^ a * q ^ b ≠ 0 := NeZero.ne _
  have hΦ := cyclotomic_dvd_of_isSpectralPair h hl hl' hne
  have hord : p ^ a * q ^ b / Nat.gcd (l - l').val (p ^ a * q ^ b) = addOrderOf (l - l') := by
    rw [Nat.gcd_comm, ← ZMod.addOrderOf_coe _ hn0, ZMod.natCast_zmod_val]
  rw [hord] at hΦ
  have hdvd : addOrderOf (l - l') ∣ p ^ a * q ^ b := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  obtain ⟨x, y, hx, hy, hxy⟩ := (Nat.dvd_mul).1 hdvd
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hx
  obtain ⟨t, htb, rfl⟩ := (Nat.dvd_prime_pow hq).1 hy
  rw [← hxy] at hΦ
  have hval : ∀ m : ℕ, cyclotomic m ℤ ∣ setMaskPoly A → (cyclotomic m ℤ).eval 1 ∣ (A.card : ℤ) := fun m hm => by
    have h1 := eval_dvd (x := 1) hm
    simpa [setMaskPoly_def, eval_finsetSum] using h1
  -- `t` is a level
  obtain _ | t := t
  · exfalso
    rw [pow_zero, mul_one] at hΦ hxy
    obtain _ | j := j
    · rw [pow_zero] at hxy
      exact hne (sub_eq_zero.1 (AddMonoid.addOrderOf_eq_one_iff.1 hxy.symm))
    · have : Fact p.Prime := ⟨hp⟩
      have h1 := hval _ hΦ
      rw [eval_one_cyclotomic_prime_pow] at h1
      exact hpA (by exact_mod_cast h1)
  have hlev : cyclotomic (q ^ (t + 1)) ℤ ∣ setMaskPoly A := by
    obtain _ | j := j
    · rwa [pow_zero, one_mul] at hΦ
    by_contra h1
    exact not_cyclotomic_dvd_of_not_mem_levels hp hq hpq hpA hlevels htb (fun h2 => h1 (mem_levels.1 h2).2) hΦ
  -- the order of the difference modulo `q ^ b`
  set ξ := modB (p ^ a) (q ^ b) (l - l') with hξ
  have hξo : addOrderOf ξ = q ^ (t + 1) := by
    have h1 : addOrderOf ξ ∣ p ^ j * q ^ (t + 1) := hxy ▸ addOrderOf_map_dvd (modB (p ^ a) (q ^ b)).toAddMonoidHom (l - l')
    have h2 : addOrderOf ξ ∣ q ^ b := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    refine Nat.dvd_antisymm (Nat.Coprime.dvd_of_dvd_mul_left ?_ h1) ?_
    · exact Nat.Coprime.coprime_dvd_left h2 (((Nat.coprime_primes hq hp).2 hpq.symm).pow b j)
    · have h3 : addOrderOf (l - l') ∣ p ^ a * addOrderOf ξ := by
        refine addOrderOf_dvd_iff_nsmul_eq_zero.2 ((eq_iff_modP_modB hcop).2 ⟨?_, ?_⟩)
        · rw [map_nsmul, mul_nsmul', nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
        · rw [map_nsmul, ← hξ, mul_nsmul', addOrderOf_nsmul_eq_zero, nsmul_zero, map_zero]
      exact Nat.Coprime.dvd_of_dvd_mul_left (((Nat.coprime_primes hq hp).2 hpq.symm).pow (t + 1) a)
        ((Dvd.intro_left _ hxy).trans h3)
  have hprim : IsPrimitiveRoot (stdAddChar ξ : ℂ) (q ^ (t + 1)) := by
    rw [← hξo]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]
    · rw [← AddChar.map_nsmul_eq_pow] at hk
      exact addOrderOf_dvd_iff_nsmul_eq_zero.2 (injective_stdAddChar (hk.trans (AddChar.map_zero_eq_one _).symm))
  obtain ⟨Q, hQ⟩ := hlev
  have h1 : aeval (stdAddChar ξ : ℂ) (setMaskPoly A) = 0 := by
    rw [hQ, map_mul, aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, map_cyclotomic,
      (hprim.isRoot_cyclotomic (pow_pos hq.pos _)).eq_zero, zero_mul]
  rw [setMaskPoly_def, map_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_pow, aeval_X, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← map_sub, ← hξ]
  congr 2
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]

/-- **A prime that does not divide the size can be dropped, on `p ^ a q ^ b` pulses**, `p = 2` included: a spectral pair whose
size `p` does not divide is a spectral pair of the same size when it is read modulo `q ^ b`. -/
theorem isSpectralPair_image_modB_of_two_primes (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A L : Finset (ZMod (p ^ a * q ^ b))} (h : IsSpectralPair A L) (hpA : ¬ p ∣ A.card) :
    Set.InjOn (modB (p ^ a) (q ^ b)) A ∧ Set.InjOn (modB (p ^ a) (q ^ b)) L ∧
      IsSpectralPair (A.image (modB (p ^ a) (q ^ b))) (L.image (modB (p ^ a) (q ^ b))) := by
  classical
  have hinj : ∀ {X Y : Finset (ZMod (p ^ a * q ^ b))}, IsSpectralPair X Y → ¬ p ∣ X.card →
      Set.InjOn (modB (p ^ a) (q ^ b)) Y := fun {X Y} hXY hX l hl l' hl' he => by
    by_contra hne
    have h1 := sum_modB_eq_zero hp hq hpq hXY hX hl hl' hne
    rw [he, sub_self] at h1
    simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h1
    exact hX (h1 ▸ dvd_zero p)
  have h1 := hinj h.symm (h.card_eq ▸ hpA)
  have h2 := hinj h hpA
  refine ⟨h1, h2, isSpectralPair_iff.2 ⟨?_, fun y hy y' hy' hne => ?_⟩⟩
  · rw [Finset.card_image_of_injOn h1, Finset.card_image_of_injOn h2, h.card_eq]
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hy'
    rw [Finset.sum_image h1]
    exact sum_modB_eq_zero hp hq hpq h hpA hl hl' fun he => hne (he ▸ rfl)

end Pair

end TilingCanons
