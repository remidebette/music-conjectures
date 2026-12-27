module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePowerMulPrime

/-!
# Fuglede's conjecture on a pulse cycle of `p ^ k * q ^ 2` pulses

For two different primes `p` and `q`, a nonempty rhythm of a cycle of `p ^ k * q ^ 2` pulses tiles
it if and only if it is spectral (`TilingCanons.fugledeOnClock_prime_pow_mul_prime_sq`). The
cycles of 36, 72 and 144 pulses are cases with `p = 2` and `q = 3`.

**Source.** G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, *On the discrete Fuglede and Pompeiu
problems*, Analysis & PDE 13 (2020), arXiv:1807.02844v3:
Theorems 2.5 and 2.6 p. 5, proof in sections 4 (pp. 11-15) and 6 (pp. 17-21). The proof here follows
theirs. Where they write a mask polynomial with vanishing values as a sum of cosets with
nonnegative weights (Theorem 4.9 p. 14), the steps below use a *four-term relation* between the
counts in the classes modulo `D` (`classCount_four_terms`).

**The proof** of spectral gives tiling, by induction on `k`; `B` is a spectrum of `A` and `n` the
number of pulses, with `p ^ k` written `p ^ m`. As on `p ^ k * q` pulses
(`SpectralPrimePowerMulPrime.lean`), either the question reduces to a shorter cycle, or `Φ_n`
divides the mask of `A`, and `Φ_p` and `Φ_q` that of `B`. If `q ^ 2` divides `|A|`, then `A` tiles
by `SpectralCofactorClasses.lean`; this is so when `Φ_{q²}` divides the mask of `B`. There remain four
cases (`periodic_or_exists_isTiling`), according to which of `Φ_{p^m}` and `Φ_{p^m q}` divide the
mask of `A`.

1. Both: `A` is a union of classes modulo `n / p`, and the question reduces to a shorter cycle.
2. Neither: points of `B` that agree modulo `q` agree modulo `p`, which the sizes of the classes
   forbid (`not_class_le_class`).
3. Only `Φ_{p^m q}`: two points of `A` agree modulo `p ^ m` and not modulo `q`
   (`cyclotomic_dvd_of_fibre`), so `Φ_{q²}` divides the mask of `B`.
4. Only `Φ_{p^m}`: two points of `A` have a difference of order `p q²`
   (`cyclotomic_mul_dvd_of_fibre`), so `Φ_{p q²}` divides the mask of `B`. Then `q ^ 2` divides
   `|B|`, or points of `B` that agree modulo `q` agree modulo `q ^ 2` (`sq_dvd_card_or`). In the
   second case `A` with its translates by `0, p ^ m, …, (q - 1) p ^ m`, and `B` with its translates by
   the multiples of `n / q`, form a spectral pair `q` times larger, to which
   `SpectralCofactorClasses.lean` applies; a tiling by the larger set is one by `A`
   (`exists_isTiling_of_enlarged`).

Tiling gives spectral as for every cycle whose length has at most two prime factors
(`SpectralCanons.lean`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Counts

variable {n : ℕ} [NeZero n] {p q j : ℕ}

omit [NeZero n] in
private theorem castHom_castHom {d D : ℕ} (h : d ∣ D) (hD : D ∣ n) (x : ZMod n) :
    ZMod.castHom h (ZMod d) (ZMod.castHom hD (ZMod D) x) =
      ZMod.castHom (h.trans hD) (ZMod d) x :=
  DFunLike.congr_fun (Subsingleton.elim
    ((ZMod.castHom h (ZMod d)).comp (ZMod.castHom hD (ZMod D)))
    (ZMod.castHom (h.trans hD) (ZMod d))) x

/-- Equal modulo `a` and modulo `b`, coprime: equal modulo `a * b`. -/
private theorem eq_of_castHom_eq {a b : ℕ} [NeZero (a * b)] (hab : a.Coprime b) {x y : ZMod (a * b)}
    (ha : ZMod.castHom (dvd_mul_right a b) (ZMod a) x =
      ZMod.castHom (dvd_mul_right a b) (ZMod a) y)
    (hb : ZMod.castHom (dvd_mul_left b a) (ZMod b) x =
      ZMod.castHom (dvd_mul_left b a) (ZMod b) y) : x = y := by
  rw [← sub_eq_zero, ← ZMod.val_eq_zero]
  refine Nat.eq_zero_of_dvd_of_lt (hab.mul_dvd_of_dvd_of_dvd
    ((dvd_val_iff (dvd_mul_right a b) _).2 ?_) ((dvd_val_iff (dvd_mul_left b a) _).2 ?_))
    (x - y).val_lt
  · rw [map_sub, ha, sub_self]
  · rw [map_sub, hb, sub_self]

theorem classCount_congr {A : Finset (ZMod n)} {c d : ℕ} (hc : c ∣ n) (hd : d ∣ n) {x : ZMod c}
    {y : ZMod d} (h : ∀ a ∈ A, ZMod.castHom hc (ZMod c) a = x ↔ ZMod.castHom hd (ZMod d) a = y) :
    classCount A c x = classCount A d y := by
  unfold classCount
  congr 1
  refine Finset.filter_congr fun a ha => ?_
  have := h a ha
  rwa [← natCast_val_eq_castHom hc, ← natCast_val_eq_castHom hd] at this

/-- The four-term relation, with the two directions as natural numbers. -/
theorem classCount_four {D : ℕ} [NeZero D] {A : Finset (ZMod n)} (hpq : p ≠ q)
    (hfac : D.primeFactors = {p, q}) (hn : D ∣ n) (h : cyclotomic D ℤ ∣ setMaskPoly A)
    {u v : ℕ} (hu : D / p ∣ u) (hv : D / q ∣ v) (z : ZMod D) :
    (classCount A D z : ℤ) - classCount A D (z + (u : ZMod D)) =
      classCount A D (z + (v : ZMod D)) - classCount A D (z + (v : ZMod D) + (u : ZMod D)) := by
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hv
  have := classCount_four_terms hpq hfac hn h s t z
  rw [mul_comm (D / p) s, mul_comm (D / q) t, Nat.cast_mul, Nat.cast_mul]
  exact this

/-- A function on `ℤ/D' q` that does not change by steps of `D'` sums over a class modulo `D'` to
`q` times its value. -/
theorem sum_class_eq_mul {D D' : ℕ} [NeZero D] (hD : D = D' * q) (g : ZMod D → ℤ)
    (z₀ : ZMod D) (hg : ∀ t : ℕ, g (z₀ + ((D' * t : ℕ) : ZMod D)) = g z₀) (h : D' ∣ D) :
    ∑ z ∈ Finset.univ.filter (fun z : ZMod D => ZMod.castHom h (ZMod D') z =
      ZMod.castHom h (ZMod D') z₀), g z = q * g z₀ := by
  classical
  have hD0 : 0 < D' := Nat.pos_of_dvd_of_pos h (NeZero.pos D)
  have hconst : ∀ z ∈ Finset.univ.filter (fun z : ZMod D => ZMod.castHom h (ZMod D') z =
      ZMod.castHom h (ZMod D') z₀), g z = g z₀ := by
    intro z hz
    obtain ⟨t, ht⟩ := (dvd_val_iff h (z - z₀)).2 (by
      rw [map_sub, (Finset.mem_filter.1 hz).2, sub_self])
    rw [← hg t, ← ht, ZMod.natCast_zmod_val, add_sub_cancel]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← grid_eq_filter_castHom z₀ h,
    card_grid _ h, nsmul_eq_mul]
  congr 2
  rw [hD, Nat.mul_div_cancel_left _ hD0]

omit [NeZero n] in
theorem classCount_sub_eq_sum (A : Finset (ZMod n)) {D D' : ℕ} [NeZero D] (h : D' ∣ D) (w : ℕ)
    (x : ZMod D') : (classCount A D' x : ℤ) - classCount A D' (x + (w : ZMod D')) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod D => ZMod.castHom h (ZMod D') z = x),
        ((classCount A D z : ℤ) - classCount A D (z + (w : ZMod D))) := by
  classical
  rw [Finset.sum_sub_distrib, classCount_eq_sum A h, classCount_eq_sum A h]
  push_cast
  congr 1
  refine (Finset.sum_bij (fun z _ => z + (w : ZMod D)) ?_ ?_ ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [map_add, hz, map_natCast]
  · intro a _ b _ hab
    exact add_right_cancel hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨b - (w : ZMod D), ?_, by ring⟩
    rw [map_sub, hb, map_natCast, add_sub_cancel_right]
  · intro _ _; rfl

/-- If `Φ_D` divides the mask, a period of the counts modulo `D / q` is one modulo `D`. -/
theorem classCount_periodic_up {D D' : ℕ} [NeZero D] {A : Finset (ZMod n)} (hq : q.Prime)
    (hpq : p ≠ q) (hfac : D.primeFactors = {p, q}) (hn : D ∣ n)
    (h : cyclotomic D ℤ ∣ setMaskPoly A) (hD : D = D' * q) {w : ℕ} (hw : D / p ∣ w)
    (hper : ∀ x : ZMod D', classCount A D' (x + (w : ZMod D')) = classCount A D' x)
    (z : ZMod D) : classCount A D (z + (w : ZMod D)) = classCount A D z := by
  have hD' : D' ∣ D := ⟨q, hD⟩
  have hDq : D / q = D' := by rw [hD, Nat.mul_div_cancel _ hq.pos]
  have h1 := sum_class_eq_mul hD
    (fun z => (classCount A D z : ℤ) - classCount A D (z + (w : ZMod D))) z
    (fun t => (classCount_four hpq hfac hn h hw (hDq ▸ dvd_mul_right D' t) z).symm) hD'
  rw [← classCount_sub_eq_sum A hD', hper, sub_self, eq_comm, mul_eq_zero] at h1
  have := h1.resolve_left (Nat.cast_ne_zero.2 hq.ne_zero)
  lia

omit [NeZero n] in
/-- A period of the counts modulo `D` is one modulo a divisor of `D`. -/
theorem classCount_periodic_down {D D' : ℕ} [NeZero D] {A : Finset (ZMod n)} (h : D' ∣ D) {w : ℕ}
    (hper : ∀ x : ZMod D, classCount A D (x + (w : ZMod D)) = classCount A D x)
    (z : ZMod D') : classCount A D' (z + (w : ZMod D')) = classCount A D' z := by
  have h1 := classCount_sub_eq_sum A h w z
  rw [Finset.sum_eq_zero fun x _ => by rw [hper, sub_self]] at h1
  lia

/-- `Φ_{p^m}` divides the mask: the counts modulo `p ^ m` have period `p ^ m / p`. -/
theorem classCount_add_of_prime_pow {m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hn : p ^ m ∣ n)
    {A : Finset (ZMod n)} (h : cyclotomic (p ^ m) ℤ ∣ setMaskPoly A) {w : ℕ}
    (hw : p ^ m / p ∣ w) (z : ZMod (p ^ m)) :
    classCount A (p ^ m) (z + (w : ZMod (p ^ m))) = classCount A (p ^ m) z := by
  classical
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 : ∀ z : ZMod (p ^ m),
      classCount A (p ^ m) (z + ((p ^ m / p : ℕ) : ZMod (p ^ m))) = classCount A (p ^ m) z := by
    intro z
    have h1 := (isCuboidNull_iff_forall_canonicalStep _).1
      ((cyclotomic_dvd_setMaskPoly_iff_isCuboidNull hn A).1 h) z
    rw [cuboidEval_singleton_zero_cuboidWeight, Nat.primeFactors_prime_pow hm hp,
      show ({p} : Finset ℕ).powerset = {∅, {p}} from rfl, Finset.sum_pair (by simp)] at h1
    simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
      inducedWeight_setWeight, add_zero, pow_zero, pow_one, one_mul, neg_one_mul] at h1
    lia
  obtain ⟨t, rfl⟩ := hw
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [mul_add, mul_one, Nat.cast_add, ← add_assoc, h1, ih]

/-- If the counts modulo `p ^ j` do not change in the direction of `p`, then `Φ_{p^j}` divides the
mask. -/
theorem cyclotomic_dvd_of_classCount_eq (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hj : 1 ≤ j)
    (hn : p ^ j ∣ n) {A : Finset (ZMod n)}
    (h : ∀ x : ZMod (p ^ j),
      classCount A (p ^ j) (x + ((p ^ j * q / p : ℕ) : ZMod (p ^ j))) = classCount A (p ^ j) x) :
    cyclotomic (p ^ j) ℤ ∣ setMaskPoly A := by
  classical
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
  have e1 : p ^ (i + 1) * q / p = p ^ i * q := by
    rw [pow_succ, mul_right_comm, Nat.mul_div_cancel _ hp.pos]
  have e2 : p ^ (i + 1) / p = p ^ i := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [e1] at h
  have hs : ∀ (t : ℕ) (x : ZMod (p ^ (i + 1))),
      classCount A _ (x + (t : ZMod (p ^ (i + 1))) * ((p ^ i * q : ℕ) : ZMod (p ^ (i + 1)))) =
        classCount A _ x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro x
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t * q ≡ 1 [MOD p] := by
    obtain ⟨t, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.coprime_primes hq hp).2 hpq.symm)
      hp.one_lt
    exact ⟨t, by rw [Nat.ModEq, mul_comm, ht.2, Nat.mod_eq_of_lt hp.one_lt]⟩
  have hcast : (t : ZMod (p ^ (i + 1))) * ((p ^ i * q : ℕ) : ZMod (p ^ (i + 1))) =
      ((p ^ i : ℕ) : ZMod (p ^ (i + 1))) := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    have := Nat.ModEq.mul_left' (p ^ i) ht
    rwa [mul_one, ← pow_succ, show p ^ i * (t * q) = t * (p ^ i * q) by ring] at this
  refine (cyclotomic_dvd_setMaskPoly_iff_isCuboidNull hn A).2
    ((isCuboidNull_iff_forall_canonicalStep _).2 fun c => ?_)
  rw [cuboidEval_singleton_zero_cuboidWeight, Nat.primeFactors_prime_pow (by lia) hp,
    show ({p} : Finset ℕ).powerset = {∅, {p}} from rfl, Finset.sum_pair (by simp)]
  have := hs t c
  rw [hcast] at this
  simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
    inducedWeight_setWeight, add_zero, e2, this]
  ring

/-- If the counts modulo `D` have period `D / p`, then `Φ_D` divides the mask. -/
theorem cyclotomic_dvd_of_classCount_periodic {D : ℕ} [NeZero D] {A : Finset (ZMod n)}
    (hpq : p ≠ q) (hfac : D.primeFactors = {p, q}) (hn : D ∣ n)
    (h : ∀ z : ZMod D, classCount A D (z + ((D / p : ℕ) : ZMod D)) = classCount A D z) :
    cyclotomic D ℤ ∣ setMaskPoly A := by
  classical
  refine (cyclotomic_dvd_setMaskPoly_iff_isCuboidNull hn A).2
    ((isCuboidNull_iff_forall_canonicalStep _).2 fun c => ?_)
  rw [cuboidEval_singleton_zero_cuboidWeight, hfac, Finset.sum_powerset_insert (by simp [hpq]),
    show ({q} : Finset ℕ).powerset = {∅, {q}} from rfl, Finset.sum_pair (by simp),
    Finset.sum_pair (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.sum_insert (by simp)]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
    inducedWeight_setWeight, add_zero, Finset.card_pair hpq, Finset.sum_pair hpq]
  have h1 := h c
  have h2 := h (c + ((D / q : ℕ) : ZMod D))
  rw [show c + ((D / q : ℕ) : ZMod D) + ((D / p : ℕ) : ZMod D) =
    c + (((D / p : ℕ) : ZMod D) + ((D / q : ℕ) : ZMod D)) by ring] at h2
  rw [h1, h2]
  ring

end Counts

section Orders

variable {n : ℕ} [NeZero n] {p q m : ℕ} {A B : Finset (ZMod n)}

theorem gcd_prime_pow {x i : ℕ} (hp : p.Prime) (hi : i ≤ m) (h1 : p ^ i ∣ x)
    (h2 : i < m → ¬ p ^ (i + 1) ∣ x) : Nat.gcd x (p ^ m) = p ^ i := by
  obtain ⟨j, hj, hg⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right x (p ^ m))
  have hij : i ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
    (hg ▸ Nat.dvd_gcd h1 (pow_dvd_pow p hi))
  rcases hij.eq_or_lt with rfl | hlt
  · exact hg
  · exact absurd ((pow_dvd_pow p hlt).trans (hg ▸ Nat.gcd_dvd_left _ _)) (h2 (by lia))

/-- Two points of `B` whose difference is divisible by `p ^ i` and `q ^ j`, and by no higher powers:
`Φ` at the order of the difference divides the mask of `A`. -/
theorem cyclotomic_dvd_of_sub (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p ^ m * q ^ 2) (hAB : ZMod.IsSpectralPair A B) {b b' : ZMod n} (hb : b ∈ B)
    (hb' : b' ∈ B) (hne : b ≠ b') {i j d : ℕ} (hi : i ≤ m) (hj : j ≤ 2)
    (hi1 : p ^ i ∣ (b - b').val) (hi2 : i < m → ¬ p ^ (i + 1) ∣ (b - b').val)
    (hj1 : q ^ j ∣ (b - b').val) (hj2 : j < 2 → ¬ q ^ (j + 1) ∣ (b - b').val)
    (hd : p ^ m * q ^ 2 = p ^ i * q ^ j * d) : cyclotomic d ℤ ∣ setMaskPoly A := by
  have h1 := cyclotomic_dvd_of_isSpectralPair hAB hb hb' hne
  have hg : Nat.gcd (b - b').val n = p ^ i * q ^ j := by
    have hcop : (p ^ m).Coprime (q ^ 2) := ((Nat.coprime_primes hp hq).2 hpq).pow m 2
    calc Nat.gcd (b - b').val n = Nat.gcd (b - b').val (p ^ m * q ^ 2) :=
          congrArg (Nat.gcd (b - b').val) hn
      _ = _ := by rw [hcop.gcd_mul, gcd_prime_pow hp hi hi1 hi2, gcd_prime_pow hq hj hj1 hj2]
  have hquot : n / (p ^ i * q ^ j) = d := by
    rw [hn, hd, Nat.mul_div_cancel_left _ (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))]
  rwa [hg, hquot] at h1

/-- `Φ_p` divides the mask: the classes modulo `p` have the same size. -/
theorem mul_classCount_prime (hp : p.Prime) (hn : p ∣ n)
    (h : cyclotomic p ℤ ∣ setMaskPoly A) (x : ZMod n) :
    p * classCount A p (ZMod.castHom hn (ZMod p) x) = A.card := by
  have h1 := (cyclotomic_prime_pow_dvd_setMaskPoly_iff hp le_rfl (by rwa [pow_one]) A).1
    (by rwa [pow_one]) x
  rw [Nat.sub_self, plane_zero, Finset.inter_univ, plane_def, pow_one, card_inter_grid A hn,
    natCast_val_eq_castHom hn] at h1
  exact h1

/-- The classes modulo `q` cannot all be inside classes modulo `p`. -/
theorem not_class_le_class (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n)
    (hqn : q ∣ n) (hB : B.Nonempty) (h1 : cyclotomic p ℤ ∣ setMaskPoly B)
    (h2 : cyclotomic q ℤ ∣ setMaskPoly B)
    (h : ∀ b ∈ B, ∀ b' ∈ B, q ∣ (b - b').val → p ∣ (b - b').val) : False := by
  classical
  obtain ⟨b, hb⟩ := hB
  set ρp := ZMod.castHom hpn (ZMod p)
  set ρq := ZMod.castHom hqn (ZMod q)
  set T := B.filter fun a => ρp a = ρp b with hT
  have hTcard : T.card = classCount B p (ρp b) := by
    rw [hT, classCount]
    congr 1
    refine Finset.filter_congr fun a _ => ?_
    rw [natCast_val_eq_castHom hpn]
  have hfib : ∀ y ∈ T.image ρq, q * (T.filter fun a => ρq a = y).card = B.card := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hcB, hcb⟩ := Finset.mem_filter.1 hc
    rw [← mul_classCount_prime hq hqn h2 c, classCount]
    congr 2
    ext a
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, natCast_val_eq_castHom hqn]
    refine ⟨fun ha => ⟨ha.1.1, ha.2⟩, fun ha => ⟨⟨ha.1, ?_⟩, ha.2⟩⟩
    have h3 := (dvd_val_iff hpn _).1 (h a ha.1 c hcB ((dvd_val_iff hqn _).2 (by
      rw [map_sub, sub_eq_zero]; exact ha.2)))
    rw [map_sub, sub_eq_zero] at h3
    exact h3.trans hcb
  have h3 : q * T.card = (T.image ρq).card * B.card := by
    rw [Finset.card_eq_sum_card_image ρq T, Finset.mul_sum, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul]
  rw [← mul_classCount_prime hp hpn h1 b, ← hTcard, ← mul_assoc] at h3
  have h4 : 0 < T.card := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩⟩
  have h5 := Nat.eq_of_mul_eq_mul_right h4 h3
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 ⟨_, h5.trans (mul_comm _ _)⟩)

end Orders

section Divisibility

variable {n : ℕ} [NeZero n] {d : ℕ}

theorem dvd_val_natCast (hd : d ∣ n) (c : ℕ) : d ∣ ((c : ℕ) : ZMod n).val ↔ d ∣ c := by
  rw [dvd_val_iff hd, map_natCast, ZMod.natCast_eq_zero_iff]

theorem dvd_val_sub (hd : d ∣ n) (x y : ZMod n) :
    d ∣ (x - y).val ↔ ZMod.castHom hd (ZMod d) x = ZMod.castHom hd (ZMod d) y := by
  rw [dvd_val_iff hd, map_sub, sub_eq_zero]

/-- Two points over `z` and `z + w`: divisors of `D` divide their difference when they
divide `w`. -/
theorem dvd_val_sub_of_castHom {D : ℕ} (hd : d ∣ D) (hD : D ∣ n) {a a' : ZMod n} {z : ZMod D}
    {w : ℕ} (ha : ZMod.castHom hD (ZMod D) a = z)
    (ha' : ZMod.castHom hD (ZMod D) a' = z + (w : ZMod D)) : d ∣ (a' - a).val ↔ d ∣ w := by
  rw [dvd_val_iff (hd.trans hD), ← castHom_castHom hd hD, map_sub, ha', ha, add_sub_cancel_left,
    map_natCast, ZMod.natCast_eq_zero_iff]

theorem mem_of_classCount_periodic {A : Finset (ZMod n)} {M : ℕ} (hM : M ∣ n)
    (h : ∀ z : ZMod n, classCount A n (z + (M : ZMod n)) = classCount A n z) :
    ∀ a ∈ A, ∀ x : ZMod n, x.val % M = a.val % M → x ∈ A := by
  intro a ha x hx
  obtain ⟨t, ht⟩ := (dvd_val_sub_iff hM x a).2 hx
  have hxa : x = a + ((M * t : ℕ) : ZMod n) := by
    rw [← ht, ZMod.natCast_zmod_val]; ring
  have hs : ∀ t : ℕ, classCount A n (a + ((M * t : ℕ) : ZMod n)) = classCount A n a := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [mul_add, mul_one, Nat.cast_add, ← add_assoc, h, ih]
  have := hs t
  rw [← hxa, classCount_self, classCount_self, ite_eq_left ha] at this
  by_contra hxA
  simp [hxA] at this

end Divisibility

section Sums

variable {n : ℕ} {A B E F : Finset (ZMod n)}

/-- If the direct sum `A + E` tiles, so does `A`. -/
theorem exists_isTiling_of_add
    (hinj : Set.InjOn (fun x : ZMod n × ZMod n => x.1 + x.2) (A ×ˢ E : Finset _))
    {C : Finset (ZMod n)} (h : IsTiling ((A ×ˢ E).image fun x => x.1 + x.2) C) :
    ∃ C', IsTiling A C' := by
  classical
  refine ⟨(E ×ˢ C).image fun x => x.1 + x.2, ?_⟩
  rw [isTiling_iff_existsUnique] at h ⊢
  intro x
  obtain ⟨⟨u, c⟩, ⟨hm, hs⟩, huniq⟩ := h x
  obtain ⟨hu, hc⟩ := Finset.mem_product.1 hm
  obtain ⟨⟨a, e⟩, hae, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨ha, he⟩ := Finset.mem_product.1 hae
  refine ⟨(a, e + c), ⟨Finset.mem_product.2 ⟨ha, Finset.mem_image.2
    ⟨(e, c), Finset.mem_product.2 ⟨he, hc⟩, rfl⟩⟩, by rw [← hs]; simp only; ring⟩, ?_⟩
  rintro ⟨a', y⟩ ⟨hm', hs'⟩
  obtain ⟨ha', hy⟩ := Finset.mem_product.1 hm'
  obtain ⟨⟨e', c'⟩, hec, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨he', hc'⟩ := Finset.mem_product.1 hec
  have hmem' : (a', e') ∈ A ×ˢ E := Finset.mem_product.2 ⟨ha', he'⟩
  have h1 := huniq (a' + e', c') ⟨Finset.mem_product.2 ⟨Finset.mem_image.2
    ⟨(a', e'), hmem', rfl⟩, hc'⟩, by rw [← hs']; simp only; ring⟩
  have h2 : a' + e' = a + e := congrArg Prod.fst h1
  have h3 : c' = c := congrArg Prod.snd h1
  have h4 : (a', e') = (a, e) := hinj (Finset.mem_coe.2 hmem') (Finset.mem_coe.2 hae) h2
  rw [Prod.mk.injEq] at h4
  rw [h4.1, h4.2, h3]

/-- Direct sums `A + E` and `B + F` form a spectral pair when every nonzero difference of `B + F`
is orthogonal to `A` or to `E`. -/
theorem isSpectralPair_add [NeZero n]
    (hA : Set.InjOn (fun x : ZMod n × ZMod n => x.1 + x.2) (A ×ˢ E : Finset _))
    (hB : Set.InjOn (fun x : ZMod n × ZMod n => x.1 + x.2) (B ×ˢ F : Finset _))
    (hAB : A.card = B.card) (hEF : E.card = F.card)
    (h : ∀ b ∈ B, ∀ f ∈ F, ∀ b' ∈ B, ∀ f' ∈ F, (b, f) ≠ (b', f') →
      ∑ a ∈ A, stdAddChar (a * ((b + f) - (b' + f'))) = 0 ∨
        ∑ e ∈ E, stdAddChar (e * ((b + f) - (b' + f'))) = 0) :
    ZMod.IsSpectralPair ((A ×ˢ E).image fun x => x.1 + x.2)
      ((B ×ˢ F).image fun x => x.1 + x.2) := by
  classical
  refine isSpectralPair_iff.2 ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hA, Finset.card_image_of_injOn hB, Finset.card_product,
      Finset.card_product, hAB, hEF]
  · intro l₁ h₁ l₂ h₂ hne
    obtain ⟨⟨b, f⟩, hbf, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨⟨b', f'⟩, hbf', rfl⟩ := Finset.mem_image.1 h₂
    obtain ⟨hb, hf⟩ := Finset.mem_product.1 hbf
    obtain ⟨hb', hf'⟩ := Finset.mem_product.1 hbf'
    have h1 := h b hb f hf b' hb' f' hf' fun he => hne (by rw [he])
    rw [Finset.sum_image hA, Finset.sum_product]
    simp only [add_mul, AddChar.map_add_eq_mul]
    rw [← Finset.sum_mul_sum]
    exact mul_eq_zero.2 h1

/-- The character sum over `0, u, …, (q - 1) u` vanishes at `x` when `q u x = 0` and
`u x ≠ 0`. -/
theorem sum_range_stdAddChar_eq_zero [NeZero n] {q u : ℕ} {x : ZMod n} (h0 : (u : ZMod n) * x ≠ 0)
    (h1 : (q : ZMod n) * ((u : ZMod n) * x) = 0) :
    ∑ k ∈ Finset.range q, stdAddChar (((k * u : ℕ) : ZMod n) * x) = 0 := by
  have h2 : ∀ k : ℕ, stdAddChar (((k * u : ℕ) : ZMod n) * x) =
      stdAddChar ((u : ZMod n) * x) ^ k := fun k => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  simp only [h2]
  have h3 : stdAddChar ((u : ZMod n) * x) ≠ (1 : ℂ) := fun h =>
    h0 (injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
  have h4 := geom_sum_mul (stdAddChar ((u : ZMod n) * x)) q
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, h1, AddChar.map_zero_eq_one, sub_self] at h4
  exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h3)

theorem injOn_add_image {q : ℕ} {g : ℕ → ZMod n}
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ k < q, ∀ k' < q, a + g k = a' + g k' → a = a' ∧ k = k') :
    Set.InjOn (fun x : ZMod n × ZMod n => x.1 + x.2)
      (A ×ˢ (Finset.range q).image g : Finset _) := by
  intro x hx y hy hs
  obtain ⟨ha, hu⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
  obtain ⟨ha', hu'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hy)
  obtain ⟨k, hk, hkx⟩ := Finset.mem_image.1 hu
  obtain ⟨k', hk', hky⟩ := Finset.mem_image.1 hu'
  have hs' : x.1 + g k = y.1 + g k' := by rw [hkx, hky]; exact hs
  obtain ⟨h1, h2⟩ := h x.1 ha y.1 ha' k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') hs'
  exact Prod.ext h1 (by rw [← hkx, ← hky, h2])

/-- To see that `A` tiles, enlarge a spectral pair `(A, B)` by `q` translates on each side. -/
theorem exists_isTiling_of_enlarge [NeZero n] {q : ℕ} (hq : 0 < q) {e f : ℕ → ZMod n}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAe : ∀ a ∈ A, ∀ a' ∈ A, ∀ k < q, ∀ k' < q, a + e k = a' + e k' → a = a' ∧ k = k')
    (hBf : ∀ b ∈ B, ∀ b' ∈ B, ∀ k < q, ∀ k' < q, b + f k = b' + f k' → b = b' ∧ k = k')
    (hAB : A.card = B.card)
    (horth : ∀ b ∈ B, ∀ k < q, ∀ b' ∈ B, ∀ k' < q, (b ≠ b' ∨ k ≠ k') →
      ∑ a ∈ A, stdAddChar (a * ((b + f k) - (b' + f k'))) = 0 ∨
        ∑ j ∈ Finset.range q, stdAddChar (e j * ((b + f k) - (b' + f k'))) = 0)
    (T : ∀ X Y : Finset (ZMod n), X.Nonempty → ZMod.IsSpectralPair X Y → X.card = q * A.card →
      ∃ C, IsTiling X C) : ∃ C, IsTiling A C := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have heO : Set.InjOn e (Finset.range q) := fun k hk k' hk' hkk =>
    (hAe a₀ ha₀ a₀ ha₀ k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') (by rw [hkk])).2
  have hfO : Set.InjOn f (Finset.range q) := fun k hk k' hk' hkk =>
    (hBf b₀ hb₀ b₀ hb₀ k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') (by rw [hkk])).2
  have hEcard : ((Finset.range q).image e).card = q := by
    rw [Finset.card_image_of_injOn heO, Finset.card_range]
  have hFcard : ((Finset.range q).image f).card = q := by
    rw [Finset.card_image_of_injOn hfO, Finset.card_range]
  have hpair := isSpectralPair_add (injOn_add_image hAe) (injOn_add_image hBf) hAB
    (hEcard.trans hFcard.symm)
    (by
      intro b hb u hu b' hb' u' hu' hne
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hu'
      rw [Finset.sum_image heO]
      refine horth b hb k (Finset.mem_range.1 hk) b' hb' k' (Finset.mem_range.1 hk') ?_
      by_contra hcon
      push Not at hcon
      exact hne (by rw [hcon.1, hcon.2]))
  have hne : (A ×ˢ (Finset.range q).image e).Nonempty :=
    Finset.Nonempty.product ⟨a₀, ha₀⟩ ((Finset.nonempty_range_iff.2 hq.ne').image e)
  have hcard : ((A ×ˢ (Finset.range q).image e).image fun x => x.1 + x.2).card = q * A.card := by
    rw [Finset.card_image_of_injOn (injOn_add_image hAe), Finset.card_product, hEcard, mul_comm]
  obtain ⟨C, hC⟩ := T _ _ (hne.image _) hpair hcard
  exact exists_isTiling_of_add (injOn_add_image hAe) hC

end Sums

section Cases

variable {n : ℕ} [NeZero n] {p q m : ℕ} {A B : Finset (ZMod n)}

theorem primeFactors_pow_mul (hp : p.Prime) (hq : q.Prime) (hm : m ≠ 0) :
    (p ^ m * q).primeFactors = {p, q} := by
  simpa using primeFactors_pow_mul_pow hp hq hm one_ne_zero

omit [NeZero n] in
theorem not_dvd_prime_pow (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : ¬ q ∣ p ^ m :=
  fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm

/-- If points of `A` that agree modulo `p ^ m` agree modulo `q`, then `Φ_{p^m q}` in the mask
gives `Φ_{p^m}`. -/
theorem cyclotomic_dvd_of_fibre (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hm : m ≠ 0)
    (hn : p ^ m * q ∣ n) (h : cyclotomic (p ^ m * q) ℤ ∣ setMaskPoly A)
    (H : ∀ a ∈ A, ∀ a' ∈ A, p ^ m ∣ (a - a').val → q ∣ (a - a').val) :
    cyclotomic (p ^ m) ℤ ∣ setMaskPoly A := by
  have : NeZero (p ^ m * q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  have hfac := primeFactors_pow_mul hp hq hm
  have key : ∀ z : ZMod (p ^ m * q), classCount A (p ^ m * q) z = 0 ∨
      classCount A (p ^ m * q) (z + ((p ^ m : ℕ) : ZMod (p ^ m * q))) = 0 := by
    intro z
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨a, ha, haz⟩ := (classCount_pos_iff hn z).1 (Nat.pos_of_ne_zero hcon.1)
    obtain ⟨a', ha', haz'⟩ := (classCount_pos_iff hn _).1 (Nat.pos_of_ne_zero hcon.2)
    have h1 := H a' ha' a ha
      ((dvd_val_sub_of_castHom (dvd_mul_right _ _) hn haz haz').2 dvd_rfl)
    exact not_dvd_prime_pow hp hq hpq
      ((dvd_val_sub_of_castHom (dvd_mul_left _ _) hn haz haz').1 h1)
  have hv : p ^ m * q / q ∣ p ^ m := by rw [Nat.mul_div_cancel _ hq.pos]
  have hper : ∀ z : ZMod (p ^ m * q),
      classCount A (p ^ m * q) (z + ((p ^ m * q / p : ℕ) : ZMod (p ^ m * q))) =
        classCount A (p ^ m * q) z := by
    intro z
    have h1 := key z
    have h2 := key (z + ((p ^ m * q / p : ℕ) : ZMod (p ^ m * q)))
    have h3 := classCount_four hpq hfac hn h dvd_rfl hv z
    rw [add_right_comm] at h2
    lia
  exact cyclotomic_dvd_of_classCount_eq hp hq hpq (Nat.pos_of_ne_zero hm)
    ((dvd_mul_right _ _).trans hn) (classCount_periodic_down (dvd_mul_right _ _) hper)

/-- If points of `A` that agree modulo `p ^ (m - 1)` and not modulo `p ^ m` agree modulo `q`, then
`Φ_{p^m}` in the mask gives `Φ_{p^m q}`. -/
theorem cyclotomic_mul_dvd_of_fibre (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : p ^ (m + 1) * q ∣ n) (h : cyclotomic (p ^ (m + 1)) ℤ ∣ setMaskPoly A)
    (H : ∀ a ∈ A, ∀ a' ∈ A, p ^ m ∣ (a - a').val → ¬ p ^ (m + 1) ∣ (a - a').val →
      q ∣ (a - a').val) : cyclotomic (p ^ (m + 1) * q) ℤ ∣ setMaskPoly A := by
  have : NeZero (p ^ (m + 1) * q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  have hP : p ^ (m + 1) ∣ p ^ (m + 1) * q := dvd_mul_right _ _
  have hQ : q ∣ p ^ (m + 1) * q := dvd_mul_left _ _
  have hw : p ^ (m + 1) * q / p = p ^ m * q := by
    rw [pow_succ, mul_right_comm, Nat.mul_div_cancel _ hp.pos]
  refine cyclotomic_dvd_of_classCount_periodic hpq
    (primeFactors_pow_mul hp hq (Nat.succ_ne_zero m)) hn fun z => ?_
  rw [hw]
  set c := classCount A (p ^ (m + 1) * q)
  set x := ZMod.castHom hP (ZMod (p ^ (m + 1))) z with hx
  have h1 : classCount A (p ^ (m + 1)) (x + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1)))) =
      classCount A (p ^ (m + 1)) x := by
    refine classCount_add_of_prime_pow hp (Nat.succ_ne_zero m) (hP.trans hn) h ?_ x
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    exact dvd_mul_right _ _
  -- points over `x` and over `x + p ^ m * q` agree modulo `q`
  have h2 : ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom (hP.trans hn) (ZMod (p ^ (m + 1))) a = x →
      ZMod.castHom (hP.trans hn) (ZMod (p ^ (m + 1))) a' =
        x + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1))) →
      ZMod.castHom (hQ.trans hn) (ZMod q) a' = ZMod.castHom (hQ.trans hn) (ZMod q) a := by
    intro a ha a' ha' hax hax'
    refine (dvd_val_sub (hQ.trans hn) a' a).1 (H a' ha' a ha ?_ ?_)
    · exact (dvd_val_sub_of_castHom (pow_dvd_pow p (Nat.le_succ m)) (hP.trans hn) hax hax').2
        (dvd_mul_right _ _)
    · rw [dvd_val_sub_of_castHom dvd_rfl (hP.trans hn) hax hax', pow_succ]
      intro hd
      exact not_dvd_prime_pow (m := 1) hq hp hpq.symm
        (by rw [pow_one]; exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos m) hd)
  have hzw : ZMod.castHom hP (ZMod (p ^ (m + 1)))
      (z + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1) * q))) =
        x + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1))) := by rw [map_add, map_natCast]
  have hzq : ZMod.castHom hQ (ZMod q) (z + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1) * q))) =
      ZMod.castHom hQ (ZMod q) z := by
    rw [map_add, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left q (p ^ m)), add_zero]
  -- a point is over `y` when it is so modulo `p ^ (m + 1)` and modulo `q`
  have hover : ∀ (a : ZMod n) (y : ZMod (p ^ (m + 1) * q)),
      ZMod.castHom hn (ZMod (p ^ (m + 1) * q)) a = y ↔
        ZMod.castHom (hP.trans hn) (ZMod (p ^ (m + 1))) a =
            ZMod.castHom hP (ZMod (p ^ (m + 1))) y ∧
          ZMod.castHom (hQ.trans hn) (ZMod q) a = ZMod.castHom hQ (ZMod q) y := by
    intro a y
    constructor
    · rintro rfl
      exact ⟨(castHom_castHom hP hn a).symm, (castHom_castHom hQ hn a).symm⟩
    · rintro ⟨h3, h4⟩
      refine eq_of_castHom_eq (((Nat.coprime_primes hp hq).2 hpq).pow_left _) ?_ ?_
      · rw [castHom_castHom hP hn, h3]
      · rw [castHom_castHom hQ hn, h4]
  by_cases hz : ∃ a ∈ A, ∃ a' ∈ A, ZMod.castHom (hP.trans hn) (ZMod (p ^ (m + 1))) a = x ∧
      ZMod.castHom (hP.trans hn) (ZMod (p ^ (m + 1))) a' =
        x + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1)))
  · obtain ⟨a, ha, a', ha', hax, hax'⟩ := hz
    by_cases hr : ZMod.castHom (hQ.trans hn) (ZMod q) a = ZMod.castHom hQ (ZMod q) z
    · -- all the points are over `z` and `z + p ^ m * q`
      have e1 : c z = classCount A (p ^ (m + 1)) x := by
        refine classCount_congr hn (hP.trans hn) fun b hb => ?_
        rw [hover, ← hx]
        exact ⟨fun h3 => h3.1, fun h3 => ⟨h3, by
          rw [← hr, ← h2 b hb a' ha' h3 hax', h2 a ha a' ha' hax hax']⟩⟩
      have e2 : c (z + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1) * q))) =
          classCount A (p ^ (m + 1)) (x + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1)))) := by
        refine classCount_congr hn (hP.trans hn) fun b hb => ?_
        rw [hover, hzw, hzq]
        exact ⟨fun h3 => h3.1, fun h3 => ⟨h3, by rw [h2 a ha b hb hax h3, hr]⟩⟩
      rw [e1, e2, h1]
    · -- none is
      have e1 : c z = 0 := by
        by_contra h0
        obtain ⟨b, hb, hbz⟩ := (classCount_pos_iff hn z).1 (Nat.pos_of_ne_zero h0)
        obtain ⟨h3, h4⟩ := (hover b z).1 hbz
        exact hr (by rw [← h4, ← h2 b hb a' ha' h3 hax', h2 a ha a' ha' hax hax'])
      have e2 : c (z + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1) * q))) = 0 := by
        by_contra h0
        obtain ⟨b, hb, hbz⟩ := (classCount_pos_iff hn _).1 (Nat.pos_of_ne_zero h0)
        obtain ⟨h3, h4⟩ := (hover b _).1 hbz
        rw [hzw] at h3
        rw [hzq] at h4
        exact hr (by rw [← h4, h2 a ha b hb hax h3])
      rw [e1, e2]
  · -- both fibres are empty
    have hempty : classCount A (p ^ (m + 1)) x = 0 := by
      by_contra h0
      obtain ⟨a, ha, hax⟩ := (classCount_pos_iff (hP.trans hn) x).1 (Nat.pos_of_ne_zero h0)
      obtain ⟨a', ha', hax'⟩ := (classCount_pos_iff (hP.trans hn) _).1
        (Nat.pos_of_ne_zero (h1 ▸ h0))
      exact hz ⟨a, ha, a', ha', hax, hax'⟩
    have e1 : c z = 0 := by
      by_contra h0
      obtain ⟨b, hb, hbz⟩ := (classCount_pos_iff hn z).1 (Nat.pos_of_ne_zero h0)
      exact ((classCount_pos_iff (hP.trans hn) x).2 ⟨b, hb, ((hover b z).1 hbz).1⟩).ne' hempty
    have e2 : c (z + ((p ^ m * q : ℕ) : ZMod (p ^ (m + 1) * q))) = 0 := by
      by_contra h0
      obtain ⟨b, hb, hbz⟩ := (classCount_pos_iff hn _).1 (Nat.pos_of_ne_zero h0)
      exact ((classCount_pos_iff (hP.trans hn) _).2
        ⟨b, hb, ((hover b _).1 hbz).1.trans hzw⟩).ne' (h1.trans hempty)
    rw [e1, e2]

/-- `Φ_q` and `Φ_{q²}` divide the mask: `q ^ 2` divides the size. -/
theorem sq_dvd_card (hq : q.Prime) (hn : q ^ 2 ∣ n) (h1 : cyclotomic q ℤ ∣ setMaskPoly B)
    (h2 : cyclotomic (q ^ 2) ℤ ∣ setMaskPoly B) : q ^ 2 ∣ B.card := by
  classical
  have hne : q ≠ q ^ 2 := by
    have := hq.one_lt
    nlinarith
  have hsub : ({q, q ^ 2} : Finset ℕ) ⊆ primePowCyclotomicDivisors B := by
    intro s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact mem_primePowCyclotomicDivisors_iff.2
        ⟨(dvd_pow_self _ two_ne_zero).trans hn, hq.isPrimePow, h1⟩
    · exact mem_primePowCyclotomicDivisors_iff.2 ⟨hn, hq.isPrimePow.pow two_ne_zero, h2⟩
  have h3 := (Finset.prod_dvd_prod_of_subset _ _ Nat.minFac hsub).trans (prod_minFac_dvd_card B)
  rwa [Finset.prod_pair hne, hq.minFac_eq, hq.pow_minFac two_ne_zero, ← sq] at h3

theorem exists_isTiling_of_sq_dvd_card (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p ^ m * q ^ 2) (hA : A.Nonempty) (hAB : ZMod.IsSpectralPair A B)
    (hqA : q ^ 2 ∣ A.card) : ∃ C, IsTiling A C := by
  subst hn
  exact exists_isTiling_of_pow_dvd_card hp hq hpq hA hAB hqA

/-- In the last case, points of the spectrum that agree modulo `q` agree modulo `q ^ 2`, or `q ^ 2`
divides the size of the spectrum. -/
theorem sq_dvd_card_or (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : p * q ^ 2 ∣ n)
    (hBq : cyclotomic q ℤ ∣ setMaskPoly B) (h : cyclotomic (p * q ^ 2) ℤ ∣ setMaskPoly B)
    (H : ∀ b ∈ B, ∀ b' ∈ B, q ∣ (b - b').val → ¬ p ∣ (b - b').val → q ^ 2 ∣ (b - b').val) :
    q ^ 2 ∣ B.card ∨ ∀ b ∈ B, ∀ b' ∈ B, q ∣ (b - b').val → q ^ 2 ∣ (b - b').val := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hK, b₁, hb₁, b₂, hb₂, hq1, hq2⟩ := hcon
  refine hK ?_
  have : NeZero (p * q ^ 2) := ⟨mul_ne_zero hp.ne_zero (pow_ne_zero _ hq.ne_zero)⟩
  have hfac : (p * q ^ 2).primeFactors = {p, q} := by
    simpa using primeFactors_pow_mul_pow hp hq one_ne_zero two_ne_zero
  have hD : p * q ^ 2 = p * q * q := by ring
  have hpD : p ∣ p * q ^ 2 := dvd_mul_right _ _
  have hq2D : q ^ 2 ∣ p * q ^ 2 := dvd_mul_left _ _
  have hqD : q ∣ p * q ^ 2 := (dvd_pow_self q two_ne_zero).trans hq2D
  have hpqD : p * q ∣ p * q ^ 2 := ⟨q, hD⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  -- the class of `b₁` modulo `q` lies in one class modulo `p`
  have hline : ∀ b ∈ B, q ∣ (b - b₁).val → p ∣ (b - b₁).val := by
    intro b hb hbq
    by_contra hbp
    have h1 := H b hb b₁ hb₁ hbq hbp
    have hb12 : p ∣ (b₁ - b₂).val := by
      by_contra h2
      exact hq2 (H b₁ hb₁ b₂ hb₂ hq1 h2)
    rw [dvd_val_sub (hqD.trans hn)] at hbq hq1
    rw [dvd_val_sub (hpD.trans hn)] at hbp hb12
    have h2 := H b hb b₂ hb₂ ((dvd_val_sub (hqD.trans hn) _ _).2 (hbq.trans hq1))
      (fun h3 => hbp (((dvd_val_sub (hpD.trans hn) _ _).1 h3).trans hb12.symm))
    rw [dvd_val_sub (hq2D.trans hn)] at h1 h2 hq2
    exact hq2 (h1.symm.trans h2)
  set ρ := ZMod.castHom hn (ZMod (p * q ^ 2)) with hρ
  -- the counts do not change by steps of `p * q` from `b₁`
  have hconst : ∀ t : ℕ, (classCount B (p * q ^ 2)
      (ρ b₁ + ((p * q * t : ℕ) : ZMod (p * q ^ 2))) : ℤ) = classCount B (p * q ^ 2) (ρ b₁) := by
    intro t
    have hzero : ∀ w : ℕ, q ∣ w → ¬ p ∣ w →
        classCount B (p * q ^ 2) (ρ b₁ + (w : ZMod (p * q ^ 2))) = 0 := by
      intro w hqw hpw
      by_contra h0
      obtain ⟨b, hb, hbz⟩ := (classCount_pos_iff hn _).1 (Nat.pos_of_ne_zero h0)
      exact hpw ((dvd_val_sub_of_castHom hpD hn rfl hbz).1
        (hline b hb ((dvd_val_sub_of_castHom hqD hn rfl hbz).2 hqw)))
    have hnp : ¬ p ∣ q ^ 2 := not_dvd_prime_pow hq hp hpq.symm
    have h1 := classCount_four hpq hfac hn h (u := q ^ 2) (v := p * q * t)
      (by rw [Nat.mul_div_cancel_left _ hp.pos])
      (by rw [hD, Nat.mul_div_cancel _ hq.pos]; exact dvd_mul_right _ _) (ρ b₁)
    rw [hzero _ (dvd_pow_self q two_ne_zero) hnp, add_assoc, ← Nat.cast_add,
      hzero (p * q * t + q ^ 2) ?_ ?_] at h1
    · rw [Nat.cast_zero, sub_zero, sub_zero] at h1
      exact h1.symm
    · exact dvd_add ((dvd_mul_left q p).mul_right t) (dvd_pow_self q two_ne_zero)
    · rw [Nat.dvd_add_right ((dvd_mul_right p q).mul_right t)]
      exact hnp
  have h1 := sum_class_eq_mul hD (fun z => (classCount B (p * q ^ 2) z : ℤ)) (ρ b₁) hconst hpqD
  have h2 : classCount B q (ZMod.castHom (hqD.trans hn) (ZMod q) b₁) =
      classCount B (p * q) (ZMod.castHom hpqD (ZMod (p * q)) (ρ b₁)) := by
    refine classCount_congr (hqD.trans hn) (hpqD.trans hn) fun b hb => ?_
    rw [castHom_castHom hpqD hn, ← dvd_val_sub, ← dvd_val_sub]
    exact ⟨fun h3 => hcop.mul_dvd_of_dvd_of_dvd (hline b hb h3) h3,
      fun h3 => (dvd_mul_left q p).trans h3⟩
  have h3 := classCount_eq_sum B hpqD (ZMod.castHom hpqD (ZMod (p * q)) (ρ b₁))
  have h4 : classCount B (p * q) (ZMod.castHom hpqD (ZMod (p * q)) (ρ b₁)) =
      q * classCount B (p * q ^ 2) (ρ b₁) := by
    rw [h3]
    exact_mod_cast h1
  rw [← mul_classCount_prime hq (hqD.trans hn) hBq b₁, h2, h4, ← mul_assoc, ← sq]
  exact dvd_mul_right _ _

omit [NeZero n] in
theorem eq_of_mul_modEq {k k' c : ℕ} (hk : k < q) (hk' : k' < q) (hc : q.Coprime c)
    (h : c * k ≡ c * k' [MOD q]) : k = k' :=
  (Nat.ModEq.cancel_left_of_coprime hc h).eq_of_lt_of_lt hk hk'

/-- `A` and the multiples `0, …, (q - 1) p ^ m` have a direct sum. -/
theorem injOn_add_left (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : n = p ^ m * q ^ 2)
    (hAB : ZMod.IsSpectralPair A B) (hBq2 : ¬ cyclotomic (q ^ 2) ℤ ∣ setMaskPoly B)
    {a a' : ZMod n} (ha : a ∈ A) (ha' : a' ∈ A) {k k' : ℕ} (hk : k < q) (hk' : k' < q)
    (hs : a + ((k * p ^ m : ℕ) : ZMod n) = a' + ((k' * p ^ m : ℕ) : ZMod n)) :
    a = a' ∧ k = k' := by
  have hPn : p ^ m ∣ n := ⟨_, hn⟩
  have hqn : q ∣ n := (dvd_pow_self q two_ne_zero).trans ⟨p ^ m, by rw [hn, mul_comm]⟩
  have hcop : q.Coprime (p ^ m) := ((Nat.coprime_primes hq hp).2 hpq.symm).pow_right m
  by_cases hqa : q ∣ (a - a').val
  · have h1 := congrArg (ZMod.castHom hqn (ZMod q)) hs
    rw [map_add, map_add, (dvd_val_sub hqn _ _).1 hqa] at h1
    have h2 := add_left_cancel h1
    rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff, mul_comm k, mul_comm k'] at h2
    have h3 := eq_of_mul_modEq hk hk' hcop h2
    subst h3
    exact ⟨add_right_cancel hs, rfl⟩
  · exfalso
    refine hBq2 (cyclotomic_dvd_of_sub hp hq hpq hn hAB.symm ha ha' ?_ le_rfl
      (Nat.zero_le 2) ?_ (fun h => absurd h (lt_irrefl _)) (by simp) (by simpa using hqa)
      (by rw [pow_zero, mul_one]))
    · rintro rfl
      exact hqa (by simp)
    · have h0 : ∀ k : ℕ, (((k * p ^ m : ℕ)) : ZMod (p ^ m)) = 0 := fun k =>
        (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left _ k)
      have h1 := congrArg (ZMod.castHom hPn (ZMod (p ^ m))) hs
      rw [map_add, map_add, map_natCast, map_natCast, h0, h0, add_zero, add_zero] at h1
      exact (dvd_val_sub hPn _ _).2 h1

/-- `B` and the multiples `0, …, (q - 1) p ^ m q` have a direct sum. -/
theorem injOn_add_right (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : n = p ^ m * q ^ 2)
    (H : ∀ b ∈ B, ∀ b' ∈ B, q ∣ (b - b').val → q ^ 2 ∣ (b - b').val)
    {b b' : ZMod n} (hb : b ∈ B) (hb' : b' ∈ B) {k k' : ℕ} (hk : k < q) (hk' : k' < q)
    (hs : b + ((k * (p ^ m * q) : ℕ) : ZMod n) = b' + ((k' * (p ^ m * q) : ℕ) : ZMod n)) :
    b = b' ∧ k = k' := by
  have hq2n : q ^ 2 ∣ n := ⟨p ^ m, by rw [hn, mul_comm]⟩
  have hqn : q ∣ n := (dvd_pow_self q two_ne_zero).trans hq2n
  have hcop : q.Coprime (p ^ m) := ((Nat.coprime_primes hq hp).2 hpq.symm).pow_right m
  have h0 : ∀ k : ℕ, (((k * (p ^ m * q) : ℕ)) : ZMod q) = 0 := fun k =>
    (ZMod.natCast_eq_zero_iff _ _).2 ((dvd_mul_left q _).mul_left k)
  have h1 := congrArg (ZMod.castHom hqn (ZMod q)) hs
  rw [map_add, map_add, map_natCast, map_natCast, h0, h0, add_zero, add_zero] at h1
  have h2 := (dvd_val_sub hq2n _ _).1 (H b hb b' hb' ((dvd_val_sub hqn _ _).2 h1))
  have h3 := congrArg (ZMod.castHom hq2n (ZMod (q ^ 2))) hs
  rw [map_add, map_add, h2] at h3
  have h4 := add_left_cancel h3
  rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff,
    show k * (p ^ m * q) = q * (p ^ m * k) by ring,
    show k' * (p ^ m * q) = q * (p ^ m * k') by ring, sq] at h4
  have h5 := eq_of_mul_modEq hk hk' hcop (Nat.ModEq.mul_left_cancel' hq.ne_zero h4)
  subst h5
  exact ⟨add_right_cancel hs, rfl⟩

/-- Frequencies prime to `q` that agree modulo `p ^ m` have the same order, so the character sums of
`A` vanish at both or at neither. -/
theorem sum_stdAddChar_eq_zero_of_dvd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p ^ m * q ^ 2) {x y : ZMod n} (hP : p ^ m ∣ (x - y).val) (hQ : q ∣ (x - y).val)
    (hx : ¬ q ∣ x.val) (h : ∑ a ∈ A, stdAddChar (a * x) = 0) :
    ∑ a ∈ A, stdAddChar (a * y) = 0 := by
  have hPn : p ^ m ∣ n := ⟨_, hn⟩
  have hqn : q ∣ n := (dvd_pow_self q two_ne_zero).trans ⟨p ^ m, by rw [hn, mul_comm]⟩
  have hcop : (p ^ m).Coprime (q ^ 2) := ((Nat.coprime_primes hp hq).2 hpq).pow m 2
  have hy : ¬ q ∣ y.val := by
    rw [dvd_val_sub hqn] at hQ
    rwa [dvd_val_iff hqn, ← hQ, ← dvd_val_iff hqn]
  have hg : ∀ z : ZMod n, ¬ q ∣ z.val → Nat.gcd (-z).val n = Nat.gcd (-z).val (p ^ m) := by
    intro z hz
    have h1 : ¬ q ∣ (-z).val := by
      rwa [dvd_val_iff hqn, map_neg, neg_eq_zero, ← dvd_val_iff hqn]
    have h2 : Nat.gcd (-z).val (q ^ 2) = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd hq).2 h1).symm.pow_right 2
    calc Nat.gcd (-z).val n = Nat.gcd (-z).val (p ^ m * q ^ 2) := congrArg _ hn
      _ = _ := by rw [hcop.gcd_mul, h2, mul_one]
  have hxy : Nat.gcd (-x).val n = Nat.gcd (-y).val n := by
    rw [hg x hx, hg y hy]
    refine Nat.ModEq.gcd_eq ((dvd_val_sub_iff hPn (-x) (-y)).1 ((dvd_val_sub hPn _ _).2 ?_))
    rw [map_neg, map_neg, (dvd_val_sub hPn _ _).1 hP]
  have hneg : ∀ z : ZMod n, ∑ a ∈ A, stdAddChar (a * z) = ∑ a ∈ A, stdAddChar (-(a * -z)) :=
    fun z => by simp only [mul_neg, neg_neg]
  rw [hneg, sum_stdAddChar_neg_eq_zero_iff] at h ⊢
  rwa [← hxy]

/-- The multiples of `p ^ m` are orthogonal to the differences of the enlarged spectrum inside one
class modulo `q`. -/
theorem sum_multiples_eq_zero (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p ^ m * q ^ 2) {b b' : ZMod n} (hb : q ^ 2 ∣ (b - b').val) {k k' : ℕ} (hk : k < q)
    (hk' : k' < q) (hkk : k ≠ k') :
    ∑ j ∈ Finset.range q, stdAddChar (((j * p ^ m : ℕ) : ZMod n) *
      (b + ((k * (p ^ m * q) : ℕ) : ZMod n) - (b' + ((k' * (p ^ m * q) : ℕ) : ZMod n)))) = 0 := by
  have hcop : q.Coprime (p ^ m) := ((Nat.coprime_primes hq hp).2 hpq.symm).pow_right m
  have hb0 : ((p ^ m : ℕ) : ZMod n) * (b - b') = 0 := by
    rw [← ZMod.natCast_zmod_val (b - b'), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hn.dvd.trans (Nat.mul_dvd_mul_left _ hb)
  have hsplit : ((p ^ m : ℕ) : ZMod n) *
      (b + ((k * (p ^ m * q) : ℕ) : ZMod n) - (b' + ((k' * (p ^ m * q) : ℕ) : ZMod n))) =
        ((p ^ m * (k * (p ^ m * q)) : ℕ) : ZMod n) -
          ((p ^ m * (k' * (p ^ m * q)) : ℕ) : ZMod n) := by
    rw [Nat.cast_mul (p ^ m) (k * _), Nat.cast_mul (p ^ m) (k' * _)]
    linear_combination hb0
  refine sum_range_stdAddChar_eq_zero ?_ ?_
  · rw [hsplit, sub_ne_zero, Ne, ZMod.natCast_eq_natCast_iff]
    intro h1
    have h2 := h1.of_dvd hn.symm.dvd
    rw [show p ^ m * (k * (p ^ m * q)) = p ^ m * (q * (p ^ m * k)) by ring,
      show p ^ m * (k' * (p ^ m * q)) = p ^ m * (q * (p ^ m * k')) by ring] at h2
    have h3 := Nat.ModEq.mul_left_cancel' (pow_pos hp.pos m).ne' h2
    rw [sq] at h3
    exact hkk (eq_of_mul_modEq hk hk' hcop (Nat.ModEq.mul_left_cancel' hq.ne_zero h3))
  · have h0 : ∀ k : ℕ, (q : ZMod n) * ((p ^ m * (k * (p ^ m * q)) : ℕ) : ZMod n) = 0 := by
      intro k
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact hn.dvd.trans ⟨k * p ^ m, by ring⟩
    rw [hsplit, mul_sub, h0, h0, sub_zero]

/-- The last case: `A` and `B` are enlarged `q` times into a spectral pair whose size is a multiple
of `q ^ 2`. -/
theorem exists_isTiling_of_enlarged (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p ^ m * q ^ 2) (hA : A.Nonempty) (hAB : ZMod.IsSpectralPair A B)
    (hBq : cyclotomic q ℤ ∣ setMaskPoly B) (hBq2 : ¬ cyclotomic (q ^ 2) ℤ ∣ setMaskPoly B)
    (H : ∀ b ∈ B, ∀ b' ∈ B, q ∣ (b - b').val → q ^ 2 ∣ (b - b').val) :
    ∃ C, IsTiling A C := by
  classical
  have hPn : p ^ m ∣ n := ⟨_, hn⟩
  have hqn : q ∣ n := (dvd_pow_self q two_ne_zero).trans ⟨p ^ m, by rw [hn, mul_comm]⟩
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.1 (hAB.card_eq ▸ Finset.card_pos.2 ⟨a₀, ha₀⟩)
  set e : ℕ → ZMod n := fun k => ((k * p ^ m : ℕ) : ZMod n) with he
  set f : ℕ → ZMod n := fun k => ((k * (p ^ m * q) : ℕ) : ZMod n) with hf
  have hAe : ∀ a ∈ A, ∀ a' ∈ A, ∀ k < q, ∀ k' < q, a + e k = a' + e k' → a = a' ∧ k = k' :=
    fun a ha a' ha' k hk k' hk' hs => injOn_add_left hp hq hpq hn hAB hBq2 ha ha' hk hk' hs
  have hBf : ∀ b ∈ B, ∀ b' ∈ B, ∀ k < q, ∀ k' < q, b + f k = b' + f k' → b = b' ∧ k = k' :=
    fun b hb b' hb' k hk k' hk' hs => injOn_add_right hp hq hpq hn H hb hb' hk hk' hs
  have hfP : ∀ k, ZMod.castHom hPn (ZMod (p ^ m)) (f k) = 0 := fun k => by
    rw [hf, map_natCast, ZMod.natCast_eq_zero_iff]
    exact (dvd_mul_right _ q).mul_left k
  have hfq : ∀ k, ZMod.castHom hqn (ZMod q) (f k) = 0 := fun k => by
    rw [hf, map_natCast, ZMod.natCast_eq_zero_iff]
    exact (dvd_mul_left q _).mul_left k
  have horth : ∀ b ∈ B, ∀ k < q, ∀ b' ∈ B, ∀ k' < q, (b ≠ b' ∨ k ≠ k') →
      ∑ a ∈ A, stdAddChar (a * ((b + f k) - (b' + f k'))) = 0 ∨
        ∑ j ∈ Finset.range q, stdAddChar (e j * ((b + f k) - (b' + f k'))) = 0 := by
    intro b hb k hk b' hb' k' hk' hne
    by_cases hqb : q ∣ (b - b').val
    · by_cases hkk : k = k'
      · subst hkk
        left
        rw [add_sub_add_right_eq_sub]
        exact hAB.sum_stdAddChar_sub_eq_zero hb hb' (hne.resolve_right fun h => h rfl)
      · exact Or.inr (sum_multiples_eq_zero hp hq hpq hn (H b hb b' hb' hqb) hk hk' hkk)
    · left
      have hbne : b ≠ b' := by
        rintro rfl
        exact hqb (by simp)
      refine sum_stdAddChar_eq_zero_of_dvd hp hq hpq hn ?_ ?_ hqb
        (hAB.sum_stdAddChar_sub_eq_zero hb hb' hbne)
      · rw [dvd_val_sub hPn]
        simp only [map_sub, map_add, hfP, add_zero]
      · rw [dvd_val_sub hqn]
        simp only [map_sub, map_add, hfq, add_zero]
  refine exists_isTiling_of_enlarge hq.pos ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ hAe hBf hAB.card_eq horth
    fun X Y hX hXY hcard => exists_isTiling_of_sq_dvd_card hp hq hpq hn hX hXY ?_
  rw [hcard, sq, hAB.card_eq]
  exact Nat.mul_dvd_mul_left q (Dvd.intro _ (mul_classCount_prime hq hqn hBq b₀))

/-- The four cases, according to `Φ_{p^m}` and `Φ_{p^m q}`. -/
theorem periodic_or_exists_isTiling (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p ^ (m + 1) * q ^ 2) (hA : A.Nonempty) (hAB : ZMod.IsSpectralPair A B)
    (h : cyclotomic n ℤ ∣ setMaskPoly A) (hBp : cyclotomic p ℤ ∣ setMaskPoly B)
    (hBq : cyclotomic q ℤ ∣ setMaskPoly B) :
    (∀ a ∈ A, ∀ x : ZMod n, x.val % (n / p) = a.val % (n / p) → x ∈ A) ∨
      ∃ C, IsTiling A C := by
  have hB : B.Nonempty := Finset.card_pos.1 (hAB.card_eq ▸ hA.card_pos)
  have hq2n : q ^ 2 ∣ n := ⟨p ^ (m + 1), by rw [hn, mul_comm]⟩
  have hqn : q ∣ n := (dvd_pow_self q two_ne_zero).trans hq2n
  have hPn : p ^ (m + 1) ∣ n := ⟨_, hn⟩
  have hpn : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero m)).trans hPn
  have hPq : p ^ (m + 1) * q ∣ n := ⟨q, by rw [hn]; ring⟩
  by_cases hBq2 : cyclotomic (q ^ 2) ℤ ∣ setMaskPoly B
  · exact Or.inr (exists_isTiling_of_sq_dvd_card hp hq hpq hn hA hAB
      (hAB.card_eq ▸ sq_dvd_card hq hq2n hBq hBq2))
  have hself : ∀ {b b' : ZMod n} {d : ℕ}, ¬ d ∣ (b - b').val → b ≠ b' := by
    rintro b b' d hd rfl
    exact hd (by simp)
  by_cases h1 : cyclotomic (p ^ (m + 1) * q) ℤ ∣ setMaskPoly A
  · have h0 : cyclotomic (p ^ (m + 1)) ℤ ∣ setMaskPoly A := by
      refine cyclotomic_dvd_of_fibre hp hq hpq (Nat.succ_ne_zero m) hPq h1 ?_
      intro a ha a' ha' haP
      by_contra haq
      exact hBq2 (cyclotomic_dvd_of_sub hp hq hpq hn hAB.symm ha ha' (hself haq) le_rfl
        (Nat.zero_le 2) haP (fun h => absurd h (lt_irrefl _)) (by simp) (by simpa using haq)
        (by rw [pow_zero, mul_one]))
    left
    have : NeZero (p ^ (m + 1) * q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
    have hdiv : n / p = p ^ m * q ^ 2 := by
      rw [hn, pow_succ, mul_right_comm, Nat.mul_div_cancel _ hp.pos]
    have hnq : n = p ^ (m + 1) * q * q := by rw [hn]; ring
    have hw0 : p ^ (m + 1) / p ∣ n / p := by
      rw [hdiv, pow_succ, Nat.mul_div_cancel _ hp.pos]
      exact dvd_mul_right _ _
    have hw1 : p ^ (m + 1) * q / p ∣ n / p := by
      rw [hdiv, pow_succ, mul_right_comm, Nat.mul_div_cancel _ hp.pos]
      exact ⟨q, by ring⟩
    have hfacn : n.primeFactors = {p, q} := by
      rw [hn]
      exact primeFactors_pow_mul_pow hp hq (Nat.succ_ne_zero m) two_ne_zero
    exact mem_of_classCount_periodic (Nat.div_dvd_of_dvd hpn)
      (classCount_periodic_up hq hpq hfacn dvd_rfl h hnq dvd_rfl
        (classCount_periodic_up hq hpq (primeFactors_pow_mul hp hq (Nat.succ_ne_zero m)) hPq h1
          rfl hw1 (classCount_add_of_prime_pow hp (Nat.succ_ne_zero m) hPn h0 hw0)))
  · right
    by_cases h0 : cyclotomic (p ^ (m + 1)) ℤ ∣ setMaskPoly A
    · -- `Φ_{p q²}` divides the mask of `B`
      have hBpq : cyclotomic (p * q ^ 2) ℤ ∣ setMaskPoly B := by
        by_contra hcon
        refine h1 (cyclotomic_mul_dvd_of_fibre hp hq hpq hPq h0 fun a ha a' ha' hm1 hm2 => ?_)
        by_contra haq
        exact hcon (cyclotomic_dvd_of_sub hp hq hpq hn hAB.symm ha ha' (hself haq)
          (Nat.le_succ m) (Nat.zero_le 2) hm1 (fun _ => hm2) (by simp) (by simpa using haq)
          (by ring))
      have hpq2n : p * q ^ 2 ∣ n := ⟨p ^ m, by rw [hn]; ring⟩
      rcases sq_dvd_card_or hp hq hpq hpq2n hBq hBpq (fun b hb b' hb' hbq hbp => by
        by_contra hbq2
        exact h1 (cyclotomic_dvd_of_sub hp hq hpq hn hAB hb hb' (hself hbp)
          (Nat.zero_le (m + 1)) one_le_two (by simp) (by simpa using hbp)
          (by simpa using hbq) (fun _ => hbq2) (by ring))) with h2 | h2
      · exact exists_isTiling_of_sq_dvd_card hp hq hpq hn hA hAB (hAB.card_eq ▸ h2)
      · exact exists_isTiling_of_enlarged hp hq hpq hn hA hAB hBq hBq2 h2
    · exfalso
      refine not_class_le_class hp hq hpq hpn hqn hB hBp hBq fun b hb b' hb' hbq => ?_
      by_contra hbp
      by_cases hbq2 : q ^ 2 ∣ (b - b').val
      · exact h0 (cyclotomic_dvd_of_sub hp hq hpq hn hAB hb hb' (hself hbp)
          (Nat.zero_le (m + 1)) le_rfl (by simp) (by simpa using hbp) hbq2
          (fun h => absurd h (lt_irrefl _)) (by ring))
      · exact h1 (cyclotomic_dvd_of_sub hp hq hpq hn hAB hb hb' (hself hbp)
          (Nat.zero_le (m + 1)) one_le_two (by simp) (by simpa using hbp)
          (by simpa using hbq) (fun _ => hbq2) (by ring))

end Cases

/-- **Fuglede's conjecture on a pulse cycle of `p ^ k * q ^ 2` pulses**, `p ≠ q` primes: a nonempty
rhythm tiles the cycle if and only if it is spectral. -/
theorem fugledeOnClock_prime_pow_mul_prime_sq {p q k : ℕ} [NeZero (p ^ k * q ^ 2)] (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) : FugledeOnClock (p ^ k * q ^ 2) := by
  have hN0 : ∀ k, NeZero (p ^ k * q ^ 2) := fun k =>
    ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have hN1 : ∀ k, NeZero (p ^ k * q) := fun k =>
    ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  have hq0 : NeZero (q ^ 2) := ⟨pow_ne_zero _ hq.ne_zero⟩
  suffices H : ∀ k, FugledeOnClock (p ^ k * q ^ 2) from (H k).of_eq rfl
  intro k
  induction k with
  | zero => exact (fugledeOnClock_prime_pow (p := q) (k := 2) hq).of_eq (by simp)
  | succ k ih =>
    have hfac := primeFactors_pow_mul_pow hp hq (Nat.succ_ne_zero k) two_ne_zero
    have hfac' : (p ^ (k + 1) * q ^ 2).primeFactors = {q, p} := by
      rw [Finset.pair_comm]
      exact hfac
    refine fugledeOnClock_of_spectral (hfac ▸ Finset.card_le_two) fun A B hA hAB => ?_
    have hNp : p ^ (k + 1) * q ^ 2 = p * (p ^ k * q ^ 2) := by ring
    have hNq : p ^ (k + 1) * q ^ 2 = q * (p ^ (k + 1) * q) := by ring
    have hdp : p ^ (k + 1) * q ^ 2 / p = p ^ k * q ^ 2 := by
      rw [hNp, Nat.mul_div_cancel_left _ hp.pos]
    have hdq : p ^ (k + 1) * q ^ 2 / q = p ^ (k + 1) * q := by
      rw [hNq, Nat.mul_div_cancel_left _ hq.pos]
    have ihq : FugledeOnClock (p ^ (k + 1) * q) := fugledeOnClock_prime_pow_mul_prime hp hq hpq
    by_cases h1 : ∀ b ∈ B, ∀ b' ∈ B, p ∣ (b - b').val
    · exact exists_isTiling_of_spectrum_class hNp ih hA hAB h1
    by_cases h2 : ∀ b ∈ B, ∀ b' ∈ B, q ∣ (b - b').val
    · exact exists_isTiling_of_spectrum_class hNq ihq hA hAB h2
    have hΦ := cyclotomic_dvd_of_not_class hp hq hfac hAB h1 h2
    rcases periodic_or_cyclotomic_dvd hq hpq hfac hAB hΦ with h3 | h3
    · rw [hdp] at h3
      exact exists_isTiling_of_periodic hNp ih hA hAB h3
    rcases periodic_or_cyclotomic_dvd hp hpq.symm hfac' hAB hΦ with h4 | h4
    · rw [hdq] at h4
      exact exists_isTiling_of_periodic hNq ihq hA hAB h4
    rcases periodic_or_exists_isTiling hp hq hpq rfl hA hAB hΦ h4 h3 with h5 | h5
    · rw [hdp] at h5
      exact exists_isTiling_of_periodic hNp ih hA hAB h5
    · exact h5

/-- The 36-pulse cycle. -/
theorem fugledeOnClock_thirtySix : FugledeOnClock 36 := by
  have : NeZero (2 ^ 2 * 3 ^ 2) := ⟨by norm_num⟩
  exact (fugledeOnClock_prime_pow_mul_prime_sq (p := 2) (q := 3) (k := 2) Nat.prime_two
    Nat.prime_three (by norm_num)).of_eq (by norm_num)

/-- The 72-pulse cycle. -/
theorem fugledeOnClock_seventyTwo : FugledeOnClock 72 := by
  have : NeZero (2 ^ 3 * 3 ^ 2) := ⟨by norm_num⟩
  exact (fugledeOnClock_prime_pow_mul_prime_sq (p := 2) (q := 3) (k := 3) Nat.prime_two
    Nat.prime_three (by norm_num)).of_eq (by norm_num)

/-- The 144-pulse cycle. -/
theorem fugledeOnClock_oneHundredFortyFour : FugledeOnClock 144 := by
  have : NeZero (2 ^ 4 * 3 ^ 2) := ⟨by norm_num⟩
  exact (fugledeOnClock_prime_pow_mul_prime_sq (p := 2) (q := 3) (k := 4) Nat.prime_two
    Nat.prime_three (by norm_num)).of_eq (by norm_num)

end TilingCanons
