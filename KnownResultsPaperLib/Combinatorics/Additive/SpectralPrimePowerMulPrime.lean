module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPrimePower
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Fuglede's conjecture on a pulse cycle of `p ^ k * q` pulses

For two different primes `p` and `q`, a nonempty rhythm of a cycle of `p ^ k * q` pulses tiles it
if and only if it is spectral (`TilingCanons.fugledeOnClock_prime_pow_mul_prime`). The cycles of
12, 24, 48 and 96 pulses are cases with `p = 2` and `q = 3`.

**Source of the statement.** R. D. Malikiosis, M. N. Kolountzakis, *Fuglede's conjecture on cyclic
groups of order p^n q*, Discrete Analysis 2017:12, Theorem 1.2 p. 2 (arXiv:1612.01328v2; their
proof is section 5, pp. 9-14).

**The proof here is not theirs.** It does not go by induction on `k`. Tiling gives spectral by
Coven-Meyerowitz and Łaba, as for every cycle whose length has at most two prime factors
(`SpectralCanons.lean`). For the converse, let `B` be a spectrum of `A`, and call a *level* of `A`
an `i` with `1 ≤ i ≤ k` such that `Φ_{p^i}` divides the mask polynomial of `A`; `m` is the number
of levels.

1. Two frequencies of `B` that agree modulo `q` and in the base-`p` digits of index `k - i`, for
   `i` a level, are equal: so each class of `B` modulo `q` has at most `p ^ m` elements
   (`card_class_le`), and `|A| ≤ q p^m`.
2. `|A|` is `p ^ m` or `q p^m` (`card_eq_or_of_isSpectralPair`). Above `p ^ m`, two frequencies
   share those digits, so `Φ_{p^j q}` divides the mask for some `j` that is not a level; the
   four-term relation of that polynomial forces a class of `A` modulo `p ^ j` to be so large that
   `|A| ≥ q p^m` (`mul_pow_card_levels_le`).
3. When `|A| = p ^ m`, (T1) holds and (T2) has nothing to check.
4. When `|A| = q p^m`, `A` and `B` have as many levels, each class of `A` modulo `q` has `p ^ m`
   elements, and it pairs with the standard set of the levels of `B`. Exchanging the two sides of
   that pair sends each level `i` of `B` to the level `k + 1 - i` of every class of `A`
   (`cyclotomic_dvd_class`). So all classes vanish together at each level of `A`, which is (T2).

(T1) and (T2) give a tiling, by Coven-Meyerowitz. The facts on masks, cuboids and standard sets
are PaperLib's (`Combinatorics/IntegerTiling`), which is AI-written and agent-reviewed only.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section General

variable {n : ℕ} [NeZero n]

/-- The sum of a set `A` at the frequency `-ξ` vanishes exactly when `Φ_m` divides the mask of `A`,
for `m` the order `n / gcd(ξ, n)` of `ξ`. -/
theorem sum_stdAddChar_neg_eq_zero_iff (A : Finset (ZMod n)) (ξ : ZMod n) :
    ∑ a ∈ A, stdAddChar (-(a * ξ)) = 0 ↔ cyclotomic (n / Nat.gcd ξ.val n) ℤ ∣ setMaskPoly A := by
  have hg : Nat.gcd ξ.val n ∣ n := Nat.gcd_dvd_right _ _
  have hm0 : n / Nat.gcd ξ.val n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hg) (Nat.pos_of_dvd_of_pos hg (NeZero.pos n))).ne'
  rw [← dft_setRealWeight_eq_zero_iff_cyclotomic_dvd (Nat.div_dvd_of_dvd hg) hm0 A
    (ξ := ξ) (by rw [mem_gcdStratum_iff, Nat.div_div_self hg (NeZero.ne n)]), dft_apply]
  simp [setRealWeight_apply, apply_ite Complex.ofReal]

/-- Two frequencies with the same base-`p` digit of index `v` that agree modulo `p ^ v` agree
modulo `p ^ (v + 1)`. -/
theorem pow_succ_dvd_val_sub_of_digit_eq {p v : ℕ} (hv : p ^ (v + 1) ∣ n) {l l' : ZMod n}
    (h : p ^ v ∣ (l - l').val) (hd : l.val / p ^ v % p = l'.val / p ^ v % p) :
    p ^ (v + 1) ∣ (l - l').val := by
  set ξ := l - l' with hξ
  have hmod : ∀ d, d ∣ n → l.val ≡ ξ.val + l'.val [MOD d] := by
    intro d hdn
    have : l.val = (ξ.val + l'.val) % n := by rw [← ZMod.val_add, hξ, sub_add_cancel]
    rw [this]
    exact (Nat.mod_modEq _ _).of_dvd hdn
  have hlow : l.val % p ^ v = l'.val % p ^ v := by
    have h1 := hmod _ ((pow_dvd_pow p (Nat.le_succ v)).trans hv)
    have h3 := h1.trans (Nat.ModEq.add_right l'.val ((Nat.modEq_zero_iff_dvd).2 h))
    rwa [zero_add] at h3
  have hnext : l.val ≡ l'.val [MOD p ^ (v + 1)] := by
    rw [Nat.ModEq, Nat.mod_pow_succ, Nat.mod_pow_succ, hlow, hd]
  refine (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' l'.val ?_)
  rw [zero_add]
  exact (hmod _ hv).symm.trans hnext

/-- The points of `A` in a class modulo `c`, counted. -/
def classCount (A : Finset (ZMod n)) (c : ℕ) (x : ZMod c) : ℕ :=
  (A.filter fun a => (a.val : ZMod c) = x).card

theorem inducedWeight_setWeight (A : Finset (ZMod n)) (c : ℕ) (x : ZMod c) :
    inducedWeight c (setWeight A) x = classCount A c x := by
  classical
  simp only [classCount, inducedWeight_apply, setWeight_apply, Finset.sum_ite_mem,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  congr 1
  ext a
  simp [and_comm]

theorem card_inter_grid (A : Finset (ZMod n)) {c : ℕ} (hc : c ∣ n) (x : ZMod n) :
    (A ∩ grid x c).card = classCount A c (x.val : ZMod c) := by
  classical
  unfold classCount
  congr 1
  ext a
  rw [Finset.mem_inter, Finset.mem_filter, mem_grid_iff_mod_eq hc, ZMod.natCast_eq_natCast_iff']

omit [NeZero n] in
/-- Counting by classes modulo a multiple. -/
theorem classCount_eq_sum (A : Finset (ZMod n)) {c d : ℕ} [NeZero d] (h : c ∣ d) (x : ZMod c) :
    classCount A c x = ∑ z ∈ Finset.univ.filter (fun z : ZMod d => ZMod.castHom h (ZMod c) z = x),
      classCount A d z := by
  classical
  unfold classCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : ZMod n => (a.val : ZMod d))
    (t := Finset.univ.filter (fun z : ZMod d => ZMod.castHom h (ZMod c) z = x))]
  · refine Finset.sum_congr rfl fun z hz => ?_
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine ⟨fun ha => ⟨ha.1.1, ha.2⟩, fun ha => ⟨⟨ha.1, ?_⟩, ha.2⟩⟩
    rw [← hz, ← ha.2, map_natCast]
  · intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha ⊢
    rw [map_natCast, ha.2]

end General

section TwoPrimes

variable {n : ℕ} [NeZero n] {p q j : ℕ}

/-- `Φ_{p^j q}` divides the mask of `A`: the counts of `A` in the classes modulo `p ^ j * q`
satisfy the four-term relation in the directions of `p` and `q`. -/
theorem classCount_add_classCount (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hj : 1 ≤ j)
    (hn : p ^ j * q ∣ n) {A : Finset (ZMod n)} (h : cyclotomic (p ^ j * q) ℤ ∣ setMaskPoly A)
    (z : ZMod (p ^ j * q)) :
    (classCount A _ z : ℤ) - classCount A _ (z + ((p ^ j * q / p : ℕ) : ZMod (p ^ j * q))) =
      classCount A _ (z + ((p ^ j * q / q : ℕ) : ZMod (p ^ j * q))) -
        classCount A _ (z + ((p ^ j * q / q : ℕ) : ZMod (p ^ j * q)) +
          ((p ^ j * q / p : ℕ) : ZMod (p ^ j * q))) := by
  classical
  have : NeZero (p ^ j * q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  have hfac : (p ^ j * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
      Nat.primeFactors_prime_pow (by lia) hp, hq.primeFactors]
    rfl
  have h1 := (isCuboidNull_iff_forall_canonicalStep _).1
    ((cyclotomic_dvd_setMaskPoly_iff_isCuboidNull hn A).1 h) z
  rw [cuboidEval_singleton_zero_cuboidWeight, hfac, Finset.sum_powerset_insert (by simp [hpq]),
    show ({q} : Finset ℕ).powerset = {∅, {q}} from rfl, Finset.sum_pair (by simp),
    Finset.sum_pair (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.sum_insert (by simp)] at h1
  simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
    inducedWeight_setWeight, add_zero, Finset.card_pair hpq,
    Finset.sum_pair hpq] at h1
  have e : z + ((p ^ j * q / q : ℕ) : ZMod (p ^ j * q)) + ((p ^ j * q / p : ℕ) : ZMod (p ^ j * q)) =
    z + (((p ^ j * q / p : ℕ) : ZMod (p ^ j * q)) + ((p ^ j * q / q : ℕ) : ZMod (p ^ j * q))) := by
    ring
  rw [e]
  linear_combination h1

/-- So the counts modulo `p ^ j` change by multiples of `q` in the direction of `p`. -/
theorem dvd_classCount_sub (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hj : 1 ≤ j)
    (hn : p ^ j * q ∣ n) {A : Finset (ZMod n)} (h : cyclotomic (p ^ j * q) ℤ ∣ setMaskPoly A)
    (x : ZMod (p ^ j)) :
    (q : ℤ) ∣ classCount A (p ^ j) x -
      classCount A (p ^ j) (x + ((p ^ j * q / p : ℕ) : ZMod (p ^ j))) := by
  classical
  have : NeZero (p ^ j * q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd : p ^ j ∣ p ^ j * q := dvd_mul_right _ _
  set u : ZMod (p ^ j * q) := ((p ^ j * q / p : ℕ) : ZMod (p ^ j * q)) with hu
  set g : ZMod (p ^ j * q) → ℤ := fun z => classCount A _ z - classCount A _ (z + u) with hg
  have hstep : ∀ z (t : ℕ), g (z + t * ((p ^ j : ℕ) : ZMod (p ^ j * q))) = g z := by
    intro z t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih]
      have := classCount_add_classCount hp hq hpq hj hn h
        (z + t * ((p ^ j : ℕ) : ZMod (p ^ j * q)))
      rw [Nat.mul_div_cancel _ hq.pos] at this
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact this.symm
  obtain ⟨z₀, hz₀⟩ := ZMod.castHom_surjective hd x
  have hconst : ∀ z, ZMod.castHom hd (ZMod (p ^ j)) z = x → g z = g z₀ := by
    intro z hz
    have h0 : ZMod.castHom hd (ZMod (p ^ j)) (z - z₀) = 0 := by rw [map_sub, hz, hz₀, sub_self]
    rw [← ZMod.natCast_zmod_val (z - z₀), map_natCast, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨t, ht⟩ := h0
    have : z = z₀ + t * ((p ^ j : ℕ) : ZMod (p ^ j * q)) := by
      rw [← Nat.cast_mul, mul_comm t, ← ht, ZMod.natCast_zmod_val]; ring
    rw [this, hstep]
  have hsum : (classCount A (p ^ j) x : ℤ) -
      classCount A (p ^ j) (x + ((p ^ j * q / p : ℕ) : ZMod (p ^ j))) =
      ∑ z ∈ Finset.univ.filter (fun z => ZMod.castHom hd (ZMod (p ^ j)) z = x), g z := by
    rw [Finset.sum_sub_distrib, classCount_eq_sum A hd, classCount_eq_sum A hd]
    push_cast
    congr 1
    refine (Finset.sum_bij (fun z _ => z + u) ?_ ?_ ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [map_add, hz, hu, map_natCast]
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨b - u, ?_, by ring⟩
      rw [map_sub, hb, hu, map_natCast, add_sub_cancel_right]
    · intro _ _; rfl
  have hcard : (Finset.univ.filter (fun z => ZMod.castHom hd (ZMod (p ^ j)) z = x)).card = q := by
    rw [← hz₀, ← grid_eq_filter_castHom z₀ hd, card_grid _ hd,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  rw [hsum, Finset.sum_congr rfl fun z hz => hconst z (Finset.mem_filter.1 hz).2,
    Finset.sum_const, hcard, nsmul_eq_mul]
  exact dvd_mul_right _ _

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

/-- The indices `i` with `1 ≤ i ≤ k` such that `Φ_{p^i}` divides the mask of `A`. -/
noncomputable def levels (p k : ℕ) (A : Finset (ZMod n)) : Finset ℕ :=
  open Classical in (Finset.Icc 1 k).filter fun i => cyclotomic (p ^ i) ℤ ∣ setMaskPoly A

omit [NeZero n] in
theorem mem_levels {k i : ℕ} {A : Finset (ZMod n)} :
    i ∈ levels p k A ↔ (1 ≤ i ∧ i ≤ k) ∧ cyclotomic (p ^ i) ℤ ∣ setMaskPoly A := by
  simp [levels]

/-- At a level `i` of `A` each class modulo `p ^ (i - 1)` is `p` times each of its parts. -/
theorem mul_card_inter_plane {k i : ℕ} (hp : p.Prime) (hn : p ^ k ∣ n) {A : Finset (ZMod n)}
    (hi : i + 1 ∈ levels p k A) (x : ZMod n) :
    p * (A ∩ plane p (i + 1) x).card = (A ∩ plane p i x).card := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_levels.1 hi
  exact (cyclotomic_prime_pow_dvd_setMaskPoly_iff hp h1 ((pow_dvd_pow p h2).trans hn) A).1 h3 x

/-- Going up: a class of `A` modulo `p ^ j` is at most `|A|` divided by `p` for each level up
to `j`. -/
theorem pow_mul_card_inter_plane_le {k : ℕ} (hp : p.Prime) (hn : p ^ k ∣ n) (A : Finset (ZMod n))
    (j : ℕ) (hj : j ≤ k) (x : ZMod n) :
    p ^ ((levels p k A).filter (· ≤ j)).card * (A ∩ plane p j x).card ≤ A.card := by
  induction j with
  | zero =>
    have : (levels p k A).filter (· ≤ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i hi => ?_
      have := (mem_levels.1 hi).1.1
      lia
    rw [this, plane_zero]
    simp
  | succ j ih =>
    refine le_trans ?_ (ih (by lia))
    by_cases hm : j + 1 ∈ levels p k A
    · have : (levels p k A).filter (· ≤ j + 1) =
          insert (j + 1) ((levels p k A).filter (· ≤ j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        refine ⟨fun h => ?_, ?_⟩
        · by_cases hi : i = j + 1
          · exact Or.inl hi
          · exact Or.inr ⟨h.1, by lia⟩
        · rintro (rfl | h)
          · exact ⟨hm, le_rfl⟩
          · exact ⟨h.1, by lia⟩
      rw [this, Finset.card_insert_of_notMem (by simp), pow_succ, mul_assoc,
        mul_card_inter_plane hp hn hm]
    · have : (levels p k A).filter (· ≤ j + 1) = (levels p k A).filter (· ≤ j) := by
        ext i
        simp only [Finset.mem_filter]
        refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, by lia⟩⟩
        rcases Nat.lt_or_ge i (j + 1) with hi | hi
        · lia
        · exact absurd (le_antisymm h.2 hi ▸ h.1) hm
      rw [this]
      refine Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.inter_subset_inter_left ?_))
      intro y hy
      obtain ⟨t, rfl⟩ := mem_plane_iff.1 hy
      exact mem_plane_iff.2 ⟨(p : ZMod n) * t, by push_cast; ring⟩

/-- Going down: a class of `A` modulo `p ^ j` is divisible by `p` for each level above `j`. -/
theorem pow_dvd_card_inter_plane {k : ℕ} (hp : p.Prime) (hn : p ^ k ∣ n) (A : Finset (ZMod n))
    (d : ℕ) : ∀ j, j + d = k → ∀ x : ZMod n,
    p ^ ((levels p k A).filter (j < ·)).card ∣ (A ∩ plane p j x).card := by
  classical
  induction d with
  | zero =>
    intro j hj x
    have : (levels p k A).filter (j < ·) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i hi => ?_
      have := (mem_levels.1 hi).1.2
      lia
    simp [this]
  | succ d ih =>
    intro j hj x
    by_cases hm : j + 1 ∈ levels p k A
    · have : (levels p k A).filter (j < ·) =
          insert (j + 1) ((levels p k A).filter (j + 1 < ·)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        refine ⟨fun h => ?_, ?_⟩
        · by_cases hi : i = j + 1
          · exact Or.inl hi
          · exact Or.inr ⟨h.1, by lia⟩
        · rintro (rfl | h)
          · exact ⟨hm, by lia⟩
          · exact ⟨h.1, by lia⟩
      rw [this, Finset.card_insert_of_notMem (by simp), pow_succ, mul_comm,
        ← mul_card_inter_plane hp hn hm]
      exact Nat.mul_dvd_mul_left _ (ih _ (by lia) x)
    · have : (levels p k A).filter (j < ·) = (levels p k A).filter (j + 1 < ·) := by
        ext i
        simp only [Finset.mem_filter]
        refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, by lia⟩⟩
        rcases Nat.lt_or_ge (j + 1) i with hi | hi
        · exact hi
        · exact absurd ((show i = j + 1 by lia) ▸ h.1) hm
      have hdj : p ^ j ∣ n := (pow_dvd_pow p (by lia)).trans hn
      have hdj' : p ^ (j + 1) ∣ n := (pow_dvd_pow p (by lia)).trans hn
      rw [this, Finset.card_eq_sum_card_image (fun a : ZMod n => a.val % p ^ (j + 1))
        (A ∩ plane p j x)]
      refine Finset.dvd_sum fun r hr => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      convert ih (j + 1) (by lia) a using 2
      ext b
      simp only [Finset.mem_filter, Finset.mem_inter, plane_def, mem_grid_iff_mod_eq hdj,
        mem_grid_iff_mod_eq hdj'] at ha ⊢
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      rw [← ha.2]
      exact (Nat.ModEq.of_dvd (pow_dvd_pow p (Nat.le_succ j)) h.2 :)

/-- `p ^ m` divides `|A|`, for `m` the number of levels of `A`. -/
theorem pow_card_levels_dvd {k : ℕ} (hp : p.Prime) (hn : p ^ k ∣ n) (A : Finset (ZMod n)) :
    p ^ (levels p k A).card ∣ A.card := by
  have h := pow_dvd_card_inter_plane hp hn A k 0 (zero_add k) 0
  rw [plane_zero, Finset.inter_univ, Finset.filter_true_of_mem] at h
  · exact h
  · intro i hi
    exact (mem_levels.1 hi).1.1

/-- If `Φ_{p^j q}` divides the mask of `A` and `Φ_{p^j}` does not (for `j = 0`: if `Φ_q` divides
it), then `|A|` is at least `q p^m`, for `m` the number of levels of `A`. -/
theorem mul_pow_card_levels_le {k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : p ^ k * q ∣ n) {A : Finset (ZMod n)} (hA : A.Nonempty) (hjk : j ≤ k)
    (hj : j ∉ levels p k A) (h : cyclotomic (p ^ j * q) ℤ ∣ setMaskPoly A) :
    q * p ^ (levels p k A).card ≤ A.card := by
  have hnk : p ^ k ∣ n := (dvd_mul_right _ _).trans hn
  have hcop : ∀ r, Nat.Coprime q (p ^ r) := fun r =>
    ((Nat.coprime_primes hq hp).2 hpq.symm).pow_right r
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [pow_zero, one_mul] at h
    have h1 := map_dvd (evalRingHom 1) h
    have : Fact q.Prime := ⟨hq⟩
    rw [coe_evalRingHom, eval_one_setMaskPoly, eval_one_cyclotomic_prime,
      Int.natCast_dvd_natCast] at h1
    exact Nat.le_of_dvd hA.card_pos
      ((hcop _).mul_dvd_of_dvd_of_dvd h1 (pow_card_levels_dvd hp hnk A))
  have hnj : p ^ j ∣ n := (pow_dvd_pow p hjk).trans hnk
  have hnjq : p ^ j * q ∣ n := (Nat.mul_dvd_mul_right (pow_dvd_pow p hjk) q).trans hn
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨x, hx⟩ : ∃ x : ZMod (p ^ j), classCount A (p ^ j)
      (x + ((p ^ j * q / p : ℕ) : ZMod (p ^ j))) ≠ classCount A (p ^ j) x := by
    by_contra hcon
    push Not at hcon
    exact hj (mem_levels.2 ⟨⟨hj1, hjk⟩, cyclotomic_dvd_of_classCount_eq hp hq hpq hj1 hnj hcon⟩)
  set r := ((levels p k A).filter (j < ·)).card with hr
  have hcount : ∀ y : ZMod (p ^ j), p ^ r ∣ classCount A (p ^ j) y ∧
      p ^ ((levels p k A).filter (· ≤ j)).card * classCount A (p ^ j) y ≤ A.card := by
    intro y
    obtain ⟨z, rfl⟩ := ZMod.castHom_surjective hnj y
    rw [← natCast_val_eq_castHom hnj, ← card_inter_grid A hnj, ← plane_def]
    exact ⟨pow_dvd_card_inter_plane hp hnk A (k - j) j (by lia) z,
      pow_mul_card_inter_plane_le hp hnk A j hjk z⟩
  have hdq := dvd_classCount_sub hp hq hpq hj1 hnjq h x
  -- one of the two counts is at least `q p^r`
  obtain ⟨y, hy⟩ : ∃ y : ZMod (p ^ j), q * p ^ r ≤ classCount A (p ^ j) y := by
    set c := classCount A (p ^ j) x
    set c' := classCount A (p ^ j) (x + ((p ^ j * q / p : ℕ) : ZMod (p ^ j))) with hc'
    have h1 : ((q * p ^ r : ℕ) : ℤ) ∣ (c : ℤ) - c' := by
      rw [Nat.cast_mul]
      refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 (hcop r)) hdq (dvd_sub ?_ ?_)
      · exact Int.natCast_dvd_natCast.2 (hcount _).1
      · exact Int.natCast_dvd_natCast.2 (hcount _).1
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · refine ⟨x, ?_⟩
      have := Int.le_of_dvd (by lia) h1
      lia
    · refine ⟨x + ((p ^ j * q / p : ℕ) : ZMod (p ^ j)), ?_⟩
      have := Int.le_of_dvd (by lia) ((dvd_neg.2 h1))
      lia
  have hsplit : (levels p k A).card = ((levels p k A).filter (· ≤ j)).card + r := by
    rw [hr, ← Finset.card_filter_add_card_filter_not (s := levels p k A) (· ≤ j)]
    simp only [not_le]
  calc q * p ^ (levels p k A).card
      = p ^ ((levels p k A).filter (· ≤ j)).card * (q * p ^ r) := by rw [hsplit, pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hy
    _ ≤ _ := (hcount y).2

end TwoPrimes

section Pairs

variable {p q k : ℕ} [NeZero (p ^ k * q)]

/-- Two frequencies of a spectrum: `Φ` at the order of their difference divides the mask. -/
theorem cyclotomic_dvd_of_isSpectralPair {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (h : ZMod.IsSpectralPair A B) {l l' : ZMod n} (hl : l ∈ B) (hl' : l' ∈ B) (hne : l ≠ l') :
    cyclotomic (n / Nat.gcd (l - l').val n) ℤ ∣ setMaskPoly A := by
  rw [← sum_stdAddChar_neg_eq_zero_iff]
  simpa only [← mul_neg, neg_sub] using (isSpectralPair_iff.1 h).2 l' hl' l hl hne.symm

/-- Two frequencies of a spectrum of `A` with the same digits at the levels of `A`: their
difference has order `p ^ j * q` for some `j` that is not a level. -/
theorem exists_not_mem_levels (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A B : Finset (ZMod (p ^ k * q))} (h : ZMod.IsSpectralPair A B) {l l' : ZMod (p ^ k * q)}
    (hl : l ∈ B) (hl' : l' ∈ B) (hne : l ≠ l')
    (hd : ∀ i ∈ levels p k A, l.val / p ^ (k - i) % p = l'.val / p ^ (k - i) % p) :
    ∃ j ≤ k, j ∉ levels p k A ∧ cyclotomic (p ^ j * q) ℤ ∣ setMaskPoly A ∧
      Nat.gcd (l - l').val (p ^ k * q) = p ^ (k - j) := by
  have hdvd := cyclotomic_dvd_of_isSpectralPair h hl hl' hne
  obtain ⟨g₁, g₂, hg₁, hg₂, hg⟩ := (Nat.dvd_mul).1 (Nat.gcd_dvd_right (l - l').val (p ^ k * q))
  obtain ⟨v, hvk, rfl⟩ := (Nat.dvd_prime_pow hp).1 hg₁
  -- a level at the first differing digit is impossible
  have hno : v < k → k - v ∉ levels p k A := by
    intro hvlt hmem
    have hvd : p ^ v ∣ (l - l').val :=
      (dvd_mul_right _ g₂).trans (hg ▸ Nat.gcd_dvd_left _ _)
    have hN : p ^ (v + 1) ∣ p ^ k * q := (pow_dvd_pow p hvlt).trans (dvd_mul_right _ _)
    have hdig := hd _ hmem
    rw [Nat.sub_sub_self hvk] at hdig
    have h1 : p ^ (v + 1) ∣ p ^ v * g₂ :=
      hg ▸ Nat.dvd_gcd (pow_succ_dvd_val_sub_of_digit_eq hN hvd hdig) hN
    have h2 : p ∣ g₂ := by
      rw [pow_succ] at h1
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) h1
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (h2.trans hg₂))
  have hpv : p ^ k = p ^ (k - v) * p ^ v := by rw [← pow_add, Nat.sub_add_cancel hvk]
  rw [← hg] at hdvd
  rcases (Nat.dvd_prime hq).1 hg₂ with rfl | rfl
  · have hquot : p ^ k * q / (p ^ v * 1) = p ^ (k - v) * q := by
      rw [mul_one, hpv, mul_right_comm, Nat.mul_div_cancel _ (pow_pos hp.pos v)]
    refine ⟨k - v, Nat.sub_le _ _, ?_, hquot ▸ hdvd, ?_⟩
    · intro hmem
      have := (mem_levels.1 hmem).1.1
      exact hno (by lia) hmem
    · rw [← hg, mul_one, Nat.sub_sub_self hvk]
  · exfalso
    have hquot : p ^ k * g₂ / (p ^ v * g₂) = p ^ (k - v) := by
      rw [Nat.mul_div_mul_right _ _ hq.pos, hpv, Nat.mul_div_cancel _ (pow_pos hp.pos v)]
    have hvlt : v < k := by
      refine lt_of_le_of_ne hvk ?_
      rintro rfl
      have h1 : p ^ v * g₂ ∣ (l - l').val := hg.dvd.trans (Nat.gcd_dvd_left _ _)
      exact sub_ne_zero.2 hne ((ZMod.val_eq_zero _).1
        (Nat.eq_zero_of_dvd_of_lt h1 (l - l').val_lt))
    exact hno hvlt (mem_levels.2 ⟨⟨by lia, Nat.sub_le _ _⟩, hquot ▸ hdvd⟩)

/-- The digits of a frequency at the levels of `A`. -/
noncomputable def levelDigits (hp : p.Prime) (A : Finset (ZMod (p ^ k * q)))
    (l : ZMod (p ^ k * q)) : levels p k A → Fin p :=
  fun i => ⟨l.val / p ^ (k - i) % p, Nat.mod_lt _ hp.pos⟩

/-- Frequencies of a spectrum of `A` that agree modulo `q` are at most `p ^ m`. -/
theorem card_class_le (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A B : Finset (ZMod (p ^ k * q))} (h : ZMod.IsSpectralPair A B) (y : ℕ) :
    (B.filter fun b => b.val % q = y).card ≤ p ^ (levels p k A).card := by
  classical
  have hcard := Finset.card_le_card_of_injOn (s := B.filter fun b => b.val % q = y)
    (t := Finset.univ) (levelDigits hp A) (by simp) ?_
  · simpa using hcard
  intro l hl l' hl' hf
  by_contra hne
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl hl'
  obtain ⟨j, -, -, -, hg⟩ := exists_not_mem_levels hp hq hpq h hl.1 hl'.1 hne
    fun i hi => congrArg Fin.val (congrFun hf ⟨i, hi⟩)
  have hqd : q ∣ (l - l').val :=
    (mem_grid_iff_dvd_val_sub (dvd_mul_left q (p ^ k))).1
      ((mem_grid_iff_mod_eq (dvd_mul_left q (p ^ k))).2 (hl'.2.trans hl.2.symm))
  have h1 : q ∣ p ^ (k - j) := hg ▸ Nat.dvd_gcd hqd (dvd_mul_left _ _)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1)).symm

omit [NeZero (p ^ k * q)] in
theorem card_eq_sum_class (hq : q.Prime) (B : Finset (ZMod (p ^ k * q))) :
    B.card = ∑ y ∈ Finset.range q, (B.filter fun b => b.val % q = y).card :=
  Finset.card_eq_sum_card_fiberwise fun _ _ =>
    Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hq.pos))

/-- **The two sizes.** A nonempty spectral set of `ℤ/p^k q` has `p ^ m` or `q p^m` elements, for
`m` the number of its levels. -/
theorem card_eq_or_of_isSpectralPair (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A B : Finset (ZMod (p ^ k * q))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B) :
    A.card = p ^ (levels p k A).card ∨ A.card = q * p ^ (levels p k A).card := by
  classical
  have hle : A.card ≤ q * p ^ (levels p k A).card := by
    rw [h.card_eq, card_eq_sum_class hq B]
    refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => card_class_le hp hq hpq h y).trans ?_
    simp
  have hge := Nat.le_of_dvd hA.card_pos (pow_card_levels_dvd hp (dvd_mul_right (p ^ k) q) A)
  rcases hge.eq_or_lt with heq | hlt
  · exact Or.inl heq.symm
  refine Or.inr (le_antisymm hle ?_)
  obtain ⟨l, hl, l', hl', hne, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := B)
    (t := Finset.univ) (f := levelDigits hp A) (by simpa [← h.card_eq] using hlt) (by simp)
  obtain ⟨j, hjk, hj, hdvd, -⟩ := exists_not_mem_levels hp hq hpq h hl hl' hne
    fun i hi => congrArg Fin.val (congrFun hf ⟨i, hi⟩)
  exact mul_pow_card_levels_le hp hq hpq dvd_rfl hA hjk hj hdvd

/-- **Reflection of the levels.** When a spectral set `A` of `ℤ/p^k q` has `q p^m` elements, each
of its classes modulo `q` has `p ^ m` elements, and `Φ_{p^i}` divides the mask of each class for
every level `i` of `A`. -/
theorem cyclotomic_dvd_class (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A B : Finset (ZMod (p ^ k * q))} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hcard : A.card = q * p ^ (levels p k A).card) {y : ℕ} (hy : y < q) :
    (A.filter fun a => a.val % q = y).card = p ^ (levels p k A).card ∧
      ∀ i ∈ levels p k A,
        cyclotomic (p ^ i) ℤ ∣ setMaskPoly (A.filter fun a => a.val % q = y) := by
  classical
  have hB : B.Nonempty := Finset.card_pos.1 (h.card_eq ▸ hA.card_pos)
  -- `A` and `B` have the same number of levels
  have hm : (levels p k B).card = (levels p k A).card := by
    rcases card_eq_or_of_isSpectralPair hp hq hpq hB h.symm with h1 | h1
    · exfalso
      have : q ∣ p ^ (levels p k B).card := by
        rw [← h1, ← h.card_eq, hcard]
        exact dvd_mul_right _ _
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow this)).symm
    · rw [← h.card_eq, hcard] at h1
      exact (Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left hq.pos h1)).symm
  have hle : ∀ y ∈ Finset.range q, (A.filter fun a => a.val % q = y).card ≤
      p ^ (levels p k A).card := fun y _ => hm ▸ card_class_le hp hq hpq h.symm y
  have hclass : ∀ y ∈ Finset.range q, (A.filter fun a => a.val % q = y).card =
      p ^ (levels p k A).card := by
    refine (Finset.sum_eq_sum_iff_of_le hle).1 ?_
    rw [← card_eq_sum_class hq A, hcard]
    simp
  -- each class pairs with the standard set of the levels of `B`
  set S := (levels p k B).image (p ^ ·) with hS
  have hSsub : S ⊆ (p ^ k * q).divisors.filter IsPrimePow := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_levels.1 hi
    exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨(pow_dvd_pow p h2).trans (dvd_mul_right _ _), NeZero.ne _⟩, hp.isPrimePow.pow (by lia)⟩
  have hinj : Set.InjOn (p ^ ·) (levels p k B : Set ℕ) :=
    (Nat.pow_right_injective hp.two_le).injOn
  have hE : (spectrumStandardSet (p ^ k * q) S).card = p ^ (levels p k A).card := by
    rw [card_spectrumStandardSet hSsub, hS, Finset.prod_image hinj, ← hm, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => hp.pow_minFac ?_
    have := (mem_levels.1 hi).1.1
    lia
  have hpair : ∀ y < q, ZMod.IsSpectralPair (A.filter fun a => a.val % q = y)
      (spectrumStandardSet (p ^ k * q) S) := by
    intro y hy
    refine ZMod.IsSpectralPair.symm (isSpectralPair_iff.2
      ⟨by rw [hE, hclass y (Finset.mem_range.2 hy)], fun a ha a' ha' hne => ?_⟩)
    rw [Finset.mem_filter] at ha ha'
    have key : cyclotomic (p ^ k * q / Nat.gcd (a' - a).val (p ^ k * q)) ℤ ∣
        setMaskPoly (spectrumStandardSet (p ^ k * q) S) := by
      have hdvd := cyclotomic_dvd_of_isSpectralPair h.symm ha'.1 ha.1 hne.symm
      have hqd : q ∣ (a' - a).val :=
        (mem_grid_iff_dvd_val_sub (dvd_mul_left q (p ^ k))).1
          ((mem_grid_iff_mod_eq (dvd_mul_left q (p ^ k))).2 (ha.2.trans ha'.2.symm))
      obtain ⟨c, hc⟩ : q ∣ Nat.gcd (a' - a).val (p ^ k * q) :=
        Nat.dvd_gcd hqd (dvd_mul_left _ _)
      have hck : c ∣ p ^ k := by
        have := Nat.gcd_dvd_right (a' - a).val (p ^ k * q)
        rw [hc, mul_comm] at this
        exact Nat.dvd_of_mul_dvd_mul_right hq.pos this
      obtain ⟨v, hvk, rfl⟩ := (Nat.dvd_prime_pow hp).1 hck
      have hvlt : v < k := by
        refine lt_of_le_of_ne hvk ?_
        rintro rfl
        have h1 : p ^ v * q ∣ (a' - a).val :=
          ((mul_comm _ _).trans hc.symm).dvd.trans (Nat.gcd_dvd_left _ _)
        exact sub_ne_zero.2 hne.symm ((ZMod.val_eq_zero _).1
          (Nat.eq_zero_of_dvd_of_lt h1 (a' - a).val_lt))
      have hquot : p ^ k * q / Nat.gcd (a' - a).val (p ^ k * q) = p ^ (k - v) := by
        rw [hc, mul_comm q, Nat.mul_div_mul_right _ _ hq.pos, Nat.pow_div hvk hp.pos]
      rw [hquot] at hdvd ⊢
      have hmem : k - v ∈ levels p k B := mem_levels.2 ⟨⟨by lia, Nat.sub_le _ _⟩, hdvd⟩
      refine (cyclotomic_dvd_setMaskPoly_spectrumStandardSet_iff S
        ((pow_dvd_pow p (Nat.sub_le _ _)).trans (dvd_mul_right _ _))
        (Nat.one_lt_pow (by lia) hp.one_lt)).2 ⟨p, ?_, ?_⟩
      · rw [Nat.primeFactors_prime_pow (by lia) hp]; simp
      · rw [hp.factorization_pow, Finsupp.single_eq_same]
        exact Finset.mem_image_of_mem _ hmem
    rw [← sum_stdAddChar_neg_eq_zero_iff] at key
    simpa only [← mul_neg, neg_sub] using key
  -- the reflected levels
  have hrefl : ∀ y < q, ∀ i ∈ levels p k B,
      cyclotomic (p ^ (k + 1 - i)) ℤ ∣ setMaskPoly (A.filter fun a => a.val % q = y) := by
    intro y hy i hi
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_levels.1 hi
    have hcopq : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
    have hmem : p ^ (i - 1) * q ∈ divSet (spectrumStandardSet (p ^ k * q) S) := by
      refine mem_divSet_spectrumStandardSet_iff.2
        ⟨Nat.mul_dvd_mul_right (pow_dvd_pow p (by lia)) q, fun r hr => ?_⟩
      have hrp := Nat.prime_of_mem_primeFactors hr
      rcases (hrp.dvd_mul).1 (Nat.dvd_of_mem_primeFactors hr) with hr | hr
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hrp hp).1 (hrp.dvd_of_dvd_pow hr)
        right
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero, add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hcopq, add_zero, Nat.sub_add_cancel h1]
        exact Finset.mem_image_of_mem _ hi
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hrp hq).1 hr
        left
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero, add_apply,
          add_apply, hp.factorization_pow, hp.factorization_pow,
          Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_of_ne hpq.symm]
    obtain ⟨e, he, e', he', hee⟩ := mem_divSet_iff.1 hmem
    have hne : e ≠ e' := by
      rintro rfl
      rw [sub_self, ZMod.val_zero, Nat.gcd_zero_left] at hee
      have := Nat.eq_of_mul_eq_mul_right hq.pos hee
      have := Nat.pow_right_injective hp.two_le this
      lia
    have := cyclotomic_dvd_of_isSpectralPair (hpair y hy) he he' hne
    rwa [hee, Nat.mul_div_mul_right _ _ hq.pos, Nat.pow_div (by lia) hp.pos,
      show k - (i - 1) = k + 1 - i by lia] at this
  refine ⟨hclass y (Finset.mem_range.2 hy), fun i hi => ?_⟩
  -- the reflection sends the levels of `B` onto those of `A`
  have hmaps : ∀ i ∈ levels p k B, k + 1 - i ∈ levels p k A := by
    intro i hi
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_levels.1 hi
    refine mem_levels.2 ⟨⟨by lia, by lia⟩, ?_⟩
    have hsum : setMaskPoly A =
        ∑ y ∈ Finset.range q, setMaskPoly (A.filter fun a => a.val % q = y) := by
      simp only [setMaskPoly_def]
      exact (Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hq.pos))
        _).symm
    rw [hsum]
    exact Finset.dvd_sum fun y hy => hrefl y (Finset.mem_range.1 hy) i hi
  obtain ⟨i', hi', rfl⟩ := Finset.surj_on_of_inj_on_of_card_le (fun i _ => k + 1 - i) hmaps
    (fun a b ha hb hab => by
      have := (mem_levels.1 ha).1
      have := (mem_levels.1 hb).1
      lia) hm.ge i hi
  exact hrefl y hy i' hi'

/-- The prime powers dividing `p ^ k * q` are the `p ^ i`, `1 ≤ i ≤ k`, and `q`. -/
theorem eq_or_mem_levels (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A : Finset (ZMod (p ^ k * q))} {s : ℕ} (hs : s ∈ primePowCyclotomicDivisors A) :
    s = q ∨ ∃ i ∈ levels p k A, s = p ^ i := by
  obtain ⟨hsn, hspp, hdvd⟩ := mem_primePowCyclotomicDivisors_iff.1 hs
  have hcop : Nat.Coprime (p ^ k) q := ((Nat.coprime_primes hp hq).2 hpq).pow_left k
  rcases (hcop.isPrimePow_dvd_mul hspp).1 hsn with h | h
  · obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).1 h
    refine Or.inr ⟨i, mem_levels.2 ⟨⟨?_, hik⟩, hdvd⟩, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact absurd (by simpa using hspp) not_isPrimePow_one
    · exact hi
  · rcases (Nat.dvd_prime hq).1 h with rfl | rfl
    · exact absurd hspp not_isPrimePow_one
    · exact Or.inl rfl

/-- When every class of `A` modulo `q` has `Φ_{p^i}` in its mask, `Φ_{p^i q}` divides the mask
of `A`. -/
theorem cyclotomic_mul_dvd_of_class (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A : Finset (ZMod (p ^ k * q))} {i : ℕ} (hik : i ≤ k)
    (h : ∀ y < q, cyclotomic (p ^ i) ℤ ∣ setMaskPoly (A.filter fun a => a.val % q = y)) :
    cyclotomic (p ^ i * q) ℤ ∣ setMaskPoly A := by
  classical
  have hpk : p ^ k = p ^ i * p ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
  have hgcd : ∀ m : ℕ, Nat.gcd ((m : ZMod (p ^ k * q))).val (p ^ k * q) =
      Nat.gcd m (p ^ k * q) := fun m => by
    rw [ZMod.val_natCast, Nat.gcd_comm m, Nat.gcd_rec (p ^ k * q) m]
  -- `ξ₁` has order `p ^ i`, and `ξ = ξ₁ + p ^ k` has order `p ^ i * q`
  have h1 : p ^ k * q / Nat.gcd (((p ^ (k - i) * q : ℕ) : ZMod (p ^ k * q))).val (p ^ k * q) =
      p ^ i := by
    rw [hgcd, hpk, mul_assoc, Nat.gcd_mul_left_right,
      Nat.mul_div_cancel _ (mul_pos (pow_pos hp.pos _) hq.pos)]
  have hcop : Nat.gcd (q + p ^ i) (p ^ i * q) = 1 := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_add_self_left]
      exact ((Nat.coprime_primes hq hp).2 hpq.symm).pow_right i
    · rw [Nat.coprime_self_add_left]
      exact ((Nat.coprime_primes hp hq).2 hpq).pow_left i
  have h2 : p ^ k * q / Nat.gcd (((p ^ (k - i) * q + p ^ k : ℕ) : ZMod (p ^ k * q))).val
      (p ^ k * q) = p ^ i * q := by
    have e1 : p ^ (k - i) * q + p ^ k = p ^ (k - i) * (q + p ^ i) := by rw [hpk]; ring
    have e2 : p ^ k * q = p ^ (k - i) * (p ^ i * q) := by rw [hpk]; ring
    rw [hgcd, e1, e2, Nat.gcd_mul_left, hcop, mul_one,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  rw [← h2, ← sum_stdAddChar_neg_eq_zero_iff,
    ← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range q) (g := fun a => a.val % q)
      (fun a _ => Finset.mem_range.2 (Nat.mod_lt _ hq.pos))]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy0 := (sum_stdAddChar_neg_eq_zero_iff _ ((p ^ (k - i) * q : ℕ) : ZMod (p ^ k * q))).2
    (h1.symm ▸ h y (Finset.mem_range.1 hy))
  rw [← mul_zero (stdAddChar (-((y * p ^ k : ℕ) : ZMod (p ^ k * q)))), ← hy0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  have hay : a * ((p ^ k : ℕ) : ZMod (p ^ k * q)) = ((y * p ^ k : ℕ) : ZMod (p ^ k * q)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
    rw [ZMod.natCast_eq_natCast_iff, mul_comm a.val, mul_comm y]
    exact Nat.ModEq.mul_left' (p ^ k) (by
      rw [Nat.ModEq, (Finset.mem_filter.1 ha).2, Nat.mod_eq_of_lt (Finset.mem_range.1 hy)])
  rw [Nat.cast_add, mul_add, hay]
  ring

/-- **Spectral ⇒ (T1) and (T2)** on `ℤ/p^k q`. -/
theorem satisfiesT1_and_satisfiesT2_of_isSpectral (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A : Finset (ZMod (p ^ k * q))} (hA : A.Nonempty) (h : TilingCanons.IsSpectral A) :
    SatisfiesT1 A ∧ SatisfiesT2 A := by
  classical
  obtain ⟨B, hAB⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 h)
  have hlev : ∀ i ∈ levels p k A, p ^ i ∈ primePowCyclotomicDivisors A := by
    intro i hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_levels.1 hi
    exact mem_primePowCyclotomicDivisors_iff.2
      ⟨(pow_dvd_pow p h2).trans (dvd_mul_right _ _), hp.isPrimePow.pow (by lia), h3⟩
  have hinj : Set.InjOn (p ^ ·) (levels p k A : Set ℕ) :=
    (Nat.pow_right_injective hp.two_le).injOn
  have hprod : ∏ s ∈ (levels p k A).image (p ^ ·), s.minFac = p ^ (levels p k A).card := by
    rw [Finset.prod_image hinj, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => hp.pow_minFac ?_
    have := (mem_levels.1 hi).1.1
    lia
  have himg : (levels p k A).image (p ^ ·) ⊆ primePowCyclotomicDivisors A := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    exact hlev i hi
  have hqimg : q ∉ (levels p k A).image (p ^ ·) := by
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    have : q ∣ p ^ i := (show p ^ i = q from hi) ▸ dvd_rfl
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow this)).symm
  have hinsert : ∏ s ∈ insert q ((levels p k A).image (p ^ ·)), s.minFac =
      q * p ^ (levels p k A).card := by
    rw [Finset.prod_insert hqimg, hprod, hq.minFac_eq]
  have hdvd := prod_minFac_dvd_card A
  rcases card_eq_or_of_isSpectralPair hp hq hpq hA hAB with hcard | hcard
  · -- `|A| = p ^ m`: `Φ_q` does not divide the mask, and only one prime is left
    have hq' : q ∉ primePowCyclotomicDivisors A := by
      intro hmem
      have h1 := (Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => s.minFac)
        (Finset.insert_subset hmem himg)).trans hdvd
      rw [hinsert, hcard] at h1
      have h2 := Nat.le_of_dvd (pow_pos hp.pos _) h1
      have h3 := Nat.mul_le_mul_right (p ^ (levels p k A).card) hq.two_le
      have h4 := pow_pos hp.pos (levels p k A).card
      lia
    refine ⟨satisfiesT1_iff_nat.2 (Nat.dvd_antisymm ?_ hdvd), satisfiesT2_iff.2 ?_⟩
    · rw [hcard, ← hprod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ himg
    · intro S hS hcop ⟨s, hs⟩
      have hpS : ∀ t ∈ S, p ∣ t := by
        intro t ht
        rcases eq_or_mem_levels hp hq hpq (hS ht) with rfl | ⟨i, hi, rfl⟩
        · exact absurd (hS ht) hq'
        · exact dvd_pow_self p (by have := (mem_levels.1 hi).1.1; lia)
      have hS1 : S = {s} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hs, fun t ht => ?_⟩
        by_contra hts
        exact hp.one_lt.ne'
          (Nat.dvd_one.1 (hcop ht hs hts ▸ Nat.dvd_gcd (hpS t ht) (hpS s hs)))
      rw [hS1, Finset.prod_singleton]
      exact (mem_primePowCyclotomicDivisors_iff.1 (hS hs)).2.2
  · -- `|A| = q p ^ m`: the classes modulo `q` give `Φ_q` and every `Φ_{p^i q}`
    have hclass := fun y (hy : y < q) => cyclotomic_dvd_class hp hq hpq hA hAB hcard hy
    have hqdvd : cyclotomic (q ^ 1) ℤ ∣ setMaskPoly A := by
      refine (cyclotomic_prime_pow_dvd_setMaskPoly_iff hq le_rfl
        (by rw [pow_one]; exact dvd_mul_left _ _) A).2 fun x => ?_
      have e : A ∩ plane q 1 x = A.filter fun a => a.val % q = x.val % q := by
        ext a
        rw [Finset.mem_inter, Finset.mem_filter, plane_def, pow_one,
          mem_grid_iff_mod_eq (dvd_mul_left _ _)]
      rw [e, (hclass _ (Nat.mod_lt _ hq.pos)).1, Nat.sub_self, plane_zero, Finset.inter_univ,
        hcard]
    rw [pow_one] at hqdvd
    have hqmem : q ∈ primePowCyclotomicDivisors A :=
      mem_primePowCyclotomicDivisors_iff.2 ⟨dvd_mul_left _ _, hq.isPrimePow, hqdvd⟩
    refine ⟨satisfiesT1_iff_nat.2 (Nat.dvd_antisymm ?_ hdvd), satisfiesT2_iff.2 ?_⟩
    · rw [hcard, ← hinsert]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_subset hqmem himg)
    · intro S hS hcop hne
      by_cases hpow : ∃ i ∈ levels p k A, p ^ i ∈ S
      · obtain ⟨i, hi, hiS⟩ := hpow
        obtain ⟨⟨h1, h2⟩, h3⟩ := mem_levels.1 hi
        have huniq : ∀ t ∈ S, t ≠ q → t = p ^ i := by
          intro t ht htq
          by_contra hts
          rcases eq_or_mem_levels hp hq hpq (hS ht) with rfl | ⟨i', hi', rfl⟩
          · exact htq rfl
          · have h1' := (mem_levels.1 hi').1.1
            exact hp.one_lt.ne' (Nat.dvd_one.1 (hcop ht hiS hts ▸
              Nat.dvd_gcd (dvd_pow_self p (by lia)) (dvd_pow_self p (by lia))))
        by_cases hqS : q ∈ S
        · have hne' : p ^ i ≠ q := fun he =>
            hqimg (Finset.mem_image.2 ⟨i, hi, he⟩)
          have hS2 : S = {p ^ i, q} := by
            ext t
            rw [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ht => ?_, ?_⟩
            · by_cases htq : t = q
              · exact Or.inr htq
              · exact Or.inl (huniq t ht htq)
            · rintro (rfl | rfl)
              · exact hiS
              · exact hqS
          rw [hS2, Finset.prod_pair hne']
          exact cyclotomic_mul_dvd_of_class hp hq hpq h2 fun y hy => (hclass y hy).2 i hi
        · have hS1 : S = {p ^ i} := Finset.eq_singleton_iff_unique_mem.2
            ⟨hiS, fun t ht => huniq t ht fun he => hqS (he ▸ ht)⟩
          rw [hS1, Finset.prod_singleton]
          exact h3
      · have hS1 : S = {q} := by
          refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, fun t ht => ?_⟩
          rcases eq_or_mem_levels hp hq hpq (hS ht) with he | ⟨i, hi, rfl⟩
          · exact he
          · exact absurd ⟨i, hi, ht⟩ hpow
        rw [hS1, Finset.prod_singleton]
        exact hqdvd

/-- **Fuglede's conjecture on a pulse cycle of `p ^ k * q` pulses**, `p ≠ q` primes: a nonempty
rhythm tiles the cycle if and only if it is spectral. -/
theorem fugledeOnClock_prime_pow_mul_prime (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    FugledeOnClock (p ^ k * q) := by
  refine fun A hA => ⟨fun ⟨B, hB⟩ =>
    (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two ?_ hB).1, fun h => ?_⟩
  · refine (Finset.card_filter_le _ _).trans ?_
    calc (p ^ k * q).primeFactors.card ≤ ({p, q} : Finset ℕ).card :=
          Finset.card_le_card fun r hr => by
            have hrp := Nat.prime_of_mem_primeFactors hr
            rw [Finset.mem_insert, Finset.mem_singleton]
            exact ((hrp.dvd_mul).1 (Nat.dvd_of_mem_primeFactors hr)).imp
              (fun h => (Nat.prime_dvd_prime_iff_eq hrp hp).1 (hrp.dvd_of_dvd_pow h))
              (Nat.prime_dvd_prime_iff_eq hrp hq).1
      _ ≤ 2 := Finset.card_le_two
  · obtain ⟨h1, h2⟩ := satisfiesT1_and_satisfiesT2_of_isSpectral hp hq hpq hA h
    exact ⟨_, isTiling_complementStandardSet_of_satisfiesT1_of_satisfiesT2 h1 h2⟩

end Pairs

/-- The 12-pulse cycle. -/
theorem fugledeOnClock_twelve : FugledeOnClock 12 :=
  haveI : NeZero (2 ^ 2 * 3) := ⟨by norm_num⟩
  fugledeOnClock_prime_pow_mul_prime (p := 2) (q := 3) (k := 2) Nat.prime_two Nat.prime_three
    (by norm_num)

/-- The 24-pulse cycle. -/
theorem fugledeOnClock_twentyfour : FugledeOnClock 24 :=
  haveI : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
  fugledeOnClock_prime_pow_mul_prime (p := 2) (q := 3) (k := 3) Nat.prime_two Nat.prime_three
    (by norm_num)

/-- The 48-pulse cycle. -/
theorem fugledeOnClock_fortyeight : FugledeOnClock 48 :=
  haveI : NeZero (2 ^ 4 * 3) := ⟨by norm_num⟩
  fugledeOnClock_prime_pow_mul_prime (p := 2) (q := 3) (k := 4) Nat.prime_two Nat.prime_three
    (by norm_num)

/-- The 96-pulse cycle. -/
theorem fugledeOnClock_ninetysix : FugledeOnClock 96 :=
  haveI : NeZero (2 ^ 5 * 3) := ⟨by norm_num⟩
  fugledeOnClock_prime_pow_mul_prime (p := 2) (q := 3) (k := 5) Nat.prime_two Nat.prime_three
    (by norm_num)

end TilingCanons
