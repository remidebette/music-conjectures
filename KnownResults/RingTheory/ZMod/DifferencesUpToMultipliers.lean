module

public import KnownResults.FieldTheory.Finite.FewSlopes
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Maps of `ZMod n` that respect differences up to multipliers

Let `K` be a group of units of `ZMod n`, and `f` a map from `ZMod n` to itself such that
`f x - f y` is a multiple of `x - y` by an element of `K`, for all `x` and `y`. Multiplication by an
element of `K` is such a map. If `f 0 = 0` and `f 1 = 1`, then `f` is the identity
(`ZMod.eq_self_of_sub_eq_mul_sub`), provided that

* `K` has no `w ≠ 1` with `(w - 1) ^ 2 = 0`;
* for each prime `p > 3` that divides `n` exactly once, some unit that is `1` modulo `n / p` is not
  in `K`.

So the maps of this kind that fix `0` are the multiplications by the elements of `K`.

The proof goes one prime power `p ^ e` at a time, by the Chinese remainder theorem. When `e ≥ 2` the
first condition makes the elements of `K` distinct modulo `p` (modulo `4` if `p = 2`), and a short
computation is enough. When `e = 1` the map has few slopes, so it is affine
(`ZMod.exists_eq_mul_add_of_sub_pow_eq`).

**Sources.** S. Evdokimov and I. Ponomarenko, "Characterization of cyclotomic schemes and normal
Schur rings over a cyclic group", Algebra i Analiz 14 (2002), no. 2, 11–55, Theorem 6.1, as quoted
in I. Kovács, "Classifying arc-transitive circulants", J. Algebraic Combin. 20 (2004) 353–358,
Theorem 3, p. 354: the condition there for a cyclotomic Schur ring to be normal is this one, up to a
set with two periods that it also allows. The proof here is direct and does not use Schur rings.
-/

@[expose] public section

namespace ZMod

/-- The case of at most one multiplier other than `1`, over any commutative ring. -/
theorem eq_self_of_subsingleton_ne_one {R : Type*} [CommRing R] {L : Subgroup Rˣ}
    (hL : ∀ k ∈ L, ∀ k' ∈ L, k ≠ 1 → k' ≠ 1 → k = k') {f : R → R} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hf : ∀ x y, ∃ k ∈ L, f x - f y = k * (x - y)) (x : R) : f x = x := by
  obtain ⟨a, ha, h2⟩ := hf x 0
  obtain ⟨b, hb, h3⟩ := hf x 1
  rw [h0, sub_zero, sub_zero] at h2
  rw [h1] at h3
  by_cases ha1 : a = 1
  · rw [h2, ha1, Units.val_one, one_mul]
  by_cases hb1 : b = 1
  · rw [hb1, Units.val_one, one_mul] at h3
    exact sub_left_injective h3
  · rw [hL a ha b hb ha1 hb1] at h2
    have h4 : (b : R) = 1 := by linear_combination h3 - h2
    exact absurd (Units.ext h4) hb1

/-- Powers of `1 + z` when `z * z = 0`. -/
theorem one_add_pow_of_mul_self {R : Type*} [CommRing R] {z : R} (hz : z * z = 0) (s : ℕ) :
    (1 + z) ^ s = 1 + s * z := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (s : R) * hz

variable {p e : ℕ}

/-- A unit of `ZMod (p ^ e)` other than `1` that is `1` modulo `p` (modulo `4` if `p = 2`) has
`1 + p ^ (e - 1)` among its powers. -/
theorem exists_pow_eq_one_add (hp : p.Prime) {m a : ℕ} (hpm : m + 2 ≤ p * m) (hme : m < e)
    (ha : ¬ p ∣ a) :
    ∃ t : ℕ, (1 + (p : ZMod (p ^ e)) ^ m * a) ^ t = 1 + (p : ZMod (p ^ e)) ^ (e - 1) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hpm
  obtain ⟨n, rfl⟩ : ∃ n, e = n + m + 1 := ⟨e - m - 1, by omega⟩
  have hpe : (p : ZMod (p ^ (n + m + 1))) ^ (n + m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨y, hy⟩ := exists_one_add_mul_pow_prime_pow_eq (R := ZMod (p ^ (n + m + 1)))
    (u := (p : ZMod (p ^ (n + m + 1))) ^ m) (v := p) hp (dvd_pow_self _ hm0)
    (by
      rw [← pow_succ', ← pow_succ, ← pow_mul, mul_comm m]
      exact pow_dvd_pow _ hpm) a n
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((hp.coprime_iff_not_dvd.mpr ha).symm) hp.one_lt
  have hs' : (a : ZMod (p ^ (n + m + 1))) * s = 1 + p * (a * s / p : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    conv_lhs => rw [← Nat.mod_add_div (a * s) p, hs]
    push_cast
    ring
  refine ⟨p ^ n * s, ?_⟩
  have hz : (p : ZMod (p ^ (n + m + 1))) ^ (n + m) * a * (p ^ (n + m) * a) = 0 := by
    have h : (p : ZMod (p ^ (n + m + 1))) ^ (n + m) * p ^ (n + m) = 0 := by
      rw [← pow_add]
      exact pow_eq_zero_of_le (by omega) hpe
    linear_combination (a : ZMod (p ^ (n + m + 1))) * a * h
  have h1 : (1 + (p : ZMod (p ^ (n + m + 1))) ^ m * a) ^ p ^ n = 1 + p ^ (n + m) * a := by
    rw [hy]
    linear_combination y * hpe
  rw [pow_mul, h1, one_add_pow_of_mul_self hz, Nat.add_sub_cancel]
  linear_combination (p : ZMod (p ^ (n + m + 1))) ^ (n + m) * hs' + (a * s / p : ℕ) * hpe

/-- If a group `L` of units of `ZMod (p ^ e)` does not contain `1 + p ^ (e - 1)`, then its only
element that is `1` modulo `p ^ m` is `1`, for `m = 1` if `p` is odd and `m = 2` if `p = 2`. -/
theorem eq_one_of_castHom_eq_one (hp : p.Prime) {L : Subgroup (ZMod (p ^ e))ˣ}
    (hL : ∀ w ∈ L, (w : ZMod (p ^ e)) ≠ 1 + (p : ZMod (p ^ e)) ^ (e - 1)) {m : ℕ}
    (hpm : m + 2 ≤ p * m) (hme : m ≤ e) {k : (ZMod (p ^ e))ˣ} (hk : k ∈ L)
    (h1 : castHom (pow_dvd_pow p hme) (ZMod (p ^ m)) k = 1) : k = 1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_contra hne
  set z := ((k : ZMod (p ^ e)) - 1).val with hzdef
  have hzk : (k : ZMod (p ^ e)) = 1 + (z : ZMod (p ^ e)) := by
    rw [hzdef, ZMod.natCast_val, ZMod.cast_id]
    ring
  have hz0 : z ≠ 0 := fun h => hne (Units.ext (by rw [hzk, h]; simp))
  have hzm : p ^ m ∣ z := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [hzk, map_add, map_one, map_natCast, add_eq_left] at h1
    exact h1
  obtain ⟨m', a, ha, hza⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz0 p hp.ne_one
  have hmm : m ≤ m' := by
    by_contra h
    refine ha ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos m')).mp ?_)
    rw [← hza, ← pow_succ]
    exact (pow_dvd_pow p (by omega)).trans hzm
  have hme' : m' < e := by
    rw [← Nat.pow_lt_pow_iff_right hp.one_lt]
    refine lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) ⟨a, hza⟩) (ZMod.val_lt _)
  have hpm' : m' + 2 ≤ p * m' := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmm
    have := Nat.mul_le_mul_right d hp.two_le
    rw [mul_add]
    omega
  obtain ⟨t, ht⟩ := exists_pow_eq_one_add hp hpm' hme' ha
  refine hL (k ^ t) (L.pow_mem hk t) ?_
  rw [Units.val_pow_eq_pow_val, hzk, hza, Nat.cast_mul, Nat.cast_pow, ht]

/-- The case of a prime power `p ^ e` with `e ≥ 2`. -/
theorem eq_self_of_prime_pow (hp : p.Prime) (he : 2 ≤ e) {L : Subgroup (ZMod (p ^ e))ˣ}
    (hL : ∀ w ∈ L, (w : ZMod (p ^ e)) ≠ 1 + (p : ZMod (p ^ e)) ^ (e - 1))
    {f : ZMod (p ^ e) → ZMod (p ^ e)} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hf : ∀ x y, ∃ k ∈ L, f x - f y = k * (x - y)) (x : ZMod (p ^ e)) : f x = x := by
  have hne : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · refine eq_self_of_subsingleton_ne_one (fun k hk k' hk' hk1 hk1' => ?_) h0 h1 hf x
    let φ := Units.map (castHom (pow_dvd_pow 2 he) (ZMod (2 ^ 2))).toMonoidHom
    have hφ : ∀ u ∈ L, φ u = 1 → u = 1 := fun u hu h =>
      eq_one_of_castHom_eq_one hp hL (by norm_num) he hu (congrArg Units.val h)
    have h4 : ∀ a b : (ZMod (2 ^ 2))ˣ, a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
    have h5 : ∀ u ∈ L, ∀ v ∈ L, u ≠ 1 → v ≠ 1 → u * v = 1 := fun u hu v hv hu1 hv1 =>
      hφ _ (L.mul_mem hu hv) (by
        rw [map_mul]
        exact h4 _ _ (fun h => hu1 (hφ u hu h)) (fun h => hv1 (hφ v hv h)))
    exact mul_left_cancel ((h5 k hk k hk hk1 hk1).trans (h5 k hk k' hk' hk1 hk1').symm)
  · have := Fact.mk hp
    have hpm : 1 + 2 ≤ p * 1 := by
      have := hp.two_le
      omega
    let φ := castHom (pow_dvd_pow p (show 1 ≤ e by omega)) (ZMod (p ^ 1))
    have : Fact (p ^ 1).Prime := ⟨by rwa [pow_one]⟩
    have hφ : ∀ u ∈ L, φ u = 1 → u = 1 := fun u hu h =>
      eq_one_of_castHom_eq_one hp hL hpm (by omega) hu h
    -- the multiples of `p` are fixed
    have hfix : ∀ y, φ y = 0 → f y = y := by
      intro y hy
      obtain ⟨a, ha, h2⟩ := hf y 0
      obtain ⟨b, hb, h3⟩ := hf y 1
      rw [h0, sub_zero, sub_zero] at h2
      rw [h1] at h3
      have h4 : (b : ZMod (p ^ e)) = 1 + (b - a) * y := by linear_combination h3 - h2
      have h5 : b = 1 := hφ b hb (by rw [h4, map_add, map_one, map_mul, hy, mul_zero, add_zero])
      rw [h5, Units.val_one, one_mul] at h3
      exact sub_left_injective h3
    have hpφ : φ (p : ZMod (p ^ e)) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
    by_cases hx : φ x = 0
    · exact hfix x hx
    obtain ⟨a, ha, h2⟩ := hf x 0
    obtain ⟨b, hb, h3⟩ := hf x p
    rw [h0, sub_zero, sub_zero] at h2
    rw [hfix p hpφ] at h3
    have h4 : φ a = φ b := by
      have h5 : ((a : ZMod (p ^ e)) - b) * x = p * (1 - b) := by linear_combination h3 - h2
      have h6 := congrArg φ h5
      rw [map_mul, map_mul, hpφ, zero_mul, map_sub] at h6
      exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_right hx)
    have hab : a = b := by
      refine mul_inv_eq_one.mp (hφ _ (L.mul_mem ha (L.inv_mem hb)) ?_)
      rw [Units.val_mul, map_mul, h4, ← map_mul, Units.mul_inv, map_one]
    subst hab
    have h5 : (p : ZMod (p ^ e)) * (a - 1) = 0 := by linear_combination h3 - h2
    have h6 : φ ((a : ZMod (p ^ e)) - 1) = 0 := by
      set c := (a : ZMod (p ^ e)) - 1
      have hc : c = (c.val : ZMod (p ^ e)) := by rw [ZMod.natCast_val, ZMod.cast_id]
      rw [hc, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h5
      rw [hc, map_natCast, ZMod.natCast_eq_zero_iff]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
      have h8 : p * p ^ (e' + 1) ∣ p * c.val := by
        rw [← pow_succ']
        exact h5
      exact (pow_dvd_pow p (by omega)).trans ((Nat.mul_dvd_mul_iff_left hp.pos).mp h8)
    have h7 : a = 1 := hφ a ha (by rw [map_sub, map_one] at h6; exact sub_eq_zero.mp h6)
    rw [h2, h7, Units.val_one, one_mul]

/-- The case of a prime. -/
theorem eq_self_of_prime (hp : p.Prime) {L : Subgroup (ZMod p)ˣ} (hL : 3 < p → L ≠ ⊤)
    {f : ZMod p → ZMod p} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hf : ∀ x y, ∃ k ∈ L, f x - f y = k * (x - y)) (x : ZMod p) : f x = x := by
  have := Fact.mk hp
  rcases Nat.lt_or_ge 3 p with h3 | h3
  · have hdvd : Nat.card L ∣ p - 1 := by
      have h := L.card_subgroup_dvd_card
      rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at h
    have hlt : Nat.card L ≠ p - 1 := fun h => hL h3 (L.eq_top_of_card_eq (by
      rw [h, Nat.card_eq_fintype_card, ZMod.card_units]))
    obtain ⟨c, hc⟩ := hdvd
    have hm : 2 * Nat.card L ≤ p - 1 := by
      have hc2 : 2 ≤ c := by
        by_contra h
        interval_cases c <;> omega
      rw [hc, mul_comm]
      exact Nat.mul_le_mul_left _ hc2
    obtain ⟨a, b, hab⟩ := exists_eq_mul_add_of_sub_pow_eq (f := f) Nat.card_pos hm fun x y => by
      obtain ⟨k, hk, h⟩ := hf x y
      have h2 : k ^ Nat.card L = 1 := by
        have := pow_card_eq_one' (x := (⟨k, hk⟩ : L))
        exact congrArg Subtype.val this
      rw [h, mul_pow, ← Units.val_pow_eq_pow_val, h2, Units.val_one, one_mul]
    have hb : b = 0 := by
      have := hab 0
      rw [h0, mul_zero, zero_add] at this
      exact this.symm
    have ha : a = 1 := by
      have := hab 1
      rw [h1, mul_one, hb, add_zero] at this
      exact this.symm
    rw [hab, ha, hb, one_mul, add_zero]
  · have h4 : ∀ q : ℕ, 2 ≤ q → q ≤ 3 → ∀ k k' : (ZMod q)ˣ, k ≠ 1 → k' ≠ 1 → k = k' := by
      intro q hq2 hq3
      interval_cases q <;> decide
    exact eq_self_of_subsingleton_ne_one (fun k _ k' _ => h4 p hp.two_le h3 k k') h0 h1 hf x

/-- A map of `ZMod n` that fixes `0` and `1`, and respects differences up to multipliers in `K`, is
the identity, when `K` has no `w ≠ 1` with `(w - 1) ^ 2 = 0` and does not contain all the units that
are `1` modulo `n / p`, for a prime `p > 3` that divides `n` exactly once. -/
theorem eq_self_of_sub_eq_mul_sub {n : ℕ} (hn : n ≠ 0) {K : Subgroup (ZMod n)ˣ}
    (hK : ∀ w ∈ K, ((w : ZMod n) - 1) * (w - 1) = 0 → w = 1)
    (hK' : ∀ p, p.Prime → 3 < p → ∀ hpn : p ∣ n, ¬ p ∣ n / p →
      ∃ u : (ZMod n)ˣ, castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) u = 1 ∧ u ∉ K)
    {f : ZMod n → ZMod n} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hf : ∀ x y, ∃ k ∈ K, f x - f y = k * (x - y)) (x : ZMod n) : f x = x := by
  have : NeZero n := ⟨hn⟩
  have hcast : ∀ y : ZMod n, y = (y.val : ZMod n) := fun y => by
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [← sub_eq_zero, hcast (f x - x), ZMod.natCast_eq_zero_iff, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hj
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hje : j ≤ e := by
    by_contra h
    refine hm ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp ?_)
    rw [← hnm, ← pow_succ]
    exact (pow_dvd_pow p (by omega)).trans hj
  refine (pow_dvd_pow p hje).trans ?_
  -- the component at `p`
  have hloc : ∀ a : ℕ, a = p ^ e → ∀ hab : a.Coprime m, ∀ hn' : n = a * m,
      (∀ L : Subgroup (ZMod a)ˣ,
        (∀ u ∈ L, ∃ k ∈ K, castHom (hn' ▸ dvd_mul_right a m) (ZMod a) k = u ∧
          (((u : ZMod a) - 1) * (u - 1) = 0 → ((k : ZMod n) - 1) * (k - 1) = 0)) →
        (∀ k : (ZMod n)ˣ, castHom (hn' ▸ dvd_mul_left m a) (ZMod m) k = 1 →
          Units.map (castHom (hn' ▸ dvd_mul_right a m) (ZMod a)).toMonoidHom k ∈ L → k ∈ K) →
        ∀ g : ZMod a → ZMod a, g 0 = 0 → g 1 = 1 →
          (∀ x y, ∃ k ∈ L, g x - g y = k * (x - y)) → ∀ x, g x = x) →
      a ∣ (f x - x).val := by
    rintro a - hab rfl hL
    let c := chineseRemainder hab
    have hc1 : ∀ y : ZMod (a * m), (c y).1 = castHom (dvd_mul_right a m) (ZMod a) y := fun y => by
      rw [hcast y, map_natCast, map_natCast, Prod.fst_natCast]
    have hc2 : ∀ y : ZMod (a * m), (c y).2 = castHom (dvd_mul_left m a) (ZMod m) y := fun y => by
      rw [hcast y, map_natCast, map_natCast, Prod.snd_natCast]
    let ψ : (ZMod a)ˣ →* (ZMod (a * m))ˣ := (Units.map c.symm.toRingHom.toMonoidHom).comp
      (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inl _ _))
    have hψ : ∀ u, c (ψ u : ZMod (a * m)) = ((u : ZMod a), (1 : ZMod m)) := fun u =>
      c.apply_symm_apply _
    let g : ZMod a → ZMod a := fun u => (c (f (c.symm (u, 1)))).1
    -- the component at `p` of `f y` depends only on that of `y`
    have hg : ∀ y, (c (f y)).1 = g (c y).1 := fun y => by
      obtain ⟨k, -, h⟩ := hf y (c.symm ((c y).1, 1))
      have h2 := congrArg (fun z => (c z).1) h
      simp only [map_sub, map_mul, RingEquiv.apply_symm_apply, Prod.fst_sub, Prod.fst_mul,
        sub_self, mul_zero] at h2
      exact sub_eq_zero.mp h2
    have hg0 : ∀ u, (c (f (c.symm (u, 0)))).2 = 0 := fun u => by
      obtain ⟨k, -, h⟩ := hf (c.symm (u, 0)) 0
      have h2 := congrArg (fun z => (c z).2) h
      simpa [h0] using h2
    have hg1 : ∀ u, (c (f (c.symm (u, 1)))).2 = 1 := fun u => by
      obtain ⟨k, -, h⟩ := hf (c.symm (u, 1)) 1
      have h2 := congrArg (fun z => (c z).2) h
      simp only [h1, map_sub, map_mul, map_one, RingEquiv.apply_symm_apply, Prod.snd_sub,
        Prod.snd_mul, Prod.snd_one, sub_self, mul_zero] at h2
      exact sub_eq_zero.mp h2
    have hfin := hL (K.comap ψ) (fun u hu => ⟨ψ u, hu, by rw [← hc1, hψ], fun h => by
        apply c.injective
        rw [map_mul, map_sub, hψ, map_one, map_zero]
        exact Prod.ext h (by simp)⟩)
      (fun k hk1 hk => by
        have h2 : ψ (Units.map (castHom (dvd_mul_right a m) (ZMod a)).toMonoidHom k) = k := by
          refine Units.ext (c.injective ?_)
          rw [hψ]
          exact Prod.ext (hc1 _).symm (by rw [hc2, hk1])
        rw [← h2]
        exact hk) g
      (by
        have := hg 0
        rw [h0, map_zero] at this
        exact this.symm)
      (by
        have := hg 1
        rw [h1, map_one] at this
        exact this.symm)
      (fun u v => by
        obtain ⟨k, hk, h⟩ := hf (c.symm (u, 1)) (c.symm (v, 0))
        have h3 : (c k).2 = 1 := by
          have h2 := congrArg (fun z => (c z).2) h
          simpa [hg0, hg1] using h2.symm
        have h4 : ψ (Units.map (castHom (dvd_mul_right a m) (ZMod a)).toMonoidHom k) = k := by
          refine Units.ext (c.injective ?_)
          rw [hψ]
          exact Prod.ext (hc1 _).symm h3.symm
        refine ⟨_, show ψ _ ∈ K by rw [h4]; exact hk, ?_⟩
        have h2 := congrArg (fun z => (c z).1) h
        simp only [map_sub, map_mul, RingEquiv.apply_symm_apply, Prod.fst_sub, Prod.fst_mul,
          hg (c.symm (v, 0))] at h2
        rw [h2, hc1]
        rfl)
    have h2 : (c (f x - x)).1 = 0 := by
      rw [map_sub, Prod.fst_sub, hg, hfin, sub_self]
    rwa [hc1, hcast (f x - x), map_natCast, ZMod.natCast_eq_zero_iff] at h2
  have hcop : (p ^ e).Coprime m := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hm)
  rcases Nat.lt_or_ge e 2 with he | he
  · interval_cases e
    · simp
    · rw [pow_one] at hnm hcop ⊢
      obtain rfl : m = n / p := by rw [hnm, Nat.mul_div_cancel_left _ hp.pos]
      refine hloc p (pow_one p).symm hcop hnm fun L _ hL2 g hg0 hg1 hg => ?_
      refine eq_self_of_prime hp (fun h3 hLt => ?_) hg0 hg1 hg
      obtain ⟨u, hu1, hu⟩ := hK' p hp h3 ⟨_, hnm⟩ hm
      exact hu (hL2 u hu1 (hLt ▸ Subgroup.mem_top _))
  · refine hloc _ rfl hcop hnm fun L hL1 _ g hg0 hg1 hg => ?_
    refine eq_self_of_prime_pow hp he (fun w hw hw1 => ?_) hg0 hg1 hg
    have hz : (p : ZMod (p ^ e)) ^ (e - 1) * p ^ (e - 1) = 0 := by
      rw [← pow_add]
      exact pow_eq_zero_of_le (show e ≤ e - 1 + (e - 1) by omega)
        (by rw [← Nat.cast_pow, ZMod.natCast_self])
    obtain ⟨k, hk, hk1, hk2⟩ := hL1 w hw
    have hk3 : k = 1 := hK k hk (hk2 (by rw [hw1, add_sub_cancel_left, hz]))
    rw [hk3, Units.val_one, map_one, hw1, eq_comm, add_eq_left, ← Nat.cast_pow,
      ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hk1
    omega

end ZMod
