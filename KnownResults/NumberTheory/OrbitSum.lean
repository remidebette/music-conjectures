module

public import KnownResults.NumberTheory.ShortCyclotomicSum
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.ZMod.Units

/-!
# Sums of roots of unity over an orbit

Let `ζ` be a primitive `n`-th root of unity in characteristic 0 and `Δ` a group of units modulo `n`.
The sum of `ζ ^ (σ * u)` for `u` in `Δ` runs over the orbit of `ζ ^ σ` (`ZMod.orbitSum`). The group
is *free* when none of its elements but `1` is congruent to `1` modulo `n / q`, for a prime `q`
whose square divides `n` (`ZMod.IsFreeOrbit`): then no orbit of primitive roots is a union of cosets
of the group of the `q`-th roots of unity.

**If `Δ` is free, its orbit sums are not zero** (`ZMod.orbitSum_ne_zero`), **and two orbits with the
same sum are equal** (`ZMod.mem_of_orbitSum_eq`).

The proof takes the largest prime `p` that divides `n` and writes `n = p ^ r * m`. The orbit sum
becomes a sum of powers of a primitive `p ^ r`-th root of unity, whose coefficients are orbit sums
modulo `m`, not zero by induction. In a vanishing sum these coefficients have period `p ^ (r - 1)`,
which would put in `Δ` an element other than `1` congruent to `1` modulo `n / p`.

**Source.** K. H. Leung and S. H. Man, "On Schur rings over cyclic groups, II", J. Algebra 183
(1996) 273–285, Proposition 2.10, pp. 278–279.
-/

@[expose] public section

open Finset IntermediateField

namespace ZMod

variable {L : Type*} [Field L] [CharZero L]

open Classical in
/-- The sum of `ζ ^ (σ * u)` over the `u` in `Δ`. -/
noncomputable def orbitSum {n : ℕ} [NeZero n] (ζ : L) (Δ : Subgroup (ZMod n)ˣ)
    (σ : (ZMod n)ˣ) : L :=
  ∑ u ∈ {u | u ∈ Δ}, ζ ^ ((σ * u : (ZMod n)ˣ) : ZMod n).val

/-- No element of `Δ` but `1` is congruent to `1` modulo `n / q`, when the square of the prime `q`
divides `n`. -/
def IsFreeOrbit {n : ℕ} (Δ : Subgroup (ZMod n)ˣ) : Prop :=
  ∀ (q d : ℕ) (hd : d ∣ n), q.Prime → q ∣ d → n = q * d → ∀ u ∈ Δ, unitsMap hd u = 1 → u = 1

section Split

variable {N m : ℕ} [NeZero N] [NeZero m]

/-- A unit modulo `N * m` is determined by its classes modulo `N` and `m`. -/
theorem unitsMap_ext (h : N.Coprime m) {u v : (ZMod (N * m))ˣ}
    (h₁ : unitsMap (dvd_mul_right N m) u = unitsMap (dvd_mul_right N m) v)
    (h₂ : unitsMap (dvd_mul_left m N) u = unitsMap (dvd_mul_left m N) v) : u = v := by
  have e₁ := congrArg Units.val h₁
  have e₂ := congrArg Units.val h₂
  simp only [unitsMap_val] at e₁ e₂
  apply Units.ext
  have : NeZero (N * m) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne m)⟩
  rw [← natCast_zmod_val (u : ZMod (N * m)), ← natCast_zmod_val (v : ZMod (N * m)),
    natCast_eq_natCast_iff, ← Nat.modEq_and_modEq_iff_modEq_mul h]
  rw [← natCast_val, ← natCast_val, natCast_eq_natCast_iff] at e₁ e₂
  exact ⟨e₁, e₂⟩

omit [CharZero L] in
/-- A primitive root of unity of order `N * m` is a product of one of order `N` and one of order
`m`, compatibly with the units. -/
theorem exists_primitiveRoot_split (h : N.Coprime m) {ζ : L} (hζ : IsPrimitiveRoot ζ (N * m)) :
    ∃ a b : L, IsPrimitiveRoot a N ∧ IsPrimitiveRoot b m ∧ ∀ u : (ZMod (N * m))ˣ,
      ζ ^ (u : ZMod (N * m)).val = a ^ (unitsMap (dvd_mul_right N m) u : ZMod N).val *
        b ^ (unitsMap (dvd_mul_left m N) u : ZMod m).val := by
  have hN := NeZero.pos N
  have hm := NeZero.pos m
  obtain ⟨e, he₁, he₂⟩ := Nat.chineseRemainder h 1 0
  obtain ⟨f, hf₁, hf₂⟩ := Nat.chineseRemainder h 0 1
  have prim : ∀ {A B e : ℕ}, 0 < A → 0 < B → IsPrimitiveRoot ζ (A * B) → e ≡ 1 [MOD A] →
      e ≡ 0 [MOD B] → IsPrimitiveRoot (ζ ^ e) A := by
    intro A B e hA hB hζ h1 h0
    obtain ⟨k, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp h0
    have h3 : IsPrimitiveRoot (ζ ^ B) A := hζ.pow (Nat.mul_pos hA hB) (mul_comm A B)
    rw [pow_mul]
    refine h3.pow_of_coprime k ?_
    have h4 : (B * k).Coprime A := by
      have := h1.gcd_eq
      rwa [Nat.gcd_one_left] at this
    exact h4.coprime_mul_left
  have ha := prim hN hm hζ he₁ he₂
  have hb := prim hm hN (mul_comm N m ▸ hζ) hf₂ hf₁
  refine ⟨ζ ^ e, ζ ^ f, ha, hb, fun u => ?_⟩
  have hef : ζ ^ (e + f) = ζ := by
    have : e + f ≡ 1 [MOD N * m] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨by simpa using he₁.add hf₁, by simpa using he₂.add hf₂⟩
    rw [pow_eq_pow_of_modEq this hζ.pow_eq_one, pow_one]
  have red : ∀ {A : ℕ} [NeZero A] (hA : A ∣ N * m) {x : L}, IsPrimitiveRoot x A →
      x ^ (unitsMap hA u : ZMod A).val = x ^ (u : ZMod (N * m)).val := by
    intro A _ hA x hx
    refine pow_eq_pow_of_modEq ?_ hx.pow_eq_one
    rw [← natCast_eq_natCast_iff, natCast_zmod_val, unitsMap_val, natCast_val]
  rw [red _ ha, red _ hb, ← mul_pow, ← pow_add, hef]

/-- The elements of `Δ` congruent to `1` modulo `N`, seen modulo `m`. -/
def fiberGroup (Δ : Subgroup (ZMod (N * m))ˣ) : Subgroup (ZMod m)ˣ :=
  (Δ ⊓ (unitsMap (dvd_mul_right N m)).ker).map (unitsMap (dvd_mul_left m N))

omit [NeZero N] [NeZero m] in
theorem mem_fiberGroup {Δ : Subgroup (ZMod (N * m))ˣ} {v : (ZMod m)ˣ} :
    v ∈ fiberGroup Δ ↔ ∃ u ∈ Δ, unitsMap (dvd_mul_right N m) u = 1 ∧
      unitsMap (dvd_mul_left m N) u = v := by
  simp [fiberGroup, Subgroup.mem_map, and_assoc]

theorem IsFreeOrbit.fiberGroup {Δ : Subgroup (ZMod (N * m))ˣ} (h : N.Coprime m)
    (hΔ : IsFreeOrbit Δ) : IsFreeOrbit (fiberGroup Δ) := by
  intro q d hd hq hqd hn v hv hv1
  obtain ⟨u, hu, h1, rfl⟩ := mem_fiberGroup.mp hv
  have hd' : N * d ∣ N * m := Nat.mul_dvd_mul_left N hd
  have : NeZero d := ⟨fun h0 => NeZero.ne m (by rw [hn, h0, mul_zero])⟩
  have hcop : N.Coprime d := h.coprime_dvd_right hd
  have : u = 1 := by
    refine hΔ q (N * d) hd' hq (hqd.mul_left N) (by rw [hn]; ring) u hu ?_
    refine unitsMap_ext hcop ?_ ?_
    · rw [map_one, ← h1]
      exact DFunLike.congr_fun (unitsMap_comp (dvd_mul_right N d) hd') u
    · rw [map_one, ← hv1]
      exact (DFunLike.congr_fun (unitsMap_comp (dvd_mul_left d N) hd') u).trans
        (DFunLike.congr_fun (unitsMap_comp hd (dvd_mul_left m N)) u).symm
  rw [this, map_one]

open Classical in
/-- The part of an orbit sum over the elements of class `j` modulo `N`. -/
noncomputable def fiberSum (b : L) (Δ : Subgroup (ZMod (N * m))ˣ) (σ : (ZMod (N * m))ˣ) (j : ℕ) :
    L :=
  have : NeZero (N * m) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne m)⟩
  ∑ u ∈ {u | u ∈ Δ ∧ (unitsMap (dvd_mul_right N m) (σ * u) : ZMod N).val = j},
    b ^ (unitsMap (dvd_mul_left m N) (σ * u) : ZMod m).val

omit [CharZero L] in
theorem exists_of_fiberSum_ne_zero {b : L} {Δ : Subgroup (ZMod (N * m))ˣ} {σ : (ZMod (N * m))ˣ}
    {j : ℕ} (h : fiberSum b Δ σ j ≠ 0) :
    ∃ u ∈ Δ, (unitsMap (dvd_mul_right N m) (σ * u) : ZMod N).val = j := by
  classical
  obtain ⟨u, hu, -⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, (mem_filter.mp hu).2⟩

omit [CharZero L] in
/-- The part of an orbit sum over one class modulo `N` is an orbit sum modulo `m`. -/
theorem fiberSum_eq_orbitSum (h : N.Coprime m) (b : L) {Δ : Subgroup (ZMod (N * m))ˣ}
    (σ : (ZMod (N * m))ˣ) {u₀ : (ZMod (N * m))ˣ} (hu₀ : u₀ ∈ Δ) :
    fiberSum b Δ σ (unitsMap (dvd_mul_right N m) (σ * u₀) : ZMod N).val =
      orbitSum b (fiberGroup Δ) (unitsMap (dvd_mul_left m N) (σ * u₀)) := by
  have : NeZero (N * m) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne m)⟩
  classical
  unfold fiberSum orbitSum
  refine sum_bij (fun u _ => unitsMap (dvd_mul_left m N) (u₀⁻¹ * u)) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu, hj⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, mem_fiberGroup.mpr
      ⟨u₀⁻¹ * u, Δ.mul_mem (Δ.inv_mem hu₀) hu, ?_, rfl⟩⟩
    have h1 := Units.ext (val_injective N hj)
    rw [map_mul, map_mul] at h1
    rw [map_mul, map_inv, mul_left_cancel h1, inv_mul_cancel]
  · intro u hu v hv huv
    have h1 := Units.ext (val_injective N
      ((mem_filter.mp hu).2.2.trans (mem_filter.mp hv).2.2.symm))
    rw [map_mul, map_mul] at h1 huv
    exact unitsMap_ext h (mul_left_cancel h1) (mul_left_cancel huv)
  · intro v hv
    obtain ⟨u, hu, h1, rfl⟩ := mem_fiberGroup.mp (mem_filter.mp hv).2
    refine ⟨u₀ * u, mem_filter.mpr ⟨mem_univ _, Δ.mul_mem hu₀ hu, ?_⟩, ?_⟩
    · rw [← mul_assoc, map_mul _ (σ * u₀), h1, mul_one]
    · rw [inv_mul_cancel_left]
  · intro u _
    rw [← map_mul, mul_assoc, mul_inv_cancel_left]

omit [CharZero L] in
/-- An orbit sum is a sum of powers of a primitive `N`-th root of unity, with the sums over the
classes modulo `N` as coefficients. -/
theorem orbitSum_eq_sum_fiberSum [NeZero (N * m)] {ζ a b : L}
    (hab : ∀ u : (ZMod (N * m))ˣ, ζ ^ (u : ZMod (N * m)).val =
      a ^ (unitsMap (dvd_mul_right N m) u : ZMod N).val *
        b ^ (unitsMap (dvd_mul_left m N) u : ZMod m).val)
    (Δ : Subgroup (ZMod (N * m))ˣ) (σ : (ZMod (N * m))ˣ) :
    orbitSum ζ Δ σ = ∑ j ∈ range N, fiberSum b Δ σ j * a ^ j := by
  classical
  unfold orbitSum fiberSum
  rw [← sum_fiberwise_of_maps_to (t := range N)
    (g := fun u => (unitsMap (dvd_mul_right N m) (σ * u) : ZMod N).val)
    fun u _ => mem_range.mpr (val_lt _)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, filter_filter]
  refine sum_congr (by congr) fun u hu => ?_
  rw [hab, mul_comm, (mem_filter.mp hu).2.2]

theorem fiberSum_mem_adjoin (b : L) (Δ : Subgroup (ZMod (N * m))ˣ) (σ : (ZMod (N * m))ˣ) (j : ℕ) :
    fiberSum b Δ σ j ∈ ℚ⟮b⟯ :=
  sum_mem fun _ _ => pow_mem (mem_adjoin_simple_self ℚ b) _

end Split

/-- A prime larger than all the prime factors of `m` does not divide the number of units modulo
`m`. -/
theorem coprime_totient_of_lt {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (h : ∀ q, q.Prime → q ∣ m → q < p) : p.Coprime m.totient := by
  rw [hp.coprime_iff_not_dvd, Nat.totient_eq_prod_factorization hm, Finsupp.prod,
    hp.prime.dvd_finsetProd_iff]
  rintro ⟨q, hq, hdvd⟩
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hlt := h q hq' (Nat.dvd_of_mem_primeFactors hq)
  rcases hp.dvd_mul.mp hdvd with h1 | h1
  · exact hlt.ne' ((Nat.prime_dvd_prime_iff_eq hp hq').mp (hp.dvd_of_dvd_pow h1))
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq'.one_lt) h1
    omega

/-- A unit modulo `p ^ (s + 1)` congruent to `1` modulo `p ^ s`, with `s ≥ 1`, has `p`-th power
`1`. -/
theorem pow_prime_eq_one {p s : ℕ} (hs : s ≠ 0) (w : (ZMod (p ^ (s + 1)))ˣ)
    (hw : unitsMap (pow_dvd_pow p s.le_succ) w = 1) : w ^ p = 1 := by
  obtain ⟨z, hz⟩ := intCast_surjective (w : ZMod (p ^ (s + 1)))
  have h1 : ((p ^ s : ℕ) : ℤ) ∣ z - 1 := by
    have h2 := congrArg Units.val hw
    rw [unitsMap_val, ← hz, cast_intCast (pow_dvd_pow p s.le_succ), Units.val_one] at h2
    rw [← intCast_zmod_eq_zero_iff_dvd]
    push_cast at h2 ⊢
    rw [h2, sub_self]
  have h3 : (p : ℤ) ∣ ∑ i ∈ range p, z ^ i := by
    have h4 : (p : ℤ) ∣ z - 1 := (Int.natCast_dvd_natCast.mpr (dvd_pow_self p hs)).trans h1
    have h5 : (p : ℤ) ∣ ∑ i ∈ range p, (z ^ i - 1) :=
      dvd_sum fun i _ => h4.trans (by simpa using sub_dvd_pow_sub_pow z 1 i)
    rw [sum_sub_distrib] at h5
    simpa using h5
  have h6 : ((p ^ (s + 1) : ℕ) : ℤ) ∣ z ^ p - 1 := by
    rw [← geom_sum_mul, pow_succ', Nat.cast_mul]
    exact mul_dvd_mul h3 h1
  refine Units.ext ?_
  rw [← intCast_zmod_eq_zero_iff_dvd] at h6
  push_cast [hz] at h6
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact sub_eq_zero.mp h6

/-- In a free group of units modulo `p ^ (s + 1) * m`, with `s ≥ 1` and `p` larger than the prime
factors of `m`, an element congruent to `1` modulo `p ^ s` is so modulo `p ^ (s + 1)`. -/
theorem IsFreeOrbit.unitsMap_eq_one {p s m : ℕ} [NeZero m] (hp : p.Prime) (hs : s ≠ 0)
    (hpm : p.Coprime m) (hlt : ∀ q, q.Prime → q ∣ m → q < p)
    {Δ : Subgroup (ZMod (p ^ (s + 1) * m))ˣ} (hΔ : IsFreeOrbit Δ) {w : (ZMod (p ^ (s + 1) * m))ˣ}
    (hw : w ∈ Δ) (h : unitsMap (pow_dvd_pow p s.le_succ)
      (unitsMap (dvd_mul_right (p ^ (s + 1)) m) w) = 1) :
    unitsMap (dvd_mul_right (p ^ (s + 1)) m) w = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd : p ^ s * m ∣ p ^ (s + 1) * m := Nat.mul_dvd_mul_right (pow_dvd_pow p s.le_succ) m
  have h1 : w ^ m.totient = 1 := by
    refine hΔ p (p ^ s * m) hd hp ((dvd_pow_self p hs).mul_right m) (by ring) _
      (Δ.pow_mem hw _) ?_
    refine unitsMap_ext (hpm.pow_left s) ?_ ?_
    · have h2 : unitsMap (dvd_mul_right (p ^ s) m) (unitsMap hd w) = 1 := by
        rw [← h]
        exact (DFunLike.congr_fun (unitsMap_comp (dvd_mul_right (p ^ s) m) hd) w).trans
          (DFunLike.congr_fun (unitsMap_comp (pow_dvd_pow p s.le_succ)
            (dvd_mul_right (p ^ (s + 1)) m)) w).symm
      rw [map_pow, map_pow, h2, one_pow, map_one]
    · rw [map_pow, map_pow, pow_totient, map_one]
  have h3 := congrArg (unitsMap (dvd_mul_right (p ^ (s + 1)) m)) h1
  rw [map_pow, map_one] at h3
  have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (pow_prime_eq_one hs _ h))
    (orderOf_dvd_of_pow_eq_one h3)
  rw [(coprime_totient_of_lt hp (NeZero.ne m) hlt).gcd_eq_one, Nat.dvd_one] at h4
  exact orderOf_eq_one_iff.mp h4

/-- There is a unit modulo `p ^ (s + 1)`, other than `1`, congruent to `1` modulo `p ^ s`. -/
theorem exists_unitsMap_eq_one {p s : ℕ} (hp : p.Prime) (hs : s ≠ 0) :
    ∃ x : (ZMod (p ^ (s + 1)))ˣ, unitsMap (pow_dvd_pow p s.le_succ) x = 1 ∧ x ≠ 1 := by
  have hps : 0 < p ^ s := pow_pos hp.pos s
  have hcop : (1 + p ^ s).Coprime (p ^ (s + 1)) := by
    refine Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr ?_)))
    intro h
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_left (dvd_pow_self p hs)).mp h))
  refine ⟨unitOfCoprime _ hcop, Units.ext ?_, fun h => ?_⟩
  · rw [unitsMap_val, coe_unitOfCoprime, cast_natCast (pow_dvd_pow p s.le_succ)]
    simp
  · have h1 := congrArg Units.val h
    rw [coe_unitOfCoprime, Units.val_one] at h1
    replace h1 := (natCast_eq_natCast_iff (1 + p ^ s) 1 _).mp (by rw [h1, Nat.cast_one])
    have h2 := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mp h1.symm
    rw [Nat.add_sub_cancel_left] at h2
    have h3 := Nat.le_of_dvd hps h2
    rw [pow_succ] at h3
    nlinarith [hp.two_le]

/-- The induction behind `orbitSum_ne_zero` and `mem_of_orbitSum_eq`: from `m` to
`p ^ (s + 1) * m`, for a prime `p` larger than the prime factors of `m`. -/
theorem orbitSum_step {p s m : ℕ} [NeZero m] [NeZero (p ^ (s + 1) * m)] (hp : p.Prime)
    (hpm : p.Coprime m) (hlt : ∀ q, q.Prime → q ∣ m → q < p)
    (ih : ∀ {b : L}, IsPrimitiveRoot b m → ∀ B : Subgroup (ZMod m)ˣ, IsFreeOrbit B →
      (∀ σ, orbitSum b B σ ≠ 0) ∧ ∀ σ τ, orbitSum b B σ = orbitSum b B τ → σ⁻¹ * τ ∈ B)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (s + 1) * m)) (Δ : Subgroup (ZMod (p ^ (s + 1) * m))ˣ)
    (hΔ : IsFreeOrbit Δ) :
    (∀ σ, orbitSum ζ Δ σ ≠ 0) ∧ ∀ σ τ, orbitSum ζ Δ σ = orbitSum ζ Δ τ → σ⁻¹ * τ ∈ Δ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN : (p ^ (s + 1)).Coprime m := hpm.pow_left _
  have hps : 0 < p ^ s := pow_pos hp.pos s
  obtain ⟨a, b, ha, hb, hab⟩ := exists_primitiveRoot_split hN hζ
  obtain ⟨ih₀, ih₁⟩ := ih hb (fiberGroup Δ) (hΔ.fiberGroup hN)
  set π₁ := unitsMap (dvd_mul_right (p ^ (s + 1)) m) with hπ₁
  set π₂ := unitsMap (dvd_mul_left m (p ^ (s + 1))) with hπ₂
  -- the coefficients of a vanishing sum have period `p ^ s`
  have per : ∀ f : ℕ → L, (∀ j, f j ∈ ℚ⟮b⟯) → ∑ j ∈ range (p ^ (s + 1)), f j * a ^ j = 0 →
      ∀ y : (ZMod (p ^ (s + 1)))ˣ, f (y : ZMod (p ^ (s + 1))).val =
        f ((y : ZMod (p ^ (s + 1))).val % p ^ s) := by
    intro f hf h0 y
    have hi : (y : ZMod (p ^ (s + 1))).val / p ^ s < p :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact val_lt _)
    rw [← hb.coeff_add_of_sum_eq_zero hp ha (NeZero.pos m) hpm.symm hf h0 hi (Nat.mod_lt _ hps),
      Nat.mod_add_div']
  have per' : ∀ f : ℕ → L, (∀ j, f j ∈ ℚ⟮b⟯) → ∑ j ∈ range (p ^ (s + 1)), f j * a ^ j = 0 →
      ∀ y x : (ZMod (p ^ (s + 1)))ˣ, unitsMap (pow_dvd_pow p s.le_succ) x = 1 →
        f ((y * x : (ZMod (p ^ (s + 1)))ˣ) : ZMod (p ^ (s + 1))).val =
          f (y : ZMod (p ^ (s + 1))).val := by
    intro f hf h0 y x hx
    rw [per f hf h0, per f hf h0 y]
    congr 1
    have h1 : unitsMap (pow_dvd_pow p s.le_succ) (y * x) =
        unitsMap (pow_dvd_pow p s.le_succ) y := by rw [map_mul, hx, mul_one]
    have h2 := congrArg Units.val h1
    rwa [unitsMap_val, unitsMap_val, ← natCast_val, ← natCast_val, natCast_eq_natCast_iff] at h2
  have hmod : s = 0 → ∀ v, v % p ^ s = 0 := by
    rintro rfl v
    rw [pow_zero, Nat.mod_one]
  have zero : ∀ σ, s = 0 → fiberSum b Δ σ 0 = 0 := by
    rintro σ rfl
    by_contra h
    obtain ⟨u, -, hu⟩ := exists_of_fiberSum_ne_zero h
    have : Fact (1 < p ^ (0 + 1)) := ⟨by simpa using hp.one_lt⟩
    exact (Units.ne_zero _) ((val_eq_zero _).mp hu)
  -- where a coefficient is not zero, up to an element congruent to `1` modulo `p ^ s`
  have ex : ∀ σ (y : (ZMod (p ^ (s + 1)))ˣ),
      fiberSum b Δ σ (y : ZMod (p ^ (s + 1))).val ≠ 0 → ∃ u ∈ Δ, π₁ (σ * u) = y := by
    intro σ y h
    obtain ⟨u, hu, hy⟩ := exists_of_fiberSum_ne_zero h
    exact ⟨u, hu, Units.ext (val_injective _ hy)⟩
  have uniq : s ≠ 0 → ∀ σ (y x : (ZMod (p ^ (s + 1)))ˣ), unitsMap (pow_dvd_pow p s.le_succ) x = 1 →
      fiberSum b Δ σ (y : ZMod (p ^ (s + 1))).val ≠ 0 →
      fiberSum b Δ σ ((y * x : (ZMod (p ^ (s + 1)))ˣ) : ZMod (p ^ (s + 1))).val ≠ 0 → x = 1 := by
    intro hs σ y x hx h1 h2
    obtain ⟨u, hu, huy⟩ := ex σ _ h1
    obtain ⟨v, hv, hvy⟩ := ex σ _ h2
    have h3 : π₁ (u⁻¹ * v) = x := by
      rw [← huy, map_mul, map_mul, mul_assoc] at hvy
      rw [map_mul, map_inv, mul_left_cancel hvy, inv_mul_cancel_left]
    rw [← h3]
    exact hΔ.unitsMap_eq_one hp hs hpm hlt (Δ.mul_mem (Δ.inv_mem hu) hv) (by rw [← hπ₁, h3, hx])
  have self : ∀ σ, fiberSum b Δ σ (π₁ σ : ZMod (p ^ (s + 1))).val ≠ 0 := by
    intro σ
    have h := fiberSum_eq_orbitSum hN b σ Δ.one_mem
    rw [mul_one] at h
    rw [h]
    exact ih₀ _
  refine ⟨fun σ h0 => ?_, fun σ τ h0 => ?_⟩
  · rw [orbitSum_eq_sum_fiberSum hab] at h0
    rcases eq_or_ne s 0 with hs | hs
    · refine self σ ?_
      rw [per _ (fiberSum_mem_adjoin b Δ σ) h0, hmod hs]
      exact zero σ hs
    · obtain ⟨x, hx, hx1⟩ := exists_unitsMap_eq_one hp hs
      refine hx1 (uniq hs σ (π₁ σ) x hx (self σ) ?_)
      rw [per' _ (fiberSum_mem_adjoin b Δ σ) h0 _ _ hx]
      exact self σ
  · rw [orbitSum_eq_sum_fiberSum hab, orbitSum_eq_sum_fiberSum hab, ← sub_eq_zero,
      ← sum_sub_distrib] at h0
    simp only [← sub_mul] at h0
    let f : ℕ → L := fun j => fiberSum b Δ σ j - fiberSum b Δ τ j
    have hf : ∀ j, f j ∈ ℚ⟮b⟯ := fun j =>
      sub_mem (fiberSum_mem_adjoin b Δ σ j) (fiberSum_mem_adjoin b Δ τ j)
    have hz : f (π₁ σ : ZMod (p ^ (s + 1))).val = 0 := by
      rcases eq_or_ne s 0 with hs | hs
      · rw [per f hf h0, hmod hs]
        simp only [f, zero _ hs, sub_self]
      by_contra hne
      obtain ⟨x, hx, hx1⟩ := exists_unitsMap_eq_one hp hs
      -- moving by such an element `x` goes from the orbit of `σ` to that of `τ`
      have move : ∀ x, unitsMap (pow_dvd_pow p s.le_succ) x = 1 → x ≠ 1 →
          fiberSum b Δ σ ((π₁ σ * x : (ZMod (p ^ (s + 1)))ˣ) : ZMod (p ^ (s + 1))).val = 0 ∧
          fiberSum b Δ τ ((π₁ σ * x : (ZMod (p ^ (s + 1)))ˣ) : ZMod (p ^ (s + 1))).val =
            - f (π₁ σ : ZMod (p ^ (s + 1))).val := by
        intro x hx hx1
        have h1 := by_contra fun h => hx1 (uniq hs σ (π₁ σ) x hx (self σ) h)
        refine ⟨h1, ?_⟩
        rw [← per' f hf h0 (π₁ σ) x hx]
        change _ = -(fiberSum b Δ σ _ - fiberSum b Δ τ _)
        rw [h1, zero_sub, neg_neg]
      have h1 := (move x hx hx1).2
      have h1' : fiberSum b Δ τ
          ((π₁ σ * x : (ZMod (p ^ (s + 1)))ˣ) : ZMod (p ^ (s + 1))).val ≠ 0 := by
        rw [h1]
        exact neg_ne_zero.mpr hne
      rcases hp.eq_two_or_odd' with rfl | hodd
      · -- for `p = 2` the number `m` is `1`, and all the coefficients are equal
        have hm : m = 1 := by
          by_contra hm
          obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm
          exact absurd (hlt q hq hqm) (not_lt.mpr hq.two_le)
        have h2 : fiberSum b Δ τ (π₁ σ : ZMod (2 ^ (s + 1))).val = 0 :=
          by_contra fun h => hx1 (uniq hs τ (π₁ σ) x hx h h1')
        obtain ⟨u, hu, huy⟩ := ex τ _ h1'
        have h3 := fiberSum_eq_orbitSum hN b τ hu
        have h4 := fiberSum_eq_orbitSum hN b σ Δ.one_mem
        have : Subsingleton (ZMod m)ˣ := by subst hm; infer_instance
        rw [← hπ₁, huy, h1, Subsingleton.elim (unitsMap _ (τ * u)) (unitsMap
          (dvd_mul_left m (2 ^ (s + 1))) (σ * 1)), ← h4, mul_one] at h3
        simp only [f, h2, sub_zero] at h3
        exact self σ (self_eq_neg.mp h3.symm)
      · have hx2 : unitsMap (pow_dvd_pow p s.le_succ) (x * x) = 1 := by
          rw [map_mul, hx, mul_one]
        have hxx : x * x ≠ 1 := by
          intro h
          have h2 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (pow_prime_eq_one hs x hx))
            (orderOf_dvd_of_pow_eq_one ((pow_two x).trans h))
          rw [(Nat.coprime_two_right.mpr hodd).gcd_eq_one, Nat.dvd_one] at h2
          exact hx1 (orderOf_eq_one_iff.mp h2)
        refine hx1 (uniq hs τ (π₁ σ * x) x hx h1' ?_)
        rw [mul_assoc, (move _ hx2 hxx).2]
        exact neg_ne_zero.mpr hne
    have h1 : fiberSum b Δ σ (π₁ σ : ZMod (p ^ (s + 1))).val =
        fiberSum b Δ τ (π₁ σ : ZMod (p ^ (s + 1))).val := sub_eq_zero.mp hz
    obtain ⟨u, hu, huy⟩ := ex τ _ (h1 ▸ self σ)
    have h2 := fiberSum_eq_orbitSum hN b τ hu
    have h3 := fiberSum_eq_orbitSum hN b σ Δ.one_mem
    rw [mul_one] at h3
    rw [← hπ₁, huy, ← h1, h3] at h2
    obtain ⟨w, hw, hw1, hw2⟩ := mem_fiberGroup.mp (ih₁ _ _ h2)
    have h4 : w = σ⁻¹ * (τ * u) := by
      refine unitsMap_ext hN ?_ ?_
      · rw [map_mul, map_inv, ← hπ₁, huy, inv_mul_cancel]
        exact hw1
      · rw [hw2, map_mul _ σ⁻¹, map_inv]
    have h5 : σ⁻¹ * τ = w * u⁻¹ := by rw [h4]; group
    rw [h5]
    exact Δ.mul_mem hw (Δ.inv_mem hu)

theorem orbitSum_aux (n : ℕ) : ∀ [NeZero n] {ζ : L}, IsPrimitiveRoot ζ n →
    ∀ Δ : Subgroup (ZMod n)ˣ, IsFreeOrbit Δ →
      (∀ σ, orbitSum ζ Δ σ ≠ 0) ∧ ∀ σ τ, orbitSum ζ Δ σ = orbitSum ζ Δ τ → σ⁻¹ * τ ∈ Δ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro _ ζ hζ Δ hΔ
    rcases eq_or_ne n 1 with rfl | hn
    · refine ⟨fun σ => ?_, fun σ τ _ => ?_⟩
      · classical
        have h1 : ζ = 1 := by simpa using hζ.pow_eq_one
        simp only [orbitSum, h1, one_pow, sum_const, nsmul_eq_mul, mul_one, ne_eq,
          Nat.cast_eq_zero]
        exact (card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, Δ.one_mem⟩⟩).ne'
      · rw [Subsingleton.elim (σ⁻¹ * τ) 1]
        exact Δ.one_mem
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr
      (lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn))
    obtain ⟨p, hpn, hmax⟩ := n.primeFactors.exists_max_image id hne
    have hp := Nat.prime_of_mem_primeFactors hpn
    obtain ⟨r, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p hp.ne_one
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero ?_
      rintro rfl
      exact hpm (by simpa [hnm] using Nat.dvd_of_mem_primeFactors hpn)
    subst hnm
    have hm : m ≠ 0 := right_ne_zero_of_mul (NeZero.ne (p ^ (s + 1) * m))
    have : NeZero m := ⟨hm⟩
    refine orbitSum_step hp ((hp.coprime_iff_not_dvd).mpr hpm) (fun q hq hqm => ?_)
      (fun hb => ih m ?_ hb) hζ Δ hΔ
    · refine lt_of_le_of_ne (hmax q (Nat.mem_primeFactors.mpr
        ⟨hq, hqm.mul_left _, NeZero.ne _⟩)) ?_
      rintro rfl
      exact hpm hqm
    · exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) (Nat.one_lt_pow s.succ_ne_zero hp.one_lt)

/-- **The sum of a primitive root of unity over a free orbit is not zero.** -/
theorem orbitSum_ne_zero {n : ℕ} [NeZero n] {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    {Δ : Subgroup (ZMod n)ˣ} (hΔ : IsFreeOrbit Δ) (σ : (ZMod n)ˣ) : orbitSum ζ Δ σ ≠ 0 :=
  (orbitSum_aux n hζ Δ hΔ).1 σ

/-- **Two free orbits of the same group with the same sum are equal.** -/
theorem mem_of_orbitSum_eq {n : ℕ} [NeZero n] {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    {Δ : Subgroup (ZMod n)ˣ} (hΔ : IsFreeOrbit Δ) {σ τ : (ZMod n)ˣ}
    (h : orbitSum ζ Δ σ = orbitSum ζ Δ τ) : σ⁻¹ * τ ∈ Δ :=
  (orbitSum_aux n hζ Δ hΔ).2 σ τ h

end ZMod
