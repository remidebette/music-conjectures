module

public import KnownResultsPaperLib.Combinatorics.Additive.SandsPrimePower

/-!
# Pulse cycles of `p² q r` pulses are good (Sands' Thm 4)

On `N = p² q r` pulses (`p, q, r` distinct primes), every rhythmic tiling canon `A ⊕ B` has a
periodic voice, so no Vuza canon lives there: `isGoodClock_prime_sq_mul_prime_mul_prime`. This is
A. D. Sands, "On the factorisation of finite abelian groups II", Acta Math. Acad. Sci. Hungar. 8
(1957), Thm 4 pp. 75–78; E. Amiot, *Music Through Fourier Space* (Springer, 2016), Thm 3.30 p. 69.
The proof here is ours; notes/known/tiling-canons.md gives the route in words.

* A voice whose size divides `p²`, `q` or `r` is handled by Sands' Thm 2
  (`SandsPrimePower.lean`). What remains is the special pair `|A| = p q`, `|B| = p r`.
* **Slicing** (`isTiling_image_filter`): with `M = p² q` prime to `r`, Tijdeman's dilation puts
  `A` in the multiples of `r`; read modulo `M`, `A` tiles `ℤ/M` with each slice of `B` by its
  residue modulo `r`. Thm 2 on `ℤ/M` gives: `A` read modulo `M` is periodic, or `B` is kept by
  `N / p` (`isPeriodic_image_or_vadd_eq_self`). On both sides, the periods of `A` and `B` read
  modulo `p² q` and `p² r` have orders `p` or `q`, and `p` or `r`.
* **Orders `q` and `r`**: restricting the canon to the cosets of the multiples of `p²`
  (`isTiling_fiber`) gives canons on `ℤ/qr`, good by Sands' Thm 2, and a voice of the whole
  canon repeats (`isPeriodic_or_isPeriodic_of_fiber_card`).
* **Orders `p` and `p`** cannot happen: a count of onsets modulo `p²`
  (`mul_dvd_div_of_dvd_card_filter`).
* **Orders `p` and `r`** (and its mirror): if `A` lies in one class modulo `p`, Thm 2 on `p q r`
  pulses ends it. Otherwise the onsets of `B` with residue `0` modulo `r` form a set `T` of `p`
  onsets, one per class modulo `p`, all with one residue modulo `q`, and `D = A + T − b₀` tiles
  with a set `C` of `r` onsets of `B` (`isTiling_image_add_sub`). On the cosets of the multiples
  of `p²`, `C` is periodic, so `B` is, or `D` is kept by the shift `p² r` of order `q`
  (`isPeriodic_or_vadd_eq_self_of_castHom_eq`). In the last case a shift argument on the
  classes modulo `p²` (`vadd_eq_self_of_move`) shows that `A` repeats after `N / p`.

Built on Tijdeman's dilation `ZMod.IsTiling.dilateSetNat_left` (PaperLib,
`SubgroupReduction.lean`; AI-written, agent-reviewed; Coven–Meyerowitz, J. Algebra 212 (1999),
Lemma 2.5 p. 7).
-/

@[expose] public section

open scoped Pointwise

namespace TilingCanons

open ZMod

variable {N M n : ℕ}

/-- Chinese remainders: two pulses with the same residues modulo `M` and `n` are equal. -/
theorem eq_of_castHom_eq [NeZero N] (hN : N = M * n) (hMn : Nat.Coprime M n) (hM : M ∣ N)
    (hn : n ∣ N) {x y : ZMod N} (h1 : ZMod.castHom hM (ZMod M) x = ZMod.castHom hM (ZMod M) y)
    (h2 : ZMod.castHom hn (ZMod n) x = ZMod.castHom hn (ZMod n) y) : x = y := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val,
    ZMod.natCast_eq_natCast_iff] at h1 h2
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hMn).mp ⟨h1, h2⟩
  rw [← hN, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  exact h

/-- Chinese remainders: every pair of residues modulo `M` and `n` comes from a pulse. -/
theorem exists_castHom_eq [NeZero N] [NeZero M] [NeZero n] (hMn : Nat.Coprime M n) (hM : M ∣ N)
    (hn : n ∣ N) (y : ZMod M) (c : ZMod n) :
    ∃ x : ZMod N, ZMod.castHom hM (ZMod M) x = y ∧ ZMod.castHom hn (ZMod n) x = c := by
  obtain ⟨z, hz1, hz2⟩ := Nat.chineseRemainder hMn y.val c.val
  refine ⟨((z : ℕ) : ZMod N), ?_, ?_⟩
  · rw [map_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val y]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz1
  · rw [map_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val c]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz2

/-- **Slicing.** On `N = M n` pulses (`M` prime to `n`), let `A ⊕ B` tile with `|A|` dividing `M`.
Read modulo `M`, the onsets of `A` are distinct, and they tile `ℤ/M` with each slice
`{b ∈ B : b ≡ c (mod n)}` read modulo `M` (Tijdeman's dilation by `s ≡ 1 (mod M)`,
`s ≡ 0 (mod n)`). -/
theorem isTiling_image_filter [NeZero N] [NeZero M] [NeZero n] (hN : N = M * n)
    (hMn : Nat.Coprime M n) (hM : M ∣ N) (hn : n ∣ N) {A B : Finset (ZMod N)} (h : IsTiling A B)
    (hcard : A.card ∣ M) (c : ZMod n) :
    Set.InjOn (ZMod.castHom hM (ZMod M)) A ∧
      IsTiling (A.image (ZMod.castHom hM (ZMod M)))
        ((B.filter fun b => ZMod.castHom hn (ZMod n) b = c).image (ZMod.castHom hM (ZMod M))) := by
  classical
  set πM := ZMod.castHom hM (ZMod M)
  set πn := ZMod.castHom hn (ZMod n)
  set s := n * ((n : ZMod M)⁻¹).val
  have hsM : πM (s : ZMod N) = 1 := by
    rw [map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one n hMn.symm]
  have hsn : πn (s : ZMod N) = 0 := by
    rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hsA : Nat.Coprime s A.card := by
    have hs1 : ((s : ℕ) : ZMod M) = 1 := by rw [← hsM, map_natCast]
    have : Nat.Coprime s M :=
      (ZMod.isUnit_iff_coprime s M).mp (by rw [hs1]; exact isUnit_one)
    exact Nat.Coprime.coprime_dvd_right hcard this
  have hd := h.dilateSetNat_left hsA
  have hinj := h.injOn_dilateSetNat_left hsA
  have huniq := isTiling_iff_existsUnique.mp hd
  have hπs : ∀ a : ZMod N, πM ((s : ZMod N) * a) = πM a ∧ πn ((s : ZMod N) * a) = 0 :=
    fun a => ⟨by rw [map_mul, hsM, one_mul], by rw [map_mul, hsn, zero_mul]⟩
  have hinjM : Set.InjOn πM A := by
    intro a₁ ha₁ a₂ ha₂ h12
    apply hinj ha₁ ha₂
    exact eq_of_castHom_eq hN hMn hM hn (by rw [(hπs a₁).1, (hπs a₂).1, h12])
      (by rw [(hπs a₁).2, (hπs a₂).2])
  refine ⟨hinjM, isTiling_iff_existsUnique.mpr fun y => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := exists_castHom_eq hMn hM hn y c
  obtain ⟨⟨d, b⟩, ⟨hdb, hsum⟩, huq⟩ := huniq x
  obtain ⟨hdA, hbB⟩ := Finset.mem_product.mp hdb
  obtain ⟨a, ha, rfl⟩ := mem_dilateSetNat_iff.mp hdA
  simp only at hsum
  have hbc : πn b = c := by
    rw [← hx2, ← hsum, map_add, (hπs a).2, zero_add]
  refine ⟨(πM a, πM b), ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hbB, hbc⟩)⟩, ?_⟩, ?_⟩
  · simp only
    rw [← hx1, ← hsum, map_add, (hπs a).1]
  · rintro ⟨u, v⟩ ⟨huv, hsum'⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hb'B, hb'c⟩ := Finset.mem_filter.mp hb'
    simp only at hsum'
    have hx' : (s : ZMod N) * a' + b' = x := by
      refine eq_of_castHom_eq hN hMn hM hn ?_ ?_
      · rw [map_add, (hπs a').1, hsum', hx1]
      · rw [map_add, (hπs a').2, zero_add, hb'c, hx2]
    have := huq ((s : ZMod N) * a', b') ⟨Finset.mem_product.mpr
      ⟨mem_dilateSetNat_iff.mpr ⟨a', ha', rfl⟩, hb'B⟩, hx'⟩
    simp only [Prod.mk.injEq] at this
    rw [hinj ha' ha this.1, this.2]

/-- A shift that keeps a set of pulses, added as many times as the set has onsets, is zero
(compare the sums of the set and of its shift). -/
theorem card_nsmul_eq_zero_of_vadd_eq_self {S : Finset (ZMod M)} {t : ZMod M}
    (ht : t +ᵥ S = S) : S.card • t = 0 := by
  classical
  have hsum : ∑ x ∈ S, (t + x) = ∑ x ∈ S, x := by
    calc ∑ x ∈ S, (t + x) = ∑ x ∈ S.image (t + ·), x :=
          (Finset.sum_image (f := fun x => x) fun _ _ _ _ h => add_left_cancel h).symm
      _ = ∑ x ∈ t +ᵥ S, x := by rw [← Finset.image_vadd]; rfl
      _ = ∑ x ∈ S, x := by rw [ht]
  rw [Finset.sum_add_distrib, Finset.sum_const] at hsum
  exact add_eq_right.mp hsum

/-- A shift of prime order `p` that keeps a set keeps it also by `M/p`, which generates the same
subgroup. -/
theorem vadd_eq_self_of_nsmul_eq_zero [NeZero M] {p : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    {S : Finset (ZMod M)} {t : ZMod M} (ht0 : t ≠ 0) (hpt : p • t = 0) (ht : t +ᵥ S = S) :
    ((M / p : ℕ) : ZMod M) +ᵥ S = S := by
  -- so `t = k (M/p)` with `0 < k < p`
  have hdvd : M / p ∣ t.val := by
    have h1 : M ∣ p * t.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hpt]
    have h2 : M / p * p ∣ t.val * p := by rw [Nat.div_mul_cancel hpM, mul_comm]; exact h1
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos h2
  obtain ⟨k, hk⟩ := hdvd
  have hkp : ¬ p ∣ k := by
    rintro ⟨j, rfl⟩
    apply ht0
    rw [← ZMod.natCast_zmod_val t, hk, ← mul_assoc, Nat.div_mul_cancel hpM,
      ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right M j
  -- `M/p = k' t` with `k k' ≡ 1 (mod p)`
  have : Fact p.Prime := ⟨hp⟩
  set k' := ((k : ZMod p)⁻¹).val
  have hkk : (k * k' : ℕ) % p = 1 := by
    have : ((k * k' : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀]
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [← ZMod.val_natCast, this, ZMod.val_one]
  have hu : ((M / p : ℕ) : ZMod M) = k' • t := by
    set j := k * k' / p
    have hkk' : k * k' = p * j + 1 := by
      have := Nat.div_add_mod (k * k') p
      rw [hkk] at this
      exact this.symm
    have hcalc : k' * (M / p * k) = M * j + M / p := by
      calc k' * (M / p * k) = M / p * (k * k') := by ring
        _ = M / p * p * j + M / p := by rw [hkk']; ring
        _ = M * j + M / p := by rw [Nat.div_mul_cancel hpM]
    rw [← ZMod.natCast_zmod_val t, hk, nsmul_eq_mul, ← Nat.cast_mul, hcalc]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add]
  have hkS : ∀ j : ℕ, (j • t) +ᵥ S = S := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ← vadd_vadd, ht, ih]
  rw [hu, hkS]

/-- A set of `p` pulses (`p` prime) that some nonzero shift keeps is kept by the shift of `M/p`,
which generates the subgroup of order `p`. -/
theorem vadd_eq_self_of_isPeriodic_of_card_eq_prime [NeZero M] {p : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {S : Finset (ZMod M)} (hS : S.card = p) (hper : IsPeriodic S) :
    ((M / p : ℕ) : ZMod M) +ᵥ S = S := by
  obtain ⟨t, ht0, ht⟩ := hper
  exact vadd_eq_self_of_nsmul_eq_zero hp hpM ht0 (hS ▸ card_nsmul_eq_zero_of_vadd_eq_self ht) ht

/-- **Step 1 of the route to Sands' Thm 4.** On `N = M n` pulses (`M = p^a m` prime to `n`,
`p ∤ m`), let `A ⊕ B` tile with `M = |A| p`. Then `A` read modulo `M` is periodic, or `B` repeats
after `N/p`: each slice of `B` has `p` onsets and tiles `ℤ/M` with `A` read modulo `M`, so by
Sands' Thm 2 (`isPeriodic_or_isPeriodic_of_card_dvd_prime_pow`) it is a coset of the subgroup
of order `p`, unless `A` read modulo `M` is periodic. -/
theorem isPeriodic_image_or_vadd_eq_self [NeZero N] [NeZero M] [NeZero n] {p a m : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hpm : ¬ p ∣ m) (hM' : M = p ^ a * m) (hN : N = M * n)
    (hMn : Nat.Coprime M n) (hM : M ∣ N) (hn : n ∣ N) {A B : Finset (ZMod N)}
    (h : IsTiling A B) (hslice : M = A.card * p) :
    IsPeriodic (A.image (ZMod.castHom hM (ZMod M))) ∨ ((N / p : ℕ) : ZMod N) +ᵥ B = B := by
  classical
  set πM := ZMod.castHom hM (ZMod M)
  set πn := ZMod.castHom hn (ZMod n)
  by_cases hA : IsPeriodic (A.image πM)
  · exact Or.inl hA
  right
  have hcard : A.card ∣ M := ⟨p, hslice⟩
  have hpM : p ∣ M := ⟨A.card, by rw [hslice, mul_comm]⟩
  -- each slice read modulo `M` is kept by `M/p`
  have hslices : ∀ c : ZMod n, ((M / p : ℕ) : ZMod M) +ᵥ
      (B.filter fun b => πn b = c).image πM = (B.filter fun b => πn b = c).image πM := by
    intro c
    obtain ⟨hinj, hT⟩ := isTiling_image_filter hN hMn hM hn h hcard c
    have hAcard : (A.image πM).card = A.card := Finset.card_image_of_injOn hinj
    have hBc : ((B.filter fun b => πn b = c).image πM).card = p := by
      have := hT.card_mul_card
      rw [hAcard] at this
      exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr (h.nonempty_left))
        (this.trans hslice)
    refine vadd_eq_self_of_isPeriodic_of_card_eq_prime hp hpM hBc ?_
    rcases isPeriodic_or_isPeriodic_of_card_dvd_prime_pow hp ha hpm hM' hT.symm
      (by rw [hBc]; exact dvd_pow_self p (by omega)) with h1 | h1
    · exact h1
    · exact absurd h1 hA
  have hNp : ((N / p : ℕ) : ZMod N) = ((M / p * n : ℕ) : ZMod N) := by
    rw [hN, Nat.mul_comm M n, Nat.mul_div_assoc _ hpM]
    congr 1
    ring
  have hπM : πM ((N / p : ℕ) : ZMod N) = n • ((M / p : ℕ) : ZMod M) := by
    rw [hNp, map_natCast, Nat.cast_mul, nsmul_eq_mul, mul_comm]
  have hπn : πn ((N / p : ℕ) : ZMod N) = 0 := by
    rw [hNp, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hiter : ∀ (c : ZMod n) (j : ℕ), (j • ((M / p : ℕ) : ZMod M)) +ᵥ
      (B.filter fun b => πn b = c).image πM = (B.filter fun b => πn b = c).image πM := by
    intro c j
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ← vadd_vadd, hslices c, ih]
  have hsub : ((N / p : ℕ) : ZMod N) +ᵥ B ⊆ B := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
    have hmem : n • ((M / p : ℕ) : ZMod M) + πM b ∈
        (B.filter fun b' => πn b' = πn b).image πM := by
      rw [← hiter (πn b) n]
      exact Finset.vadd_mem_vadd_finset (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hb, rfl⟩))
    obtain ⟨b', hb', hb'eq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hb'B, hb'c⟩ := Finset.mem_filter.mp hb'
    have : b' = ((N / p : ℕ) : ZMod N) +ᵥ b := by
      refine eq_of_castHom_eq hN hMn hM hn ?_ ?_
      · rw [vadd_eq_add, map_add, hπM, hb'eq]
      · rw [vadd_eq_add, map_add, hπn, zero_add, hb'c]
    rw [← this]
    exact hb'B
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_vadd_finset])

/-! ### Restricting a canon to the cosets of a subgroup -/

section Restrict

variable {N m k : ℕ}

/-- The embedding of `ℤ/k` onto the multiples of `m` in `ℤ/N`, `N = m k`. -/
def scaleEmb (m N : ℕ) {k : ℕ} (y : ZMod k) : ZMod N := ((m * y.val : ℕ) : ZMod N)

theorem scaleEmb_add [NeZero k] (hN : N = m * k) (y₁ y₂ : ZMod k) :
    scaleEmb m N (y₁ + y₂) = scaleEmb m N y₁ + scaleEmb m N y₂ := by
  unfold scaleEmb
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add, hN, Nat.mul_mod_mul_left,
    ← mul_add, Nat.mul_mod_mul_left, Nat.mod_mod]

theorem scaleEmb_injective [NeZero k] (hN : N = m * k) (hm : m ≠ 0) :
    Function.Injective (scaleEmb m N (k := k)) := by
  intro y₁ y₂ h
  unfold scaleEmb at h
  rw [ZMod.natCast_eq_natCast_iff', hN, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt (ZMod.val_lt y₁), Nat.mod_eq_of_lt (ZMod.val_lt y₂)] at h
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h)

theorem castHom_scaleEmb (hm : m ∣ N) (y : ZMod k) :
    ZMod.castHom hm (ZMod m) (scaleEmb m N y) = 0 := by
  unfold scaleEmb
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem exists_scaleEmb_eq [NeZero N] [NeZero k] (hN : N = m * k) (hm : m ∣ N) {x : ZMod N}
    (hx : ZMod.castHom hm (ZMod m) x = 0) : ∃ y : ZMod k, scaleEmb m N y = x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨j, hj⟩ := hx
  have hjk : j < k := by
    have := ZMod.val_lt x
    rw [hj, hN] at this
    exact Nat.lt_of_mul_lt_mul_left this
  refine ⟨(j : ZMod k), ?_⟩
  unfold scaleEmb
  rw [ZMod.val_natCast_of_lt hjk, ← hj, ZMod.natCast_zmod_val]

/-- **Fibres of a canon.** Let `A ⊕ B` tile `ℤ/N` and read both voices modulo `m ∣ N`. If the
readings have at most `m` pairs between them, they tile `ℤ/m` exactly once, and then the onsets of
`A` above one residue and the onsets of `B` above another, both moved back to the subgroup of
multiples of `m`, tile it: as sets of `ℤ/k` (`N = m k`), they form a canon. -/
theorem isTiling_fiber [NeZero N] [NeZero k] (hN : N = m * k) (hm : m ∣ N)
    {A B : Finset (ZMod N)} (h : IsTiling A B)
    (hcard : (A.image (ZMod.castHom hm (ZMod m))).card *
      (B.image (ZMod.castHom hm (ZMod m))).card ≤ m) {a b : ZMod N} (ha : a ∈ A) (hb : b ∈ B) :
    IsTiling (Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A)
      (Finset.univ.filter fun y : ZMod k => b + scaleEmb m N y ∈ B) := by
  classical
  have hm0 : m ≠ 0 := by rintro rfl; simp at hN; exact NeZero.ne N hN
  have : NeZero m := ⟨hm0⟩
  set π := ZMod.castHom hm (ZMod m)
  have huniq := isTiling_iff_existsUnique.mp h
  -- the readings modulo `m` tile `ℤ/m` once
  have hsep : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, π a₁ + π b₁ = π a₂ + π b₂ →
      π a₁ = π a₂ ∧ π b₁ = π b₂ := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h12
    have key := Finset.inj_on_of_surj_on_of_card_le
      (s := A.image π ×ˢ B.image π) (t := (Finset.univ : Finset (ZMod m)))
      (fun u _ => u.1 + u.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ (a₁ := (π a₁, π b₁))
      (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha₁, Finset.mem_image_of_mem _ hb₁⟩)
      (a₂ := (π a₂, π b₂))
      (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha₂, Finset.mem_image_of_mem _ hb₂⟩)
      h12
    · exact Prod.mk.inj key
    · intro w _
      obtain ⟨x, rfl⟩ := ZMod.castHom_surjective hm w
      obtain ⟨⟨a₀, b₀⟩, ⟨hab, hsum⟩, -⟩ := huniq x
      obtain ⟨ha₀, hb₀⟩ := Finset.mem_product.mp hab
      exact ⟨(π a₀, π b₀), Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha₀,
        Finset.mem_image_of_mem _ hb₀⟩, by simp only at hsum ⊢; rw [← hsum, map_add]⟩
    · rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact hcard
  rw [isTiling_iff_existsUnique]
  intro z
  obtain ⟨⟨a', b'⟩, ⟨hab', hsum⟩, huq⟩ := huniq (a + b + scaleEmb m N z)
  obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hab'
  simp only at hsum
  have hπ := hsep a' ha' b' hb' a ha b hb (by
    rw [← map_add, ← map_add, hsum, map_add, castHom_scaleEmb hm, add_zero])
  obtain ⟨y₁, hy₁⟩ := exists_scaleEmb_eq hN hm (x := a' - a) (by rw [map_sub, hπ.1, sub_self])
  obtain ⟨y₂, hy₂⟩ := exists_scaleEmb_eq hN hm (x := b' - b) (by rw [map_sub, hπ.2, sub_self])
  have hz : y₁ + y₂ = z := by
    apply scaleEmb_injective hN hm0
    rw [scaleEmb_add hN, hy₁, hy₂]
    linear_combination hsum
  refine ⟨(y₁, y₂), ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hz⟩, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hy₁]; simpa using ha'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hy₂]; simpa using hb'
  · rintro ⟨u₁, u₂⟩ ⟨hu, hu12⟩
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂ hu12
    have := huq (a + scaleEmb m N u₁, b + scaleEmb m N u₂)
      ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, by
        simp only
        rw [← hu12, scaleEmb_add hN]; ring⟩
    simp only [Prod.mk.injEq] at this
    have e1 : scaleEmb m N u₁ = scaleEmb m N y₁ := by rw [hy₁, ← this.1]; ring
    have e2 : scaleEmb m N u₂ = scaleEmb m N y₂ := by rw [hy₂, ← this.2]; ring
    rw [scaleEmb_injective hN hm0 e1, scaleEmb_injective hN hm0 e2]

/-- A shift that keeps the fibre above `a`, read in `ℤ/k`, keeps the onsets of `A` above the
residue of `a`. -/
theorem vadd_mem_of_vadd_fiber [NeZero N] [NeZero k] (hN : N = m * k) (hm : m ∣ N)
    {A : Finset (ZMod N)} {a : ZMod N} {t : ZMod k}
    (ht : t +ᵥ (Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A) =
      Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A)
    {a' : ZMod N} (ha' : a' ∈ A)
    (hπ : ZMod.castHom hm (ZMod m) a' = ZMod.castHom hm (ZMod m) a) :
    scaleEmb m N t + a' ∈ A := by
  classical
  obtain ⟨y, hy⟩ := exists_scaleEmb_eq hN hm (x := a' - a) (by rw [map_sub, hπ, sub_self])
  have hyA : y ∈ Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hy]; simpa using ha'
  have hty : t +ᵥ y ∈ Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A := by
    rw [← ht]; exact Finset.vadd_mem_vadd_finset hyA
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, vadd_eq_add] at hty
  rw [scaleEmb_add hN, hy] at hty
  convert hty using 1
  ring

theorem card_fiber [NeZero N] [NeZero k] (hN : N = m * k) (hm : m ∣ N) (A : Finset (ZMod N))
    (a : ZMod N) :
    (Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A).card =
      (A.filter fun a' => ZMod.castHom hm (ZMod m) a' = ZMod.castHom hm (ZMod m) a).card := by
  classical
  have hm0 : m ≠ 0 := by rintro rfl; simp at hN; exact NeZero.ne N hN
  rw [← Finset.card_image_of_injective _
    ((add_right_injective a).comp (scaleEmb_injective (k := k) hN hm0))]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, by rw [map_add, castHom_scaleEmb hm, add_zero]⟩
  · rintro ⟨hx, hπ⟩
    obtain ⟨y, hy⟩ := exists_scaleEmb_eq hN hm (x := x - a) (by rw [map_sub, hπ, sub_self])
    exact ⟨y, by rw [hy]; simpa using hx, by rw [hy]; ring⟩

theorem vadd_eq_self_of_forall_add_mem {S : Finset (ZMod N)} {t : ZMod N}
    (h : ∀ x ∈ S, t + x ∈ S) : t +ᵥ S = S := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_vadd_finset])
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hx
  exact h y hy

/-- If every fibre of `A` above the residues modulo `m` has `ℓ` onsets (`ℓ` prime) and is periodic
in `ℤ/k`, then `A` is kept by the shift `m k / ℓ`. -/
theorem vadd_eq_self_of_forall_fiber [NeZero N] [NeZero k] (hN : N = m * k) (hm : m ∣ N)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓk : ℓ ∣ k) {A : Finset (ZMod N)}
    (hcard : ∀ a ∈ A, (Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A).card = ℓ)
    (hper : ∀ a ∈ A, IsPeriodic (Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A)) :
    scaleEmb m N ((k / ℓ : ℕ) : ZMod k) +ᵥ A = A :=
  vadd_eq_self_of_forall_add_mem fun a ha => vadd_mem_of_vadd_fiber hN hm
    (vadd_eq_self_of_isPeriodic_of_card_eq_prime hℓ hℓk (hcard a ha) (hper a ha)) ha rfl

theorem scaleEmb_div_ne_zero [NeZero N] [NeZero k] (hN : N = m * k) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓk : ℓ ∣ k) : scaleEmb m N ((k / ℓ : ℕ) : ZMod k) ≠ 0 := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hN; exact NeZero.ne N hN
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hu0 : ((k / ℓ : ℕ) : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hpos : 0 < k / ℓ := Nat.div_pos (Nat.le_of_dvd hk0 hℓk) hℓ.pos
    have hlt : k / ℓ < k := Nat.div_lt_self hk0 hℓ.one_lt
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
  intro h0
  apply hu0
  apply scaleEmb_injective (k := k) hN hm0
  rw [h0]
  simp [scaleEmb]

/-- If every fibre of `A` above the residues modulo `m` has `ℓ` onsets (`ℓ` prime) and is periodic
in `ℤ/k`, then `A` repeats after `m k / ℓ`. -/
theorem isPeriodic_of_forall_fiber [NeZero N] [NeZero k] (hN : N = m * k) (hm : m ∣ N)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓk : ℓ ∣ k) {A : Finset (ZMod N)}
    (hcard : ∀ a ∈ A, (Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A).card = ℓ)
    (hper : ∀ a ∈ A, IsPeriodic (Finset.univ.filter fun y : ZMod k => a + scaleEmb m N y ∈ A)) :
    IsPeriodic A :=
  ⟨_, scaleEmb_div_ne_zero hN hℓ hℓk, vadd_eq_self_of_forall_fiber hN hm hℓ hℓk hcard hper⟩

/-- **Step 2 of the route to Sands' Thm 4.** On `N = m q r` pulses (`q ≠ r` primes), let `A ⊕ B`
tile, with at least `q` onsets of `A` above each residue modulo `m` that `A` meets, and at least
`r` onsets of `B` above each residue that `B` meets. Then the fibres tile `ℤ/q r`, which is good
(`isGoodClock_prime_pow_mul_prime`), and `A` or `B` is periodic. -/
theorem isPeriodic_or_isPeriodic_of_fiber_card [NeZero N] {q r : ℕ} (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) (hN : N = m * (q * r)) (hm : m ∣ N) {A B : Finset (ZMod N)}
    (h : IsTiling A B)
    (hA : ∀ a ∈ A, q ≤ (A.filter fun a' =>
      ZMod.castHom hm (ZMod m) a' = ZMod.castHom hm (ZMod m) a).card)
    (hB : ∀ b ∈ B, r ≤ (B.filter fun b' =>
      ZMod.castHom hm (ZMod m) b' = ZMod.castHom hm (ZMod m) b).card) :
    IsPeriodic A ∨ IsPeriodic B := by
  classical
  have : NeZero (q * r) := ⟨mul_ne_zero hq.ne_zero hr.ne_zero⟩
  set π := ZMod.castHom hm (ZMod m)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hN; exact NeZero.ne N hN
  -- the readings modulo `m` have at most `m` pairs
  have hAimg : q * (A.image π).card ≤ A.card := by
    refine Finset.mul_card_image_le_card A q fun w hw => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact hA a ha
  have hBimg : r * (B.image π).card ≤ B.card := by
    refine Finset.mul_card_image_le_card B r fun w hw => ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    exact hB b hb
  have hAB := h.card_mul_card
  have hcard : (A.image π).card * (B.image π).card ≤ m := by
    have h1 : (q * r) * ((A.image π).card * (B.image π).card) ≤ (q * r) * m := by
      calc (q * r) * ((A.image π).card * (B.image π).card)
          = (q * (A.image π).card) * (r * (B.image π).card) := by ring
        _ ≤ A.card * B.card := Nat.mul_le_mul hAimg hBimg
        _ = (q * r) * m := by rw [hAB, hN]; ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hq.pos hr.pos)
  -- each pair of fibres is a canon on `q r` pulses, with `q` and `r` onsets
  have hfib : ∀ a ∈ A, ∀ b ∈ B,
      IsTiling (Finset.univ.filter fun y : ZMod (q * r) => a + scaleEmb m N y ∈ A)
        (Finset.univ.filter fun y : ZMod (q * r) => b + scaleEmb m N y ∈ B) ∧
      (Finset.univ.filter fun y : ZMod (q * r) => a + scaleEmb m N y ∈ A).card = q ∧
      (Finset.univ.filter fun y : ZMod (q * r) => b + scaleEmb m N y ∈ B).card = r := by
    intro a ha b hb
    have hT := isTiling_fiber hN hm h hcard ha hb
    have hc := hT.card_mul_card
    have h1 := card_fiber (k := q * r) hN hm A a
    have h2 := card_fiber (k := q * r) hN hm B b
    have hqa := hA a ha
    have hrb := hB b hb
    rw [← h1] at hqa
    rw [← h2] at hrb
    refine ⟨hT, ?_, ?_⟩
    · by_contra hne
      have : q + 1 ≤ _ := lt_of_le_of_ne hqa (Ne.symm hne)
      nlinarith [hr.pos]
    · by_contra hne
      have : r + 1 ≤ _ := lt_of_le_of_ne hrb (Ne.symm hne)
      nlinarith [hq.pos]
  have hgood : IsGoodClock (q * r) := by
    simpa using isGoodClock_prime_pow_mul_prime hq hr hqr 1
  by_cases hall : ∀ a ∈ A,
      IsPeriodic (Finset.univ.filter fun y : ZMod (q * r) => a + scaleEmb m N y ∈ A)
  · obtain ⟨b, hb⟩ := h.nonempty_right
    left
    exact isPeriodic_of_forall_fiber hN hm hq (dvd_mul_right q r)
      (fun a ha => (hfib a ha b hb).2.1) hall
  · push Not at hall
    obtain ⟨a₀, ha₀, hnper⟩ := hall
    right
    refine isPeriodic_of_forall_fiber hN hm hr (dvd_mul_left r q)
      (fun b hb => (hfib a₀ ha₀ b hb).2.2) fun b hb => ?_
    rcases hgood _ _ (hfib a₀ ha₀ b hb).1 with h1 | h1
    · exact absurd h1 hnper
    · exact h1

/-- **A voice inside one coset.** On `N = m k` pulses, let `A ⊕ B` tile with all onsets of `A`
congruent modulo `m`. If every canon on `k` pulses with a voice of `ℓ = k / |A|` onsets (`ℓ`
prime) has a periodic voice, then `A` or `B` is periodic: `A`, moved back to `ℤ/k`, tiles with
each fibre of `B`. -/
theorem isPeriodic_or_isPeriodic_of_forall_castHom_eq [NeZero N] [NeZero k] (hN : N = m * k)
    (hm : m ∣ N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓk : ℓ ∣ k) {A B : Finset (ZMod N)}
    (h : IsTiling A B) (hk : k = A.card * ℓ)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom hm (ZMod m) a = ZMod.castHom hm (ZMod m) a')
    (hgood : ∀ S U : Finset (ZMod k), IsTiling S U → U.card = ℓ → IsPeriodic S ∨ IsPeriodic U) :
    IsPeriodic A ∨ IsPeriodic B := by
  classical
  have hm0 : m ≠ 0 := by rintro rfl; simp at hN; exact NeZero.ne N hN
  have : NeZero m := ⟨hm0⟩
  set π := ZMod.castHom hm (ZMod m)
  obtain ⟨a₀, ha₀⟩ := h.nonempty_left
  have hAimg : (A.image π).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy
      exact hA a ha a' ha'
  have hcard : (A.image π).card * (B.image π).card ≤ m := by
    calc (A.image π).card * (B.image π).card ≤ 1 * (B.image π).card :=
          Nat.mul_le_mul_right _ hAimg
      _ ≤ (Finset.univ : Finset (ZMod m)).card := by
          rw [one_mul]; exact Finset.card_le_univ _
      _ = m := by rw [Finset.card_univ, ZMod.card]
  set A' := Finset.univ.filter fun y : ZMod k => a₀ + scaleEmb m N y ∈ A
  have hA'card : A'.card = A.card := by
    rw [card_fiber hN hm A a₀]
    congr 1
    exact Finset.filter_true_of_mem fun a ha => hA a ha a₀ ha₀
  have hfib : ∀ b ∈ B, IsTiling A' (Finset.univ.filter fun y : ZMod k => b + scaleEmb m N y ∈ B) ∧
      (Finset.univ.filter fun y : ZMod k => b + scaleEmb m N y ∈ B).card = ℓ := by
    intro b hb
    have hT := isTiling_fiber hN hm h hcard ha₀ hb
    refine ⟨hT, ?_⟩
    have hc := hT.card_mul_card
    rw [hA'card] at hc
    exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr h.nonempty_left) (hc.trans hk)
  by_cases hper : IsPeriodic A'
  · left
    obtain ⟨t, ht0, ht⟩ := hper
    refine ⟨scaleEmb m N t, ?_, vadd_eq_self_of_forall_add_mem fun a ha =>
      vadd_mem_of_vadd_fiber hN hm ht ha (hA a ha a₀ ha₀)⟩
    intro h0
    apply ht0
    apply scaleEmb_injective (k := k) hN hm0
    rw [h0]
    simp [scaleEmb]
  · right
    refine isPeriodic_of_forall_fiber hN hm hℓ hℓk (fun b hb => (hfib b hb).2) fun b hb => ?_
    rcases hgood _ _ (hfib b hb).1 (hfib b hb).2 with h1 | h1
    · exact absurd h1 hper
    · exact h1

/-- **Dividing a canon by a period of one voice.** If `S ⊕ U` tiles `ℤ/M` and `S` is kept by the
shift `m` (`m ∣ M`), then reading both voices modulo `m` gives a canon of `ℤ/m`, and `U` reads
injectively. -/
theorem isTiling_image_of_vadd_eq_self [NeZero M] (hm : m ∣ M) {S U : Finset (ZMod M)}
    (h : IsTiling S U) (hS : ((m : ℕ) : ZMod M) +ᵥ S = S) :
    IsTiling (S.image (ZMod.castHom hm (ZMod m))) (U.image (ZMod.castHom hm (ZMod m))) ∧
      Set.InjOn (ZMod.castHom hm (ZMod m)) U := by
  classical
  have hm0 : m ≠ 0 := by
    rintro rfl; exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hm)
  have : NeZero m := ⟨hm0⟩
  set π := ZMod.castHom hm (ZMod m)
  have huniq := isTiling_iff_existsUnique.mp h
  -- the shifts by multiples of `m` keep `S`
  have hSj : ∀ j : ℕ, ∀ s ∈ S, j • ((m : ℕ) : ZMod M) + s ∈ S := by
    intro j
    induction j with
    | zero => intro s hs; simpa using hs
    | succ j ih =>
      intro s hs
      have h1 := ih s hs
      have h2 : ((m : ℕ) : ZMod M) + (j • ((m : ℕ) : ZMod M) + s) ∈ S := by
        have := Finset.vadd_mem_vadd_finset (a := ((m : ℕ) : ZMod M)) h1
        rwa [hS] at this
      convert h2 using 1
      rw [succ_nsmul]; abel
  have hker : ∀ x : ZMod M, π x = 0 → ∃ j : ℕ, x = j • ((m : ℕ) : ZMod M) := by
    intro x hx
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨j, hj⟩ := hx
    refine ⟨j, ?_⟩
    rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hj, ZMod.natCast_zmod_val]
  -- two decompositions with the same reading differ by a multiple of `m` in `S`
  have hsep : ∀ s₁ ∈ S, ∀ u₁ ∈ U, ∀ s₂ ∈ S, ∀ u₂ ∈ U, π s₁ + π u₁ = π s₂ + π u₂ →
      π s₁ = π s₂ ∧ u₁ = u₂ := by
    intro s₁ hs₁ u₁ hu₁ s₂ hs₂ u₂ hu₂ h12
    obtain ⟨j, hj⟩ := hker (s₁ + u₁ - (s₂ + u₂)) (by rw [map_sub, map_add, map_add, h12, sub_self])
    obtain ⟨z, -, hz⟩ := huniq (s₁ + u₁)
    have e1 := hz (s₁, u₁) ⟨Finset.mem_product.mpr ⟨hs₁, hu₁⟩, rfl⟩
    have e2 := hz (j • ((m : ℕ) : ZMod M) + s₂, u₂)
      ⟨Finset.mem_product.mpr ⟨hSj j s₂ hs₂, hu₂⟩, by
        simp only; rw [← hj]; abel⟩
    have e := e1.trans e2.symm
    simp only [Prod.mk.injEq] at e
    refine ⟨?_, e.2⟩
    rw [e.1, map_add, map_nsmul, map_natCast, ZMod.natCast_self, nsmul_zero, zero_add]
  refine ⟨isTiling_iff_existsUnique.mpr fun w => ?_, fun u₁ hu₁ u₂ hu₂ h12 => ?_⟩
  · obtain ⟨x, rfl⟩ := ZMod.castHom_surjective hm w
    obtain ⟨⟨s, u⟩, ⟨hsu, hsum⟩, -⟩ := huniq x
    obtain ⟨hs, hu⟩ := Finset.mem_product.mp hsu
    refine ⟨(π s, π u), ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs,
      Finset.mem_image_of_mem _ hu⟩, by simp only at hsum ⊢; rw [← hsum, map_add]⟩, ?_⟩
    rintro ⟨v₁, v₂⟩ ⟨hv, hvsum⟩
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_product.mp hv
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv₂
    simp only at hvsum hsum
    have := hsep s' hs' u' hu' s hs u hu (by rw [hvsum, ← hsum, map_add])
    rw [this.1, this.2]
  · obtain ⟨s, hs⟩ := h.nonempty_left
    exact (hsep s hs u₁ hu₁ s hs u₂ hu₂ (by rw [h12])).2

/-- **A voice of `r` onsets above one residue.** On `N = m q r` pulses (`q ≠ r` primes), let
`D ⊕ C` tile with the `r` onsets of `C` above one residue modulo `m`. Then `C` is periodic, or `D`
is kept by the shift `m r` (of order `q`): each fibre of `D` tiles the good cycle `ℤ/q r` with `C`
moved back to the multiples of `m`. -/
theorem isPeriodic_or_vadd_eq_self_of_castHom_eq [NeZero N] {q r : ℕ} (hq : q.Prime)
    (hr : r.Prime) (hqr : q ≠ r) (hN : N = m * (q * r)) (hm : m ∣ N) {D C : Finset (ZMod N)}
    (h : IsTiling D C) (hCc : C.card = r) {c₀ : ZMod N} (hc₀ : c₀ ∈ C)
    (hC : ∀ c ∈ C, ZMod.castHom hm (ZMod m) c = ZMod.castHom hm (ZMod m) c₀) :
    IsPeriodic C ∨ scaleEmb m N (((q * r) / q : ℕ) : ZMod (q * r)) +ᵥ D = D := by
  classical
  have : NeZero (q * r) := ⟨mul_ne_zero hq.ne_zero hr.ne_zero⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hN; exact NeZero.ne N hN
  have : NeZero m := ⟨hm0⟩
  set π := ZMod.castHom hm (ZMod m)
  have hCimg : (C.image π).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
      rw [hC c hc, hC c' hc']
  have hcard : (D.image π).card * (C.image π).card ≤ m := by
    calc (D.image π).card * (C.image π).card ≤ (D.image π).card * 1 :=
          Nat.mul_le_mul_left _ hCimg
      _ ≤ (Finset.univ : Finset (ZMod m)).card := by
          rw [mul_one]; exact Finset.card_le_univ _
      _ = m := by rw [Finset.card_univ, ZMod.card]
  set C' := Finset.univ.filter fun y : ZMod (q * r) => c₀ + scaleEmb m N y ∈ C
  have hC'c : C'.card = r := by
    rw [card_fiber hN hm C c₀, ← hCc]
    congr 1
    exact Finset.filter_true_of_mem fun c hc => hC c hc
  have hfib : ∀ d ∈ D, IsTiling (Finset.univ.filter fun y : ZMod (q * r) => d + scaleEmb m N y ∈ D)
      C' ∧ (Finset.univ.filter fun y : ZMod (q * r) => d + scaleEmb m N y ∈ D).card = q := by
    intro d hd
    have hT := isTiling_fiber hN hm h hcard hd hc₀
    refine ⟨hT, ?_⟩
    have hc := hT.card_mul_card
    rw [hC'c] at hc
    exact Nat.eq_of_mul_eq_mul_right hr.pos hc
  have hgood : IsGoodClock (q * r) := by
    simpa using isGoodClock_prime_pow_mul_prime hq hr hqr 1
  by_cases hper : IsPeriodic C'
  · left
    obtain ⟨t, ht0, ht⟩ := hper
    refine ⟨scaleEmb m N t, ?_, vadd_eq_self_of_forall_add_mem fun c hc =>
      vadd_mem_of_vadd_fiber hN hm ht hc (hC c hc)⟩
    intro h0
    apply ht0
    apply scaleEmb_injective (k := q * r) hN hm0
    rw [h0]
    simp [scaleEmb]
  · right
    refine vadd_eq_self_of_forall_fiber hN hm hq (dvd_mul_right q r)
      (fun d hd => (hfib d hd).2) fun d hd => ?_
    rcases hgood _ _ (hfib d hd).1 with h1 | h1
    · exact h1
    · exact absurd h1 hper

end Restrict

/-! ### Counting onsets above residues -/

section Count

variable {N M m : ℕ}

theorem addOrderOf_dvd_card_of_vadd_eq_self {S : Finset (ZMod M)} {t : ZMod M}
    (ht : t +ᵥ S = S) : addOrderOf t ∣ S.card :=
  addOrderOf_dvd_of_nsmul_eq_zero (card_nsmul_eq_zero_of_vadd_eq_self ht)

/-- If `A` reads injectively modulo `M` and its reading is kept by a shift `t` that vanishes
modulo `m ∣ M`, then the order of `t` divides the number of onsets of `A` above each residue
modulo `m`. -/
theorem addOrderOf_dvd_card_filter (hM : M ∣ N) (hmM : m ∣ M) {A : Finset (ZMod N)}
    (hinj : Set.InjOn (ZMod.castHom hM (ZMod M)) A) {t : ZMod M}
    (ht : t +ᵥ A.image (ZMod.castHom hM (ZMod M)) = A.image (ZMod.castHom hM (ZMod M)))
    (htm : ZMod.castHom hmM (ZMod m) t = 0) (c : ZMod m) :
    addOrderOf t ∣ (A.filter fun a => ZMod.castHom (hmM.trans hM) (ZMod m) a = c).card := by
  classical
  set πM := ZMod.castHom hM (ZMod M)
  have hcomp : ∀ x, ZMod.castHom (hmM.trans hM) (ZMod m) x = ZMod.castHom hmM (ZMod m) (πM x) :=
    fun x => by rw [← ZMod.castHom_comp hmM hM]; rfl
  have himg : (A.filter fun a => ZMod.castHom (hmM.trans hM) (ZMod m) a = c).image πM =
      (A.image πM).filter fun x => ZMod.castHom hmM (ZMod m) x = c := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, hcomp]
    constructor
    · rintro ⟨a, ⟨ha, hc⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hc⟩
    · rintro ⟨⟨a, ha, rfl⟩, hc⟩; exact ⟨a, ⟨ha, hc⟩, rfl⟩
  rw [← Finset.card_image_of_injOn (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)),
    himg]
  refine addOrderOf_dvd_card_of_vadd_eq_self (vadd_eq_self_of_forall_add_mem fun x hx => ?_)
  obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨?_, by rw [map_add, htm, zero_add, hxc]⟩
  rw [← ht]
  exact Finset.vadd_mem_vadd_finset hxA

/-- **A count modulo `p²`.** If, for both voices of a canon on `N` pulses, the number of onsets
above each residue modulo a prime `p ∣ N` is a multiple of `p`, then `p²` divides `N / p`: the
`N / p` pulses that are multiples of `p` are each reached once, by pairs counted `p · p` at a
time. -/
theorem mul_dvd_div_of_dvd_card_filter [NeZero N] {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    {A B : Finset (ZMod N)} (h : IsTiling A B)
    (hA : ∀ c : ZMod p, p ∣ (A.filter fun a => ZMod.castHom hpN (ZMod p) a = c).card)
    (hB : ∀ c : ZMod p, p ∣ (B.filter fun b => ZMod.castHom hpN (ZMod p) b = c).card) :
    p * p ∣ N / p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (N / p) := ⟨by
    intro h0
    rcases Nat.div_eq_zero_iff.mp h0 with h1 | h1
    · exact hp.ne_zero h1
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hpN) (not_le.mpr h1)⟩
  set π := ZMod.castHom hpN (ZMod p)
  have hN : N = p * (N / p) := (Nat.mul_div_cancel' hpN).symm
  -- the multiples of `p`
  have hker : (Finset.univ.filter fun w : ZMod N => π w = 0).card = N / p := by
    have : (Finset.univ.filter fun w : ZMod N => π w = 0) =
        (Finset.univ : Finset (ZMod (N / p))).image (scaleEmb p N) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · exact fun hw => exists_scaleEmb_eq hN hpN hw
      · rintro ⟨y, rfl⟩; exact castHom_scaleEmb hpN y
    rw [this, Finset.card_image_of_injective _ (scaleEmb_injective hN hp.ne_zero),
      Finset.card_univ, ZMod.card]
  -- pairs of the canon whose sum is a multiple of `p`
  have hpairs : ((A ×ˢ B).filter fun x => π (x.1 + x.2) = 0).card = N / p := by
    rw [← hker]
    have huniq := isTiling_iff_existsUnique.mp h
    refine Finset.card_bij (fun x _ => x.1 + x.2) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro x hx y hy hxy
      simp only [Finset.mem_filter] at hx hy
      obtain ⟨z, -, hz⟩ := huniq (x.1 + x.2)
      exact (hz x ⟨hx.1, rfl⟩).trans (hz y ⟨hy.1, hxy.symm⟩).symm
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨z, ⟨hz, hzw⟩, -⟩ := huniq w
      exact ⟨z, Finset.mem_filter.mpr ⟨hz, by rw [hzw]; exact hw⟩, hzw⟩
  -- the same count, residue by residue
  have hsum : ((A ×ˢ B).filter fun x => π (x.1 + x.2) = 0).card =
      ∑ c : ZMod p, (A.filter fun a => π a = c).card *
        (B.filter fun b => π b = -c).card := by
    rw [Finset.card_filter, Finset.sum_product]
    have : ∀ a ∈ A, (∑ b ∈ B, if π (a + b) = 0 then 1 else 0) =
        (B.filter fun b => π b = -π a).card := by
      intro a _
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [map_add, add_eq_zero_iff_eq_neg']
    rw [Finset.sum_congr rfl this, ← Finset.sum_fiberwise A π]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const,
      smul_eq_mul]
  rw [← hpairs, hsum]
  exact Finset.dvd_sum fun c _ => mul_dvd_mul (hA c) (hB (-c))

/-- A periodic set of `ℓ` pulses (`ℓ` prime) on `ℤ/M` lies above one residue modulo any `m ∣ M`
that divides `M / ℓ`. -/
theorem castHom_eq_of_isPeriodic_of_card_eq_prime [NeZero M] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓM : ℓ ∣ M) (hm : m ∣ M) (hmℓ : m ∣ M / ℓ) {S : Finset (ZMod M)} (hS : S.card = ℓ)
    (hper : IsPeriodic S) {x y : ZMod M} (hx : x ∈ S) (hy : y ∈ S) :
    ZMod.castHom hm (ZMod m) x = ZMod.castHom hm (ZMod m) y := by
  classical
  set v : ZMod M := ((M / ℓ : ℕ) : ZMod M)
  have hv := vadd_eq_self_of_isPeriodic_of_card_eq_prime hℓ hℓM hS hper
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hv0 : v ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hpos : 0 < M / ℓ := Nat.div_pos (Nat.le_of_dvd hM0 hℓM) hℓ.pos
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr (Nat.div_lt_self hM0 hℓ.one_lt))
  have hord : addOrderOf v = ℓ := by
    refine addOrderOf_eq_prime ?_ hv0
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hℓM, ZMod.natCast_self]
  have hvm : ZMod.castHom hm (ZMod m) v = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hmℓ
  set c := ZMod.castHom hm (ZMod m) x
  have hF : v +ᵥ S.filter (fun z => ZMod.castHom hm (ZMod m) z = c) =
      S.filter (fun z => ZMod.castHom hm (ZMod m) z = c) := by
    refine vadd_eq_self_of_forall_add_mem fun z hz => ?_
    obtain ⟨hzS, hzc⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, by rw [map_add, hvm, zero_add, hzc]⟩
    rw [← hv]; exact Finset.vadd_mem_vadd_finset hzS
  have hdvd := addOrderOf_dvd_card_of_vadd_eq_self hF
  rw [hord] at hdvd
  have hpos : 0 < (S.filter fun z => ZMod.castHom hm (ZMod m) z = c).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hle := Nat.le_of_dvd hpos hdvd
  have heq : S.filter (fun z => ZMod.castHom hm (ZMod m) z = c) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hS]; exact hle)
  have : y ∈ S.filter (fun z => ZMod.castHom hm (ZMod m) z = c) := by rw [heq]; exact hy
  exact ((Finset.mem_filter.mp this).2).symm

/-- A periodic set with `p q` onsets (`p ≠ q` primes dividing `M`) is kept by the shift `M / p` or
by the shift `M / q`. -/
theorem vadd_eq_self_or_of_isPeriodic_of_card_eq_mul [NeZero M] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpM : p ∣ M) (hqM : q ∣ M) {S : Finset (ZMod M)} (hS : S.card = p * q)
    (hper : IsPeriodic S) :
    ((M / p : ℕ) : ZMod M) +ᵥ S = S ∨ ((M / q : ℕ) : ZMod M) +ᵥ S = S := by
  obtain ⟨t, ht0, ht⟩ := hper
  have h0 := card_nsmul_eq_zero_of_vadd_eq_self ht
  rw [hS, mul_nsmul'] at h0
  by_cases hqt : q • t = 0
  · exact Or.inr (vadd_eq_self_of_nsmul_eq_zero hq hqM ht0 hqt ht)
  · left
    refine vadd_eq_self_of_nsmul_eq_zero hp hpM hqt h0 ?_
    have hk : ∀ j : ℕ, (j • t) +ᵥ S = S := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [succ_nsmul, ← vadd_vadd, ht, ih]
    exact hk q

theorem addOrderOf_natCast_div [NeZero M] {ℓ : ℕ} (hℓM : ℓ ∣ M) :
    addOrderOf ((M / ℓ : ℕ) : ZMod M) = ℓ := by
  have hM0 : M ≠ 0 := NeZero.ne M
  rw [ZMod.addOrderOf_coe _ hM0, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hℓM),
    Nat.div_div_self hℓM hM0]

end Count

/-! ### The last case of the route to Sands' Thm 4 -/

section LastCase

theorem castHom_castHom {a b c : ℕ} (h1 : a ∣ b) (h2 : b ∣ c) (x : ZMod c) :
    ZMod.castHom h1 (ZMod a) (ZMod.castHom h2 (ZMod b) x) = ZMod.castHom (h1.trans h2) (ZMod a) x :=
  by rw [← ZMod.castHom_comp h1 h2]; rfl

variable {N p q r : ℕ}

/-- **Step 4, second case: one slice.** On `N = p² q r` pulses, let `A ⊕ B` tile with `p q` and
`p r` onsets, `A` read modulo `p² q` kept by the shift `p q`, and `A` not inside one coset of the
subgroup of index `p`. Read modulo `p q`, the slice of `B` above a residue `z` modulo `r` has `p`
distinct onsets and tiles the good cycle `ℤ/p q` with the image of `A`; that image is not
periodic, so the slice's image is. -/
theorem slice_isPeriodic [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    {A B : Finset (ZMod N)} (h : IsTiling A B) (hAc : A.card = p * q)
    (hM : p ^ 2 * q ∣ N) (hpq_dvd : p * q ∣ p ^ 2 * q)
    (hĀ : ((p * q : ℕ) : ZMod (p ^ 2 * q)) +ᵥ A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))) =
      A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))))
    (hpN : p ∣ N)
    (hnot : ¬ ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom hpN (ZMod p) a = ZMod.castHom hpN (ZMod p) a')
    (hrN : r ∣ N) (z : ZMod r) :
    have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    IsTiling ((A.image (ZMod.castHom hM (ZMod (p ^ 2 * q)))).image
        (ZMod.castHom hpq_dvd (ZMod (p * q))))
      (((B.filter fun b => ZMod.castHom hrN (ZMod r) b = z).image
        (ZMod.castHom hM (ZMod (p ^ 2 * q)))).image (ZMod.castHom hpq_dvd (ZMod (p * q)))) ∧
    (((B.filter fun b => ZMod.castHom hrN (ZMod r) b = z).image
        (ZMod.castHom hM (ZMod (p ^ 2 * q)))).image
          (ZMod.castHom hpq_dvd (ZMod (p * q)))).card = p ∧
    IsPeriodic (((B.filter fun b => ZMod.castHom hrN (ZMod r) b = z).image
        (ZMod.castHom hM (ZMod (p ^ 2 * q)))).image (ZMod.castHom hpq_dvd (ZMod (p * q)))) := by
  classical
  intro _
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p ^ 2 * q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  set π₁ := ZMod.castHom hM (ZMod (p ^ 2 * q))
  set π₂ := ZMod.castHom hpq_dvd (ZMod (p * q))
  set Bz := B.filter fun b => ZMod.castHom hrN (ZMod r) b = z
  have hcop : Nat.Coprime (p ^ 2 * q) r :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr))
      ((Nat.coprime_primes hq hr).mpr hqr)
  obtain ⟨hinjA, hT⟩ := isTiling_image_filter (M := p ^ 2 * q) (n := r) (by rw [hN]) hcop hM hrN h
    (by rw [hAc]; exact ⟨p, by ring⟩) z
  obtain ⟨hT₂, hinjB⟩ := isTiling_image_of_vadd_eq_self hpq_dvd hT hĀ
  have hĀc : (A.image π₁).card = p * q := by rw [Finset.card_image_of_injOn hinjA, hAc]
  have hBzc : (Bz.image π₁).card = p := by
    have := hT.card_mul_card
    rw [hĀc] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) (this.trans (by ring))
  have hB₂c : ((Bz.image π₁).image π₂).card = p := by
    rw [Finset.card_image_of_injOn hinjB, hBzc]
  have hA₂c : ((A.image π₁).image π₂).card = q := by
    have := hT₂.card_mul_card
    rw [hB₂c] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos (this.trans (by ring))
  have hgood : IsGoodClock (p * q) := by simpa using isGoodClock_prime_pow_mul_prime hp hq hpq 1
  refine ⟨hT₂, hB₂c, ?_⟩
  rcases hgood _ _ hT₂ with hper | hper
  · exfalso
    apply hnot
    intro a ha a' ha'
    have := castHom_eq_of_isPeriodic_of_card_eq_prime hq (dvd_mul_left q p) (dvd_mul_right p q)
      (by rw [Nat.mul_div_cancel _ hq.pos]) hA₂c hper
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha))
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha'))
    simpa only [π₂, π₁, castHom_castHom] using this
  · exact hper

/-- **Step 4, second case: the residue `h(z)`.** Under the hypotheses of `slice_isPeriodic`, the
onsets of `B` with one residue modulo `r` share their residue modulo `q`. -/
theorem castHom_eq_of_castHom_eq_of_not [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    {A B : Finset (ZMod N)} (h : IsTiling A B) (hAc : A.card = p * q)
    (hM : p ^ 2 * q ∣ N)
    (hĀ : ((p * q : ℕ) : ZMod (p ^ 2 * q)) +ᵥ A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))) =
      A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))))
    (hpN : p ∣ N)
    (hnot : ¬ ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom hpN (ZMod p) a = ZMod.castHom hpN (ZMod p) a')
    (hrN : r ∣ N) (hqN : q ∣ N) {b b' : ZMod N} (hb : b ∈ B) (hb' : b' ∈ B)
    (hbb : ZMod.castHom hrN (ZMod r) b = ZMod.castHom hrN (ZMod r) b') :
    ZMod.castHom hqN (ZMod q) b = ZMod.castHom hqN (ZMod q) b' := by
  classical
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq_dvd : p * q ∣ p ^ 2 * q := ⟨p, by ring⟩
  obtain ⟨-, hc, hper⟩ := slice_isPeriodic hp hq hr hpq hpr hqr hN h hAc hM hpq_dvd hĀ hpN hnot hrN
    (ZMod.castHom hrN (ZMod r) b)
  have hbz : b ∈ B.filter fun b'' => ZMod.castHom hrN (ZMod r) b'' = ZMod.castHom hrN (ZMod r) b :=
    Finset.mem_filter.mpr ⟨hb, rfl⟩
  have hbz' :
      b' ∈ B.filter fun b'' => ZMod.castHom hrN (ZMod r) b'' = ZMod.castHom hrN (ZMod r) b :=
    Finset.mem_filter.mpr ⟨hb', hbb.symm⟩
  have := castHom_eq_of_isPeriodic_of_card_eq_prime hp (dvd_mul_right p q) (dvd_mul_left q p)
    (by rw [Nat.mul_div_cancel_left _ hp.pos]) hc hper
    (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hbz))
    (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hbz'))
  simpa only [castHom_castHom] using this

/-- **Step 4, second case: the lines of `A`.** Under the hypotheses of `slice_isPeriodic`, two
onsets of `A` with one residue modulo `q` have one residue modulo `p q`: dividing the canon of
`ℤ/p q` by the period of the slice's image shows that the image of `A` reads injectively modulo
`q`. -/
theorem castHom_eq_of_castHom_eq_left [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    {A B : Finset (ZMod N)} (h : IsTiling A B) (hAc : A.card = p * q)
    (hM : p ^ 2 * q ∣ N)
    (hĀ : ((p * q : ℕ) : ZMod (p ^ 2 * q)) +ᵥ A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))) =
      A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))))
    (hpN : p ∣ N)
    (hnot : ¬ ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom hpN (ZMod p) a = ZMod.castHom hpN (ZMod p) a')
    (hqN : q ∣ N) (hpqN : p * q ∣ N) {a a' : ZMod N} (ha : a ∈ A) (ha' : a' ∈ A)
    (haa : ZMod.castHom hqN (ZMod q) a = ZMod.castHom hqN (ZMod q) a') :
    ZMod.castHom hpqN (ZMod (p * q)) a = ZMod.castHom hpqN (ZMod (p * q)) a' := by
  classical
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have hpq_dvd : p * q ∣ p ^ 2 * q := ⟨p, by ring⟩
  have hrN : r ∣ N := ⟨p ^ 2 * q, by rw [hN]; ring⟩
  obtain ⟨hT₂, hc, hper⟩ := slice_isPeriodic hp hq hr hpq hpr hqr hN h hAc hM hpq_dvd hĀ hpN hnot
    hrN 0
  have hv := vadd_eq_self_of_isPeriodic_of_card_eq_prime hp (dvd_mul_right p q) hc hper
  rw [Nat.mul_div_cancel_left _ hp.pos] at hv
  have hq_dvd : q ∣ p * q := dvd_mul_left q p
  obtain ⟨-, hinj⟩ := isTiling_image_of_vadd_eq_self hq_dvd hT₂.symm hv
  have e := hinj (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha))
    (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha'))
    (by simpa only [castHom_castHom] using haa)
  simpa only [castHom_castHom] using e

/-- Chinese remainders with three pairwise coprime factors. -/
theorem eq_of_castHom_eq₃ [NeZero N] {a b c : ℕ} (hN : N = a * b * c) (hab : Nat.Coprime a b)
    (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) (ha : a ∣ N) (hb : b ∣ N) (hc : c ∣ N)
    {x y : ZMod N} (h1 : ZMod.castHom ha (ZMod a) x = ZMod.castHom ha (ZMod a) y)
    (h2 : ZMod.castHom hb (ZMod b) x = ZMod.castHom hb (ZMod b) y)
    (h3 : ZMod.castHom hc (ZMod c) x = ZMod.castHom hc (ZMod c) y) : x = y := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val,
    ZMod.natCast_eq_natCast_iff] at h1 h2 h3
  have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h1, h2⟩
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.mul_left hac hbc)).mp ⟨h12, h3⟩
  rw [← hN, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  exact h

/-- **Step 4, second case: the second voice.** On `N = p² q r` pulses, let `B` (with `p r`
onsets) read injectively modulo `p² r`, its reading be kept by the shift `p²`, and its onsets
with one residue modulo `r` share their residue modulo `q`. Then above each residue modulo `p²`
that `B` meets, `B` has one onset for each residue modulo `r`. -/
theorem exists_mem_castHom_eq [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r) {B : Finset (ZMod N)}
    (hM' : p ^ 2 * r ∣ N) (hinj : Set.InjOn (ZMod.castHom hM' (ZMod (p ^ 2 * r))) B)
    (hBbar : ((p ^ 2 : ℕ) : ZMod (p ^ 2 * r)) +ᵥ B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r))) =
      B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r))))
    (hp2N : p ^ 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (hres : ∀ b ∈ B, ∀ b' ∈ B, ZMod.castHom hrN (ZMod r) b = ZMod.castHom hrN (ZMod r) b' →
      ZMod.castHom hqN (ZMod q) b = ZMod.castHom hqN (ZMod q) b')
    {b : ZMod N} (hb : b ∈ B) (z : ZMod r) :
    ∃ b' ∈ B, ZMod.castHom hp2N (ZMod (p ^ 2)) b' = ZMod.castHom hp2N (ZMod (p ^ 2)) b ∧
      ZMod.castHom hrN (ZMod r) b' = z := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p ^ 2 * r) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  have hcop2q : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop2r : Nat.Coprime (p ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  set π₂ := ZMod.castHom hp2N (ZMod (p ^ 2))
  set πr := ZMod.castHom hrN (ZMod r)
  set F := B.filter fun b' => π₂ b' = π₂ b
  -- `F` has at least `r` onsets
  have hp2 : p ^ 2 ∣ p ^ 2 * r := dvd_mul_right _ _
  have hord : addOrderOf ((p ^ 2 : ℕ) : ZMod (p ^ 2 * r)) = r := by
    rw [ZMod.addOrderOf_coe _ (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hr.ne_zero),
      Nat.gcd_eq_right (dvd_mul_right _ _)]
    exact Nat.mul_div_cancel_left r (pow_pos hp.pos 2)
  have hdvd := addOrderOf_dvd_card_filter hM' hp2 hinj hBbar
    (by rw [map_natCast, ZMod.natCast_self]) (π₂ b)
  rw [hord] at hdvd
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  have hFr : r ≤ F.card := Nat.le_of_dvd hFpos hdvd
  -- its onsets have distinct residues modulo `r`
  have hFinj : Set.InjOn πr F := by
    intro x hx y hy hxy
    obtain ⟨hxB, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyB, hy2⟩ := Finset.mem_filter.mp hy
    exact eq_of_castHom_eq₃ (by rw [hN]) hcop2q hcop2r hcopqr hp2N hqN hrN (hx2.trans hy2.symm)
      (hres x hxB y hyB hxy) hxy
  have hsurj : F.image πr = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hFinj, ZMod.card]
    refine le_antisymm ?_ hFr
    calc F.card = (F.image πr).card := (Finset.card_image_of_injOn hFinj).symm
      _ ≤ Fintype.card (ZMod r) := Finset.card_le_univ _
      _ = r := ZMod.card r
  have hz : z ∈ F.image πr := by rw [hsurj]; exact Finset.mem_univ z
  obtain ⟨b', hb'F, hb'z⟩ := Finset.mem_image.mp hz
  obtain ⟨hb'B, hb'2⟩ := Finset.mem_filter.mp hb'F
  exact ⟨b', hb'B, hb'2, hb'z⟩

/-- **Step 4, second case: the second voice as a sum.** Under the hypotheses of
`exists_mem_castHom_eq`, with `b₀ ∈ B` a multiple of `r`, every onset of `B` is `t + c − b₀` for
exactly one `t` in the slice `T` of the multiples of `r` and one `c` in the part `C` of `B` above
the residue of `b₀` modulo `p²`, and every such sum is in `B`. -/
theorem mem_iff_exists_add_sub [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r) {B : Finset (ZMod N)}
    (hM' : p ^ 2 * r ∣ N) (hinj : Set.InjOn (ZMod.castHom hM' (ZMod (p ^ 2 * r))) B)
    (hBbar : ((p ^ 2 : ℕ) : ZMod (p ^ 2 * r)) +ᵥ B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r))) =
      B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r))))
    (hp2N : p ^ 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (hres : ∀ b ∈ B, ∀ b' ∈ B, ZMod.castHom hrN (ZMod r) b = ZMod.castHom hrN (ZMod r) b' →
      ZMod.castHom hqN (ZMod q) b = ZMod.castHom hqN (ZMod q) b')
    {b₀ : ZMod N} (hb₀ : b₀ ∈ B) (hb₀r : ZMod.castHom hrN (ZMod r) b₀ = 0) (x : ZMod N) :
    x ∈ B ↔ ∃ t ∈ B, ZMod.castHom hrN (ZMod r) t = 0 ∧ ∃ c ∈ B,
      ZMod.castHom hp2N (ZMod (p ^ 2)) c = ZMod.castHom hp2N (ZMod (p ^ 2)) b₀ ∧
      x = t + c - b₀ := by
  have hcop2q : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop2r : Nat.Coprime (p ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have crt := fun {x y : ZMod N} => eq_of_castHom_eq₃ (x := x) (y := y) (by rw [hN]) hcop2q
    hcop2r hcopqr hp2N hqN hrN
  have ex := fun {b : ZMod N} (hb : b ∈ B) (z : ZMod r) =>
    exists_mem_castHom_eq hp hq hr hpq hpr hqr hN hM' hinj hBbar hp2N hqN hrN hres hb z
  constructor
  · intro hx
    obtain ⟨t, ht, ht2, htr⟩ := ex hx 0
    obtain ⟨c, hc, hc2, hcr⟩ := ex hb₀ (ZMod.castHom hrN (ZMod r) x)
    refine ⟨t, ht, htr, c, hc, hc2, crt ?_ ?_ ?_⟩
    · rw [map_sub, map_add, ht2, hc2, add_sub_cancel_right]
    · rw [map_sub, map_add, hres t ht b₀ hb₀ (htr.trans hb₀r.symm), hres c hc x hx hcr,
        add_sub_cancel_left]
    · rw [map_sub, map_add, htr, hcr, hb₀r]; ring
  · rintro ⟨t, ht, htr, c, hc, hc2, rfl⟩
    obtain ⟨b', hb', hb'2, hb'r⟩ := ex ht (ZMod.castHom hrN (ZMod r) c)
    have : b' = t + c - b₀ := crt ?_ ?_ ?_
    · rw [← this]; exact hb'
    · rw [hb'2, map_sub, map_add, hc2, add_sub_cancel_right]
    · rw [hres b' hb' c hc hb'r, map_sub, map_add, hres t ht b₀ hb₀ (htr.trans hb₀r.symm),
        add_sub_cancel_left]
    · rw [hb'r, map_sub, map_add, htr, hb₀r]; ring

/-- **Step 4, second case: a new canon.** Under the hypotheses of `mem_iff_exists_add_sub`, with
`A ⊕ B` a canon, the sums `a + t − b₀` (`a ∈ A`, `t` in the slice `T` of `B`) tile `ℤ/N` with the
part `C` of `B` above the residue of `b₀` modulo `p²`. -/
theorem isTiling_image_add_sub [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r) {A B : Finset (ZMod N)}
    (h : IsTiling A B)
    (hM' : p ^ 2 * r ∣ N) (hinj : Set.InjOn (ZMod.castHom hM' (ZMod (p ^ 2 * r))) B)
    (hBbar : ((p ^ 2 : ℕ) : ZMod (p ^ 2 * r)) +ᵥ B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r))) =
      B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r))))
    (hp2N : p ^ 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (hres : ∀ b ∈ B, ∀ b' ∈ B, ZMod.castHom hrN (ZMod r) b = ZMod.castHom hrN (ZMod r) b' →
      ZMod.castHom hqN (ZMod q) b = ZMod.castHom hqN (ZMod q) b')
    {b₀ : ZMod N} (hb₀ : b₀ ∈ B) (hb₀r : ZMod.castHom hrN (ZMod r) b₀ = 0) :
    IsTiling ((A ×ˢ B.filter fun t => ZMod.castHom hrN (ZMod r) t = 0).image
        fun x => x.1 + x.2 - b₀)
      (B.filter fun c =>
        ZMod.castHom hp2N (ZMod (p ^ 2)) c = ZMod.castHom hp2N (ZMod (p ^ 2)) b₀) := by
  classical
  have hcop2q : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop2r : Nat.Coprime (p ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have crt := fun {x y : ZMod N} => eq_of_castHom_eq₃ (x := x) (y := y) (by rw [hN]) hcop2q
    hcop2r hcopqr hp2N hqN hrN
  have hmem := mem_iff_exists_add_sub hp hq hr hpq hpr hqr hN hM' hinj hBbar hp2N hqN hrN hres
    hb₀ hb₀r
  -- the decomposition of an onset of `B` is unique
  have huniqB : ∀ t ∈ B, ZMod.castHom hrN (ZMod r) t = 0 → ∀ t' ∈ B,
      ZMod.castHom hrN (ZMod r) t' = 0 → ∀ c c' : ZMod N,
      ZMod.castHom hp2N (ZMod (p ^ 2)) c = ZMod.castHom hp2N (ZMod (p ^ 2)) b₀ →
      ZMod.castHom hp2N (ZMod (p ^ 2)) c' = ZMod.castHom hp2N (ZMod (p ^ 2)) b₀ →
      t + c - b₀ = t' + c' - b₀ → t = t' ∧ c = c' := by
    intro t ht htr t' ht' ht'r c c' hc hc' he
    have htt : t = t' := by
      refine crt ?_ (hres t ht t' ht' (htr.trans ht'r.symm)) (htr.trans ht'r.symm)
      have := congrArg (ZMod.castHom hp2N (ZMod (p ^ 2))) he
      rwa [map_sub, map_add, map_sub, map_add, hc, hc', add_sub_cancel_right,
        add_sub_cancel_right] at this
    subst htt
    exact ⟨rfl, by simpa using he⟩
  have huniq := isTiling_iff_existsUnique.mp h
  rw [isTiling_iff_existsUnique]
  intro x
  obtain ⟨⟨a, b⟩, ⟨hab, hsum⟩, huq⟩ := huniq x
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨t, ht, htr, c, hc, hc2, rfl⟩ := (hmem b).mp hb
  simp only at hsum
  refine ⟨(a + t - b₀, c), ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(a, t),
    Finset.mem_product.mpr ⟨ha, Finset.mem_filter.mpr ⟨ht, htr⟩⟩, rfl⟩,
    Finset.mem_filter.mpr ⟨hc, hc2⟩⟩, by simp only; rw [← hsum]; ring⟩, ?_⟩
  rintro ⟨d, c'⟩ ⟨hdc, hdsum⟩
  obtain ⟨hd, hc'⟩ := Finset.mem_product.mp hdc
  obtain ⟨⟨a', t'⟩, hat', rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨ha', ht'⟩ := Finset.mem_product.mp hat'
  obtain ⟨ht'B, ht'r⟩ := Finset.mem_filter.mp ht'
  obtain ⟨hc'B, hc'2⟩ := Finset.mem_filter.mp hc'
  simp only at hdsum
  have hb' : t' + c' - b₀ ∈ B := (hmem _).mpr ⟨t', ht'B, ht'r, c', hc'B, hc'2, rfl⟩
  have := huq (a', t' + c' - b₀) ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, by
    simp only; rw [← hdsum]; ring⟩
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, hbb⟩ := this
  obtain ⟨rfl, rfl⟩ := huniqB t' ht'B ht'r t ht htr c' c hc'2 hc2 hbb
  rfl

/-- **Step 4, the shift argument, one move.** On `N = p² q r` pulses, let `A` and `T` be such
that the onsets of `T` share their residues modulo `q` and `r` and have distinct residues modulo
`p`, the lines of `A` (its onsets with one residue modulo `q`) each lie in one class modulo `p`,
and for every `a ∈ A`, `t ∈ T` and residue `y` modulo `q`, some `a' ∈ A` on line `y` and `t' ∈ T`
have `a' + t' ≡ a + t (mod p²)` and `a' ≡ a (mod r)`. If `a₁ ∈ A` has class `σ'`, then going to
the line of `a₁` and back moves an onset `a` of class `σ` by `(t − t₂) − (s − s₂)`, whenever
`t₂ ≡ t + σ − σ'` and `s₂ ≡ s + σ − σ'` modulo `p`. -/
theorem add_sub_mem_of_move [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    (hp2N : p ^ 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N) (hpN : p ∣ N) {A T : Finset (ZMod N)}
    (hTq : ∀ t ∈ T, ∀ t' ∈ T, ZMod.castHom hqN (ZMod q) t = ZMod.castHom hqN (ZMod q) t')
    (hTr : ∀ t ∈ T, ∀ t' ∈ T, ZMod.castHom hrN (ZMod r) t = ZMod.castHom hrN (ZMod r) t')
    (hTp : ∀ t ∈ T, ∀ t' ∈ T, ZMod.castHom hpN (ZMod p) t = ZMod.castHom hpN (ZMod p) t' → t = t')
    (hline : ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom hqN (ZMod q) a = ZMod.castHom hqN (ZMod q) a' →
      ZMod.castHom hpN (ZMod p) a = ZMod.castHom hpN (ZMod p) a')
    (hmove : ∀ a ∈ A, ∀ t ∈ T, ∀ y : ZMod q, ∃ a' ∈ A, ∃ t' ∈ T,
      ZMod.castHom hqN (ZMod q) a' = y ∧
      ZMod.castHom hp2N (ZMod (p ^ 2)) (a' + t') = ZMod.castHom hp2N (ZMod (p ^ 2)) (a + t) ∧
      ZMod.castHom hrN (ZMod r) a' = ZMod.castHom hrN (ZMod r) a)
    {a₁ a : ZMod N} (ha₁ : a₁ ∈ A) (ha : a ∈ A) {t t₂ s s₂ : ZMod N} (ht : t ∈ T) (ht₂ : t₂ ∈ T)
    (hs : s ∈ T) (hs₂ : s₂ ∈ T)
    (ht₂p : ZMod.castHom hpN (ZMod p) t₂ = ZMod.castHom hpN (ZMod p) t +
      (ZMod.castHom hpN (ZMod p) a - ZMod.castHom hpN (ZMod p) a₁))
    (hs₂p : ZMod.castHom hpN (ZMod p) s₂ = ZMod.castHom hpN (ZMod p) s +
      (ZMod.castHom hpN (ZMod p) a - ZMod.castHom hpN (ZMod p) a₁)) :
    a + (t - t₂) - (s - s₂) ∈ A := by
  have hcop2q : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop2r : Nat.Coprime (p ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have crt := fun {x y : ZMod N} => eq_of_castHom_eq₃ (x := x) (y := y) (by rw [hN]) hcop2q
    hcop2r hcopqr hp2N hqN hrN
  have hpp2 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  set πp := ZMod.castHom hpN (ZMod p)
  set π₂ := ZMod.castHom hp2N (ZMod (p ^ 2))
  set πq := ZMod.castHom hqN (ZMod q)
  set πr := ZMod.castHom hrN (ZMod r)
  have hp_of : ∀ x, ZMod.castHom hpp2 (ZMod p) (π₂ x) = πp x := fun x => castHom_castHom _ _ x
  -- to the line of `a₁`
  obtain ⟨a₂, ha₂, t₃, ht₃, ha₂q, ha₂2, ha₂r⟩ := hmove a ha t ht (πq a₁)
  have ha₂p : πp a₂ = πp a₁ := hline a₂ ha₂ a₁ ha₁ ha₂q
  have ht₃eq : t₃ = t₂ := by
    apply hTp t₃ ht₃ t₂ ht₂
    have := congrArg (ZMod.castHom hpp2 (ZMod p)) ha₂2
    rw [hp_of, hp_of, map_add, map_add, ha₂p] at this
    rw [ht₂p]; linear_combination this
  subst ht₃eq
  -- and back, through `s₂`
  obtain ⟨a₃, ha₃, t₄, ht₄, ha₃q, ha₃2, ha₃r⟩ := hmove a₂ ha₂ s₂ hs₂ (πq a)
  have ha₃p : πp a₃ = πp a := hline a₃ ha₃ a ha ha₃q
  have ht₄eq : t₄ = s := by
    apply hTp t₄ ht₄ s hs
    have := congrArg (ZMod.castHom hpp2 (ZMod p)) ha₃2
    rw [hp_of, hp_of, map_add, map_add, ha₃p, ha₂p, hs₂p] at this
    linear_combination this
  subst ht₄eq
  have : a₃ = a + (t - t₃) - (t₄ - s₂) := by
    refine crt ?_ ?_ ?_
    · rw [map_add, map_add] at ha₃2 ha₂2
      simp only [map_sub, map_add]
      linear_combination ha₃2 + ha₂2
    · rw [ha₃q]
      simp only [map_sub, map_add]
      rw [hTq t ht t₃ ht₂, hTq t₄ ht₄ s₂ hs₂]
      ring
    · rw [ha₃r, ha₂r]
      simp only [map_sub, map_add]
      rw [hTr t ht t₃ ht₂, hTr t₄ ht₄ s₂ hs₂]
      ring
  rw [← this]
  exact ha₃

theorem nsmul_eq_zero_of_castHom_eq_zero {p : ℕ} [NeZero (p ^ 2)] (hpp2 : p ∣ p ^ 2)
    {x : ZMod (p ^ 2)}
    (hx : ZMod.castHom hpp2 (ZMod p) x = 0) : p • x = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨j, hj⟩ := hx
  rw [← ZMod.natCast_zmod_val x, hj, nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_two,
    Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem castHom_eq_zero_of_nsmul_eq_zero {p : ℕ} [NeZero (p ^ 2)] (hp : p.Prime)
    (hpp2 : p ∣ p ^ 2) {x : ZMod (p ^ 2)} (hx : p • x = 0) : ZMod.castHom hpp2 (ZMod p) x = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  have h := (ZMod.natCast_eq_zero_iff (p * x.val) (p ^ 2)).mp
    (by rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx])
  exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by rw [← pow_two]; exact h)

/-- **Step 4, the shift argument.** Under the hypotheses of `add_sub_mem_of_move`, if `T` meets
every class modulo `p` and `A` meets two classes, then `A` repeats after `N / p`: the moves of
`add_sub_mem_of_move` are not all zero, or `T` would be kept by a shift that is not a multiple of
`p`, and a nonzero move is a shift of order `p`. -/
theorem vadd_eq_self_of_move [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    (hp2N : p ^ 2 ∣ N) (hqN : q ∣ N) (hrN : r ∣ N) (hpN : p ∣ N) {A T : Finset (ZMod N)}
    (hTq : ∀ t ∈ T, ∀ t' ∈ T, ZMod.castHom hqN (ZMod q) t = ZMod.castHom hqN (ZMod q) t')
    (hTr : ∀ t ∈ T, ∀ t' ∈ T, ZMod.castHom hrN (ZMod r) t = ZMod.castHom hrN (ZMod r) t')
    (hTp : ∀ t ∈ T, ∀ t' ∈ T, ZMod.castHom hpN (ZMod p) t = ZMod.castHom hpN (ZMod p) t' → t = t')
    (hTcover : ∀ σ : ZMod p, ∃ t ∈ T, ZMod.castHom hpN (ZMod p) t = σ)
    (hline : ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom hqN (ZMod q) a = ZMod.castHom hqN (ZMod q) a' →
      ZMod.castHom hpN (ZMod p) a = ZMod.castHom hpN (ZMod p) a')
    (hmove : ∀ a ∈ A, ∀ t ∈ T, ∀ y : ZMod q, ∃ a' ∈ A, ∃ t' ∈ T,
      ZMod.castHom hqN (ZMod q) a' = y ∧
      ZMod.castHom hp2N (ZMod (p ^ 2)) (a' + t') = ZMod.castHom hp2N (ZMod (p ^ 2)) (a + t) ∧
      ZMod.castHom hrN (ZMod r) a' = ZMod.castHom hrN (ZMod r) a)
    (hnot : ¬ ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom hpN (ZMod p) a = ZMod.castHom hpN (ZMod p) a') :
    ((N / p : ℕ) : ZMod N) +ᵥ A = A := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop2q : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop2r : Nat.Coprime (p ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have crt := fun {x y : ZMod N} => eq_of_castHom_eq₃ (x := x) (y := y) (by rw [hN]) hcop2q
    hcop2r hcopqr hp2N hqN hrN
  have hpp2 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  set πp := ZMod.castHom hpN (ZMod p)
  set π₂ := ZMod.castHom hp2N (ZMod (p ^ 2))
  set πq := ZMod.castHom hqN (ZMod q)
  set πr := ZMod.castHom hrN (ZMod r)
  have hp_of : ∀ x, ZMod.castHom hpp2 (ZMod p) (π₂ x) = πp x := fun x => castHom_castHom _ _ x
  refine vadd_eq_self_of_forall_add_mem fun a ha => ?_
  -- a line of another class
  obtain ⟨a₁, ha₁, hne⟩ : ∃ a₁ ∈ A, πp a ≠ πp a₁ := by
    by_contra hall
    push Not at hall
    exact hnot fun x hx y hy => (hall x hx).symm.trans (hall y hy)
  set δ := πp a - πp a₁
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  choose! nxt hnxtT hnxtp using fun t => hTcover (πp t + δ)
  -- the moves are not all zero
  obtain ⟨t₀, ht₀, -⟩ := hTcover 0
  have hTc : T.card = p := by
    rw [← Finset.card_image_of_injOn (f := πp) (fun x hx y hy hxy => hTp x hx y hy hxy)]
    rw [show T.image πp = Finset.univ from Finset.eq_univ_of_forall fun σ => by
      obtain ⟨t, ht, rfl⟩ := hTcover σ; exact Finset.mem_image_of_mem _ ht]
    rw [Finset.card_univ, ZMod.card]
  obtain ⟨t, ht, s, hs, hg⟩ : ∃ t ∈ T, ∃ s ∈ T, (t - nxt t) - (s - nxt s) ≠ 0 := by
    by_contra hall
    push Not at hall
    set e₀ := t₀ - nxt t₀
    have hkeep : (-e₀) +ᵥ T = T := vadd_eq_self_of_forall_add_mem fun x hx => by
      have h1 : x - nxt x = e₀ := sub_eq_zero.mp (hall x hx t₀ ht₀)
      have : -e₀ + x = nxt x := by rw [← h1]; ring
      rw [this]; exact hnxtT x
    have h0 := card_nsmul_eq_zero_of_vadd_eq_self hkeep
    rw [hTc, smul_neg, neg_eq_zero] at h0
    have h2 : p • π₂ e₀ = 0 := by rw [← map_nsmul, h0, map_zero]
    have h3 := castHom_eq_zero_of_nsmul_eq_zero hp hpp2 h2
    rw [hp_of, map_sub, hnxtp t₀] at h3
    exact hδ (by linear_combination -h3)
  set g := (t - nxt t) - (s - nxt s)
  -- `g` vanishes modulo `p`, `q` and `r`
  have hgp : πp g = 0 := by
    simp only [g, map_sub, hnxtp t, hnxtp s]; ring
  have hgq : πq g = 0 := by
    simp only [g, map_sub, hTq t ht (nxt t) (hnxtT t), hTq s hs (nxt s) (hnxtT s)]; ring
  have hgr : πr g = 0 := by
    simp only [g, map_sub, hTr t ht (nxt t) (hnxtT t), hTr s hs (nxt s) (hnxtT s)]; ring
  have hpg : p • g = 0 := by
    refine crt ?_ ?_ ?_
    · rw [map_nsmul, map_zero]
      exact nsmul_eq_zero_of_castHom_eq_zero hpp2 (by rw [hp_of]; exact hgp)
    · rw [map_nsmul, hgq, nsmul_zero, map_zero]
    · rw [map_nsmul, hgr, nsmul_zero, map_zero]
  -- `g` keeps the class of `a` in `A`
  set S := A.filter fun x => πp x = πp a
  have hgS : g +ᵥ S = S := vadd_eq_self_of_forall_add_mem fun x hx => by
    obtain ⟨hxA, hxp⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_, by rw [map_add, hgp, zero_add, hxp]⟩
    have := add_sub_mem_of_move hp hq hr hpq hpr hqr hN hp2N hqN hrN hpN hTq hTr hTp hline hmove
      ha₁ hxA ht (hnxtT t) hs (hnxtT s) (by rw [hnxtp t, hxp]) (by rw [hnxtp s, hxp])
    convert this using 1
    simp only [g]; ring
  have hw := vadd_eq_self_of_nsmul_eq_zero hp hpN hg hpg hgS
  have : ((N / p : ℕ) : ZMod N) + a ∈ S := by
    rw [← hw]; exact Finset.vadd_mem_vadd_finset (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  exact (Finset.mem_filter.mp this).1

/-- **Step 4, second case: a slice meets each class modulo `p` once.** Under the hypotheses of
`slice_isPeriodic`, the onsets of `B` with one residue modulo `r` have distinct residues modulo
`p`, and they meet every class. -/
theorem slice_bijOn_castHom [NeZero N] (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    {A B : Finset (ZMod N)} (h : IsTiling A B) (hAc : A.card = p * q)
    (hM : p ^ 2 * q ∣ N)
    (hĀ : ((p * q : ℕ) : ZMod (p ^ 2 * q)) +ᵥ A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))) =
      A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))))
    (hpN : p ∣ N)
    (hnot : ¬ ∀ a ∈ A, ∀ a' ∈ A, ZMod.castHom hpN (ZMod p) a = ZMod.castHom hpN (ZMod p) a')
    (hrN : r ∣ N) (z : ZMod r) :
    (∀ b ∈ B, ∀ b' ∈ B, ZMod.castHom hrN (ZMod r) b = z → ZMod.castHom hrN (ZMod r) b' = z →
      ZMod.castHom hpN (ZMod p) b = ZMod.castHom hpN (ZMod p) b' → b = b') ∧
    ∀ σ : ZMod p, ∃ b ∈ B, ZMod.castHom hrN (ZMod r) b = z ∧ ZMod.castHom hpN (ZMod p) b = σ := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p ^ 2 * q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hpq_dvd : p * q ∣ p ^ 2 * q := ⟨p, by ring⟩
  have hqN : q ∣ N := ⟨p ^ 2 * r, by rw [hN]; ring⟩
  have hp2N : p ^ 2 ∣ N := ⟨q * r, by rw [hN]; ring⟩
  set π₁ := ZMod.castHom hM (ZMod (p ^ 2 * q))
  set π₂ := ZMod.castHom hpq_dvd (ZMod (p * q))
  set Bz := B.filter fun b => ZMod.castHom hrN (ZMod r) b = z
  have hcop2q : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop2r : Nat.Coprime (p ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have hcoppq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop : Nat.Coprime (p ^ 2 * q) r := Nat.Coprime.mul_left hcop2r hcopqr
  obtain ⟨-, hT⟩ := isTiling_image_filter (M := p ^ 2 * q) (n := r) (by rw [hN]) hcop hM hrN h
    (by rw [hAc]; exact ⟨p, by ring⟩) z
  obtain ⟨-, hinjB⟩ := isTiling_image_of_vadd_eq_self hpq_dvd hT hĀ
  obtain ⟨-, hc, -⟩ := slice_isPeriodic hp hq hr hpq hpr hqr hN h hAc hM hpq_dvd hĀ hpN hnot hrN z
  have hp2M : p ^ 2 ∣ p ^ 2 * q := dvd_mul_right _ _
  have hqM : q ∣ p ^ 2 * q := dvd_mul_left _ _
  have hp_pq : p ∣ p * q := dvd_mul_right _ _
  have hq_pq : q ∣ p * q := dvd_mul_left _ _
  have hinj : ∀ b ∈ B, ∀ b' ∈ B, ZMod.castHom hrN (ZMod r) b = z →
      ZMod.castHom hrN (ZMod r) b' = z →
      ZMod.castHom hpN (ZMod p) b = ZMod.castHom hpN (ZMod p) b' → b = b' := by
    intro b hb b' hb' hbz hb'z hbp
    have hbq := castHom_eq_of_castHom_eq_of_not hp hq hr hpq hpr hqr hN h hAc hM hĀ hpN hnot hrN
      hqN hb hb' (hbz.trans hb'z.symm)
    have h₂ : π₂ (π₁ b) = π₂ (π₁ b') := by
      refine eq_of_castHom_eq (M := p) (n := q) rfl hcoppq hp_pq hq_pq ?_ ?_
      · simpa only [π₂, π₁, castHom_castHom] using hbp
      · simpa only [π₂, π₁, castHom_castHom] using hbq
    have h₁ := hinjB (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hbz⟩))
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb', hb'z⟩)) h₂
    refine eq_of_castHom_eq₃ (by rw [hN]) hcop2q hcop2r hcopqr hp2N hqN hrN ?_ hbq
      (hbz.trans hb'z.symm)
    have := congrArg (ZMod.castHom hp2M (ZMod (p ^ 2))) h₁
    simpa only [π₁, castHom_castHom] using this
  refine ⟨hinj, ?_⟩
  -- `Bz` has at least `p` onsets, with distinct classes, so it meets them all
  have hBz : p ≤ Bz.card := by
    calc p = ((Bz.image π₁).image π₂).card := hc.symm
      _ ≤ (Bz.image π₁).card := Finset.card_image_le
      _ ≤ Bz.card := Finset.card_image_le
  have hinjp : Set.InjOn (ZMod.castHom hpN (ZMod p)) Bz := fun x hx y hy hxy =>
    hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 hxy
  have huniv : Bz.image (ZMod.castHom hpN (ZMod p)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinjp, ZMod.card]
    refine le_antisymm ?_ hBz
    calc Bz.card = (Bz.image (ZMod.castHom hpN (ZMod p))).card :=
          (Finset.card_image_of_injOn hinjp).symm
      _ ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
      _ = p := ZMod.card p
  intro σ
  have : σ ∈ Bz.image (ZMod.castHom hpN (ZMod p)) := by rw [huniv]; exact Finset.mem_univ σ
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp this
  exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, rfl⟩

/-- **Step 4 of the route to Sands' Thm 4.** On `N = p² q r` pulses, let `A ⊕ B` tile with `p q`
and `p r` onsets, `A` read modulo `p² q` kept by the shift `p q` (of order `p`), and `B` read
modulo `p² r` (injectively) kept by the shift `p²` (of order `r`). Then `A` or `B` is
periodic. -/
theorem isPeriodic_or_isPeriodic_of_order_p_r [NeZero N] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    {A B : Finset (ZMod N)} (h : IsTiling A B) (hAc : A.card = p * q) (hM : p ^ 2 * q ∣ N)
    (hĀ : ((p * q : ℕ) : ZMod (p ^ 2 * q)) +ᵥ A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))) =
      A.image (ZMod.castHom hM (ZMod (p ^ 2 * q))))
    (hM' : p ^ 2 * r ∣ N) (hinj : Set.InjOn (ZMod.castHom hM' (ZMod (p ^ 2 * r))) B)
    (hBbar : ((p ^ 2 : ℕ) : ZMod (p ^ 2 * r)) +ᵥ B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r))) =
      B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r)))) :
    IsPeriodic A ∨ IsPeriodic B := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p * q * r) := ⟨mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  have : NeZero (q * r) := ⟨mul_ne_zero hq.ne_zero hr.ne_zero⟩
  have hpN : p ∣ N := ⟨p * q * r, by rw [hN]; ring⟩
  have hqN : q ∣ N := ⟨p ^ 2 * r, by rw [hN]; ring⟩
  have hrN : r ∣ N := ⟨p ^ 2 * q, by rw [hN]; ring⟩
  have hp2N : p ^ 2 ∣ N := ⟨q * r, by rw [hN]; ring⟩
  have hcop2q : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop2r : Nat.Coprime (p ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have crt := fun {x y : ZMod N} => eq_of_castHom_eq₃ (x := x) (y := y) (by rw [hN]) hcop2q
    hcop2r hcopqr hp2N hqN hrN
  set πp := ZMod.castHom hpN (ZMod p)
  set π₂ := ZMod.castHom hp2N (ZMod (p ^ 2))
  set πq := ZMod.castHom hqN (ZMod q)
  set πr := ZMod.castHom hrN (ZMod r)
  by_cases hA1 : ∀ a ∈ A, ∀ a' ∈ A, πp a = πp a'
  · -- `A` inside one coset of the subgroup of index `p`: Thm 2 on `p q r` pulses
    refine isPeriodic_or_isPeriodic_of_forall_castHom_eq (k := p * q * r) (by rw [hN]; ring) hpN
      hr (dvd_mul_left r _) h (by rw [hAc]) hA1 fun S U hSU hU => ?_
    have := isPeriodic_or_isPeriodic_of_card_dvd_prime_pow hr le_rfl
      (n := p * q) (fun hd => ?_) (by ring) hSU.symm (by rw [hU, pow_one])
    · exact this.symm
    · rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
      · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h1).symm
      · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1).symm
  -- otherwise: the slices of `B` and the canon `(A + T) ⊕ C`
  have hres : ∀ b ∈ B, ∀ b' ∈ B, πr b = πr b' → πq b = πq b' := fun b hb b' hb' hbb =>
    castHom_eq_of_castHom_eq_of_not hp hq hr hpq hpr hqr hN h hAc hM hĀ hpN hA1 hrN hqN hb hb' hbb
  obtain ⟨b, hb⟩ := h.nonempty_right
  obtain ⟨b₀, hb₀, -, hb₀r⟩ := exists_mem_castHom_eq hp hq hr hpq hpr hqr hN hM' hinj hBbar hp2N
    hqN hrN hres hb 0
  set T := B.filter fun t => πr t = 0
  set C := B.filter fun c => π₂ c = π₂ b₀
  set D := (A ×ˢ T).image fun x => x.1 + x.2 - b₀
  have hDC : IsTiling D C := isTiling_image_add_sub hp hq hr hpq hpr hqr hN h hM' hinj hBbar hp2N
    hqN hrN hres hb₀ hb₀r
  have hmem := mem_iff_exists_add_sub hp hq hr hpq hpr hqr hN hM' hinj hBbar hp2N hqN hrN hres
    hb₀ hb₀r
  -- `C` has `r` onsets
  have hCinj : Set.InjOn πr C := fun x hx y hy hxy => by
    obtain ⟨hxB, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyB, hy2⟩ := Finset.mem_filter.mp hy
    exact crt (hx2.trans hy2.symm) (hres x hxB y hyB hxy) hxy
  have hCc : C.card = r := by
    rw [← Finset.card_image_of_injOn hCinj]
    rw [show C.image πr = Finset.univ from Finset.eq_univ_of_forall fun z => by
      obtain ⟨c, hc, hc2, hcz⟩ := exists_mem_castHom_eq hp hq hr hpq hpr hqr hN hM' hinj hBbar hp2N
        hqN hrN hres hb₀ z
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hc2⟩, hcz⟩]
    rw [Finset.card_univ, ZMod.card]
  have hb₀C : b₀ ∈ C := Finset.mem_filter.mpr ⟨hb₀, rfl⟩
  rcases isPeriodic_or_vadd_eq_self_of_castHom_eq hq hr hqr (m := p ^ 2) (by rw [hN]; ring) hp2N
    hDC hCc hb₀C fun c hc => (Finset.mem_filter.mp hc).2 with hC | hD
  · -- `C` periodic: so is `B`
    right
    obtain ⟨t, ht0, ht⟩ := hC
    refine ⟨t, ht0, vadd_eq_self_of_forall_add_mem fun x hx => ?_⟩
    obtain ⟨t', ht', ht'r, c, hc, hc2, rfl⟩ := (hmem x).mp hx
    have htc : t + c ∈ C := by
      rw [← ht]; exact Finset.vadd_mem_vadd_finset (Finset.mem_filter.mpr ⟨hc, hc2⟩)
    obtain ⟨htcB, htc2⟩ := Finset.mem_filter.mp htc
    refine (hmem _).mpr ⟨t', ht', ht'r, t + c, htcB, htc2, by ring⟩
  · -- `D` kept by a shift of order `q`: the shift argument
    left
    set u := scaleEmb (p ^ 2) N (((q * r) / q : ℕ) : ZMod (q * r))
    have hu : u = ((p ^ 2 * r : ℕ) : ZMod N) := by
      simp only [u, scaleEmb]
      rw [Nat.mul_div_cancel_left _ hq.pos, ZMod.val_natCast_of_lt (by
        calc r = 1 * r := (one_mul r).symm
          _ < q * r := Nat.mul_lt_mul_of_pos_right hq.one_lt hr.pos)]
    have hu2 : π₂ u = 0 := by rw [hu, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hur : πr u = 0 := by rw [hu, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have huq : πq u ≠ 0 := by
      rw [hu, map_natCast, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)).symm
      · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h1)
    have hDk : ∀ k : ℕ, ∀ d ∈ D, k • u + d ∈ D := by
      intro k
      induction k with
      | zero => intro d hd; simpa using hd
      | succ k ih =>
        intro d hd
        have h1 : u + (k • u + d) ∈ D := by
          have := Finset.vadd_mem_vadd_finset (a := u) (ih d hd); rwa [hD] at this
        convert h1 using 1; rw [succ_nsmul]; abel
    have hTq : ∀ t ∈ T, ∀ t' ∈ T, πq t = πq t' := fun t ht t' ht' =>
      hres t (Finset.mem_filter.mp ht).1 t' (Finset.mem_filter.mp ht').1
        ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm)
    have hTr : ∀ t ∈ T, ∀ t' ∈ T, πr t = πr t' := fun t ht t' ht' =>
      (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm
    obtain ⟨hslice, hcover⟩ := slice_bijOn_castHom hp hq hr hpq hpr hqr hN h hAc hM hĀ hpN hA1 hrN 0
    have hTp : ∀ t ∈ T, ∀ t' ∈ T, πp t = πp t' → t = t' := fun t ht t' ht' htt =>
      hslice t (Finset.mem_filter.mp ht).1 t' (Finset.mem_filter.mp ht').1
        (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp ht').2 htt
    have hTcover : ∀ σ : ZMod p, ∃ t ∈ T, πp t = σ := fun σ => by
      obtain ⟨t, ht, htr, htp⟩ := hcover σ
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, htr⟩, htp⟩
    have hpqN : p * q ∣ N := ⟨p * r, by rw [hN]; ring⟩
    have hline : ∀ a ∈ A, ∀ a' ∈ A, πq a = πq a' → πp a = πp a' := fun a ha a' ha' haa => by
      have := castHom_eq_of_castHom_eq_left hp hq hr hpq hpr hqr hN h hAc hM hĀ hpN hA1 hqN hpqN
        ha ha' haa
      have := congrArg (ZMod.castHom (dvd_mul_right p q) (ZMod p)) this
      simpa only [castHom_castHom] using this
    have hmove : ∀ a ∈ A, ∀ t ∈ T, ∀ y : ZMod q, ∃ a' ∈ A, ∃ t' ∈ T,
        πq a' = y ∧ π₂ (a' + t') = π₂ (a + t) ∧ πr a' = πr a := by
      intro a ha t ht y
      have : Fact q.Prime := ⟨hq⟩
      set k := ((y - πq a) / πq u).val
      have hk : πq (k • u) = y - πq a := by
        rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ huq]
      have hd : a + t - b₀ ∈ D :=
        Finset.mem_image.mpr ⟨(a, t), Finset.mem_product.mpr ⟨ha, ht⟩, rfl⟩
      obtain ⟨⟨a', t'⟩, hat', he⟩ := Finset.mem_image.mp (hDk k _ hd)
      obtain ⟨ha', ht'⟩ := Finset.mem_product.mp hat'
      simp only at he
      have he' : a' + t' = k • u + a + t := by linear_combination he
      refine ⟨a', ha', t', ht', ?_, ?_, ?_⟩
      · have := congrArg πq he'
        rw [map_add, map_add, map_add, hk, hTq t' ht' t ht] at this
        linear_combination this
      · rw [he', map_add, map_add, map_add, map_nsmul, hu2, nsmul_zero, zero_add]
      · have := congrArg πr he'
        rw [map_add, map_add, map_add, map_nsmul, hur, nsmul_zero, zero_add,
          hTr t' ht' t ht] at this
        linear_combination this
    refine ⟨((N / p : ℕ) : ZMod N), ?_, vadd_eq_self_of_move hp hq hr hpq hpr hqr hN hp2N hqN hrN
      hpN hTq hTr hTp hTcover hline hmove hA1⟩
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    exact absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hN0 hpN) hp.pos) hd)
      (not_le.mpr (Nat.div_lt_self hN0 hp.one_lt))

/-- **The special pair of Sands' Thm 4.** On `N = p² q r` pulses, a canon with voices of `p q`
and `p r` onsets has a periodic voice. -/
theorem isPeriodic_or_isPeriodic_of_card_eq_mul [NeZero N] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    {A B : Finset (ZMod N)} (h : IsTiling A B) (hAc : A.card = p * q) (hBc : B.card = p * r) :
    IsPeriodic A ∨ IsPeriodic B := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p ^ 2 * q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  have : NeZero (p ^ 2 * r) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hr.ne_zero⟩
  have hcop2q : Nat.Coprime (p ^ 2) q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop2r : Nat.Coprime (p ^ 2) r :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hr).mpr hpr)
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have hpN : p ∣ N := ⟨p * q * r, by rw [hN]; ring⟩
  have hqN : q ∣ N := ⟨p ^ 2 * r, by rw [hN]; ring⟩
  have hrN : r ∣ N := ⟨p ^ 2 * q, by rw [hN]; ring⟩
  have hM : p ^ 2 * q ∣ N := ⟨r, by rw [hN]⟩
  have hM' : p ^ 2 * r ∣ N := ⟨q, by rw [hN]; ring⟩
  have hNp : N / p ≠ 0 := by
    rw [hN, show p ^ 2 * q * r = p * (p * q * r) by ring, Nat.mul_div_cancel_left _ hp.pos]
    exact mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have hper_of : ∀ {S : Finset (ZMod N)}, ((N / p : ℕ) : ZMod N) +ᵥ S = S → IsPeriodic S :=
    fun hS => ⟨_, natCast_ne_zero_of_lt (Nat.pos_of_ne_zero hNp)
      (Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) hp.one_lt), hS⟩
  have hpq' : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hpr' : ¬ p ∣ r := fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)
  -- step 1, on both sides
  rcases isPeriodic_image_or_vadd_eq_self (M := p ^ 2 * q) (n := r) hp (a := 2)
    (by norm_num) hpq' rfl
    (by rw [hN]) (Nat.Coprime.mul_left hcop2r hcopqr) hM hrN h (by rw [hAc]; ring) with hĀ | hB
  swap; · exact Or.inr (hper_of hB)
  rcases isPeriodic_image_or_vadd_eq_self (M := p ^ 2 * r) (n := q) hp (a := 2)
    (by norm_num) hpr' rfl
    (by rw [hN]; ring) (Nat.Coprime.mul_left hcop2q hcopqr.symm) hM' hqN h.symm
    (by rw [hBc]; ring) with hBper | hA
  swap; · exact Or.inl (hper_of hA)
  have hinjA := (isTiling_image_filter (M := p ^ 2 * q) (n := r) (by rw [hN])
    (Nat.Coprime.mul_left hcop2r hcopqr) hM hrN h (by rw [hAc]; exact ⟨p, by ring⟩) 0).1
  have hinjB := (isTiling_image_filter (M := p ^ 2 * r) (n := q) (by rw [hN]; ring)
    (Nat.Coprime.mul_left hcop2q hcopqr.symm) hM' hqN h.symm
    (by rw [hBc]; exact ⟨p, by ring⟩) 0).1
  have hĀc : (A.image (ZMod.castHom hM (ZMod (p ^ 2 * q)))).card = p * q := by
    rw [Finset.card_image_of_injOn hinjA, hAc]
  have hBbarc : (B.image (ZMod.castHom hM' (ZMod (p ^ 2 * r)))).card = p * r := by
    rw [Finset.card_image_of_injOn hinjB, hBc]
  have hdivq : (p ^ 2 * q) / p = p * q := by
    rw [show p ^ 2 * q = p * (p * q) by ring, Nat.mul_div_cancel_left _ hp.pos]
  have hdivq' : (p ^ 2 * q) / q = p ^ 2 := Nat.mul_div_cancel _ hq.pos
  have hdivr : (p ^ 2 * r) / p = p * r := by
    rw [show p ^ 2 * r = p * (p * r) by ring, Nat.mul_div_cancel_left _ hp.pos]
  have hdivr' : (p ^ 2 * r) / r = p ^ 2 := Nat.mul_div_cancel _ hr.pos
  rcases vadd_eq_self_or_of_isPeriodic_of_card_eq_mul hp hq ⟨p * q, by ring⟩ ⟨p ^ 2, by ring⟩
    hĀc hĀ with hAp | hAq <;>
  rcases vadd_eq_self_or_of_isPeriodic_of_card_eq_mul hp hr ⟨p * r, by ring⟩ ⟨p ^ 2, by ring⟩
    hBbarc hBper with hBp | hBr
  · -- both of order `p`: impossible
    exfalso
    rw [hdivq] at hAp
    rw [hdivr] at hBp
    have hcA := addOrderOf_dvd_card_filter (m := p) hM ⟨p * q, by ring⟩ hinjA hAp
      (by rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul])
    have hcB := addOrderOf_dvd_card_filter (m := p) hM' ⟨p * r, by ring⟩ hinjB hBp
      (by rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul])
    have hoA : addOrderOf ((p * q : ℕ) : ZMod (p ^ 2 * q)) = p := by
      rw [← hdivq]; exact addOrderOf_natCast_div ⟨p * q, by ring⟩
    have hoB : addOrderOf ((p * r : ℕ) : ZMod (p ^ 2 * r)) = p := by
      rw [← hdivr]; exact addOrderOf_natCast_div ⟨p * r, by ring⟩
    have hdvd := mul_dvd_div_of_dvd_card_filter hp hpN h
      (fun c => by have := hcA c; rwa [hoA] at this)
      (fun c => by have := hcB c; rwa [hoB] at this)
    rw [hN, show p ^ 2 * q * r = p * (p * (q * r)) by ring, Nat.mul_div_cancel_left _ hp.pos]
      at hdvd
    have := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
    rcases (Nat.Prime.dvd_mul hp).mp this with h1 | h1
    · exact hpq' h1
    · exact hpr' h1
  · exact isPeriodic_or_isPeriodic_of_order_p_r hp hq hr hpq hpr hqr hN h hAc hM
      (by rw [hdivq] at hAp; exact hAp) hM' hinjB (by rw [hdivr'] at hBr; exact hBr)
  · exact (isPeriodic_or_isPeriodic_of_order_p_r hp hr hq hpr hpq (Ne.symm hqr) (by rw [hN]; ring)
      h.symm hBc hM' (by rw [hdivr] at hBp; exact hBp) hM hinjA
      (by rw [hdivq'] at hAq; exact hAq)).symm
  · -- orders `q` and `r`: step 2
    rw [hdivq'] at hAq
    rw [hdivr'] at hBr
    have hp2N : p ^ 2 ∣ N := ⟨q * r, by rw [hN]; ring⟩
    have hoA : addOrderOf ((p ^ 2 : ℕ) : ZMod (p ^ 2 * q)) = q := by
      have := addOrderOf_natCast_div (M := p ^ 2 * q) (ℓ := q) ⟨p ^ 2, by ring⟩
      rwa [hdivq'] at this
    have hoB : addOrderOf ((p ^ 2 : ℕ) : ZMod (p ^ 2 * r)) = r := by
      have := addOrderOf_natCast_div (M := p ^ 2 * r) (ℓ := r) ⟨p ^ 2, by ring⟩
      rwa [hdivr'] at this
    refine isPeriodic_or_isPeriodic_of_fiber_card (m := p ^ 2) hq hr hqr (by rw [hN]; ring) hp2N
      h (fun a ha => ?_) (fun b hb => ?_)
    · have hc := addOrderOf_dvd_card_filter (m := p ^ 2) hM ⟨q, rfl⟩ hinjA hAq
        (by rw [map_natCast, ZMod.natCast_self]) (ZMod.castHom hp2N (ZMod (p ^ 2)) a)
      rw [hoA] at hc
      exact Nat.le_of_dvd (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩) hc
    · have hc := addOrderOf_dvd_card_filter (m := p ^ 2) hM' ⟨r, rfl⟩ hinjB hBr
        (by rw [map_natCast, ZMod.natCast_self]) (ZMod.castHom hp2N (ZMod (p ^ 2)) b)
      rw [hoB] at hc
      exact Nat.le_of_dvd (Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩) hc

/-- On `N = p² q r` pulses, a canon where `q` divides only the size of `A` and `r` only the size
of `B` has a periodic voice: Thm 2 when a voice is prime to `p`, the special pair otherwise. -/
theorem isPeriodic_or_isPeriodic_of_dvd_of_not_dvd [NeZero N] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hN : N = p ^ 2 * q * r)
    {A B : Finset (ZMod N)} (h : IsTiling A B) (hqA : q ∣ A.card) (hrB : r ∣ B.card)
    (hrA : ¬ r ∣ A.card) (hqB : ¬ q ∣ B.card) : IsPeriodic A ∨ IsPeriodic B := by
  have hN' := h.card_mul_card
  have hqp' : ¬ q ∣ p := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
  have hrp' : ¬ r ∣ p := fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm
  have hAd : A.card ∣ p ^ 2 * q * r := hN ▸ Dvd.intro _ hN'
  have hBd : B.card ∣ p ^ 2 * r * q :=
    (show p ^ 2 * q * r = p ^ 2 * r * q by ring) ▸ hN ▸ Dvd.intro_left _ hN'
  have hcop' : ∀ {ℓ x : ℕ}, ℓ.Prime → ¬ ℓ ∣ x → Nat.Coprime x ℓ :=
    fun hℓ hx => ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hx).symm
  by_cases hpA : p ∣ A.card
  swap
  · -- `|A|` divides `q`
    have hAq : A.card ∣ q := by
      have h1 := (hcop' hr hrA).dvd_of_dvd_mul_right hAd
      exact (Nat.Coprime.pow_right 2 (hcop' hp hpA)).dvd_of_dvd_mul_left h1
    refine isPeriodic_or_isPeriodic_of_card_dvd_prime_pow hq (a := 1) (n := p ^ 2 * r)
      le_rfl (fun hd => ?_) (by rw [hN]; ring) h (by rw [pow_one]; exact hAq)
    rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
    · exact hqp' (hq.dvd_of_dvd_pow h1)
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h1)
  by_cases hpB : p ∣ B.card
  swap
  · have hBr : B.card ∣ r := by
      have h1 := (hcop' hq hqB).dvd_of_dvd_mul_right hBd
      exact (Nat.Coprime.pow_right 2 (hcop' hp hpB)).dvd_of_dvd_mul_left h1
    refine (isPeriodic_or_isPeriodic_of_card_dvd_prime_pow hr (a := 1) (n := p ^ 2 * q)
      le_rfl (fun hd => ?_) (by rw [hN]; ring) h.symm (by rw [pow_one]; exact hBr)).symm
    rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
    · exact hrp' (hr.dvd_of_dvd_pow h1)
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1).symm
  obtain ⟨a', ha'⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq)
    hpA hqA
  obtain ⟨b', hb'⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hr).mpr hpr)
    hpB hrB
  have hpos : 0 < p ^ 2 * q * r := by
    have := hp.pos; have := hq.pos; have := hr.pos; positivity
  have h1 : p ^ 2 * q * r * (a' * b') = p ^ 2 * q * r * 1 := by
    calc p ^ 2 * q * r * (a' * b') = p * q * a' * (p * r * b') := by ring
      _ = _ := by rw [← ha', ← hb', hN', hN, mul_one]
  have hab := Nat.eq_of_mul_eq_mul_left hpos h1
  have ha1 : a' = 1 := Nat.eq_one_of_mul_eq_one_right hab
  have hb1 : b' = 1 := Nat.eq_one_of_mul_eq_one_left hab
  exact isPeriodic_or_isPeriodic_of_card_eq_mul hp hq hr hpq hpr hqr hN h
    (by rw [ha', ha1, mul_one]) (by rw [hb', hb1, mul_one])

/-- **Pulse cycles of `p² q r` pulses are good** (`p, q, r` distinct primes): every rhythmic
tiling canon on them repeats, in its rhythm or in its entries, so none is a Vuza canon. Sands
1957, Thm 4 pp. 75–78; Amiot 2016, Thm 3.30 p. 69. The proof is ours (module docstring). -/
theorem isGoodClock_prime_sq_mul_prime_mul_prime (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : IsGoodClock (p ^ 2 * q * r) := by
  intro A B h
  have : NeZero (p ^ 2 * q * r) :=
    ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero) hr.ne_zero⟩
  have hN := h.card_mul_card
  have hpq' : ¬ p ∣ q := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hpr' : ¬ p ∣ r := fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)
  have hqr' : ¬ q ∣ r := fun hd => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hqp' : ¬ q ∣ p := fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
  have hrp' : ¬ r ∣ p := fun hd => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm
  have hrq' : ¬ r ∣ q := fun hd => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm
  have hcop : ∀ {ℓ x : ℕ}, ℓ.Prime → ¬ ℓ ∣ x → Nat.Coprime x ℓ :=
    fun hℓ hx => ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hx).symm
  -- Thm 2 for a voice whose size divides `p²`, `q` or `r`
  have thm2 : ∀ {F E : Finset (ZMod (p ^ 2 * q * r))}, IsTiling F E →
      (F.card ∣ p ^ 2 ∨ F.card ∣ q ∨ F.card ∣ r) → IsPeriodic F ∨ IsPeriodic E := by
    intro F E hFE hF
    rcases hF with hF | hF | hF
    · refine isPeriodic_or_isPeriodic_of_card_dvd_prime_pow hp (a := 2) (n := q * r)
        (by norm_num) (fun hd => ?_) (by ring) hFE hF
      rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
      · exact hpq' h1
      · exact hpr' h1
    · refine isPeriodic_or_isPeriodic_of_card_dvd_prime_pow hq (a := 1) (n := p ^ 2 * r)
        le_rfl (fun hd => ?_) (by ring) hFE (by rw [pow_one]; exact hF)
      rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
      · exact hqp' (hq.dvd_of_dvd_pow h1)
      · exact hqr' h1
    · refine isPeriodic_or_isPeriodic_of_card_dvd_prime_pow hr (a := 1) (n := p ^ 2 * q)
        le_rfl (fun hd => ?_) (by ring) hFE (by rw [pow_one]; exact hF)
      rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
      · exact hrp' (hr.dvd_of_dvd_pow h1)
      · exact hrq' h1
  have hAdvd : A.card ∣ p ^ 2 * q * r := Dvd.intro _ hN
  have hBdvd : B.card ∣ p ^ 2 * q * r := Dvd.intro_left _ hN
  -- a voice prime to `q r` divides `p²`, and so on
  have red : ∀ {c : ℕ}, c ∣ p ^ 2 * q * r → (¬ q ∣ c ∧ ¬ r ∣ c → c ∣ p ^ 2) ∧
      (¬ p ∣ c ∧ ¬ r ∣ c → c ∣ q) ∧ (¬ p ∣ c ∧ ¬ q ∣ c → c ∣ r) := by
    intro c hc
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have := (hcop hr h2).dvd_of_dvd_mul_right hc
      exact (hcop hq h1).dvd_of_dvd_mul_right this
    · have h3 : c ∣ p ^ 2 * r * q := by rw [show p ^ 2 * r * q = p ^ 2 * q * r by ring]; exact hc
      have := (Nat.Coprime.pow_right 2 (hcop hp h1)).dvd_of_dvd_mul_left
        ((hcop hr h2).dvd_of_dvd_mul_left (by rw [show p ^ 2 * r * q = p ^ 2 * (r * q) by ring,
          ← mul_assoc, mul_comm (p ^ 2) r, mul_assoc] at h3; exact h3))
      exact this
    · have := (hcop hq h2).dvd_of_dvd_mul_left
        ((Nat.Coprime.pow_right 2 (hcop hp h1)).dvd_of_dvd_mul_left
          (by rw [show p ^ 2 * q * r = p ^ 2 * (q * r) by ring] at hc; exact hc))
      exact this
  have hpos : 0 < p ^ 2 * q * r := Nat.pos_of_ne_zero (NeZero.ne _)
  by_cases hA1 : ¬ q ∣ A.card ∧ ¬ r ∣ A.card
  · exact thm2 h (Or.inl ((red hAdvd).1 hA1))
  by_cases hB1 : ¬ q ∣ B.card ∧ ¬ r ∣ B.card
  · exact (thm2 h.symm (Or.inl ((red hBdvd).1 hB1))).symm
  -- a prime to the first power divides only one voice
  have once : ∀ {ℓ m : ℕ}, ℓ.Prime → ¬ ℓ ∣ p → ¬ ℓ ∣ m → p ^ 2 * q * r = ℓ * (p ^ 2 * m) →
      ¬ (ℓ ∣ A.card ∧ ℓ ∣ B.card) := by
    rintro ℓ m hℓ hℓp hℓm he ⟨h1, h2⟩
    have := Nat.mul_dvd_mul h1 h2
    rw [hN, he] at this
    rcases (Nat.Prime.dvd_mul hℓ).mp (Nat.dvd_of_mul_dvd_mul_left hℓ.pos this) with h3 | h3
    · exact hℓp (hℓ.dvd_of_dvd_pow h3)
    · exact hℓm h3
  have onceq := once hq hqp' hqr' (by ring)
  have oncer := once hr hrp' hrq' (by ring)
  push Not at hA1 hB1
  by_cases hqA : q ∣ A.card
  · have hqB : ¬ q ∣ B.card := fun h2 => onceq ⟨hqA, h2⟩
    have hrB : r ∣ B.card := hB1 hqB
    have hrA : ¬ r ∣ A.card := fun h2 => oncer ⟨h2, hrB⟩
    exact isPeriodic_or_isPeriodic_of_dvd_of_not_dvd hp hq hr hpq hpr hqr rfl h hqA hrB hrA hqB
  · have hrA : r ∣ A.card := by
      by_contra hrA
      exact hqA (by_contra fun hq' => absurd (hA1 hq') hrA)
    have hrB : ¬ r ∣ B.card := fun h2 => oncer ⟨hrA, h2⟩
    have hqB : q ∣ B.card := by
      by_contra hqB
      exact hrB (hB1 hqB)
    exact isPeriodic_or_isPeriodic_of_dvd_of_not_dvd hp hr hq hpr hpq (Ne.symm hqr) (by ring) h hrA
      hqB hqA hrB

end LastCase

/-- No Vuza canon on 60 pulses (`2² · 3 · 5`). -/
theorem isGoodClock_sixty : IsGoodClock 60 := by
  have h := isGoodClock_prime_sq_mul_prime_mul_prime Nat.prime_two Nat.prime_three Nat.prime_five
    (by decide) (by decide) (by decide)
  norm_num at h
  exact h

end TilingCanons
