module

public import KnownResultsPaperLib.Combinatorics.Additive.TilingCanons

/-!
# Jedrzejewski's construction of Vuza canons, as he states it

F. Jedrzejewski, *On the enumeration of Vuza canons*, arXiv:1304.6609v2 (2014):

* Thm 2 p. 2 (credited to Vuza 1991): a Vuza canon on `N` pulses needs `N` to be outside the
  orders `p^α`, `p^α q`, `p² q²`, `p^α q r` (`α = 1, 2`), `p q r s`; equivalently `N` is a
  *Vuza order* `n₁ n₂ n₃ p₁ p₂` with `p₁ ≠ p₂` primes and `n₁ p₁`, `n₂ p₂` coprime. (The paper
  writes the size condition as `pᵢ nᵢ ≥ 2`; with some `nᵢ = 1` the construction below gives
  periodic entries in every case with `N ≤ 600` (our brute-force check). Vuza's own statement,
  Perspectives of New Music 29(2) (1991), Prop 2.2 p. 34, asks for `nᵢ ≥ 2` for `i = 1, 2, 3`,
  and the remark after it says these `N` are exactly the orders outside his list `N` of Thm 2.2
  p. 33.) Its p. 1 gives the history: Rédei 1950 for `p^α`, `p q`, `p q r`;
  de Bruijn 1953 for `p^α q`; Sands 1957 for `p² q²`, `p² q r`, `p q r s` (Sands 1957, Thm 3 p. 74,
  Thm 4 p. 75, Thm 5 p. 78; on p. 73 he credits `p^λ`, `p^λ q`, `p q r` to Hajós, Rédei and de
  Bruijn together).
* Vuza's construction (Prop 2.2 p. 34, proof pp. 34–37; erratum to part 1 in 30(2) (1992) p. 125,
  for one line of p. 36) is more general than Thm 12 below: the rhythm is a sum of two
  non-periodic sets of representatives, and the entries are built from two sets stable under
  different subgroups. Its proof shows that neither of its own voices is periodic when every
  `nᵢ ≥ 2`; for Jedrzejewski's `R` that step is the hypothesis of `JedrzejewskiTheorem12`, and
  `not_isPeriodic_jedrzejewskiEntries` proves it here, with our own argument.
* Thm 12 p. 4: with `Iₐ = {0, …, a − 1}` and `k Iₐ` its multiples by `k`, the rhythm
  `S = A + B`, `A = n₁ p₁ n₃ I_{n₂}`, `B = n₂ p₂ n₃ I_{n₁}`, and the entries
  `R = (U + V' + K₁) ∪ (U' + V + K₂)`, `U = n₁ n₂ n₃ p₁ I_{p₂}`, `V = n₁ n₂ n₃ p₂ I_{p₁}`,
  `U' = n₂ n₃ I_{p₂}`, `V' = n₁ n₃ I_{p₁}`, `K₁ = {0}`, `K₂ = {1, …, n₃ − 1}`, make a Vuza canon on
  `N = n₁ n₂ n₃ p₁ p₂` pulses whenever `R` is not periodic. The paper says the proof is direct
  from its Lemma 9 p. 3 (`Iₐ ⊕ a I_b = ℤ/ab`, and `c Iₐ ⊕ a I_{bc} = ℤ/abc` for `a` prime to `c`).

The reading of `R` in `KnownResultsPaperLib.Combinatorics.Additive.TilingCanons` (taken from
Amiot 2016 p. 69, where the operator is garbled) is this one with the indices 1 and 2 exchanged;
`S` is symmetric in them, so both readings give Vuza canons (`isVuzaCanon_hundredEight` below is
built from the exchanged one).

* `multiplesSet N k a`: `k Iₐ`, defined as PaperLib's dilation `ZMod.dilateSetNat k Iₐ`
  (`multiplesSet_eq_image`: the pulses `k i`, `i < a`).
* `isTiling_multiplesSet_one`, `isTiling_multiplesSet_of_coprime`: Lemma 9 p. 3, both halves,
  from PaperLib's `ZMod.isTiling_grid_zero_image_range` and Tijdeman's dilation theorem
  `ZMod.IsTiling.dilateSetNat_left` (`PaperLib/Combinatorics/IntegerTiling/`, `Tijdeman.lean`
  and `SubgroupReduction.lean`; AI-written, agent-reviewed only).
* `jedrzejewskiRhythm`, `jedrzejewskiEntries`: `S` and `R` on a pulse cycle of `N` pulses.
* `JedrzejewskiTheorem12`: Thm 12 as a statement, proved as `jedrzejewskiTheorem12`, from
  `isTiling_jedrzejewski` (`S ⊕ R` tiles; primality is not used, only `n₁ p₁` prime to `n₂ p₂`)
  and `not_isPeriodic_jedrzejewskiRhythm` (`S` is never periodic, for any `nᵢ ≥ 1`).
* `not_isPeriodic_jedrzejewskiEntries`: `R` is not periodic when every `nᵢ ≥ 2` (Vuza's
  condition), so `isVuzaCanon_jedrzejewski`: `(S, R)` is a Vuza canon on every
  `N = n₁ n₂ n₃ p₁ p₂` with `p₁, p₂ ≥ 2`, every `nᵢ ≥ 2` and `n₁ p₁` prime to `n₂ p₂`, with no
  hypothesis on `R` (primality of `p₁, p₂` is not used).
* `isVuzaCanon_jedrzejewski_seventyTwo`, `isVuzaCanon_hundredEight`,
  `isVuzaCanon_hundredTwenty`: instances on 72, 108 and 120 pulses (the three smallest bad
  orders), from `isVuzaCanon_jedrzejewski`; for 108 and 120 the kernel only checks that the
  listed rhythm and entries are the construction's (`jedrzejewski_hundredEight`, ...).

The proof does not go through Lemma 9. The tiling is shown pulse by pulse: residue modulo `n₃`
picks the half of `R`, then division by a unit modulo `n₁` (or `n₂`) and a mixed-radix
expansion give the summands, and `|S| |R| ≤ N` turns the onto sum map into a bijection
(`isTiling_of_forall_exists_add_eq`). The rhythm is not periodic because, reduced modulo
`n₃ n₁ p₁`, it is `n₃ n₂ p₂ I_{n₁}`, a run of `n₁` pulses on a cycle of `n₁ p₁ ≥ 2 n₁` steps,
which a shift cannot keep (and the same modulo `n₃ n₂ p₂`). So, of Thm 12's three conditions,
only the non-periodicity of `R` stays a hypothesis, as in the paper; with every `nᵢ ≥ 2` it is
proved too (the section on the entries says how).

Ours: the Lean, the proof, the instance. The construction and the statement are Jedrzejewski's.
-/

@[expose] public section

open scoped Pointwise

namespace TilingCanons

open ZMod

/-- `k Iₐ`: the pulses `0, k, 2k, …, (a − 1)k` on a pulse cycle of `N` pulses. It is PaperLib's
dilation `ZMod.dilateSetNat k` (`PaperLib/Combinatorics/IntegerTiling/SubgroupReduction.lean`) of
`Iₐ`, so that Tijdeman's dilation theorem (`ZMod.IsTiling.dilateSetNat_left`) applies to it. -/
def multiplesSet (N k a : ℕ) : Finset (ZMod N) :=
  dilateSetNat k ((Finset.range a).image fun i : ℕ => (i : ZMod N))

/-- `k Iₐ` pulse by pulse. -/
theorem multiplesSet_eq_image (N k a : ℕ) :
    multiplesSet N k a = (Finset.range a).image fun i => ((k * i : ℕ) : ZMod N) := by
  rw [multiplesSet, dilateSetNat_def, Finset.image_image]
  congr 1
  funext i
  simp

/-- `a I_b` on a pulse cycle of `a b` pulses is PaperLib's grid of step `a` (`ZMod.grid 0 a`). -/
theorem multiplesSet_eq_grid {a b : ℕ} [NeZero (a * b)] :
    multiplesSet (a * b) a b = grid (0 : ZMod (a * b)) a := by
  have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (a * b)))
  have hab : ((a : ZMod (a * b)) * (b : ZMod (a * b))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  ext x
  rw [multiplesSet_eq_image, Finset.mem_image, mem_grid_iff]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, by push_cast; ring⟩
  · rintro ⟨y, rfl⟩
    refine ⟨y.val % b, Finset.mem_range.2 (Nat.mod_lt _ hb), ?_⟩
    have hy : (y : ZMod (a * b)) = ((y.val % b : ℕ) : ZMod (a * b)) +
        (b : ZMod (a * b)) * ((y.val / b : ℕ) : ZMod (a * b)) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    generalize y.val % b = r at hy ⊢
    generalize y.val / b = q at hy
    rw [hy]
    push_cast
    linear_combination (-(q : ZMod (a * b))) * hab

/-- **Jedrzejewski's Lemma 9 p. 3, first half**: `Iₐ ⊕ a I_b = ℤ/ab`. It is PaperLib's
`ZMod.isTiling_grid_zero_image_range` (`PaperLib/Combinatorics/IntegerTiling/Tijdeman.lean`). -/
theorem isTiling_multiplesSet_one {a b : ℕ} [NeZero (a * b)] :
    IsTiling (multiplesSet (a * b) 1 a) (multiplesSet (a * b) a b) := by
  rw [multiplesSet_eq_grid, multiplesSet, dilateSetNat_one]
  exact (isTiling_grid_zero_image_range (dvd_mul_right a b)).symm

/-- **Jedrzejewski's Lemma 9 p. 3, second half**: `c Iₐ ⊕ a I_{bc} = ℤ/abc` for `c` prime to `a`:
the first half on `a (b c)` pulses, dilated on the left by `c` (Tijdeman's dilation theorem,
PaperLib's `ZMod.IsTiling.dilateSetNat_left`). -/
theorem isTiling_multiplesSet_of_coprime {a b c : ℕ} [NeZero (a * (b * c))]
    (hc : Nat.Coprime c a) :
    IsTiling (multiplesSet (a * (b * c)) c a) (multiplesSet (a * (b * c)) a (b * c)) := by
  have h := isTiling_multiplesSet_one (a := a) (b := b * c)
  rw [multiplesSet, dilateSetNat_one] at h
  have hbc : 0 < b * c := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (a * (b * c))))
  have hcard : ((Finset.range a).image fun i : ℕ => (i : ZMod (a * (b * c)))).card = a := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hle : a ≤ a * (b * c) := Nat.le_mul_of_pos_right a hbc
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hij
  exact h.dilateSetNat_left (r := c) (by rwa [hcard])

/-- Jedrzejewski's rhythm `S = n₁ p₁ n₃ I_{n₂} + n₂ p₂ n₃ I_{n₁}` (Thm 12 p. 4). -/
def jedrzejewskiRhythm (N p₁ p₂ n₁ n₂ n₃ : ℕ) : Finset (ZMod N) :=
  multiplesSet N (n₁ * p₁ * n₃) n₂ + multiplesSet N (n₂ * p₂ * n₃) n₁

/-- Jedrzejewski's entries `R = (U + V' + {0}) ∪ (U' + V + {1, …, n₃ − 1})` (Thm 12 p. 4). -/
def jedrzejewskiEntries (N p₁ p₂ n₁ n₂ n₃ : ℕ) : Finset (ZMod N) :=
  (multiplesSet N (n₁ * n₂ * n₃ * p₁) p₂ + multiplesSet N (n₁ * n₃) p₁) ∪
    (multiplesSet N (n₂ * n₃) p₂ + multiplesSet N (n₁ * n₂ * n₃ * p₂) p₁ +
      (Finset.Ioo 0 n₃).image fun i => ((i : ℕ) : ZMod N))

/-- Jedrzejewski's Thm 12 p. 4, as stated there: for distinct primes `p₁, p₂` and positive
`n₁, n₂, n₃` with `n₁ p₁` prime to `n₂ p₂`, if the entries `R` are not periodic, `(S, R)` is a
Vuza canon on `n₁ n₂ n₃ p₁ p₂` pulses. Stated, not proved. -/
def JedrzejewskiTheorem12 : Prop :=
  ∀ p₁ p₂ n₁ n₂ n₃ : ℕ, p₁.Prime → p₂.Prime → p₁ ≠ p₂ → 0 < n₁ → 0 < n₂ → 0 < n₃ →
    Nat.Coprime (n₁ * p₁) (n₂ * p₂) →
    ¬ IsPeriodic (jedrzejewskiEntries (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃) →
    IsVuzaCanon (jedrzejewskiRhythm (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃)
      (jedrzejewskiEntries (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃)

/-! ### Proof of Thm 12

The tiling: `S` and `R₁ = U + V'` lie in `n₃ ℤ`, and `R₂ = U' + V + K₂` has one coset of `n₃ ℤ` for
each `k ∈ K₂`. Dividing by `n₃`, a pulse `y` of `ℤ/n₁ n₂ p₁ p₂` is
`y = b n₂ p₂ + n₁ (v + p₁ (a + n₂ u))` (from `S + R₁`) and `y = a n₁ p₁ + n₂ (u + p₂ (b + n₁ v))`
(from `S + U' + V`): choose `b` modulo `n₁` (where `n₂ p₂` is invertible), then write what is
left in mixed radix. Every pulse is reached and `|S| |R| ≤ N`, so the sum is a bijection. The
rhythm: reduced modulo `n₃ n₁ p₁`, `S` is `n₃ n₂ p₂ I_{n₁}`, which no nonzero shift keeps since
`I_{n₁}` is shorter than half of `ℤ/n₁ p₁`; likewise modulo `n₃ n₂ p₂`. -/

/-- A tiling from a sum map onto the pulse cycle and a size bound `|A| |B| ≤ N`. -/
theorem isTiling_of_forall_exists_add_eq {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (h : ∀ x : ZMod N, ∃ a ∈ A, ∃ b ∈ B, a + b = x) (hcard : A.card * B.card ≤ N) :
    IsTiling A B := by
  rw [isTiling_iff_isComplement, AddSubgroup.IsComplement,
    Fintype.bijective_iff_surjective_and_card]
  have hs : Function.Surjective
      fun x : ↥(A : Set (ZMod N)) × ↥(B : Set (ZMod N)) => (x.1 : ZMod N) + x.2 := by
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := h x
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  refine ⟨hs, le_antisymm ?_ (Fintype.card_le_of_surjective _ hs)⟩
  simpa [Fintype.card_prod, ZMod.card] using hcard

/-- Division with a unit: for `c` prime to `n`, every integer `y` is `b c + n z` modulo `n k`,
with `b < n` and `z < k`. -/
private theorem exists_add_mul_dvd_sub {c n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hc : Nat.Coprime c n) (y : ℤ) :
    ∃ b < n, ∃ z < k, ((n * k : ℕ) : ℤ) ∣ y - (b * c + n * z : ℕ) := by
  have : NeZero n := ⟨hn.ne'⟩
  set u : (ZMod n)ˣ := ZMod.unitOfCoprime c hc
  set b := ((y : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)).val
  have hb : ((b * c : ℕ) : ZMod n) = (y : ZMod n) := by
    have hu : ((c : ℕ) : ZMod n) = (u : ZMod n) := rfl
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hu, mul_assoc, Units.inv_mul, mul_one]
  have hdvd : (n : ℤ) ∣ y - (b * c : ℕ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hb ⊢
    rw [hb, sub_self]
  obtain ⟨w, hw⟩ := hdvd
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  refine ⟨b, ZMod.val_lt _, (w % k).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos w hk'
    omega
  · refine ⟨w / k, ?_⟩
    have h0 : 0 ≤ w % k := Int.emod_nonneg w hk'.ne'
    have hz : (((w % k).toNat : ℕ) : ℤ) = w % k := Int.toNat_of_nonneg h0
    push_cast at hw ⊢
    rw [hz, Int.emod_def]
    linear_combination hw

/-- Mixed radix: `z < p (n q)` is `v + p (a + n u)` with `v < p`, `a < n`, `u < q`. -/
private theorem exists_mixedRadix {p n q z : ℕ} (hp : 0 < p) (hn : 0 < n) (hz : z < p * (n * q)) :
    ∃ v < p, ∃ a < n, ∃ u < q, z = v + p * (a + n * u) := by
  refine ⟨z % p, Nat.mod_lt _ hp, z / p % n, Nat.mod_lt _ hn, z / p / n, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc z < p * (n * q) := hz
      _ = q * (p * n) := by ring
  · rw [Nat.mod_add_div (z / p) n, Nat.mod_add_div]

/-- The cancellation behind the rhythm: if `L c (b₀ + n − 1) ≡ L c b'` modulo `L n p`, with
`c` prime to `n p`, `p ≥ 2` and `b₀, b' < n`, then `b₀ = 0`. -/
private theorem eq_zero_of_modEq {L n p c b₀ b' : ℕ} (hL : 0 < L) (hp : 2 ≤ p)
    (hc : Nat.Coprime c (n * p)) (hb₀ : b₀ < n) (hb' : b' < n)
    (h : L * (c * (b₀ + (n - 1))) ≡ L * (c * b') [MOD L * (n * p)]) : b₀ = 0 := by
  have h1 := Nat.ModEq.mul_left_cancel' hL.ne' h
  have h2 := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.gcd_eq_one hc.symm) h1
  have hnp : 2 * n ≤ n * p := by nlinarith
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  omega

theorem mem_multiplesSet {N k a : ℕ} {x : ZMod N} :
    x ∈ multiplesSet N k a ↔ ∃ i < a, ((k * i : ℕ) : ZMod N) = x := by
  simp [multiplesSet_eq_image]

theorem card_multiplesSet_le (N k a : ℕ) : (multiplesSet N k a).card ≤ a := by
  rw [multiplesSet_eq_image]
  exact Finset.card_image_le.trans (Finset.card_range a).le

/-- **Jedrzejewski's rhythm `S` and entries `R` tile** the pulse cycle of `n₁ n₂ n₃ p₁ p₂`
pulses whenever `n₁ p₁` is prime to `n₂ p₂` (Thm 12 p. 4, first half). -/
theorem isTiling_jedrzejewski {p₁ p₂ n₁ n₂ n₃ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (hn₃ : 0 < n₃) (hcop : Nat.Coprime (n₁ * p₁) (n₂ * p₂)) :
    IsTiling (jedrzejewskiRhythm (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃)
      (jedrzejewskiEntries (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃) := by
  set N := n₁ * n₂ * n₃ * p₁ * p₂ with hN
  have : NeZero N := ⟨by positivity⟩
  refine isTiling_of_forall_exists_add_eq (fun x => ?_) ?_
  · -- `x = k + n₃ y` with `k < n₃`
    have hx : x = ((x.val % n₃ + n₃ * (x.val / n₃) : ℕ) : ZMod N) := by
      rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
    set k := x.val % n₃
    set y := x.val / n₃
    rcases Nat.eq_zero_or_pos k with hk | hk
    · -- `S + R₁`
      obtain ⟨b, hb, z, hz, hd⟩ := exists_add_mul_dvd_sub (c := n₂ * p₂) (k := p₁ * (n₂ * p₂))
        hn₁ (by positivity) (Nat.Coprime.coprime_dvd_right (dvd_mul_right n₁ p₁) hcop.symm) y
      obtain ⟨v, hv, a, ha, u, hu, rfl⟩ := exists_mixedRadix hp₁ hn₂ hz
      obtain ⟨q, hq⟩ := hd
      refine ⟨((n₁ * p₁ * n₃ * a : ℕ) : ZMod N) + ((n₂ * p₂ * n₃ * b : ℕ) : ZMod N),
        Finset.add_mem_add (mem_multiplesSet.2 ⟨a, ha, rfl⟩) (mem_multiplesSet.2 ⟨b, hb, rfl⟩),
        ((n₁ * n₂ * n₃ * p₁ * u : ℕ) : ZMod N) + ((n₁ * n₃ * v : ℕ) : ZMod N),
        Finset.mem_union_left _ (Finset.add_mem_add (mem_multiplesSet.2 ⟨u, hu, rfl⟩)
          (mem_multiplesSet.2 ⟨v, hv, rfl⟩)), ?_⟩
      rw [hx, hk]
      have h0 : (((n₃ * y : ℕ) : ℤ) : ZMod N) - (((n₁ * p₁ * n₃ * a + n₂ * p₂ * n₃ * b +
          (n₁ * n₂ * n₃ * p₁ * u + n₁ * n₃ * v) : ℕ) : ℤ) : ZMod N) = 0 := by
        rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine ⟨q, ?_⟩
        push_cast at hq ⊢
        rw [hN]
        push_cast
        linear_combination (n₃ : ℤ) * hq
      push_cast at h0 ⊢
      linear_combination -h0
    · -- `S + U' + V + k`
      obtain ⟨a, ha, z, hz, hd⟩ := exists_add_mul_dvd_sub (c := n₁ * p₁) (k := p₂ * (n₁ * p₁))
        hn₂ (by positivity) (Nat.Coprime.coprime_dvd_right (dvd_mul_right n₂ p₂) hcop) y
      obtain ⟨u, hu, b, hb, v, hv, rfl⟩ := exists_mixedRadix hp₂ hn₁ hz
      obtain ⟨q, hq⟩ := hd
      have hkn : k < n₃ := Nat.mod_lt _ hn₃
      refine ⟨((n₁ * p₁ * n₃ * a : ℕ) : ZMod N) + ((n₂ * p₂ * n₃ * b : ℕ) : ZMod N),
        Finset.add_mem_add (mem_multiplesSet.2 ⟨a, ha, rfl⟩) (mem_multiplesSet.2 ⟨b, hb, rfl⟩),
        ((n₂ * n₃ * u : ℕ) : ZMod N) + ((n₁ * n₂ * n₃ * p₂ * v : ℕ) : ZMod N) + ((k : ℕ) : ZMod N),
        Finset.mem_union_right _ (Finset.add_mem_add (Finset.add_mem_add
          (mem_multiplesSet.2 ⟨u, hu, rfl⟩) (mem_multiplesSet.2 ⟨v, hv, rfl⟩))
          (Finset.mem_image.2 ⟨k, Finset.mem_Ioo.2 ⟨hk, hkn⟩, rfl⟩)), ?_⟩
      rw [hx]
      have h0 : (((n₃ * y : ℕ) : ℤ) : ZMod N) - (((n₁ * p₁ * n₃ * a + n₂ * p₂ * n₃ * b +
          (n₂ * n₃ * u + n₁ * n₂ * n₃ * p₂ * v) : ℕ) : ℤ) : ZMod N) = 0 := by
        rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine ⟨q, ?_⟩
        push_cast at hq ⊢
        rw [hN]
        push_cast
        linear_combination (n₃ : ℤ) * hq
      push_cast at h0 ⊢
      linear_combination -h0
  · have hS : (jedrzejewskiRhythm N p₁ p₂ n₁ n₂ n₃).card ≤ n₂ * n₁ :=
      Finset.card_add_le.trans (Nat.mul_le_mul (card_multiplesSet_le _ _ _)
        (card_multiplesSet_le _ _ _))
    have hR : (jedrzejewskiEntries N p₁ p₂ n₁ n₂ n₃).card ≤ p₂ * p₁ + p₂ * p₁ * (n₃ - 1) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact Finset.card_add_le.trans (Nat.mul_le_mul (card_multiplesSet_le _ _ _)
          (card_multiplesSet_le _ _ _))
      · refine Finset.card_add_le.trans (Nat.mul_le_mul (Finset.card_add_le.trans
          (Nat.mul_le_mul (card_multiplesSet_le _ _ _) (card_multiplesSet_le _ _ _))) ?_)
        exact Finset.card_image_le.trans (by simp)
    calc _ ≤ (n₂ * n₁) * (p₂ * p₁ + p₂ * p₁ * (n₃ - 1)) := Nat.mul_le_mul hS hR
      _ = N := by
        obtain ⟨m, rfl⟩ : ∃ m, n₃ = m + 1 := ⟨n₃ - 1, by omega⟩
        simp only [hN, Nat.add_sub_cancel]
        ring

/-- **Jedrzejewski's rhythm `S` is not periodic** when `p₁, p₂ ≥ 2` and `n₁ p₁` is prime to
`n₂ p₂` (Thm 12 p. 4, second half). -/
theorem not_isPeriodic_jedrzejewskiRhythm {p₁ p₂ n₁ n₂ n₃ : ℕ} (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃) (hcop : Nat.Coprime (n₁ * p₁) (n₂ * p₂)) :
    ¬ IsPeriodic (jedrzejewskiRhythm (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃) := by
  set N := n₁ * n₂ * n₃ * p₁ * p₂ with hN
  rintro ⟨t, ht0, ht⟩
  have hmem : ∀ a < n₂, ∀ b < n₁, ((n₁ * p₁ * n₃ * a : ℕ) : ZMod N) +
      ((n₂ * p₂ * n₃ * b : ℕ) : ZMod N) ∈ jedrzejewskiRhythm N p₁ p₂ n₁ n₂ n₃ :=
    fun a ha b hb =>
      Finset.add_mem_add (mem_multiplesSet.2 ⟨a, ha, rfl⟩) (mem_multiplesSet.2 ⟨b, hb, rfl⟩)
  have hshift : ∀ s ∈ jedrzejewskiRhythm N p₁ p₂ n₁ n₂ n₃,
      ∃ a < n₂, ∃ b < n₁, ((n₁ * p₁ * n₃ * a : ℕ) : ZMod N) +
        ((n₂ * p₂ * n₃ * b : ℕ) : ZMod N) = t + s := by
    intro s hs
    have : t + s ∈ jedrzejewskiRhythm N p₁ p₂ n₁ n₂ n₃ := by
      rw [← ht]; exact Finset.vadd_mem_vadd_finset hs
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.1 this
    obtain ⟨a, ha, rfl⟩ := mem_multiplesSet.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_multiplesSet.1 hy
    exact ⟨a, ha, b, hb, hxy⟩
  -- `t` itself is in `S`
  obtain ⟨a₀, ha₀, b₀, hb₀, ht'⟩ := hshift _ (hmem 0 hn₂ 0 hn₁)
  simp only [mul_zero, Nat.cast_zero, add_zero] at ht'
  -- shifting the last pulse of `n₃ n₂ p₂ I_{n₁}`
  obtain ⟨a₁, -, b₁, hb₁, h₁⟩ := hshift _ (hmem 0 hn₂ (n₁ - 1) (by omega))
  obtain ⟨a₂, ha₂, b₂, -, h₂⟩ := hshift _ (hmem (n₂ - 1) (by omega) 0 hn₁)
  have hb : b₀ = 0 := by
    have hd : n₃ * (n₁ * p₁) ∣ N := ⟨n₂ * p₂, by rw [hN]; ring⟩
    have h := congrArg (ZMod.castHom hd (ZMod (n₃ * (n₁ * p₁)))) h₁
    rw [← ht'] at h
    simp only [map_add, map_natCast] at h
    have hz : ∀ a, ((n₁ * p₁ * n₃ * a : ℕ) : ZMod (n₃ * (n₁ * p₁))) = 0 := fun a =>
      (ZMod.natCast_eq_zero_iff _ _).2 ⟨a, by ring⟩
    rw [hz, hz, hz, zero_add, zero_add, zero_add] at h
    refine eq_zero_of_modEq hn₃ hp₁ (Nat.Coprime.symm hcop) hb₀ hb₁ ?_
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast at h ⊢
    linear_combination -h
  have ha : a₀ = 0 := by
    have hd : n₃ * (n₂ * p₂) ∣ N := ⟨n₁ * p₁, by rw [hN]; ring⟩
    have h := congrArg (ZMod.castHom hd (ZMod (n₃ * (n₂ * p₂)))) h₂
    rw [← ht'] at h
    simp only [map_add, map_natCast] at h
    have hz : ∀ b, ((n₂ * p₂ * n₃ * b : ℕ) : ZMod (n₃ * (n₂ * p₂))) = 0 := fun b =>
      (ZMod.natCast_eq_zero_iff _ _).2 ⟨b, by ring⟩
    rw [hz, hz, hz, add_zero, add_zero, add_zero] at h
    refine eq_zero_of_modEq hn₃ hp₂ hcop ha₀ ha₂ ?_
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast at h ⊢
    linear_combination -h
  apply ht0
  rw [← ht', ha, hb]
  simp

/-! ### The entries are not periodic when every `nᵢ ≥ 2`

Vuza's condition (Prop 2.2 p. 34). Read modulo `n₃`, `R₁ = U + V'` is the class `0` and
`R₂ = U' + V + K₂` the other classes. If a shift `t` keeps `R` and `t ≡ 0 (mod n₃)`, it keeps
`R₁` and `R₂`; read modulo `N / p₂`, `R₁` is the run `n₁ n₃ I_{p₁}` on a cycle of `n₂ p₁ ≥ 2 p₁`
steps, so `t` lies in `U`, and likewise in `V`, which meet only at `0`. If `t ≢ 0 (mod n₃)`, `t`
carries some class of `R₂` onto `R₁`, so `R₁` is kept by the generator `N / p₁` of `V`, and then
by a multiple of it that is `n₁ n₂ n₃` modulo `N / p₂`: the run `n₁ n₃ I_{p₁}` would be kept by
the step `n₂ ≥ 1` of a cycle of `n₂ p₁` steps, longer than the run. -/

theorem mem_jedrzejewskiEntries {N p₁ p₂ n₁ n₂ n₃ : ℕ} {x : ZMod N} :
    x ∈ jedrzejewskiEntries N p₁ p₂ n₁ n₂ n₃ ↔
      (∃ i < p₂, ∃ j < p₁, ((n₁ * n₂ * n₃ * p₁ * i : ℕ) : ZMod N) +
        ((n₁ * n₃ * j : ℕ) : ZMod N) = x) ∨
      (∃ i < p₂, ∃ h < p₁, ∃ k, 0 < k ∧ k < n₃ ∧ ((n₂ * n₃ * i : ℕ) : ZMod N) +
        ((n₁ * n₂ * n₃ * p₂ * h : ℕ) : ZMod N) + ((k : ℕ) : ZMod N) = x) := by
  simp only [jedrzejewskiEntries, Finset.mem_union, Finset.mem_add, mem_multiplesSet,
    Finset.mem_image, Finset.mem_Ioo]
  constructor
  · rintro (⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩ |
      ⟨_, ⟨_, ⟨i, hi, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩, _, ⟨k, ⟨hk0, hk⟩, rfl⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, j, hj, rfl⟩
    · exact Or.inr ⟨i, hi, h, hh, k, hk0, hk, rfl⟩
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, h, hh, k, hk0, hk, rfl⟩)
    · exact Or.inl ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨_, ⟨i, hi, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩, _, ⟨k, ⟨hk0, hk⟩, rfl⟩, rfl⟩

/-- **Jedrzejewski's entries `R` are not periodic** when `p₁, p₂ ≥ 2`, every `nᵢ ≥ 2` and
`n₁ p₁` is prime to `n₂ p₂` (Vuza 1991, Prop 2.2 p. 34, for his more general construction). -/
theorem not_isPeriodic_jedrzejewskiEntries {p₁ p₂ n₁ n₂ n₃ : ℕ} (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂)
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) (hcop : Nat.Coprime (n₁ * p₁) (n₂ * p₂)) :
    ¬ IsPeriodic (jedrzejewskiEntries (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃) := by
  set N := n₁ * n₂ * n₃ * p₁ * p₂ with hN
  set R := jedrzejewskiEntries N p₁ p₂ n₁ n₂ n₃
  rintro ⟨t, ht0, ht⟩
  have hp : Nat.Coprime p₁ p₂ :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) (Nat.Coprime.coprime_dvd_right
      (dvd_mul_left _ _) hcop)
  have hR : ∀ x ∈ R, t + x ∈ R := fun x hx => by
    rw [← ht]; exact Finset.vadd_mem_vadd_finset hx
  have hR' : ∀ x ∈ R, -t + x ∈ R := fun x hx => by
    rw [← ht] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.1 hx
    simpa [vadd_eq_add] using hy
  have hd3 : n₃ ∣ N := ⟨n₁ * n₂ * p₁ * p₂, by rw [hN]; ring⟩
  set ρ := ZMod.castHom hd3 (ZMod n₃)
  have hρ0 : ∀ m : ℕ, n₃ ∣ m → ρ (m : ZMod N) = 0 := fun m hm => by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hm
  have hρk : ∀ k : ℕ, 0 < k → k < n₃ → ρ (k : ZMod N) ≠ 0 := fun k hk0 hk => by
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.eq_zero_of_dvd_of_lt hd hk) hk0.ne'
  have hk_eq : ∀ k k' : ℕ, k < n₃ → k' < n₃ → ρ (k : ZMod N) = ρ (k' : ZMod N) → k = k' := by
    intro k k' hk hk' he
    rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff'] at he
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at he
  -- the two halves, told apart by `ρ`
  have hR₁ : ∀ i j : ℕ, ρ (((n₁ * n₂ * n₃ * p₁ * i : ℕ) : ZMod N) +
      ((n₁ * n₃ * j : ℕ) : ZMod N)) = 0 := fun i j => by
    rw [map_add, hρ0 _ ⟨n₁ * n₂ * p₁ * i, by ring⟩, hρ0 _ ⟨n₁ * j, by ring⟩, add_zero]
  have hR₂ : ∀ i h k : ℕ, ρ (((n₂ * n₃ * i : ℕ) : ZMod N) +
      ((n₁ * n₂ * n₃ * p₂ * h : ℕ) : ZMod N) + ((k : ℕ) : ZMod N)) = ρ (k : ZMod N) :=
    fun i h k => by
      rw [map_add, map_add, hρ0 _ ⟨n₂ * i, by ring⟩, hρ0 _ ⟨n₁ * n₂ * p₂ * h, by ring⟩,
        zero_add, zero_add]
  have hfirst : ∀ x ∈ R, ρ x = 0 → ∃ i < p₂, ∃ j < p₁,
      ((n₁ * n₂ * n₃ * p₁ * i : ℕ) : ZMod N) + ((n₁ * n₃ * j : ℕ) : ZMod N) = x := by
    intro x hx hρ
    rcases mem_jedrzejewskiEntries.1 hx with hx | ⟨i, -, h, -, k, hk0, hk, rfl⟩
    · exact hx
    · exact absurd (by rw [← hR₂ i h k]; exact hρ) (hρk k hk0 hk)
  have hsecond : ∀ x ∈ R, ρ x ≠ 0 → ∃ i < p₂, ∃ h < p₁, ∃ k, 0 < k ∧ k < n₃ ∧
      ((n₂ * n₃ * i : ℕ) : ZMod N) + ((n₁ * n₂ * n₃ * p₂ * h : ℕ) : ZMod N) +
        ((k : ℕ) : ZMod N) = x := by
    intro x hx hρ
    rcases mem_jedrzejewskiEntries.1 hx with ⟨i, -, j, -, rfl⟩ | hx
    · exact absurd (hR₁ i j) hρ
    · exact hx
  have hmem₁ : ∀ i < p₂, ∀ j < p₁, ((n₁ * n₂ * n₃ * p₁ * i : ℕ) : ZMod N) +
      ((n₁ * n₃ * j : ℕ) : ZMod N) ∈ R := fun i hi j hj =>
    mem_jedrzejewskiEntries.2 (Or.inl ⟨i, hi, j, hj, rfl⟩)
  have hmem₂ : ∀ i < p₂, ∀ h < p₁, ∀ k, 0 < k → k < n₃ → ((n₂ * n₃ * i : ℕ) : ZMod N) +
      ((n₁ * n₂ * n₃ * p₂ * h : ℕ) : ZMod N) + ((k : ℕ) : ZMod N) ∈ R :=
    fun i hi h hh k hk0 hk => mem_jedrzejewskiEntries.2 (Or.inr ⟨i, hi, h, hh, k, hk0, hk, rfl⟩)
  have hN0 : ∀ m : ℕ, N ∣ m → (m : ZMod N) = 0 := fun m hm => (ZMod.natCast_eq_zero_iff _ _).2 hm
  have h0R : (0 : ZMod N) ∈ R := by
    simpa using hmem₁ 0 (by omega) 0 (by omega)
  by_cases hρt : ρ t = 0
  · -- `t` keeps both halves: it lies in `U` and in `V`
    obtain ⟨i₀, hi₀, j₀, hj₀, htj⟩ := hfirst _ (by simpa using hR 0 h0R) (by simpa using hρt)
    obtain ⟨i', -, j', hj', hj''⟩ := hfirst _ (hR _ (hmem₁ 0 (by omega) (p₁ - 1) (by omega)))
      (by rw [map_add, hρt, hR₁, add_zero])
    have hj₀0 : j₀ = 0 := by
      have hd : n₁ * n₃ * (p₁ * n₂) ∣ N := ⟨p₂, by rw [hN]; ring⟩
      have h := congrArg (ZMod.castHom hd (ZMod (n₁ * n₃ * (p₁ * n₂)))) hj''
      have hz : ∀ a, ((n₁ * n₂ * n₃ * p₁ * a : ℕ) : ZMod (n₁ * n₃ * (p₁ * n₂))) = 0 := fun a =>
        (ZMod.natCast_eq_zero_iff _ _).2 ⟨a, by ring⟩
      rw [← htj] at h
      simp only [map_add, map_natCast, hz, zero_add] at h
      refine eq_zero_of_modEq (L := n₁ * n₃) (n := p₁) (p := n₂) (c := 1) (by positivity) hn₂
        (Nat.coprime_one_left _) hj₀ hj' ?_
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast at h ⊢
      linear_combination -h
    -- the same on `R₂`, through the onsets `1` and `1 + n₂ n₃ (p₂ − 1)`
    have hρ1 : ρ ((1 : ℕ) : ZMod N) ≠ 0 := hρk 1 one_pos (by omega)
    have hm1 := hmem₂ 0 (by omega) 0 (by omega) 1 one_pos (by omega)
    have hm2 := hmem₂ (p₂ - 1) (by omega) 0 (by omega) 1 one_pos (by omega)
    obtain ⟨i₁, hi₁, h₁, hh₁, k₁, -, hk₁, he₁⟩ := hsecond _ (hR _ hm1)
      (by rw [map_add, hρt, zero_add, hR₂]; exact hρ1)
    obtain ⟨i₂, hi₂, h₂, hh₂, k₂, -, hk₂, he₂⟩ := hsecond _ (hR _ hm2)
      (by rw [map_add, hρt, zero_add, hR₂]; exact hρ1)
    have hk₁1 : k₁ = 1 := hk_eq _ _ hk₁ (by omega) (by
      have := congrArg ρ he₁; rw [hR₂, map_add, hρt, zero_add, hR₂] at this; exact this)
    have hk₂1 : k₂ = 1 := hk_eq _ _ hk₂ (by omega) (by
      have := congrArg ρ he₂; rw [hR₂, map_add, hρt, zero_add, hR₂] at this; exact this)
    subst hk₁1 hk₂1
    have hi₁0 : i₁ = 0 := by
      have hd : n₂ * n₃ * (p₂ * n₁) ∣ N := ⟨p₁, by rw [hN]; ring⟩
      have hz : ∀ a, ((n₁ * n₂ * n₃ * p₂ * a : ℕ) : ZMod (n₂ * n₃ * (p₂ * n₁))) = 0 := fun a =>
        (ZMod.natCast_eq_zero_iff _ _).2 ⟨a, by ring⟩
      have ht' : t = ((n₂ * n₃ * i₁ : ℕ) : ZMod N) + ((n₁ * n₂ * n₃ * p₂ * h₁ : ℕ) : ZMod N) := by
        have := he₁; push_cast at this ⊢; linear_combination -this
      have h := congrArg (ZMod.castHom hd (ZMod (n₂ * n₃ * (p₂ * n₁)))) he₂
      rw [ht'] at h
      simp only [map_add, map_natCast, hz, add_zero] at h
      refine eq_zero_of_modEq (L := n₂ * n₃) (n := p₂) (p := n₁) (c := 1) (by positivity) hn₁
        (Nat.coprime_one_left _) hi₁ hi₂ ?_
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast at h ⊢
      linear_combination -h
    -- `U` and `V` meet only at `0`
    subst hj₀0 hi₁0
    have he : ((n₁ * n₂ * n₃ * (p₁ * i₀) : ℕ) : ZMod N) =
        ((n₁ * n₂ * n₃ * (p₂ * h₁) : ℕ) : ZMod N) := by
      have h1 := htj; have h2 := he₁
      push_cast at h1 h2 ⊢
      linear_combination h1 - h2
    rw [ZMod.natCast_eq_natCast_iff, hN,
      show n₁ * n₂ * n₃ * p₁ * p₂ = n₁ * n₂ * n₃ * (p₁ * p₂) by ring] at he
    have h2 := Nat.ModEq.of_mul_right p₂ (Nat.ModEq.mul_left_cancel' (by positivity) he)
    have h3 : p₁ ∣ p₂ * h₁ :=
      (Nat.modEq_zero_iff_dvd).1
        ((Nat.modEq_zero_iff_dvd.2 (dvd_mul_right p₁ i₀)).symm.trans h2).symm
    have hh0 : h₁ = 0 := Nat.eq_zero_of_dvd_of_lt (hp.dvd_of_dvd_mul_left h3) hh₁
    apply ht0
    have h1 := he₁
    rw [hh0] at h1
    push_cast at h1
    linear_combination -h1
  · -- `t` carries a class of `R₂` onto `R₁`, so `R₁` is kept by `N / p₁`
    set Q := n₁ * n₂ * n₃ * p₂
    have hQ : ∀ x ∈ R, ρ x = 0 → x + (Q : ZMod N) ∈ R := by
      intro x hx hρx
      obtain ⟨i, hi, h, hh, k, hk0, hk, he⟩ := hsecond _ (hR' x hx)
        (by rw [map_add, hρx, add_zero, map_neg, neg_ne_zero]; exact hρt)
      have hwrap : ((Q * ((h + 1) % p₁) : ℕ) : ZMod N) = ((Q * h : ℕ) : ZMod N) + (Q : ZMod N) := by
        rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, hN,
          show n₁ * n₂ * n₃ * p₁ * p₂ = Q * p₁ by ring, ← mul_add_one]
        exact Nat.ModEq.mul_left' Q (Nat.mod_modEq (h + 1) p₁)
      have := hR _ (hmem₂ i hi ((h + 1) % p₁) (Nat.mod_lt _ (by omega)) k hk0 hk)
      convert this using 1
      rw [hwrap]
      linear_combination -he
    have hQm : ∀ m : ℕ, ∀ x ∈ R, ρ x = 0 → x + ((Q * m : ℕ) : ZMod N) ∈ R := by
      intro m
      induction m with
      | zero => intro x hx _; simpa using hx
      | succ m ih =>
        intro x hx hρx
        have h1 := hQ _ (ih x hx hρx) (by rw [map_add, hρx, hρ0 _ ⟨n₁ * n₂ * p₂ * m, by ring⟩,
          add_zero])
        convert h1 using 1
        push_cast; ring
    -- a multiple of `N / p₁` that is `n₁ n₂ n₃` modulo `N / p₂`
    have : NeZero p₁ := ⟨by omega⟩
    set m := ((p₂ : ZMod p₁)⁻¹).val
    have hm : p₂ * m ≡ 1 [MOD p₁] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
      exact ZMod.coe_mul_inv_eq_one p₂ hp.symm
    obtain ⟨i', -, j', hj', he⟩ := hfirst _ (hQm m _ (hmem₁ 0 (by omega) (p₁ - 1) (by omega))
      (hR₁ _ _)) (by rw [map_add, hR₁, hρ0 _ ⟨n₁ * n₂ * p₂ * m, by ring⟩, add_zero])
    have hd : n₁ * n₃ * (n₂ * p₁) ∣ N := ⟨p₂, by rw [hN]; ring⟩
    have h := congrArg (ZMod.castHom hd (ZMod (n₁ * n₃ * (n₂ * p₁)))) he
    have hz : ∀ a, ((n₁ * n₂ * n₃ * p₁ * a : ℕ) : ZMod (n₁ * n₃ * (n₂ * p₁))) = 0 := fun a =>
      (ZMod.natCast_eq_zero_iff _ _).2 ⟨a, by ring⟩
    simp only [map_add, map_natCast, hz, zero_add] at h
    have h' : ((n₁ * n₃ * j' : ℕ) : ZMod (n₁ * n₃ * (n₂ * p₁))) =
        ((n₁ * n₃ * ((p₁ - 1) + n₂ * (p₂ * m)) : ℕ) : ZMod (n₁ * n₃ * (n₂ * p₁))) := by
      simp only [Q] at h
      push_cast at h ⊢
      linear_combination h
    have h2 := Nat.ModEq.mul_left_cancel' (by positivity)
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 h')
    have h3 := h2.trans (Nat.ModEq.add_left (p₁ - 1) (Nat.ModEq.mul_left' n₂ hm))
    have hlt : p₁ - 1 + n₂ * 1 < n₂ * p₁ := by
      zify [show 1 ≤ p₁ by omega]; nlinarith
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt (by nlinarith), Nat.mod_eq_of_lt hlt] at h3
    omega

/-- **Jedrzejewski's Thm 12 p. 4.** -/
theorem jedrzejewskiTheorem12 : JedrzejewskiTheorem12 :=
  fun _ _ _ _ _ hp₁ hp₂ _ hn₁ hn₂ hn₃ hcop hR =>
    ⟨isTiling_jedrzejewski hp₁.pos hp₂.pos hn₁ hn₂ hn₃ hcop,
      not_isPeriodic_jedrzejewskiRhythm hp₁.two_le hp₂.two_le hn₁ hn₂ hn₃ hcop, hR⟩

/-- **Jedrzejewski's canons are Vuza canons when every `nᵢ ≥ 2`**: Thm 12 p. 4 without its
hypothesis on `R`, under Vuza's size condition (Prop 2.2 p. 34). -/
theorem isVuzaCanon_jedrzejewski {p₁ p₂ n₁ n₂ n₃ : ℕ} (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂)
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) (hcop : Nat.Coprime (n₁ * p₁) (n₂ * p₂)) :
    IsVuzaCanon (jedrzejewskiRhythm (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃)
      (jedrzejewskiEntries (n₁ * n₂ * n₃ * p₁ * p₂) p₁ p₂ n₁ n₂ n₃) :=
  ⟨isTiling_jedrzejewski (by omega) (by omega) (by omega) (by omega) (by omega) hcop,
    not_isPeriodic_jedrzejewskiRhythm hp₁ hp₂ (by omega) (by omega) (by omega) hcop,
    not_isPeriodic_jedrzejewskiEntries hp₁ hp₂ hn₁ hn₂ hn₃ hcop⟩

/-- On 72 pulses (`p₁ = 2, p₂ = 3, n₁ = 2, n₂ = 3, n₃ = 2`) the rhythm is the one of
`isVuzaCanon_seventytwo_rhythm'`. -/
theorem jedrzejewskiRhythm_seventyTwo : jedrzejewskiRhythm 72 2 3 2 3 2 = vuzaRhythm' := by
  decide +kernel

theorem jedrzejewskiEntries_seventyTwo :
    jedrzejewskiEntries 72 2 3 2 3 2 = {0, 1, 4, 7, 13, 24, 28, 37, 43, 48, 49, 52} := by
  decide +kernel

/-- Thm 12 at its smallest instance, 72 pulses: a Vuza canon. -/
theorem isVuzaCanon_jedrzejewski_seventyTwo :
    IsVuzaCanon (jedrzejewskiRhythm 72 2 3 2 3 2) (jedrzejewskiEntries 72 2 3 2 3 2) :=
  isVuzaCanon_jedrzejewski (p₁ := 2) (p₂ := 3) (n₁ := 2) (n₂ := 3) (n₃ := 2) le_rfl (by norm_num)
    le_rfl (by norm_num) le_rfl (by norm_num)

/-! ### Vuza canons on 108 and 120 pulses

The next two bad orders after 72. Both are Jedrzejewski's canons, read with the indices 1 and 2
of `TilingCanons` exchanged (computed first by `scripts/canons.py --jedrzejewski`). -/

/-- Rhythm of a Vuza canon on 108 pulses: Jedrzejewski's `S` with `p₁ = 3, p₂ = 2, n₁ = 3,
n₂ = 2, n₃ = 3`. -/
def vuzaRhythm108 : Finset (ZMod 108) := {0, 12, 24, 27, 39, 51}

/-- Its entries, Jedrzejewski's `R`. -/
def vuzaEntries108 : Finset (ZMod 108) :=
  {0, 1, 2, 7, 8, 9, 18, 37, 38, 43, 44, 54, 63, 72, 73, 74, 79, 80}

/-- Rhythm of a Vuza canon on 120 pulses: Jedrzejewski's `S` with `p₁ = 5, p₂ = 2, n₁ = 3,
n₂ = 2, n₃ = 2`. -/
def vuzaRhythm120 : Finset (ZMod 120) := {0, 8, 16, 30, 38, 46}

/-- Its entries, Jedrzejewski's `R`. -/
def vuzaEntries120 : Finset (ZMod 120) :=
  {0, 1, 5, 6, 12, 18, 24, 25, 29, 49, 53, 60, 66, 72, 73, 77, 78, 84, 97, 101}

theorem jedrzejewski_hundredEight : jedrzejewskiRhythm 108 3 2 3 2 3 = vuzaRhythm108 ∧
    jedrzejewskiEntries 108 3 2 3 2 3 = vuzaEntries108 := by
  decide +kernel

theorem jedrzejewski_hundredTwenty : jedrzejewskiRhythm 120 5 2 3 2 2 = vuzaRhythm120 ∧
    jedrzejewskiEntries 120 5 2 3 2 2 = vuzaEntries120 := by
  decide +kernel

theorem isVuzaCanon_hundredEight : IsVuzaCanon vuzaRhythm108 vuzaEntries108 := by
  rw [← jedrzejewski_hundredEight.1, ← jedrzejewski_hundredEight.2]
  exact isVuzaCanon_jedrzejewski (p₁ := 3) (p₂ := 2) (n₁ := 3) (n₂ := 2) (n₃ := 3) (by norm_num)
    le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)

theorem isVuzaCanon_hundredTwenty : IsVuzaCanon vuzaRhythm120 vuzaEntries120 := by
  rw [← jedrzejewski_hundredTwenty.1, ← jedrzejewski_hundredTwenty.2]
  exact isVuzaCanon_jedrzejewski (p₁ := 5) (p₂ := 2) (n₁ := 3) (n₂ := 2) (n₃ := 2) (by norm_num)
    le_rfl (by norm_num) le_rfl le_rfl (by norm_num)

theorem not_isGoodClock_hundredEight : ¬ IsGoodClock 108 :=
  not_isGoodClock_iff.mpr ⟨_, _, isVuzaCanon_hundredEight⟩

theorem not_isGoodClock_hundredTwenty : ¬ IsGoodClock 120 :=
  not_isGoodClock_iff.mpr ⟨_, _, isVuzaCanon_hundredTwenty⟩

end TilingCanons
