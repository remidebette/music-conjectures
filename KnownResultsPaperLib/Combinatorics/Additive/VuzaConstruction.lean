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
  Vuza's argument (pp. 36–37) is a model for proving it.
* Thm 12 p. 4: with `Iₐ = {0, …, a − 1}` and `k Iₐ` its multiples by `k`, the rhythm
  `S = A + B`, `A = n₁ p₁ n₃ I_{n₂}`, `B = n₂ p₂ n₃ I_{n₁}`, and the entries
  `R = (U + V' + K₁) ∪ (U' + V + K₂)`, `U = n₁ n₂ n₃ p₁ I_{p₂}`, `V = n₁ n₂ n₃ p₂ I_{p₁}`,
  `U' = n₂ n₃ I_{p₂}`, `V' = n₁ n₃ I_{p₁}`, `K₁ = {0}`, `K₂ = {1, …, n₃ − 1}`, make a Vuza canon on
  `N = n₁ n₂ n₃ p₁ p₂` pulses whenever `R` is not periodic. The paper says the proof is direct
  from its Lemma 9 p. 3 (`Iₐ ⊕ a I_b = ℤ/ab`, and `c Iₐ ⊕ a I_{bc} = ℤ/abc` for `a` prime to `c`).

The reading of `R` in `KnownResultsPaperLib.Combinatorics.Additive.TilingCanons` (taken from
Amiot 2016 p. 69, where the operator is garbled) is this one with the indices 1 and 2 exchanged; `S` is symmetric in them, so
both readings give Vuza canons (`isVuzaCanon_hundredEight` there was built from the exchanged
one).

* `multiplesSet N k a`: `k Iₐ`, defined as PaperLib's dilation `ZMod.dilateSetNat k Iₐ`
  (`multiplesSet_eq_image`: the pulses `k i`, `i < a`).
* `isTiling_multiplesSet_one`, `isTiling_multiplesSet_of_coprime`: Lemma 9 p. 3, both halves,
  from PaperLib's `ZMod.isTiling_grid_zero_image_range` and Tijdeman's dilation theorem
  `ZMod.IsTiling.dilateSetNat_left` (`PaperLib/Combinatorics/IntegerTiling/`, `Tijdeman.lean`
  and `SubgroupReduction.lean`; AI-written, agent-reviewed only, statements read for this use).
* `jedrzejewskiRhythm`, `jedrzejewskiEntries`: `S` and `R` on a pulse cycle of `N` pulses.
* `JedrzejewskiTheorem12`: Thm 12 as a statement. **Stated, not proved.**
* `isVuzaCanon_jedrzejewski_seventyTwo`: the instance `p₁ = 2, p₂ = 3, n₁ = 2, n₂ = 3, n₃ = 2`
  on 72 pulses, checked by the kernel.

Ours: the Lean, the instance. The construction is Jedrzejewski's.
-/

@[expose] public section

open scoped Pointwise

namespace MusicConjectures.TilingCanons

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

/-- On 72 pulses (`p₁ = 2, p₂ = 3, n₁ = 2, n₂ = 3, n₃ = 2`) the rhythm is the one of
`isVuzaCanon_seventytwo_rhythm'`. -/
theorem jedrzejewskiRhythm_seventyTwo : jedrzejewskiRhythm 72 2 3 2 3 2 = vuzaRhythm' := by
  decide +kernel

theorem jedrzejewskiEntries_seventyTwo :
    jedrzejewskiEntries 72 2 3 2 3 2 = {0, 1, 4, 7, 13, 24, 28, 37, 43, 48, 49, 52} := by
  decide +kernel

/-- Thm 12 at its smallest instance, 72 pulses: a Vuza canon. -/
theorem isVuzaCanon_jedrzejewski_seventyTwo :
    IsVuzaCanon (jedrzejewskiRhythm 72 2 3 2 3 2) (jedrzejewskiEntries 72 2 3 2 3 2) := by
  rw [jedrzejewskiRhythm_seventyTwo, jedrzejewskiEntries_seventyTwo]
  refine ⟨?_, ?_, ?_⟩
  · rw [isTiling_iff_weightConv_setWeight, funext_iff]
    decide +kernel
  · unfold IsPeriodic
    decide +kernel
  · unfold IsPeriodic
    decide +kernel

end MusicConjectures.TilingCanons
