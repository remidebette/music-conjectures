module

public import MusicConjectures.Chords.OrbitCover
public import Mathlib.Tactic.LinearCombination

/-!
# Chords of `m + 2` notes on `m³` degrees with the same web and no affine map between them

Theorem and proof: H. C. Jung, *Affinely inequivalent primitive orbit covers with isomorphic
nerves*, preprint, not refereed, version 1.0.1 (2026), doi:10.5281/zenodo.24981754, Theorem 2,
pp. 5–6. The preprint comes with Lean code for `m = 3` only.

On a note clock of `m³` scale degrees take the chords

* `cubeA m`: the degrees `0` and `m`, with the `m` degrees `1 + m² k`;
* `cubeB m`: the degrees `0` and `m + m²`, with the same `m` degrees `1 + m² k`.

Number the degrees by `m q + r` with `0 ≤ r < m`. The renaming `m q + r ↦ m (1 + m) q + r`
(`cubePerm`) carries one cover onto the other, so the nerves are isomorphic
(`nerveIso_cube`), and no affine map with invertible slope sends one chord onto the other
(`not_affineEquiv_cube`). For `m = 3` the chords are `{0, 1, 3, 10, 19}` and
`{0, 1, 10, 12, 19}` on 27 degrees.

The source asks for `m` odd, which makes the covers primitive: `m + 2` is then coprime to `m³`
(`coprime_cube`). The rest of the proof works for every `m ≥ 2`, and is stated so here.

With `not_affineEquiv_eight` and `not_affineEquiv_twentyFour` of `OrbitCover.lean`, these are
counterexamples to the "only if" of D. Flieder, *A theory of scales and orbit covers*,
arXiv:2604.02373, Corollary 4.1 (p. 14), here on infinitely many odd numbers of degrees.
-/

@[expose] public section

namespace OrbitCover

open Finset

/-- A renaming that keeps "the degree `x` lies in the chord of index `j`" is an isomorphism of the
nerves. -/
theorem nerveIso_of_sub_mem_iff {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (e : Equiv.Perm (ZMod n)) (h : ∀ x j, x - j ∈ A ↔ e x - e j ∈ B) : NerveIso A B := by
  refine ⟨e, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    refine ⟨e x, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact mem_translate.mpr ((h x j).mp (mem_translate.mp (hx j hj)))
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, fun j hj => mem_translate.mpr ((h _ j).mpr ?_)⟩
    rw [e.apply_symm_apply]
    exact mem_translate.mp (hy _ (Finset.mem_map_of_mem e.toEmbedding hj))

/-- The `m` degrees `1 + m² k` on `m³` degrees: all the degrees that are `1` modulo `m²`. -/
def cubeClass (m : ℕ) : Finset (ZMod (m ^ 3)) :=
  (range m).image fun k : ℕ => 1 + (m : ZMod (m ^ 3)) ^ 2 * (k : ZMod (m ^ 3))

/-- The chord `{0, m}` with the degrees `1 + m² k` (Jung, proof of Theorem 2, p. 5). -/
def cubeA (m : ℕ) : Finset (ZMod (m ^ 3)) := insert 0 (insert (m : ZMod (m ^ 3)) (cubeClass m))

/-- The chord `{0, m + m²}` with the degrees `1 + m² k` (Jung, proof of Theorem 2, p. 5). -/
def cubeB (m : ℕ) : Finset (ZMod (m ^ 3)) :=
  insert 0 (insert ((m : ZMod (m ^ 3)) + (m : ZMod (m ^ 3)) ^ 2) (cubeClass m))

section

variable {m : ℕ}

private theorem cube_zero : (m : ZMod (m ^ 3)) ^ 3 = 0 := by
  have := ZMod.natCast_self (m ^ 3)
  push_cast at this
  exact this

private theorem sq_ne_zero' (hm : 2 ≤ m) : (m : ZMod (m ^ 3)) ^ 2 ≠ 0 := by
  intro h
  have h' : ((m ^ 2 : ℕ) : ZMod (m ^ 3)) = 0 := by push_cast; exact h
  have h2 := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp h')
  have h3 : m ^ 2 < m ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  omega

private theorem two_mul_ne_zero' (hm : 2 ≤ m) : 2 * (m : ZMod (m ^ 3)) ≠ 0 := by
  intro h
  have h' : ((2 * m : ℕ) : ZMod (m ^ 3)) = 0 := by push_cast; exact h
  have h2 := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp h')
  nlinarith [Nat.mul_le_mul hm hm, pow_succ m 2, sq m]

/-- `1` is not a multiple of `m`. -/
private theorem one_ne_mul (hm : 2 ≤ m) (c : ZMod (m ^ 3)) :
    (1 : ZMod (m ^ 3)) ≠ (m : ZMod (m ^ 3)) * c := by
  intro h
  have h2 : (m : ZMod (m ^ 3)) ^ 2 = 0 := by
    have h3 := cube_zero (m := m)
    linear_combination (m : ZMod (m ^ 3)) ^ 2 * h + c * h3
  exact sq_ne_zero' hm h2

variable [NeZero m]

theorem mem_cubeClass {x : ZMod (m ^ 3)} :
    x ∈ cubeClass m ↔ ∃ k : ZMod (m ^ 3), x = 1 + (m : ZMod (m ^ 3)) ^ 2 * k := by
  simp only [cubeClass, mem_image, mem_range]
  constructor
  · rintro ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k.val % m, Nat.mod_lt _ (NeZero.pos m), ?_⟩
    have h : (m : ZMod (m ^ 3)) * ((k.val / m : ℕ) : ZMod (m ^ 3)) +
        ((k.val % m : ℕ) : ZMod (m ^ 3)) = k := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
    have h3 := cube_zero (m := m)
    linear_combination (m : ZMod (m ^ 3)) ^ 2 * h - ((k.val / m : ℕ) : ZMod (m ^ 3)) * h3

theorem mem_cubeA {x : ZMod (m ^ 3)} :
    x ∈ cubeA m ↔ x = 0 ∨ x = m ∨ ∃ k : ZMod (m ^ 3), x = 1 + (m : ZMod (m ^ 3)) ^ 2 * k := by
  rw [cubeA, mem_insert, mem_insert, mem_cubeClass]

theorem mem_cubeB {x : ZMod (m ^ 3)} :
    x ∈ cubeB m ↔ x = 0 ∨ x = m + (m : ZMod (m ^ 3)) ^ 2 ∨
      ∃ k : ZMod (m ^ 3), x = 1 + (m : ZMod (m ^ 3)) ^ 2 * k := by
  rw [cubeB, mem_insert, mem_insert, mem_cubeClass]

/-! ### The renaming -/

/-- `m q + r ↦ m (1 + m) q + r`, for `0 ≤ r < m` (Jung, proof of Theorem 2, p. 5). -/
def cubeMap (m : ℕ) (x : ZMod (m ^ 3)) : ZMod (m ^ 3) :=
  x + (m : ZMod (m ^ 3)) ^ 2 * ((x.val / m : ℕ) : ZMod (m ^ 3))

/-- On two degrees that differ by a multiple of `m`, the renaming multiplies the difference by
`1 + m`. -/
theorem cubeMap_sub {x j c : ZMod (m ^ 3)} (h : x - j = (m : ZMod (m ^ 3)) * c) :
    cubeMap m x - cubeMap m j = (1 + (m : ZMod (m ^ 3))) * (x - j) := by
  have hmod : x.val % m = j.val % m := by
    have hd : m ∣ m ^ 3 := dvd_pow_self m (by norm_num)
    have h1 : ZMod.castHom hd (ZMod m) x = ZMod.castHom hd (ZMod m) j := by
      rw [← sub_eq_zero, ← map_sub, h, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val j, map_natCast, map_natCast] at h1
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  have hx : (m : ZMod (m ^ 3)) * ((x.val / m : ℕ) : ZMod (m ^ 3)) +
      ((x.val % m : ℕ) : ZMod (m ^ 3)) = x := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
  have hj : (m : ZMod (m ^ 3)) * ((j.val / m : ℕ) : ZMod (m ^ 3)) +
      ((x.val % m : ℕ) : ZMod (m ^ 3)) = j := by
    rw [hmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
  unfold cubeMap
  linear_combination (m : ZMod (m ^ 3)) * hx - (m : ZMod (m ^ 3)) * hj

omit [NeZero m] in
/-- `1 + m` can be cancelled: its inverse is `1 - m + m²`. -/
private theorem cancel {a b : ZMod (m ^ 3)}
    (h : (1 + (m : ZMod (m ^ 3))) * a = (1 + (m : ZMod (m ^ 3))) * b) : a = b := by
  have h3 := cube_zero (m := m)
  linear_combination (1 - (m : ZMod (m ^ 3)) + (m : ZMod (m ^ 3)) ^ 2) * h + (b - a) * h3

theorem cubeMap_injective : Function.Injective (cubeMap m) := by
  intro x j h
  have h1 : x - j = m * (m * (((j.val / m : ℕ) : ZMod (m ^ 3)) -
      ((x.val / m : ℕ) : ZMod (m ^ 3)))) := by
    unfold cubeMap at h
    linear_combination h
  have h2 := cubeMap_sub h1
  rw [h, sub_self] at h2
  exact sub_eq_zero.mp (cancel (by rw [← h2, mul_zero]))

/-- The renaming as a permutation of the degrees. -/
noncomputable def cubePerm (m : ℕ) [NeZero m] : Equiv.Perm (ZMod (m ^ 3)) :=
  Equiv.ofBijective (cubeMap m) (Finite.injective_iff_bijective.mp cubeMap_injective)

/-- **Jung, Theorem 2 (p. 5), first half.** The covers of `cubeA m` and `cubeB m` have isomorphic
nerves. -/
theorem nerveIso_cube (hm : 2 ≤ m) : NerveIso (cubeA m) (cubeB m) := by
  refine nerveIso_of_sub_mem_iff (cubePerm m) fun x j => ?_
  change x - j ∈ cubeA m ↔ cubeMap m x - cubeMap m j ∈ cubeB m
  rw [mem_cubeA, mem_cubeB]
  by_cases hc : ∃ c, x - j = m * c
  · obtain ⟨c, hc⟩ := hc
    rw [cubeMap_sub hc]
    refine or_congr ⟨fun h => by rw [h, mul_zero], fun h => cancel (by rw [h, mul_zero])⟩
      (or_congr ⟨fun h => by rw [h]; ring, fun h => cancel (by rw [h]; ring)⟩ ⟨?_, ?_⟩)
    · rintro ⟨k, hk⟩
      exact (one_ne_mul hm (c - m * k) (by linear_combination hc - hk)).elim
    · rintro ⟨k, hk⟩
      exact (one_ne_mul hm ((1 + m) * c - m * k)
        (by linear_combination (1 + (m : ZMod (m ^ 3))) * hc - hk)).elim
  · obtain ⟨t, ht⟩ : ∃ t, cubeMap m x - cubeMap m j = x - j + (m : ZMod (m ^ 3)) ^ 2 * t :=
      ⟨((x.val / m : ℕ) : ZMod (m ^ 3)) - ((j.val / m : ℕ) : ZMod (m ^ 3)), by
        unfold cubeMap; ring⟩
    rw [ht]
    refine or_congr ⟨fun h => (hc ⟨0, by rw [h, mul_zero]⟩).elim,
        fun h => (hc ⟨-(m * t), by linear_combination h⟩).elim⟩
      (or_congr ⟨fun h => (hc ⟨1, by rw [h, mul_one]⟩).elim,
        fun h => (hc ⟨1 + m - m * t, by linear_combination h⟩).elim⟩ ⟨?_, ?_⟩)
    · rintro ⟨k, hk⟩; exact ⟨k + t, by rw [hk]; ring⟩
    · rintro ⟨k, hk⟩; exact ⟨k - t, by linear_combination hk⟩

/-- **Jung, Theorem 2 (p. 5), second half.** No affine map with invertible slope sends `cubeA m`
onto `cubeB m`. -/
theorem not_affineEquiv_cube (hm : 2 ≤ m) : ¬ AffineEquiv (cubeA m) (cubeB m) := by
  rintro ⟨u, v, b, huv, hAB⟩
  have h3 := cube_zero (m := m)
  have hs := sq_ne_zero' hm
  have h1 := one_ne_mul hm
  have hf : ∀ a ∈ cubeA m, u * a + b ∈ cubeB m := fun a ha => hAB ▸ mem_image_of_mem _ ha
  -- the degrees `1 + m² k` go to degrees `1 + m² k`
  have hC : ∀ k, u + b + (m : ZMod (m ^ 3)) ^ 2 * k ∈ cubeB m := by
    intro k
    have h := hf (1 + (m : ZMod (m ^ 3)) ^ 2 * (v * k)) (mem_cubeA.mpr (.inr (.inr ⟨_, rfl⟩)))
    have e : u * (1 + (m : ZMod (m ^ 3)) ^ 2 * (v * k)) + b
        = u + b + (m : ZMod (m ^ 3)) ^ 2 * k := by
      linear_combination (m : ZMod (m ^ 3)) ^ 2 * k * huv
    rwa [e] at h
  have key : ∃ k, u + b = 1 + (m : ZMod (m ^ 3)) ^ 2 * k := by
    rcases mem_cubeB.mp (hC 0) with h | h | ⟨k, h⟩
    · exfalso
      rcases mem_cubeB.mp (hC 1) with h' | h' | ⟨k, h'⟩
      · exact hs (by linear_combination h' - h)
      · exact hs (by linear_combination (m : ZMod (m ^ 3)) * (h - h'))
      · exact h1 (m - m * k) (by linear_combination h - h')
    · exfalso
      rcases mem_cubeB.mp (hC 1) with h' | h' | ⟨k, h'⟩
      · exact hs (by linear_combination (m : ZMod (m ^ 3)) * (h' - h) - 2 * h3)
      · exact hs (by linear_combination h' - h)
      · exact h1 (1 + 2 * m - m * k) (by linear_combination h - h')
    · exact ⟨k, by linear_combination h⟩
  obtain ⟨k, hk⟩ := key
  have hm' := mem_cubeB.mp (hf m (mem_cubeA.mpr (.inr (.inl rfl))))
  rcases mem_cubeB.mp (hf 0 (mem_cubeA.mpr (.inl rfl))) with h0 | h0 | ⟨l, h0⟩
  · -- `b = 0`: then `m` goes to `m`
    have e : u * m + b = m := by
      linear_combination (m : ZMod (m ^ 3)) * hk + (1 - (m : ZMod (m ^ 3))) * h0 + k * h3
    rw [e] at hm'
    rcases hm' with h | h | ⟨l, h⟩
    · exact hs (by linear_combination (m : ZMod (m ^ 3)) * h)
    · exact hs (by linear_combination -h)
    · exact h1 (1 - m * l) (by linear_combination -h)
  · -- `b = m + m²`: then `m` goes to `2 m`
    have e : u * m + b = 2 * m := by
      linear_combination (m : ZMod (m ^ 3)) * hk + (1 - (m : ZMod (m ^ 3))) * h0 + (k - 1) * h3
    rw [e] at hm'
    rcases hm' with h | h | ⟨l, h⟩
    · exact two_mul_ne_zero' hm h
    · exact hs (by linear_combination (m : ZMod (m ^ 3)) * h + h3)
    · exact h1 (2 - m * l) (by linear_combination -h)
  · -- `b = 1 + m² l`: then `u` is a multiple of `m`, and not invertible
    exact h1 (m * (k - l) * v) (by linear_combination -huv + v * (hk - h0))

/-! ### The number of notes -/

theorem card_cubeClass (m : ℕ) [NeZero m] : (cubeClass m).card = m := by
  rw [cubeClass, card_image_of_injOn, card_range]
  intro a ha b hb hab
  have ha' : a < m := by simpa using ha
  have hb' : b < m := by simpa using hb
  have hlt : ∀ c < m, m ^ 2 * c < m ^ 3 := fun c hc => by
    rw [pow_succ m 2]; exact Nat.mul_lt_mul_of_pos_left hc (pow_pos (NeZero.pos m) 2)
  have h : ((m ^ 2 * a : ℕ) : ZMod (m ^ 3)) = ((m ^ 2 * b : ℕ) : ZMod (m ^ 3)) := by
    push_cast; exact add_left_cancel hab
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt a ha'), Nat.mod_eq_of_lt (hlt b hb')] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos m) 2) h

theorem card_cubeA (hm : 2 ≤ m) : (cubeA m).card = m + 2 := by
  have h1 := one_ne_mul hm
  rw [cubeA, card_insert_of_notMem, card_insert_of_notMem, card_cubeClass]
  · rw [mem_cubeClass]
    rintro ⟨k, h⟩
    exact h1 (1 - m * k) (by linear_combination -h)
  · rw [mem_insert, mem_cubeClass]
    rintro (h | ⟨k, h⟩)
    · exact sq_ne_zero' hm (by linear_combination -(m : ZMod (m ^ 3)) * h)
    · exact h1 (-(m * k)) (by linear_combination -h)

theorem card_cubeB (hm : 2 ≤ m) : (cubeB m).card = m + 2 := by
  have h1 := one_ne_mul hm
  rw [cubeB, card_insert_of_notMem, card_insert_of_notMem, card_cubeClass]
  · rw [mem_cubeClass]
    rintro ⟨k, h⟩
    exact h1 (1 + m - m * k) (by linear_combination -h)
  · rw [mem_insert, mem_cubeClass]
    rintro (h | ⟨k, h⟩)
    · have h3 := cube_zero (m := m)
      exact sq_ne_zero' hm (by linear_combination -(m : ZMod (m ^ 3)) * h - h3)
    · exact h1 (-(m * k)) (by linear_combination -h)

omit [NeZero m] in
/-- For `m` odd the covers are primitive: the number of notes is coprime to the number of
degrees. -/
theorem coprime_cube (hm : Odd m) : Nat.Coprime (m + 2) (m ^ 3) := by
  refine Nat.Coprime.pow_right 3 ?_
  rw [Nat.coprime_self_add_left]
  exact (Nat.coprime_two_left).mpr hm

end

/-- **Jung, Theorem 2 (p. 5).** For every odd `m ≥ 3`, two chords of `m + 2` notes on `m³` degrees,
a size coprime to `m³`, have isomorphic nerves and are not affinely equivalent. -/
theorem exists_nerveIso_not_affineEquiv_cube (m : ℕ) [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) :
    ∃ A B : Finset (ZMod (m ^ 3)), A.card = m + 2 ∧ B.card = m + 2 ∧
      Nat.Coprime (m + 2) (m ^ 3) ∧ NerveIso A B ∧ ¬ AffineEquiv A B :=
  ⟨cubeA m, cubeB m, card_cubeA (by omega), card_cubeB (by omega), coprime_cube hodd,
    nerveIso_cube (by omega), not_affineEquiv_cube (by omega)⟩

end OrbitCover
