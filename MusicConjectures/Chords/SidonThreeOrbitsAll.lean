module

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
public import MusicConjectures.Chords.SidonThreeOrbits

/-!
# Three-orbit + `{0}` Babai–Sós Sidon sets of size `3 · 2 ^ d - 2` in `(ℤ / 8) ^ d` for all `d ≥ 8`

`SidonThreeOrbits.lean` proves that `T* ∪ 5 T* ∪ 6 T*` is a Babai–Sós Sidon set of size
`3 · (2 ^ d - 1)` in `(ℤ / 8) ^ d` for every **odd** `d`. It fails for even `d` (because `𝔽_{2^d}`
contains cube roots of unity) and cannot absorb `0`.

This file constructs a **universal** three-orbit + `{0}` family that works for **every `d ≥ 8`**
(both even and odd `d`) and achieves **`3 · 2 ^ d - 2 = 3 · (2 ^ d - 1) + 1`** elements in
`WittEight F ≃+ (ℤ / 8) ^ d` (`|F| = 2 ^ d`):
$$
  S = \{(0, 0, 0)\}
    \cup \{(t, 0, 0) : t \neq 0\}
    \cup \{(t, 0, b t^4) : t \neq 0\}
    \cup \{(0, s, \alpha s^2) : s \neq 0\}.
$$

## Criterion and proof of existence

Writing `Tr(x) = ∑ i < d, x ^ (2 ^ i)` for the absolute trace on `F = 𝔽_{2^d}`, the set `S` is a
Babai–Sós Sidon set whenever `α ≠ 1` and `b` satisfy:

1. `Tr(α) = 1`, `Tr(α⁻¹) = 1`, `Tr(b) = 0`, `Tr(α * b) = 1`;
2. `∀ y : F, y ^ 3 + y ≠ (α + b) / (α + 1) ^ 3`.

Setting `v = (α + b) / (α + 1) ^ 3`, `A = (α + 1) ^ 3`, `B = α * A`, such `(α, b)` exist
for every `d ≥ 4`, which is proved here for `d ≥ 8`:

* For **`d ≥ 8`** (`q ≥ 256`), `Cslib.ForMathlib.WeierstrassCurve.hasse_bound` applied to:
  - the Kloosterman elliptic curves `W_c : Y² + X Y = X³ + c X` (`c ∈ {1, A, B, A + B}`), and
  - the cubic Artin–Schreier elliptic curves `E_C : Y² + C⁻¹ Y = X³ + C⁻² X` (`C ∈ {A, B, A + B}`),
  shows first that some `α ∈ F \ {0, 1}` has `Tr(α) = Tr(α⁻¹) = 1` (`4 # ≥ q - 3 - 2 √q > 0`),
  and then that `m₀ = #{v ∈ F : Tr(A v) = 1, Tr(B v) = 0, ∀ y, y³ + y ≠ v}` satisfies
  `24 m₀ ≥ 2 q - 24 √q - 2 > 0` for `q ≥ 256`.
* For **`d = 4, 5, 6, 7`**, one pair `(α, b)` for each `d` is checked in
  `SidonThreeOrbitsSmall.lean` (all pairs: `scripts/sidon_three_orbits_zero.py`); for `d = 3`
  there is none.

Note: this is still a constant-factor improvement (`3 · n ^ (1 / 3) - 2`) over the cube root, not
an exponent gain above `1 / 3`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114.
* `MusicConjectures/Chords/SidonTwoOrbits.lean`, `MusicConjectures/Chords/SidonThreeOrbits.lean`,
  and `notes/problems/green31-above-cube-root.md` (PR #281, PR #282).
-/

@[expose] public section

open Finset

namespace SidonThreeOrbitsAll

/-! ### Part 1: Absolute trace in characteristic `2` -/

/-- Absolute trace `∑ i < d, x ^ (2 ^ i)` on a field of characteristic `2`. -/
def tr2 {F : Type*} [Field F] (d : ℕ) (x : F) : F :=
  ∑ i ∈ range d, x ^ (2 ^ i)

section Trace
variable {F : Type*} [Field F] [CharP F 2]

private lemma add_pow_two_pow {F : Type*} [Field F] [CharP F 2] (i : ℕ) (x y : F) :
    (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) := by
  simpa [iterateFrobenius_def] using map_add (iterateFrobenius F 2 i) x y

omit [CharP F 2] in
theorem tr2_zero (d : ℕ) : tr2 d (0 : F) = 0 := by
  simp only [tr2]
  exact sum_eq_zero fun i _ => zero_pow (pow_ne_zero i two_ne_zero)

theorem tr2_add (d : ℕ) (x y : F) : tr2 d (x + y) = tr2 d x + tr2 d y := by
  simp only [tr2, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => add_pow_two_pow i x y

omit [CharP F 2] in
theorem tr2_sq [Fintype F] {d : ℕ} (hcard : Fintype.card F = 2 ^ d) (x : F) :
    tr2 d (x ^ 2) = tr2 d x := by
  have hpow : x ^ (2 ^ d) = x := by
    rw [← hcard]; exact FiniteField.pow_card x
  simp only [tr2]
  have h1 : ∀ i, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := fun i => by
    rw [← pow_mul, pow_succ']
  simp_rw [h1]
  have hshift : ∑ i ∈ range d, x ^ (2 ^ (i + 1)) + x =
      ∑ i ∈ range d, x ^ (2 ^ i) + x ^ (2 ^ d) := by
    have hL := sum_range_succ (fun i => x ^ (2 ^ i)) d
    have hR := sum_range_succ' (fun i => x ^ (2 ^ i)) d
    simp only [pow_zero, pow_one] at hR
    linear_combination hR.symm.trans hL
  rw [hpow] at hshift
  exact add_right_cancel hshift

theorem tr2_sq_add_self [Fintype F] {d : ℕ} (hcard : Fintype.card F = 2 ^ d) (x : F) :
    (tr2 d x) ^ 2 + tr2 d x = 0 := by
  have hsq : (tr2 d x) ^ 2 = tr2 d (x ^ 2) := by
    have := map_sum (frobenius F 2) (fun i => x ^ (2 ^ i)) (range d)
    simp only [tr2, frobenius_def] at this ⊢
    rw [this]
    exact sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hsq, tr2_sq hcard, CharTwo.add_self_eq_zero]

theorem tr2_eq_zero_or_one [Fintype F] {d : ℕ} (hcard : Fintype.card F = 2 ^ d) (x : F) :
    tr2 d x = 0 ∨ tr2 d x = 1 := by
  have h := tr2_sq_add_self hcard x
  have hfac : tr2 d x * (tr2 d x - 1) = 0 := by
    calc tr2 d x * (tr2 d x - 1) = tr2 d x ^ 2 - tr2 d x := by ring
      _ = tr2 d x ^ 2 + tr2 d x := by rw [CharTwo.sub_eq_add]
      _ = 0 := h
  rcases mul_eq_zero.1 hfac with h0 | h1
  · exact .inl h0
  · exact .inr (sub_eq_zero.1 h1)

theorem tr2_artinSchreier [Fintype F] {d : ℕ} (hcard : Fintype.card F = 2 ^ d) (z : F) :
    tr2 d (z ^ 2 + z) = 0 := by
  rw [tr2_add, tr2_sq hcard, CharTwo.add_self_eq_zero]

omit [CharP F 2] in
theorem tr2_one (d : ℕ) : tr2 d (1 : F) = (d : F) := by
  simp [tr2]

private lemma card_artinSchreier_image [Fintype F] [DecidableEq F] :
    2 * #(univ.image fun z : F => z ^ 2 + z) = Fintype.card F := by
  let f : F → F := fun z => z ^ 2 + z
  have hfib : ∀ y ∈ univ.image f, #(univ.filter fun z : F => f z = y) = 2 := by
    intro y hy
    simp only [mem_image, mem_univ, true_and] at hy
    obtain ⟨z₀, rfl⟩ := hy
    have hset : univ.filter (fun z : F => f z = f z₀) = {z₀, z₀ + 1} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, f]
      constructor
      · intro h
        have hfac : (z + z₀) * (z + z₀ + 1) = 0 := by
          have hdiff : (z ^ 2 + z) + (z₀ ^ 2 + z₀) = 0 := CharTwo.add_eq_zero.2 h
          calc (z + z₀) * (z + z₀ + 1)
              = (z ^ 2 + z) + (z₀ ^ 2 + z₀) + 2 * (z * z₀) := by ring
            _ = 0 := by rw [hdiff, CharTwo.two_eq_zero, zero_mul, add_zero]
        rcases mul_eq_zero.1 hfac with h0 | h1
        · exact .inl (CharTwo.add_eq_zero.1 h0)
        · exact .inr (CharTwo.add_eq_zero.1 (by rwa [add_assoc] at h1))
      · rintro (rfl | rfl)
        · rfl
        · rw [add_sq]; ring_nf; simp [CharTwo.two_eq_zero, show (3 : F) = 1 by
            rw [show (3 : F) = 2 + 1 by norm_num, CharTwo.two_eq_zero, zero_add]]
    rw [hset, card_pair (by
      intro h; have : (0 : F) = 1 := add_left_cancel (a := z₀) (by simp at h)
      exact one_ne_zero this.symm)]
  have hsum : ∑ y ∈ univ.image f, #(univ.filter fun z : F => f z = y) = Fintype.card F := by
    rw [← card_biUnion]
    · congr 1; ext z; simp [mem_image]
    · intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.2 fun z h1 h2 =>
        hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum

theorem card_tr2_eq_zero [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) :
    2 * #(univ.filter fun x : F => tr2 d x = 0) = Fintype.card F := by
  let P : Polynomial F := ∑ i ∈ range d, Polynomial.X ^ (2 ^ i)
  have hP_eval : ∀ x : F, P.eval x = tr2 d x := fun x => by
    change Polynomial.evalRingHom x (∑ i ∈ range d, Polynomial.X ^ (2 ^ i)) = _
    simp [tr2, map_sum]
  have hP_deg : P.natDegree = 2 ^ (d - 1) := by
    have htop : P = (∑ i ∈ range (d - 1), Polynomial.X ^ (2 ^ i)) + Polynomial.X ^ (2 ^ (d - 1)) := by
      simp only [P]
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, sum_range_succ]
    rw [htop]
    have hlt : (∑ i ∈ range (d - 1), (Polynomial.X : Polynomial F) ^ (2 ^ i)).natDegree <
        ((Polynomial.X : Polynomial F) ^ (2 ^ (d - 1))).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨pow_pos (by norm_num) _, fun i hi => ?_⟩
      change ((Polynomial.X : Polynomial F) ^ (2 ^ i)).natDegree < 2 ^ (d - 1)
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_lt_pow_right (by norm_num) (mem_range.1 hi)
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hP_deg; rw [h0, Polynomial.natDegree_zero] at this
    exact (pow_ne_zero (d - 1) two_ne_zero) this.symm
  have hker_le : #(univ.filter fun x : F => tr2 d x = 0) ≤ 2 ^ (d - 1) := by
    have hsub : univ.filter (fun x : F => tr2 d x = 0) ⊆ P.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
      exact (mem_filter.1 hx).2
    exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' P).trans (by rw [hP_deg])))
  have hf_sub : (univ.image fun z : F => z ^ 2 + z) ⊆ univ.filter fun x : F => tr2 d x = 0 := by
    intro x hx
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨z, rfl⟩ := hx
    exact mem_filter.2 ⟨mem_univ _, tr2_artinSchreier hcard z⟩
  have hf_card := card_artinSchreier_image (F := F)
  have hle := card_le_card hf_sub
  have hpow2 : 2 * 2 ^ (d - 1) = Fintype.card F := by
    rw [hcard, ← pow_succ', show (d - 1) + 1 = d by omega]
  linarith

theorem tr2_eq_zero_iff [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) (x : F) :
    tr2 d x = 0 ↔ ∃ z : F, z ^ 2 + z = x := by
  let f : F → F := fun z => z ^ 2 + z
  have hsub : univ.image f ⊆ univ.filter fun y : F => tr2 d y = 0 := by
    intro y hy
    simp only [mem_image, mem_univ, true_and] at hy
    obtain ⟨z, rfl⟩ := hy
    exact mem_filter.2 ⟨mem_univ _, tr2_artinSchreier hcard z⟩
  have hker := card_tr2_eq_zero (F := F) hd hcard
  have him : 2 * #(univ.image f) = Fintype.card F := card_artinSchreier_image (F := F)
  have heq : univ.image f = univ.filter fun y : F => tr2 d y = 0 :=
    eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro hx
    have : x ∈ univ.image f := heq ▸ mem_filter.2 ⟨mem_univ x, hx⟩
    simpa [mem_image, f] using this
  · rintro ⟨z, rfl⟩
    exact tr2_artinSchreier hcard z

theorem tr2_eq_one_iff [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) (x : F) :
    tr2 d x = 1 ↔ ∀ z : F, z ^ 2 + z ≠ x := by
  constructor
  · intro h1 z hz
    have h0 : tr2 d x = 0 := hz ▸ tr2_artinSchreier hcard z
    exact one_ne_zero (h1.symm.trans h0)
  · intro h
    rcases tr2_eq_zero_or_one hcard x with h0 | h1
    · exfalso
      obtain ⟨z, hz⟩ := (tr2_eq_zero_iff hd hcard x).1 h0
      exact h z hz
    · exact h1

/-- Sign character `(-1) ^ Tr(x) ∈ {1, -1}` in `ℤ`. -/
def sgn [DecidableEq F] (d : ℕ) (x : F) : ℤ :=
  if tr2 d x = 0 then 1 else -1

theorem sgn_add [Fintype F] [DecidableEq F] {d : ℕ} (hcard : Fintype.card F = 2 ^ d) (x y : F) :
    sgn d (x + y) = sgn d x * sgn d y := by
  unfold sgn
  rw [tr2_add]
  rcases tr2_eq_zero_or_one hcard x with hx | hx <;>
    rcases tr2_eq_zero_or_one hcard y with hy | hy <;>
    simp [hx, hy, CharTwo.add_self_eq_zero]

omit [CharP F 2] in
theorem sgn_eq_one_sub [DecidableEq F] {d : ℕ} (x : F) :
    (1 + sgn d x : ℤ) = if tr2 d x = 0 then 2 else 0 := by
  unfold sgn; split_ifs <;> norm_num

theorem sgn_one_sub [Fintype F] [DecidableEq F] {d : ℕ} (hcard : Fintype.card F = 2 ^ d) (x : F) :
    (1 - sgn d x : ℤ) = if tr2 d x = 1 then 2 else 0 := by
  unfold sgn
  rcases tr2_eq_zero_or_one hcard x with hx | hx <;> simp [hx]

theorem sum_sgn_mul [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) {a : F} (ha : a ≠ 0) :
    ∑ x : F, sgn d (a * x) = 0 := by
  have hbij : ∑ x : F, sgn d (a * x) = ∑ y : F, sgn d y :=
    Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun _ => rfl
  rw [hbij]
  have h0 := card_tr2_eq_zero (F := F) hd hcard
  have hsplit : ∑ y : F, sgn d y =
      (#(univ.filter fun y : F => tr2 d y = 0) : ℤ) -
      (#(univ.filter fun y : F => ¬ tr2 d y = 0) : ℤ) := by
    simp only [sgn, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]
    ring
  have hcomp : #(univ.filter fun y : F => tr2 d y = 0) +
      #(univ.filter fun y : F => ¬ tr2 d y = 0) = Fintype.card F :=
    card_filter_add_card_filter_not _
  omega

theorem sum_sgn_inv [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) :
    ∑ v ∈ univ.erase (0 : F), sgn d v⁻¹ = -1 := by
  have hbij : ∑ v ∈ univ.erase (0 : F), sgn d v⁻¹ = ∑ y ∈ univ.erase (0 : F), sgn d y := by
    refine sum_nbij (fun v => v⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv; exact mem_erase.2 ⟨inv_ne_zero (mem_erase.1 hv).1, mem_univ _⟩
    · intro v₁ _ v₂ _ h; exact inv_injective h
    · intro y hy; exact ⟨y⁻¹, mem_erase.2 ⟨inv_ne_zero (mem_erase.1 hy).1, mem_univ _⟩, inv_inv y⟩
  rw [hbij]
  have htot := sum_sgn_mul (F := F) hd hcard one_ne_zero
  simp only [one_mul] at htot
  rw [← add_sum_erase _ _ (mem_univ (0 : F))] at htot
  have h0 : sgn d (0 : F) = 1 := by simp [sgn, tr2_zero]
  linarith

/-! ### Part 2: Two Hasse character-sum bounds in characteristic `2` -/

/-- **Cubic Artin–Schreier Hasse bound:** for every `C ≠ 0` in `F` (`|F| = 2 ^ d`),
`(∑ y : F, (-1) ^ Tr(C (y ^ 3 + y))) ^ 2 ≤ 4 |F|`, proved via `W : Y² + C⁻¹ Y = X³ + C⁻² X`. -/
theorem sq_sum_sgn_cubic_le [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) {C : F} (hC : C ≠ 0) :
    (∑ y : F, sgn d (C * (y ^ 3 + y))) ^ 2 ≤ 4 * Fintype.card F := by
  classical
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  let W : WeierstrassCurve F := ⟨0, 0, C⁻¹ ^ 2, C⁻¹ ^ 2, 0⟩
  have hΔ : W.Δ = C⁻¹ ^ 8 := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have h27 : (27 : F) = 1 := by
      rw [show (27 : F) = 2 * 13 + 1 by norm_num, h2, zero_mul, zero_add]
    have h64 : (64 : F) = 0 := by
      rw [show (64 : F) = 2 * 32 by norm_num, h2, zero_mul]
    ring_nf
    simp [h27, h64, CharTwo.neg_eq]
  have : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hΔ]
    exact pow_ne_zero 8 (inv_ne_zero hC)
  have hhasse := Cslib.ForMathlib.WeierstrassCurve.hasse_bound W
  -- Bijection between affine points of `W` and `{(y, z) : F × F | z ^ 2 + z = C * (y ^ 3 + y)}`.
  let P : Finset (F × F) := univ.filter fun p => p.2 ^ 2 + p.2 = C * (p.1 ^ 3 + p.1)
  have hcardW : Nat.card W.toAffine.Point = #P + 1 := by
    have : Fintype W.toAffine.Point := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    let e : W.toAffine.Point ≃ Option {p : F × F // p ∈ P} :=
      { toFun := fun pt => match pt with
          | .zero => none
          | .some x y h => some ⟨(C * x, C ^ 2 * y), mem_filter.2 ⟨mem_univ _, by
              rw [WeierstrassCurve.Affine.nonsingular_iff] at h
              have heq := h.1
              simp only [WeierstrassCurve.Affine.equation_iff, W, zero_mul, add_zero] at heq
              have hC0 : C ≠ 0 := hC
              calc (C ^ 2 * y) ^ 2 + C ^ 2 * y
                  = C ^ 4 * (y ^ 2 + C⁻¹ ^ 2 * y) := by field_simp [hC0]
                _ = C ^ 4 * (x ^ 3 + C⁻¹ ^ 2 * x) := by rw [heq]
                _ = C * ((C * x) ^ 3 + C * x) := by field_simp [hC0]⟩⟩
        invFun := fun o => match o with
          | none => .zero
          | some ⟨(y, z), h⟩ => .some (C⁻¹ * y) (C⁻¹ ^ 2 * z) (by
              have heq : z ^ 2 + z = C * (y ^ 3 + y) := (mem_filter.1 h).2
              rw [WeierstrassCurve.Affine.nonsingular_iff]
              refine ⟨?_, .inr ?_⟩
              · simp only [WeierstrassCurve.Affine.equation_iff, W, zero_mul, add_zero]
                calc (C⁻¹ ^ 2 * z) ^ 2 + C⁻¹ ^ 2 * (C⁻¹ ^ 2 * z)
                    = C⁻¹ ^ 4 * (z ^ 2 + z) := by ring
                  _ = C⁻¹ ^ 4 * (C * (y ^ 3 + y)) := by rw [heq]
                  _ = (C⁻¹ * y) ^ 3 + C⁻¹ ^ 2 * (C⁻¹ * y) := by field_simp [hC]
              · simp only [W, CharTwo.neg_eq, zero_mul, sub_zero]
                intro he
                exact pow_ne_zero 2 (inv_ne_zero hC) (by linear_combination -he + (C⁻¹ ^ 2) * h2))
        left_inv := fun pt => by
          cases pt with
          | zero => rfl
          | some x y h =>
            dsimp
            have hx : C⁻¹ * (C * x) = x := by field_simp [hC]
            have hy : (C ^ 2)⁻¹ * (C ^ 2 * y) = y := by field_simp [hC]
            simp [hx, hy]
        right_inv := fun o => by
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨⟨y, z⟩, h⟩
            dsimp
            have hy : C * (C⁻¹ * y) = y := by field_simp [hC]
            have hz : C ^ 2 * (C⁻¹ ^ 2 * z) = z := by field_simp [hC]
            congr 1; apply Subtype.ext; exact Prod.ext hy hz }
    rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_coe]
  -- Count `P` by projecting onto `y`.
  have hcardP : (#P : ℤ) = Fintype.card F + ∑ y : F, sgn d (C * (y ^ 3 + y)) := by
    have hfib : ∀ y : F, (#(P.filter fun p => p.1 = y) : ℤ) = 1 + sgn d (C * (y ^ 3 + y)) := by
      intro y
      rw [sgn_eq_one_sub]
      by_cases htr : tr2 d (C * (y ^ 3 + y)) = 0
      · simp only [htr, ↓reduceIte]
        obtain ⟨z₀, hz₀⟩ := (tr2_eq_zero_iff hd hcard _).1 htr
        have hset : P.filter (fun p => p.1 = y) = {(y, z₀), (y, z₀ + 1)} := by
          ext ⟨y', z'⟩
          simp only [P, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨heq, rfl⟩
            have hfac : (z' + z₀) * (z' + z₀ + 1) = 0 := by
              have hdiff : (z' ^ 2 + z') + (z₀ ^ 2 + z₀) = 0 := by
                rw [heq, hz₀, CharTwo.add_self_eq_zero]
              calc (z' + z₀) * (z' + z₀ + 1)
                  = (z' ^ 2 + z') + (z₀ ^ 2 + z₀) + 2 * (z' * z₀) := by ring
                _ = 0 := by rw [hdiff, h2, zero_mul, add_zero]
            rcases mul_eq_zero.1 hfac with h0 | h1
            · exact .inl ⟨rfl, CharTwo.add_eq_zero.1 h0⟩
            · exact .inr ⟨rfl, CharTwo.add_eq_zero.1 (by rwa [add_assoc] at h1)⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hz₀, rfl⟩
            · exact ⟨by
                have hadd : (z₀ + 1) ^ 2 + (z₀ + 1) = z₀ ^ 2 + z₀ := by
                  rw [add_sq]; ring_nf
                  simp [h2, show (3 : F) = 1 by rw [show (3 : F) = 2 + 1 by norm_num, h2, zero_add]]
                exact hadd.trans hz₀, rfl⟩
        rw [hset, card_pair (by
          intro h; have h2' := congrArg Prod.snd h
          exact one_ne_zero (add_left_cancel (a := z₀) (by simp at h2')).symm)]
        norm_num
      · simp only [htr, ↓reduceIte]
        have hempty : P.filter (fun p => p.1 = y) = ∅ := by
          ext ⟨y', z'⟩
          simp only [P, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨heq, rfl⟩
          exact htr ((tr2_eq_zero_iff hd hcard _).2 ⟨z', heq⟩)
        rw [hempty, card_empty]; norm_num
    have hsumP : #P = ∑ y : F, #(P.filter fun p => p.1 = y) := by
      rw [← card_biUnion]
      · congr 1; ext p; simp
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.2 fun p h1 h2 =>
          hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    rw [hsumP, Nat.cast_sum, sum_congr rfl fun y _ => hfib y, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
  rw [hcardW] at hhasse
  have hcast : ((#P + 1 : ℕ) : ℤ) - ((Fintype.card F : ℤ) + 1) =
      ∑ y : F, sgn d (C * (y ^ 3 + y)) := by push_cast; linarith
  rwa [hcast] at hhasse

/-- **Kloosterman Hasse bound:** for every `c ≠ 0` in `F` (`|F| = 2 ^ d`),
`(∑ v ∈ univ.erase 0, (-1) ^ Tr(c * v + v⁻¹)) ^ 2 ≤ 4 |F|`, proved via
`W : Y² + X Y = X³ + c X`. -/
theorem sq_sum_sgn_kloosterman_le [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) {c : F} (hc : c ≠ 0) :
    (∑ v ∈ univ.erase (0 : F), sgn d (c * v + v⁻¹)) ^ 2 ≤ 4 * Fintype.card F := by
  classical
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  let W : WeierstrassCurve F := ⟨1, 0, 0, c, 0⟩
  have hΔ : W.Δ = c ^ 2 := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have h64 : (64 : F) = 0 := by rw [show (64 : F) = 2 * 32 by norm_num, h2, zero_mul]
    ring_nf
    simp [h64]
  have : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hΔ]
    exact pow_ne_zero 2 hc
  have hhasse := Cslib.ForMathlib.WeierstrassCurve.hasse_bound W
  let P : Finset (F × F) :=
    (univ.erase (0 : F) ×ˢ univ).filter fun p => p.2 ^ 2 + p.2 = c * p.1 + p.1⁻¹
  have h00_ns : W.toAffine.Nonsingular 0 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by simp [WeierstrassCurve.Affine.equation_iff, W], .inl ?_⟩
    simp [W, hc.symm]
  have hcardW : Nat.card W.toAffine.Point = #P + 2 := by
    have : Fintype W.toAffine.Point := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    let e : W.toAffine.Point ≃ Option (Option {p : F × F // p ∈ P}) :=
      { toFun := fun pt => match pt with
          | .zero => none
          | .some x y h =>
            if hx : x = 0 then some none
            else some (some ⟨(c⁻¹ * x, x⁻¹ * y), mem_filter.2 ⟨mem_product.2
              ⟨mem_erase.2 ⟨mul_ne_zero (inv_ne_zero hc) hx, mem_univ _⟩, mem_univ _⟩, by
                rw [WeierstrassCurve.Affine.nonsingular_iff] at h
                have heq := h.1
                simp only [WeierstrassCurve.Affine.equation_iff, W] at heq
                field_simp [hc, hx] at heq ⊢
                linear_combination heq⟩⟩)
        invFun := fun o => match o with
          | none => .zero
          | some none => .some 0 0 h00_ns
          | some (some ⟨(v, z), h⟩) =>
            .some (c * v) (c * v * z) (by
              have hv : v ≠ 0 := (mem_erase.1 (mem_product.1 (mem_filter.1 h).1).1).1
              have heq : z ^ 2 + z = c * v + v⁻¹ := (mem_filter.1 h).2
              rw [WeierstrassCurve.Affine.nonsingular_iff]
              refine ⟨?_, .inr ?_⟩
              · simp only [WeierstrassCurve.Affine.equation_iff, W]
                field_simp [hv] at heq
                linear_combination c ^ 2 * v * heq
              · simp only [W, CharTwo.neg_eq, one_mul, sub_zero]
                intro he
                exact mul_ne_zero hc hv (by linear_combination -he + (c * v) * h2))
        left_inv := fun pt => by
          cases pt with
          | zero => rfl
          | some x y h =>
            dsimp
            by_cases hx : x = 0
            · subst hx
              simp only [↓reduceDIte]
              have hy : y = 0 := by
                rw [WeierstrassCurve.Affine.nonsingular_iff] at h
                have heq := h.1
                simp only [WeierstrassCurve.Affine.equation_iff, W, mul_zero, zero_mul,
                  add_zero] at heq
                exact eq_zero_of_pow_eq_zero (by rw [zero_pow (by norm_num)] at heq; exact heq)
              subst hy; rfl
            · simp only [hx, ↓reduceDIte]
              have hx' : c * (c⁻¹ * x) = x := by field_simp [hc]
              have hy' : x * (x⁻¹ * y) = y := by field_simp [hx]
              simp [hx', hy']
        right_inv := fun o => by
          cases o with
          | none => rfl
          | some o2 =>
            cases o2 with
            | none => simp
            | some p =>
              rcases p with ⟨⟨v, z⟩, h⟩
              have hv : v ≠ 0 := (mem_erase.1 (mem_product.1 (mem_filter.1 h).1).1).1
              have hcv : c * v ≠ 0 := mul_ne_zero hc hv
              dsimp
              simp only [hcv, ↓reduceDIte]
              have hv' : c⁻¹ * (c * v) = v := by field_simp [hc]
              have hz' : (c * v)⁻¹ * (c * v * z) = z := by field_simp [hc, hv]
              congr 2; apply Subtype.ext; exact Prod.ext hv' hz' }
    rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_option, Fintype.card_coe]
  have hcardP : (#P : ℤ) = (Fintype.card F - 1) + ∑ v ∈ univ.erase (0 : F), sgn d (c * v + v⁻¹) := by
    have hfib : ∀ v ∈ univ.erase (0 : F),
        (#(P.filter fun p => p.1 = v) : ℤ) = 1 + sgn d (c * v + v⁻¹) := by
      intro v hv
      have hv0 : v ≠ 0 := (mem_erase.1 hv).1
      rw [sgn_eq_one_sub]
      by_cases htr : tr2 d (c * v + v⁻¹) = 0
      · simp only [htr, ↓reduceIte]
        obtain ⟨z₀, hz₀⟩ := (tr2_eq_zero_iff hd hcard _).1 htr
        have hset : P.filter (fun p => p.1 = v) = {(v, z₀), (v, z₀ + 1)} := by
          ext ⟨v', z'⟩
          simp only [P, mem_filter, mem_product, mem_erase, mem_univ, and_true,
            mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, heq⟩, rfl⟩
            have hfac : (z' + z₀) * (z' + z₀ + 1) = 0 := by
              have hdiff : (z' ^ 2 + z') + (z₀ ^ 2 + z₀) = 0 := by
                rw [heq, hz₀, CharTwo.add_self_eq_zero]
              calc (z' + z₀) * (z' + z₀ + 1)
                  = (z' ^ 2 + z') + (z₀ ^ 2 + z₀) + 2 * (z' * z₀) := by ring
                _ = 0 := by rw [hdiff, h2, zero_mul, add_zero]
            rcases mul_eq_zero.1 hfac with h0 | h1
            · exact .inl ⟨rfl, CharTwo.add_eq_zero.1 h0⟩
            · exact .inr ⟨rfl, CharTwo.add_eq_zero.1 (by rwa [add_assoc] at h1)⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hv0, hz₀⟩, rfl⟩
            · exact ⟨⟨hv0, by
                have hadd : (z₀ + 1) ^ 2 + (z₀ + 1) = z₀ ^ 2 + z₀ := by
                  rw [add_sq]; ring_nf
                  simp [h2, show (3 : F) = 1 by rw [show (3 : F) = 2 + 1 by norm_num, h2, zero_add]]
                exact hadd.trans hz₀⟩, rfl⟩
        rw [hset, card_pair (by
          intro h; have h2' := congrArg Prod.snd h
          exact one_ne_zero (add_left_cancel (a := z₀) (by simp at h2')).symm)]
        norm_num
      · simp only [htr, ↓reduceIte]
        have hempty : P.filter (fun p => p.1 = v) = ∅ := by
          ext ⟨v', z'⟩
          simp only [P, mem_filter, mem_product, mem_erase, mem_univ, and_true,
            notMem_empty, iff_false]
          rintro ⟨⟨_, heq⟩, rfl⟩
          exact htr ((tr2_eq_zero_iff hd hcard _).2 ⟨z', heq⟩)
        rw [hempty, card_empty]; norm_num
    have hsumP : #P = ∑ v ∈ univ.erase (0 : F), #(P.filter fun p => p.1 = v) := by
      rw [← card_biUnion]
      · congr 1; ext p
        simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · intro hp
          exact ⟨p.1, (mem_erase.1 (mem_product.1 (mem_filter.1 hp).1).1).1, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro v₁ _ v₂ _ hne
        exact Finset.disjoint_left.2 fun p h1 h2 =>
          hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    rw [hsumP, Nat.cast_sum, sum_congr rfl hfib, sum_add_distrib, sum_const,
      card_erase_of_mem (mem_univ 0), card_univ, nsmul_eq_mul, mul_one]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  rw [hcardW] at hhasse
  have hcast : ((#P + 2 : ℕ) : ℤ) - ((Fintype.card F : ℤ) + 1) =
      ∑ v ∈ univ.erase (0 : F), sgn d (c * v + v⁻¹) := by push_cast; linarith
  rwa [hcast] at hhasse

/-! ### Part 3: Unique root of `y³ + y = v` implies `Tr(v⁻¹) = 1 + Tr(1)` -/

/-- If `v ≠ 0` has a **unique** preimage `y₀` under `y ↦ y ^ 3 + y` in a field of characteristic `2`
with `|F| = 2 ^ d`, then `Tr(v⁻¹) = 1 + Tr(1)`. -/
theorem tr2_inv_of_unique_cubic_root [Fintype F] [DecidableEq F] {d : ℕ} (hd : 1 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) {v y₀ : F} (hv : v ≠ 0) (hy₀ : y₀ ^ 3 + y₀ = v)
    (huniq : ∀ y : F, y ^ 3 + y = v → y = y₀) :
    tr2 d v⁻¹ = 1 + tr2 d 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hy0 : y₀ ≠ 0 := fun h => hv (by rw [← hy₀, h]; ring)
  have hy1 : y₀ + 1 ≠ 0 := fun h => hv (by
    have : y₀ = 1 := CharTwo.add_eq_zero.1 h
    rw [← hy₀, this]; simp [CharTwo.add_self_eq_zero])
  have hno : ∀ z : F, z ^ 2 + z ≠ 1 + y₀⁻¹ ^ 2 := by
    intro z hz
    let y := y₀ * z
    have hcub : y ^ 3 + y = v := by
      have hq0 : y₀ ^ 3 * (z ^ 2 + z + 1 + y₀⁻¹ ^ 2) = 0 := by
        have : z ^ 2 + z + (1 + y₀⁻¹ ^ 2) = 0 := CharTwo.add_eq_zero.2 hz
        rw [← add_assoc] at this; rw [this, mul_zero]
      have hq : y ^ 2 + y₀ * y + y₀ ^ 2 + 1 = 0 := by
        have : y₀ ^ 3 * (z ^ 2 + z + 1 + y₀⁻¹ ^ 2) = y₀ * (y ^ 2 + y₀ * y + y₀ ^ 2 + 1) := by
          dsimp [y]; field_simp [hy0]
        exact (mul_eq_zero.1 (this ▸ hq0)).resolve_left hy0
      have hdiff : (y + y₀) * (y ^ 2 + y₀ * y + y₀ ^ 2 + 1) = (y ^ 3 + y) + (y₀ ^ 3 + y₀) := by
        calc (y + y₀) * (y ^ 2 + y₀ * y + y₀ ^ 2 + 1)
            = (y ^ 3 + y) + (y₀ ^ 3 + y₀) + 2 * (y ^ 2 * y₀ + y * y₀ ^ 2) := by ring
          _ = (y ^ 3 + y) + (y₀ ^ 3 + y₀) := by rw [h2, zero_mul, add_zero]
      rw [hq, mul_zero, hy₀] at hdiff
      exact CharTwo.add_eq_zero.1 hdiff.symm
    have heq : y = y₀ := huniq y hcub
    have hz1 : z = 1 := mul_left_cancel₀ hy0 (by simpa [y] using heq)
    rw [hz1] at hz
    have : y₀⁻¹ ^ 2 = 1 := by
      rw [one_pow, CharTwo.add_self_eq_zero] at hz
      exact (CharTwo.add_eq_zero.1 hz.symm).symm
    have : y₀⁻¹ = 1 := by
      have : (y₀⁻¹ + 1) ^ 2 = 0 := by rw [add_sq, this, one_pow]; simp [CharTwo.add_self_eq_zero, h2]
      exact CharTwo.add_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have : y₀ = 1 := by
      calc y₀ = y₀ * 1 := (mul_one _).symm
        _ = y₀ * y₀⁻¹ := by rw [this]
        _ = 1 := mul_inv_cancel₀ hy0
    exact hy1 (by rw [this, CharTwo.add_self_eq_zero])
  have htr : tr2 d (1 + y₀⁻¹ ^ 2) = 1 := (tr2_eq_one_iff hd hcard _).2 hno
  rw [tr2_add, tr2_sq hcard] at htr
  have hpart : v⁻¹ = y₀⁻¹ + (y₀ + 1)⁻¹ + (y₀ + 1)⁻¹ ^ 2 := by
    have hv' : v = y₀ * (y₀ + 1) ^ 2 := by
      rw [← hy₀, add_sq]; simp [h2]; ring
    rw [hv']
    field_simp [hy0, hy1]
    have h4 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, h2, zero_mul]
    ring_nf; simp [h2, h4]
  rw [hpart, tr2_add, tr2_add, tr2_sq hcard, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  calc tr2 d y₀⁻¹
      = (tr2 d 1 + tr2 d y₀⁻¹) + tr2 d 1 := by
        rw [add_comm (tr2 d 1), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    _ = 1 + tr2 d 1 := by rw [htr]

/-! ### Part 4: Existence of valid `(α, b)` for every `d ≥ 8` via Hasse's bound -/

/-- For every `d ≥ 8` (`|F| ≥ 256`), there exist `α, b : F` satisfying all conditions for the
three-orbit + `{0}` Babai–Sós Sidon set of size `3 * |F| - 2`. -/
theorem exists_params_of_eight_le [Fintype F] [DecidableEq F] {d : ℕ} (hd : 8 ≤ d)
    (hcard : Fintype.card F = 2 ^ d) :
    ∃ α b : F, α ≠ 1 ∧ tr2 d α = 1 ∧ tr2 d b = 0 ∧ tr2 d α⁻¹ = 1 ∧ tr2 d (α * b) = 1 ∧
      ∀ y : F, y ^ 3 + y ≠ (α + b) / (α + 1) ^ 3 := by
  have hd1 : 1 ≤ d := by omega
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  set q : ℕ := Fintype.card F
  have hq256 : 256 ≤ q := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      _ = q := hcard.symm
  -- Step 1: pick `α ∈ F \ {0, 1}` with `Tr(α) = 1` and `Tr(α⁻¹) = 1`.
  let K1 : ℤ := ∑ v ∈ univ.erase (0 : F), sgn d (1 * v + v⁻¹)
  have hK1_sq : K1 ^ 2 ≤ 4 * (q : ℤ) := sq_sum_sgn_kloosterman_le hd1 hcard one_ne_zero
  have hK1_gt : -(q : ℤ) + 3 < K1 := by nlinarith
  have hsum_α : ∑ α ∈ univ.erase (0 : F), (1 - sgn d α) * (1 - sgn d α⁻¹) =
      ((q : ℤ) - 1) + 1 + 1 + K1 := by
    have hexp : ∀ α : F, (1 - sgn d α) * (1 - sgn d α⁻¹) =
        1 - sgn d α - sgn d α⁻¹ + sgn d (1 * α + α⁻¹) := fun α => by
      rw [one_mul, sgn_add hcard]; ring
    simp_rw [hexp]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const,
      card_erase_of_mem (mem_univ 0), card_univ, nsmul_eq_mul, mul_one]
    have hs1 : ∑ α ∈ univ.erase (0 : F), sgn d α = -1 := by
      have htot := sum_sgn_mul (F := F) hd1 hcard one_ne_zero
      simp only [one_mul] at htot
      rw [← add_sum_erase _ _ (mem_univ (0 : F))] at htot
      have h0 : sgn d (0 : F) = 1 := by simp [sgn, tr2_zero]
      linarith
    have hs2 : ∑ α ∈ univ.erase (0 : F), sgn d α⁻¹ = -1 := sum_sgn_inv hd1 hcard
    rw [hs1, hs2]
    have hqpos : 1 ≤ q := by omega
    change ((q - 1 : ℕ) : ℤ) - (-1) - (-1) + K1 = ((q : ℤ) - 1) + 1 + 1 + K1
    omega
  have hα_exists : ∃ α ∈ univ.erase (0 : F), α ≠ 1 ∧ tr2 d α = 1 ∧ tr2 d α⁻¹ = 1 := by
    let Sα := (univ.erase (0 : F)).filter fun α => tr2 d α = 1 ∧ tr2 d α⁻¹ = 1
    have hcard_α : 4 * (#Sα : ℤ) = ((q : ℤ) - 1) + 1 + 1 + K1 := by
      rw [← hsum_α]
      have hterm : ∀ α : F, (1 - sgn d α) * (1 - sgn d α⁻¹) =
          if tr2 d α = 1 ∧ tr2 d α⁻¹ = 1 then 4 else 0 := fun α => by
        rw [sgn_one_sub hcard α, sgn_one_sub hcard α⁻¹]
        split_ifs <;> simp_all
      simp_rw [hterm, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero]
      ring
    have hcard_gt : 4 < 4 * (#Sα : ℤ) := by linarith
    have hge2 : 2 ≤ #Sα := by omega
    obtain ⟨α₁, hα₁, α₂, hα₂, hne⟩ := one_lt_card.1 (by omega : 1 < #Sα)
    by_cases h1 : α₁ = 1
    · exact ⟨α₂, (mem_filter.1 hα₂).1, fun h2 => hne (h1.trans h2.symm), (mem_filter.1 hα₂).2⟩
    · exact ⟨α₁, (mem_filter.1 hα₁).1, h1, (mem_filter.1 hα₁).2⟩
  obtain ⟨α, hα_nz, hα1, htrα, htrαinv⟩ := hα_exists
  have hα0 : α ≠ 0 := (mem_erase.1 hα_nz).1
  -- Step 2: set `A = (α + 1) ^ 3`, `B = α * A`, `T = {v ≠ 0 | Tr(A v) = 1 ∧ Tr(B v) = 0}`.
  let A : F := (α + 1) ^ 3
  let B : F := α * A
  have hαp1 : α + 1 ≠ 0 := fun h => hα1 (CharTwo.add_eq_zero.1 h)
  have hA0 : A ≠ 0 := pow_ne_zero 3 hαp1
  have hB0 : B ≠ 0 := mul_ne_zero hα0 hA0
  have hAB0 : A + B ≠ 0 := by
    have : A + B = (α + 1) * A := by dsimp [B]; ring
    rw [this]; exact mul_ne_zero hαp1 hA0
  let T : Finset F := (univ.erase (0 : F)).filter fun v => tr2 d (A * v) = 1 ∧ tr2 d (B * v) = 0
  have hT_card : 4 * (#T : ℤ) = (q : ℤ) := by
    have hsumT : ∑ v : F, (1 - sgn d (A * v)) * (1 + sgn d (B * v)) = (q : ℤ) := by
      have hexp : ∀ v : F, (1 - sgn d (A * v)) * (1 + sgn d (B * v)) =
          1 - sgn d (A * v) + sgn d (B * v) - sgn d ((A + B) * v) := fun v => by
        rw [add_mul, sgn_add hcard]; ring
      simp_rw [hexp]
      rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
        sum_sgn_mul hd1 hcard hA0, sum_sgn_mul hd1 hcard hB0, sum_sgn_mul hd1 hcard hAB0]
      ring
    have hterm : ∀ v : F, (1 - sgn d (A * v)) * (1 + sgn d (B * v)) =
        if tr2 d (A * v) = 1 ∧ tr2 d (B * v) = 0 then 4 else 0 := fun v => by
      rw [sgn_one_sub hcard (A * v), sgn_eq_one_sub (B * v)]
      by_cases h1 : tr2 d (A * v) = 1 <;> by_cases h2' : tr2 d (B * v) = 0 <;> simp [h1, h2']
    simp_rw [hterm, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero] at hsumT
    have hfilt : univ.filter (fun v : F => tr2 d (A * v) = 1 ∧ tr2 d (B * v) = 0) = T := by
      ext v
      simp only [T, mem_filter, mem_erase, mem_univ, and_true, true_and]
      exact ⟨fun h => ⟨fun hv0 => by rw [hv0, mul_zero, tr2_zero] at h; exact one_ne_zero h.1.symm, h⟩,
        fun h => h.2⟩
    rw [hfilt] at hsumT
    linarith
  -- Step 3: bound `Y = {y : F | y^3 + y ∈ T}` via the cubic Artin–Schreier Hasse bound.
  let g : F → F := fun y => y ^ 3 + y
  let Y : Finset F := univ.filter fun y => g y ∈ T
  have hsq_bound : ∀ s : ℤ, s ^ 2 ≤ 4 * (q : ℤ) → |s| ≤ 2 * (Nat.sqrt q : ℤ) + 2 := fun s hs => by
    have hlt : q < (Nat.sqrt q + 1) * (Nat.sqrt q + 1) := Nat.lt_succ_sqrt q
    have hZ : (q : ℤ) < ((Nat.sqrt q : ℤ) + 1) ^ 2 := by exact_mod_cast (by simpa [sq] using hlt)
    have hup : 4 * (q : ℤ) < (2 * (Nat.sqrt q : ℤ) + 2) ^ 2 := by nlinarith
    have hnn : 0 ≤ 2 * (Nat.sqrt q : ℤ) + 2 := by omega
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hY_le : 4 * (#Y : ℤ) ≤ (q : ℤ) + 6 * (Nat.sqrt q : ℤ) + 6 := by
    have hsumY : ∑ y : F, (1 - sgn d (A * g y)) * (1 + sgn d (B * g y)) =
        (q : ℤ) - (∑ y : F, sgn d (A * g y)) + (∑ y : F, sgn d (B * g y)) -
        (∑ y : F, sgn d ((A + B) * g y)) := by
      have hexp : ∀ y : F, (1 - sgn d (A * g y)) * (1 + sgn d (B * g y)) =
          1 - sgn d (A * g y) + sgn d (B * g y) - sgn d ((A + B) * g y) := fun y => by
        rw [add_mul, sgn_add hcard]; ring
      simp_rw [hexp]
      rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hterm : ∀ y : F, (1 - sgn d (A * g y)) * (1 + sgn d (B * g y)) =
        if g y ∈ T then 4 else 0 := fun y => by
      rw [sgn_one_sub hcard (A * g y), sgn_eq_one_sub (B * g y)]
      have hiff : g y ∈ T ↔ tr2 d (A * g y) = 1 ∧ tr2 d (B * g y) = 0 := by
        simp only [T, mem_filter, mem_erase, mem_univ, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun h0 => by
          rw [h0, mul_zero, tr2_zero] at h; exact one_ne_zero h.1.symm, h⟩⟩
      split_ifs <;> simp_all
    simp_rw [hterm, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero] at hsumY
    have bA := abs_le.1 (hsq_bound _ (sq_sum_sgn_cubic_le hd1 hcard hA0))
    have bB := abs_le.1 (hsq_bound _ (sq_sum_sgn_cubic_le hd1 hcard hB0))
    have bAB := abs_le.1 (hsq_bound _ (sq_sum_sgn_cubic_le hd1 hcard hAB0))
    change (#Y : ℤ) * 4 = _ at hsumY
    linarith
  -- Step 4: bound `T₁ = {v ∈ T | cnt v = 1}` via the Kloosterman Hasse bound.
  let T1 : Finset F := T.filter fun v => #(univ.filter fun y : F => g y = v) = 1
  let T0 : Finset F := T.filter fun v => #(univ.filter fun y : F => g y = v) = 0
  let T3 : Finset F := T.filter fun v => #(univ.filter fun y : F => g y = v) = 3
  -- Every `v ∈ T` has `0`, `1`, or `3` preimages under `y ↦ y ^ 3 + y`.
  have hfib_cases : ∀ v ∈ T, #(univ.filter fun y : F => g y = v) ∈ ({0, 1, 3} : Finset ℕ) := by
    intro v hv
    have hv0 : v ≠ 0 := (mem_erase.1 (mem_filter.1 hv).1).1
    let Q : Polynomial F := Polynomial.X ^ 3 + Polynomial.X + Polynomial.C v
    have hQ_deg : Q.natDegree = 3 := by
      simp only [Q]
      have h1 : (Polynomial.X + Polynomial.C v : Polynomial F).natDegree <
          (Polynomial.X ^ 3 : Polynomial F).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        calc (Polynomial.X + Polynomial.C v).natDegree
            ≤ max (Polynomial.X : Polynomial F).natDegree (Polynomial.C v).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp [Polynomial.natDegree_C]
          _ < 3 := by norm_num
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
    have hle3 : #(univ.filter fun y : F => g y = v) ≤ 3 := by
      have hsub : univ.filter (fun y : F => g y = v) ⊆ Q.roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        have := (mem_filter.1 hy).2
        linear_combination this + v * h2
      exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' Q).trans (by rw [hQ_deg])))
    have hne2 : #(univ.filter fun y : F => g y = v) ≠ 2 := by
      intro h2c
      obtain ⟨y₁, hy₁, y₂, hy₂, h12⟩ := one_lt_card.1 (by omega : 1 < #(univ.filter fun y => g y = v))
      have hg1 : g y₁ = v := (mem_filter.1 hy₁).2
      have hg2 : g y₂ = v := (mem_filter.1 hy₂).2
      have hy10 : y₁ ≠ 0 := fun h => hv0 (by rw [← hg1, h]; simp [g])
      have hy20 : y₂ ≠ 0 := fun h => hv0 (by rw [← hg2, h]; simp [g])
      let y₃ := y₁ + y₂
      have hg3 : g y₃ = v := by
        have hq : y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 + 1 = 0 := by
          have hfac : (y₁ + y₂) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 + 1) = 0 := by
            have hd' : (y₁ ^ 3 + y₁) + (y₂ ^ 3 + y₂) = 0 := by
              change g y₁ + g y₂ = 0; rw [hg1, hg2, CharTwo.add_self_eq_zero]
            calc (y₁ + y₂) * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 + 1)
                = (y₁ ^ 3 + y₁) + (y₂ ^ 3 + y₂) + 2 * (y₁ ^ 2 * y₂ + y₁ * y₂ ^ 2) := by ring
              _ = 0 := by rw [hd', h2, zero_mul, add_zero]
          exact (mul_eq_zero.1 hfac).resolve_left (fun h => h12 (CharTwo.add_eq_zero.1 h))
        dsimp [g, y₃]
        have hdiff : (y₁ + y₂) ^ 3 + (y₁ + y₂) + (y₁ ^ 3 + y₁) =
            y₂ * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 + 1) + 2 * (y₁ ^ 3 + y₁ + y₁ ^ 2 * y₂ + y₁ * y₂ ^ 2) := by ring
        rw [hq, mul_zero, h2, zero_mul, add_zero] at hdiff
        have hdiff2 : ((y₁ + y₂) ^ 3 + (y₁ + y₂)) = (y₁ ^ 3 + y₁) :=
          CharTwo.add_eq_zero.1 hdiff
        exact hdiff2.trans hg1
      have hy3_mem : y₃ ∈ univ.filter fun y => g y = v := mem_filter.2 ⟨mem_univ _, hg3⟩
      have h31 : y₃ ≠ y₁ := fun h => hy20 (by linear_combination h)
      have h32 : y₃ ≠ y₂ := fun h => hy10 (by linear_combination h)
      have hsub3 : ({y₁, y₂, y₃} : Finset F) ⊆ univ.filter fun y => g y = v := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hy₁
        · exact hy₂
        · exact hy3_mem
      have hc3 : #({y₁, y₂, y₃} : Finset F) = 3 := by
        rw [card_insert_of_notMem (by simp [h12, h31.symm]), card_pair h32.symm]
      have := card_le_card hsub3
      omega
    simp only [mem_insert, mem_singleton]; omega
  -- Exact partition `T = T0 ⊔ T1 ⊔ T3` and double-counting `Y`.
  have hT_part : #T = #T0 + #T1 + #T3 := by
    have hdisj01 : Disjoint T0 T1 := Finset.disjoint_left.2 fun v h0 h1 => by
      have := (mem_filter.1 h0).2; have := (mem_filter.1 h1).2; omega
    have hdisj03 : Disjoint T0 T3 := Finset.disjoint_left.2 fun v h0 h3 => by
      have := (mem_filter.1 h0).2; have := (mem_filter.1 h3).2; omega
    have hdisj13 : Disjoint T1 T3 := Finset.disjoint_left.2 fun v h1 h3 => by
      have := (mem_filter.1 h1).2; have := (mem_filter.1 h3).2; omega
    have hunion : T0 ∪ T1 ∪ T3 = T := by
      ext v
      simp only [mem_union, T0, T1, T3, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hv
        have hc := hfib_cases v hv
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with h | h | h
        · exact .inl (.inl ⟨hv, h⟩)
        · exact .inl (.inr ⟨hv, h⟩)
        · exact .inr ⟨hv, h⟩
    rw [← hunion, card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj03, hdisj13⟩),
      card_union_of_disjoint hdisj01]
  have hY_count : #Y = #T1 + 3 * #T3 := by
    have hbi : Y = T.biUnion fun v => univ.filter fun y => g y = v := by
      ext y; simp only [Y, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨g y, h, rfl⟩, fun ⟨_, hv, he⟩ => he ▸ hv⟩
    rw [hbi, card_biUnion]
    · have hsum_split : ∑ v ∈ T, #(univ.filter fun y => g y = v) =
          ∑ v ∈ T0, #(univ.filter fun y => g y = v) +
          ∑ v ∈ T1, #(univ.filter fun y => g y = v) +
          ∑ v ∈ T3, #(univ.filter fun y => g y = v) := by
        have hdisj01 : Disjoint T0 T1 := Finset.disjoint_left.2 fun v h0 h1 => by
          have := (mem_filter.1 h0).2; have := (mem_filter.1 h1).2; omega
        have hdisj03 : Disjoint T0 T3 := Finset.disjoint_left.2 fun v h0 h3 => by
          have := (mem_filter.1 h0).2; have := (mem_filter.1 h3).2; omega
        have hdisj13 : Disjoint T1 T3 := Finset.disjoint_left.2 fun v h1 h3 => by
          have := (mem_filter.1 h1).2; have := (mem_filter.1 h3).2; omega
        have hunion : T0 ∪ T1 ∪ T3 = T := by
          ext v; simp only [mem_union, T0, T1, T3, mem_filter]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro hv
            have hc := hfib_cases v hv
            simp only [mem_insert, mem_singleton] at hc
            rcases hc with h | h | h
            · exact .inl (.inl ⟨hv, h⟩)
            · exact .inl (.inr ⟨hv, h⟩)
            · exact .inr ⟨hv, h⟩
        rw [← hunion, sum_union (Finset.disjoint_union_left.2 ⟨hdisj03, hdisj13⟩),
          sum_union hdisj01]
      rw [hsum_split]
      rw [sum_congr rfl fun v hv => (mem_filter.1 hv).2,
        sum_congr rfl fun v hv => (mem_filter.1 hv).2,
        sum_congr rfl fun v hv => (mem_filter.1 hv).2]
      simp [mul_comm, T1, T3]
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.2 fun y h1 h2 =>
        hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  -- Kloosterman upper bound on `#T1`.
  let eps : F := 1 + tr2 d 1
  have hT1_sub : T1 ⊆ (univ.erase (0 : F)).filter fun v =>
      tr2 d (A * v) = 1 ∧ tr2 d (B * v) = 0 ∧ tr2 d v⁻¹ = eps := by
    intro v hv
    have hvT : v ∈ T := (mem_filter.1 hv).1
    have hcnt1 : #(univ.filter fun y => g y = v) = 1 := (mem_filter.1 hv).2
    obtain ⟨y₀, hy₀_set⟩ := card_eq_one.1 hcnt1
    have hy₀_mem : y₀ ∈ univ.filter fun y => g y = v := by
      rw [hy₀_set]; exact mem_singleton_self y₀
    have hy₀ : g y₀ = v := (mem_filter.1 hy₀_mem).2
    have huniq : ∀ y : F, g y = v → y = y₀ := fun y hy =>
      mem_singleton.1 (hy₀_set ▸ mem_filter.2 ⟨mem_univ y, hy⟩)
    have hv0 : v ≠ 0 := (mem_erase.1 (mem_filter.1 hvT).1).1
    exact mem_filter.2 ⟨(mem_filter.1 hvT).1, (mem_filter.1 hvT).2.1, (mem_filter.1 hvT).2.2,
      tr2_inv_of_unique_cubic_root hd1 hcard hv0 hy₀ huniq⟩
  have hT1_le : 8 * (#T1 : ℤ) ≤ (q : ℤ) + 6 * (Nat.sqrt q : ℤ) + 7 := by
    let eS : ℤ := if eps = 0 then 1 else -1
    have heS_val : ∀ v : F, (1 + eS * sgn d v⁻¹ : ℤ) = if tr2 d v⁻¹ = eps then 2 else 0 := fun v => by
      dsimp [eS, eps, sgn]
      rcases tr2_eq_zero_or_one hcard 1 with h1 | h1 <;>
        rcases tr2_eq_zero_or_one hcard v⁻¹ with hv | hv <;>
        simp [h1, hv, CharTwo.add_self_eq_zero, one_ne_zero, zero_ne_one]
    have hsum_T1 :
        ∑ v ∈ univ.erase (0 : F), (1 - sgn d (A * v)) * (1 + sgn d (B * v)) * (1 + eS * sgn d v⁻¹) =
        (q : ℤ) + eS * (-1 - (∑ v ∈ univ.erase 0, sgn d (A * v + v⁻¹)) +
          (∑ v ∈ univ.erase 0, sgn d (B * v + v⁻¹)) -
          (∑ v ∈ univ.erase 0, sgn d ((A + B) * v + v⁻¹))) := by
      have hexp : ∀ v : F,
          (1 - sgn d (A * v)) * (1 + sgn d (B * v)) * (1 + eS * sgn d v⁻¹) =
          (1 - sgn d (A * v) + sgn d (B * v) - sgn d ((A + B) * v)) +
          eS * (sgn d v⁻¹ - sgn d (A * v + v⁻¹) + sgn d (B * v + v⁻¹) -
            sgn d ((A + B) * v + v⁻¹)) := fun v => by
        rw [sgn_add hcard (A * v) v⁻¹, sgn_add hcard (B * v) v⁻¹,
          sgn_add hcard ((A + B) * v) v⁻¹, add_mul, sgn_add hcard (A * v) (B * v)]
        ring
      have hlin_zero : ∀ C : F, C ≠ 0 → ∑ v ∈ univ.erase (0 : F), sgn d (C * v) = -1 := fun C hC => by
        have htot := sum_sgn_mul (F := F) hd1 hcard hC
        rw [← add_sum_erase _ _ (mem_univ (0 : F))] at htot
        have h0 : sgn d (C * 0) = 1 := by simp [sgn, tr2_zero]
        linarith
      simp_rw [hexp]
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
        sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
        sum_const, card_erase_of_mem (mem_univ 0), card_univ, nsmul_eq_mul, mul_one,
        hlin_zero A hA0, hlin_zero B hB0, hlin_zero (A + B) hAB0, sum_sgn_inv hd1 hcard]
      have hqpos : 1 ≤ q := by omega
      have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      rw [hcast]; ring
    have hterm : ∀ v : F,
        (1 - sgn d (A * v)) * (1 + sgn d (B * v)) * (1 + eS * sgn d v⁻¹) =
        if tr2 d (A * v) = 1 ∧ tr2 d (B * v) = 0 ∧ tr2 d v⁻¹ = eps then 8 else 0 := fun v => by
      rw [sgn_one_sub hcard (A * v), sgn_eq_one_sub (B * v), heS_val v]
      split_ifs <;> simp_all
    simp_rw [hterm, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero] at hsum_T1
    have bA := abs_le.1 (hsq_bound _ (sq_sum_sgn_kloosterman_le hd1 hcard hA0))
    have bB := abs_le.1 (hsq_bound _ (sq_sum_sgn_kloosterman_le hd1 hcard hB0))
    have bAB := abs_le.1 (hsq_bound _ (sq_sum_sgn_kloosterman_le hd1 hcard hAB0))
    have heS_pm : eS = 1 ∨ eS = -1 := by dsimp [eS]; split_ifs <;> simp
    have hcard_le : (#T1 : ℤ) ≤
        (#((univ.erase (0 : F)).filter fun v =>
          tr2 d (A * v) = 1 ∧ tr2 d (B * v) = 0 ∧ tr2 d v⁻¹ = eps) : ℤ) :=
      Nat.cast_le.2 (card_le_card hT1_sub)
    rcases heS_pm with he | he <;> rw [he] at hsum_T1 <;> linarith
  -- Step 5: combine! `24 * #T0 = 24 * #T - 16 * #T1 - 8 * #Y ≥ 2 q - 24 √q - 26 > 0` for `q ≥ 256`!
  have hm0_eq : 24 * (#T0 : ℤ) = 24 * (#T : ℤ) - 16 * (#T1 : ℤ) - 8 * (#Y : ℤ) := by
    have : (#T : ℤ) = #T0 + #T1 + #T3 := by exact_mod_cast hT_part
    have : (#Y : ℤ) = #T1 + 3 * #T3 := by exact_mod_cast hY_count
    linarith
  have hrt_le : (Nat.sqrt q : ℤ) ^ 2 ≤ (q : ℤ) := by
    have : (Nat.sqrt q) ^ 2 ≤ q := by simpa [sq] using Nat.sqrt_le q
    exact_mod_cast this
  have hq_big : 24 * (Nat.sqrt q : ℤ) + 26 < 2 * (q : ℤ) := by
    have hrt16 : (16 : ℤ) ≤ (Nat.sqrt q : ℤ) := by
      have : 16 ≤ Nat.sqrt q := Nat.le_sqrt.2 (by omega)
      exact_mod_cast this
    have hdiff : 0 < 2 * (Nat.sqrt q : ℤ) ^ 2 - 24 * (Nat.sqrt q : ℤ) - 26 := by
      have hs : (Nat.sqrt q : ℤ) - 6 ≥ 10 := by omega
      have hsq : ((Nat.sqrt q : ℤ) - 6) ^ 2 ≥ 100 := by nlinarith
      nlinarith
    linarith
  have hT0_pos : 0 < #T0 := by omega
  obtain ⟨v, hv⟩ := card_pos.1 hT0_pos
  have hvT : v ∈ T := (mem_filter.1 hv).1
  have hv_trA : tr2 d (A * v) = 1 := (mem_filter.1 hvT).2.1
  have hv_trB : tr2 d (B * v) = 0 := (mem_filter.1 hvT).2.2
  have hv_no : ∀ y : F, y ^ 3 + y ≠ v := fun y hy => by
    have hcnt0 : #(univ.filter fun y' => g y' = v) = 0 := (mem_filter.1 hv).2
    have hmem : y ∈ univ.filter fun y' => g y' = v := mem_filter.2 ⟨mem_univ y, hy⟩
    rw [card_eq_zero.1 hcnt0] at hmem
    exact notMem_empty y hmem
  let b : F := α + A * v
  refine ⟨α, b, hα1, htrα, ?_, htrαinv, ?_, ?_⟩
  · dsimp [b]; rw [tr2_add, htrα, hv_trA, CharTwo.add_self_eq_zero]
  · have hα2 : tr2 d (α * α) = 1 := by rw [← sq, tr2_sq hcard, htrα]
    have : α * b = α * α + B * v := by dsimp [b, B]; ring
    rw [this, tr2_add, hα2, hv_trB, add_zero]
  · have : (α + b) / (α + 1) ^ 3 = v := by
      have hsum : α + b = A * v := by
        dsimp [b]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [hsum]; change (A * v) / A = v
      field_simp [hA0]
    rw [this]; exact hv_no

end Trace

/-! ### Part 5: The three-orbit + `{0}` Babai–Sós Sidon set in `WittEight F` -/

/-- The three-orbit + `{0}` set
`{0} ∪ {(t, 0, 0) : t ≠ 0} ∪ {(t, 0, b t⁴) : t ≠ 0} ∪ {(0, s, α s²) : s ≠ 0}`
in `WittEight F`. -/
def threeOrbitZeroFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F] (b α : F) :
    Finset (SidonTwoOrbits.WittEight F) :=
  {0} ∪
  ((univ.erase (0 : F)).image fun t => ⟨t, 0, 0⟩) ∪
  ((univ.erase (0 : F)).image fun t => ⟨t, 0, b * t ^ 4⟩) ∪
  ((univ.erase (0 : F)).image fun s => ⟨0, s, α * s ^ 2⟩)

theorem card_threeOrbitZeroFinset {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    {b α : F} (hb : b ≠ 0) :
    #(threeOrbitZeroFinset b α) = 3 * Fintype.card F - 2 := by
  let Z : Finset (SidonTwoOrbits.WittEight F) := {0}
  let O0 : Finset (SidonTwoOrbits.WittEight F) := (univ.erase (0 : F)).image fun t => ⟨t, 0, 0⟩
  let O1 : Finset (SidonTwoOrbits.WittEight F) := (univ.erase (0 : F)).image fun t => ⟨t, 0, b * t ^ 4⟩
  let O2 : Finset (SidonTwoOrbits.WittEight F) := (univ.erase (0 : F)).image fun s => ⟨0, s, α * s ^ 2⟩
  have hc0 : #O0 = Fintype.card F - 1 := by
    rw [card_image_of_injOn (fun _ _ _ _ h => congrArg SidonTwoOrbits.WittEight.c0 h),
      card_erase_of_mem (mem_univ 0), card_univ]
  have hc1 : #O1 = Fintype.card F - 1 := by
    rw [card_image_of_injOn (fun _ _ _ _ h => congrArg SidonTwoOrbits.WittEight.c0 h),
      card_erase_of_mem (mem_univ 0), card_univ]
  have hc2 : #O2 = Fintype.card F - 1 := by
    rw [card_image_of_injOn (fun _ _ _ _ h => congrArg SidonTwoOrbits.WittEight.c1 h),
      card_erase_of_mem (mem_univ 0), card_univ]
  have hdZ0 : Disjoint Z O0 := Finset.disjoint_left.2 fun p hp1 hp2 => by
    simp only [Z, mem_singleton] at hp1; subst hp1
    simp only [O0, mem_image, mem_erase, mem_univ, and_true] at hp2
    obtain ⟨t, ht, h⟩ := hp2
    exact ht (congrArg SidonTwoOrbits.WittEight.c0 h)
  have hdZ1 : Disjoint Z O1 := Finset.disjoint_left.2 fun p hp1 hp2 => by
    simp only [Z, mem_singleton] at hp1; subst hp1
    simp only [O1, mem_image, mem_erase, mem_univ, and_true] at hp2
    obtain ⟨t, ht, h⟩ := hp2
    exact ht (congrArg SidonTwoOrbits.WittEight.c0 h)
  have hdZ2 : Disjoint Z O2 := Finset.disjoint_left.2 fun p hp1 hp2 => by
    simp only [Z, mem_singleton] at hp1; subst hp1
    simp only [O2, mem_image, mem_erase, mem_univ, and_true] at hp2
    obtain ⟨s, hs, h⟩ := hp2
    exact hs (congrArg SidonTwoOrbits.WittEight.c1 h)
  have hd01 : Disjoint O0 O1 := Finset.disjoint_left.2 fun p hp1 hp2 => by
    simp only [O0, O1, mem_image, mem_erase, mem_univ, and_true] at hp1 hp2
    obtain ⟨t₁, ht₁, h1⟩ := hp1
    obtain ⟨t₂, _, h2⟩ := hp2
    have h0 : t₁ = t₂ := congrArg SidonTwoOrbits.WittEight.c0 (h1.trans h2.symm)
    subst h0
    have hc : b * t₁ ^ 4 = 0 := congrArg SidonTwoOrbits.WittEight.c2 (h2.trans h1.symm)
    exact mul_ne_zero hb (pow_ne_zero 4 ht₁) hc
  have hd02 : Disjoint O0 O2 := Finset.disjoint_left.2 fun p hp1 hp2 => by
    simp only [O0, O2, mem_image, mem_erase, mem_univ, and_true] at hp1 hp2
    obtain ⟨t, ht, h1⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact ht (congrArg SidonTwoOrbits.WittEight.c0 (h1.trans h2.symm))
  have hd12 : Disjoint O1 O2 := Finset.disjoint_left.2 fun p hp1 hp2 => by
    simp only [O1, O2, mem_image, mem_erase, mem_univ, and_true] at hp1 hp2
    obtain ⟨t, ht, h1⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact ht (congrArg SidonTwoOrbits.WittEight.c0 (h1.trans h2.symm))
  change #(Z ∪ O0 ∪ O1 ∪ O2) = _
  rw [card_union_of_disjoint (Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2 ⟨hdZ2, hd02⟩, hd12⟩),
      card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdZ1, hd01⟩),
      card_union_of_disjoint hdZ0, card_singleton, hc0, hc1, hc2]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-- Auxiliary: if `p ∈ threeOrbitZeroFinset b α`, classify which of the 4 pieces it belongs to. -/
private inductive Piece (F : Type*) [Zero F] where
  | zero
  | unit (t : F) (ht : t ≠ 0) (c : Bool)
  | twoR (s : F) (hs : s ≠ 0)

private def evalPiece {F : Type*} [Field F] (b α : F) :
    Piece F → SidonTwoOrbits.WittEight F
  | .zero => 0
  | .unit t _ c => ⟨t, 0, if c then b * t ^ 4 else 0⟩
  | .twoR s _ => ⟨0, s, α * s ^ 2⟩

private lemma mem_threeOrbitZeroFinset_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b α : F} {p : SidonTwoOrbits.WittEight F} :
    p ∈ threeOrbitZeroFinset b α ↔ ∃ x : Piece F, evalPiece b α x = p := by
  simp only [threeOrbitZeroFinset, mem_union, mem_singleton, mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro (((rfl | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact ⟨.zero, rfl⟩
    · exact ⟨.unit t ht false, rfl⟩
    · exact ⟨.unit t ht true, rfl⟩
    · exact ⟨.twoR s hs, rfl⟩
  · rintro ⟨x, rfl⟩
    cases x with
    | zero => exact .inl (.inl (.inl rfl))
    | unit t ht c =>
      cases c
      · exact .inl (.inl (.inr ⟨t, ht, rfl⟩))
      · exact .inl (.inr ⟨t, ht, rfl⟩)
    | twoR s hs => exact .inr ⟨s, hs, rfl⟩

/-- Key impossibility helper for the `unit + twoR = unit + unit` equation. -/
private lemma no_unit_twoR_eq_unit_unit {F : Type*} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] {d : ℕ} (hcard : Fintype.card F = 2 ^ d)
    {α b : F} (hα1 : α ≠ 1) (htrαinv : tr2 d α⁻¹ = 1) (htrαb : tr2 d (α * b) = 1)
    (hcub : ∀ y : F, y ^ 3 + y ≠ (α + b) / (α + 1) ^ 3)
    {t₁ t₂ t₃ : F} (ht1 : t₁ ≠ 0) (ht2 : t₂ ≠ 0) (ht3 : t₃ ≠ 0)
    (c₁ c₂ c₃ : Bool)
    (hsum : t₁ + t₂ = t₃)
    (hc2 : (if c₁ then b * t₁ ^ 4 else 0) + (if c₂ then b * t₂ ^ 4 else 0) + t₁ * t₂ * t₃ ^ 2 =
      (if c₃ then b * t₃ ^ 4 else 0) + α * (t₁ * t₂) ^ 2) : False := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0, inv_zero, tr2_zero] at htrαinv; exact one_ne_zero htrαinv.symm
  have hαp1 : α + 1 ≠ 0 := fun h => hα1 (CharTwo.add_eq_zero.1 h)
  -- Helper when `c₁ = c₂`: `α z² + z ∈ {0, b}` with `z = u² + u ≠ 0`, `Tr(z) = 0`.
  have hsame : ∀ (r : Bool),
      (if r then b * t₃ ^ 4 else 0) + t₁ * t₂ * t₃ ^ 2 = α * (t₁ * t₂) ^ 2 → False := fun r hr => by
    let u := t₁ / t₃
    let z := u ^ 2 + u
    have hu0 : u ≠ 0 := div_ne_zero ht1 ht3
    have hu1 : u ≠ 1 := fun h => ht2 (by
      have : t₁ = t₃ := (div_eq_one_iff_eq ht3).1 h
      rw [this] at hsum; exact add_left_cancel (a := t₃) (by simpa using hsum))
    have hz0 : z ≠ 0 := by
      intro h
      have : u * (u + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h0 | h1
      · exact hu0 h0
      · exact hu1 (CharTwo.add_eq_zero.1 h1)
    have ht12 : t₁ * t₂ = z * t₃ ^ 2 := by
      have ht1' : t₁ = u * t₃ := (div_mul_cancel₀ _ ht3).symm
      have ht2' : t₂ = (u + 1) * t₃ := by
        rw [ht1'] at hsum
        have : t₂ = t₃ + u * t₃ := by
          calc t₂ = (u * t₃ + t₂) + u * t₃ := by
                rw [add_comm (u * t₃) t₂, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = t₃ + u * t₃ := by rw [hsum]
        rw [this]; ring
      rw [ht1', ht2']; dsimp [z]; ring
    rw [ht12] at hr
    have hzeq : α * z ^ 2 + z = if r then b else 0 := by
      apply mul_right_cancel₀ (pow_ne_zero 4 ht3)
      cases r <;> simp only [↓reduceIte, Bool.false_eq_true, zero_mul, zero_add] at hr ⊢
      · have hsum0 : (α * z ^ 2 + z) * t₃ ^ 4 = 0 := by
          have : z * t₃ ^ 4 + α * z ^ 2 * t₃ ^ 4 = 0 := by
            have := congrArg (· + z * t₃ ^ 4) hr
            simpa [add_assoc, CharTwo.add_self_eq_zero] using
              (by calc z * t₃ ^ 4 + α * z ^ 2 * t₃ ^ 4
                    = (α * (z * t₃ ^ 2) ^ 2) + z * t₃ ^ 4 := by ring
                  _ = (z * t₃ ^ 2 * t₃ ^ 2) + z * t₃ ^ 4 := by rw [← hr]
                  _ = z * t₃ ^ 4 + z * t₃ ^ 4 := by ring
                  _ = 0 := CharTwo.add_self_eq_zero _)
          calc (α * z ^ 2 + z) * t₃ ^ 4 = z * t₃ ^ 4 + α * z ^ 2 * t₃ ^ 4 := by ring
            _ = 0 := this
        exact hsum0
      · have : z * t₃ ^ 4 + α * z ^ 2 * t₃ ^ 4 = b * t₃ ^ 4 := by
          have h1 : b * t₃ ^ 4 + z * t₃ ^ 4 = α * z ^ 2 * t₃ ^ 4 := by
            calc b * t₃ ^ 4 + z * t₃ ^ 4 = b * t₃ ^ 4 + z * t₃ ^ 2 * t₃ ^ 2 := by ring
              _ = α * (z * t₃ ^ 2) ^ 2 := hr
              _ = α * z ^ 2 * t₃ ^ 4 := by ring
          calc z * t₃ ^ 4 + α * z ^ 2 * t₃ ^ 4
              = z * t₃ ^ 4 + (b * t₃ ^ 4 + z * t₃ ^ 4) := by rw [h1]
            _ = b * t₃ ^ 4 + (z * t₃ ^ 4 + z * t₃ ^ 4) := by ring
            _ = b * t₃ ^ 4 := by rw [CharTwo.add_self_eq_zero, add_zero]
        calc (α * z ^ 2 + z) * t₃ ^ 4 = z * t₃ ^ 4 + α * z ^ 2 * t₃ ^ 4 := by ring
          _ = b * t₃ ^ 4 := this
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte] at hzeq
      have hz_inv : z = α⁻¹ := by
        have hfac : z * (α * z + 1) = 0 := by linear_combination hzeq
        have h1 : α * z = 1 := CharTwo.add_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left hz0)
        calc z = α⁻¹ * (α * z) := by field_simp [hα0]
          _ = α⁻¹ * 1 := by rw [h1]
          _ = α⁻¹ := mul_one _
      have : tr2 d α⁻¹ = 0 := hz_inv ▸ tr2_artinSchreier hcard u
      exact one_ne_zero (htrαinv.symm.trans this)
    · simp only [↓reduceIte] at hzeq
      have htr : tr2 d (α * b) = 0 := by
        have : (α * z) ^ 2 + α * z = α * b := by linear_combination α * hzeq
        rw [← this]; exact tr2_artinSchreier hcard (α * z)
      exact one_ne_zero (htrαb.symm.trans htr)
  -- Helper when `c₁ = true, c₂ = false`: reduces to `y³ + y = (α + b) / (α + 1)³`.
  have hdiff : ∀ (u₁ u₂ : F), u₁ ≠ 0 → u₂ ≠ 0 → u₁ + u₂ = t₃ →
      b * u₁ ^ 4 + u₁ * u₂ * t₃ ^ 2 =
        (if c₃ then b * t₃ ^ 4 else 0) + α * (u₁ * u₂) ^ 2 → False := fun u₁ u₂ hu10 hu20 hs he => by
    let u := if c₃ then u₂ / t₃ else u₁ / t₃
    have hu0 : u ≠ 0 := by dsimp [u]; split_ifs <;> exact div_ne_zero (by assumption) ht3
    have hcore : α * (u ^ 4 + u ^ 2) + (u ^ 2 + u) = b * u ^ 4 := by
      have hu1' : u₁ = (u₁ / t₃) * t₃ := (div_mul_cancel₀ _ ht3).symm
      have hu2' : u₂ = (u₂ / t₃) * t₃ := (div_mul_cancel₀ _ ht3).symm
      have h12 : u₁ / t₃ + u₂ / t₃ = 1 := by field_simp [ht3]; exact hs
      have h4p : ∀ x : F, (x + 1) ^ 4 = x ^ 4 + 1 := fun x => by
        simpa using add_pow_two_pow 2 x (1 : F)
      apply mul_right_cancel₀ (pow_ne_zero 4 ht3)
      cases c₃
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at he
        simp only [u, Bool.false_eq_true, ↓reduceIte]
        rw [hu1', hu2'] at he
        have hsub : u₂ / t₃ = u₁ / t₃ + 1 := by
          calc u₂ / t₃ = (u₁ / t₃ + u₂ / t₃) + u₁ / t₃ := by
                rw [add_comm (u₁ / t₃), add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = 1 + u₁ / t₃ := by rw [h12]
            _ = u₁ / t₃ + 1 := add_comm _ _
        rw [hsub] at he
        apply CharTwo.add_eq_zero.1
        have h0 : (b * (u₁ / t₃) ^ 4 + (u₁ / t₃) * (u₁ / t₃ + 1) +
            α * ((u₁ / t₃) * (u₁ / t₃ + 1)) ^ 2) * t₃ ^ 4 = 0 := by
          have : b * ((u₁ / t₃) * t₃) ^ 4 + (u₁ / t₃) * t₃ * ((u₁ / t₃ + 1) * t₃) * t₃ ^ 2 =
              α * ((u₁ / t₃) * t₃ * ((u₁ / t₃ + 1) * t₃)) ^ 2 := he
          calc (b * (u₁ / t₃) ^ 4 + (u₁ / t₃) * (u₁ / t₃ + 1) +
                α * ((u₁ / t₃) * (u₁ / t₃ + 1)) ^ 2) * t₃ ^ 4
              = (b * ((u₁ / t₃) * t₃) ^ 4 + (u₁ / t₃) * t₃ * ((u₁ / t₃ + 1) * t₃) * t₃ ^ 2) +
                α * ((u₁ / t₃) * t₃ * ((u₁ / t₃ + 1) * t₃)) ^ 2 := by ring
            _ = 0 := CharTwo.add_eq_zero.2 this
        have heq : (α * ((u₁ / t₃) ^ 4 + (u₁ / t₃) ^ 2) + ((u₁ / t₃) ^ 2 + u₁ / t₃)) * t₃ ^ 4 +
            b * (u₁ / t₃) ^ 4 * t₃ ^ 4 =
            (b * (u₁ / t₃) ^ 4 + (u₁ / t₃) * (u₁ / t₃ + 1) +
              α * ((u₁ / t₃) * (u₁ / t₃ + 1)) ^ 2) * t₃ ^ 4 := by
          rw [mul_pow, add_sq, one_pow]; ring_nf; simp [h2]
        rw [heq, h0]
      · simp only [↓reduceIte] at he
        simp only [u, ↓reduceIte]
        rw [hu1', hu2'] at he
        have hsub : u₁ / t₃ = u₂ / t₃ + 1 := by
          calc u₁ / t₃ = (u₁ / t₃ + u₂ / t₃) + u₂ / t₃ := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = 1 + u₂ / t₃ := by rw [h12]
            _ = u₂ / t₃ + 1 := add_comm _ _
        rw [hsub] at he
        apply CharTwo.add_eq_zero.1
        have h0 : (b * ((u₂ / t₃) ^ 4 + 1) + (u₂ / t₃ + 1) * (u₂ / t₃) +
            b + α * ((u₂ / t₃ + 1) * (u₂ / t₃)) ^ 2) * t₃ ^ 4 = 0 := by
          have : b * ((u₂ / t₃ + 1) * t₃) ^ 4 + (u₂ / t₃ + 1) * t₃ * ((u₂ / t₃) * t₃) * t₃ ^ 2 =
              b * t₃ ^ 4 + α * ((u₂ / t₃ + 1) * t₃ * ((u₂ / t₃) * t₃)) ^ 2 := he
          calc (b * ((u₂ / t₃) ^ 4 + 1) + (u₂ / t₃ + 1) * (u₂ / t₃) +
                b + α * ((u₂ / t₃ + 1) * (u₂ / t₃)) ^ 2) * t₃ ^ 4
              = (b * ((u₂ / t₃ + 1) * t₃) ^ 4 + (u₂ / t₃ + 1) * t₃ * ((u₂ / t₃) * t₃) * t₃ ^ 2) +
                (b * t₃ ^ 4 + α * ((u₂ / t₃ + 1) * t₃ * ((u₂ / t₃) * t₃)) ^ 2) := by
                  rw [mul_pow (u₂ / t₃ + 1) t₃ 4, h4p (u₂ / t₃)]; ring
            _ = 0 := CharTwo.add_eq_zero.2 this
        have heq : (α * ((u₂ / t₃) ^ 4 + (u₂ / t₃) ^ 2) + ((u₂ / t₃) ^ 2 + u₂ / t₃)) * t₃ ^ 4 +
            b * (u₂ / t₃) ^ 4 * t₃ ^ 4 =
            (b * ((u₂ / t₃) ^ 4 + 1) + (u₂ / t₃ + 1) * (u₂ / t₃) +
              b + α * ((u₂ / t₃ + 1) * (u₂ / t₃)) ^ 2) * t₃ ^ 4 := by
          rw [mul_pow, add_sq, one_pow]; ring_nf; simp only [h2, mul_zero, add_zero]
        rw [heq, h0]
    let w := u⁻¹
    let y := (w + (α + 1)) / (α + 1)
    apply hcub y
    have hwcub : w ^ 3 + (α + 1) * w ^ 2 = α + b := by
      have huw : w * u = 1 := inv_mul_cancel₀ hu0
      apply mul_right_cancel₀ (pow_ne_zero 4 hu0)
      calc (w ^ 3 + (α + 1) * w ^ 2) * u ^ 4
          = (w * u) ^ 3 * u + (α + 1) * (w * u) ^ 2 * u ^ 2 := by ring
        _ = u + (α + 1) * u ^ 2 := by rw [huw]; ring
        _ = α * u ^ 4 + (α * (u ^ 4 + u ^ 2) + (u ^ 2 + u)) := by
              ring_nf; simp only [h2, mul_zero, add_zero]
        _ = α * u ^ 4 + b * u ^ 4 := by rw [hcore]
        _ = (α + b) * u ^ 4 := by ring
    dsimp [y]
    field_simp [hαp1]
    have h3 : (w + (α + 1)) * ((w + (α + 1)) ^ 2 + (α + 1) ^ 2) = w ^ 3 + (α + 1) * w ^ 2 := by
      have h3F : (3 : F) = 1 := by rw [show (3 : F) = 2 + 1 by norm_num, h2, zero_add]
      have h4F : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, h2, zero_mul]
      rw [add_sq w (α + 1), add_assoc, CharTwo.add_self_eq_zero, add_zero]
      ring_nf; simp [h2, h3F, h4F]
    rw [h3, hwcub]
  -- Dispatch on `(c₁, c₂)`.
  cases c₁ <;> cases c₂
  · exact hsame c₃ (by
      cases c₃ <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hc2 ⊢
      · exact hc2
      · calc b * t₃ ^ 4 + t₁ * t₂ * t₃ ^ 2
            = b * t₃ ^ 4 + (b * t₃ ^ 4 + α * (t₁ * t₂) ^ 2) := by rw [hc2]
          _ = α * (t₁ * t₂) ^ 2 + (b * t₃ ^ 4 + b * t₃ ^ 4) := by ring
          _ = α * (t₁ * t₂) ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero])
  · exact hdiff t₂ t₁ ht2 ht1 (by rw [add_comm]; exact hsum) (by
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hc2
      rw [mul_comm t₂ t₁]; exact hc2)
  · exact hdiff t₁ t₂ ht1 ht2 hsum (by
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc2; exact hc2)
  · have ht4 : t₁ ^ 4 + t₂ ^ 4 = t₃ ^ 4 := by
      rw [← hsum]
      simpa using (add_pow_two_pow 2 t₁ t₂).symm
    exact hsame (!c₃) (by
      simp only [↓reduceIte] at hc2
      have hb4 : b * t₁ ^ 4 + b * t₂ ^ 4 = b * t₃ ^ 4 := by rw [← mul_add, ht4]
      cases c₃ <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        zero_add] at hc2 ⊢
      · rwa [hb4] at hc2
      · rw [hb4] at hc2
        exact add_left_cancel hc2)

/-- **Main theorem in `WittEight F`:** under the trace and cubic non-value hypotheses,
`threeOrbitZeroFinset b α` is a Babai–Sós Sidon set of size `3 * |F| - 2`. -/
theorem isBabaiSosSidon_threeOrbitZeroFinset {F : Type*} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] {d : ℕ} (hcard : Fintype.card F = 2 ^ d)
    {α b : F} (hα1 : α ≠ 1) (htrα : tr2 d α = 1) (htrb : tr2 d b = 0)
    (htrαinv : tr2 d α⁻¹ = 1) (htrαb : tr2 d (α * b) = 1)
    (hcub : ∀ y : F, y ^ 3 + y ≠ (α + b) / (α + 1) ^ 3) :
    (threeOrbitZeroFinset b α).IsBabaiSosSidon := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hα0 : α ≠ 0 := by intro h; rw [h, tr2_zero] at htrα; exact one_ne_zero htrα.symm
  have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero, tr2_zero] at htrαb; exact one_ne_zero htrαb.symm
  have hαb : α ≠ b := fun h => one_ne_zero (htrα.symm.trans (h ▸ htrb))
  have h4eq : ∀ x y : F, x ^ 4 = y ^ 4 → x = y := fun x y hxy =>
    frobenius_inj F 2 (frobenius_inj F 2 (by
      change (x ^ 2) ^ 2 = (y ^ 2) ^ 2; rwa [← pow_mul, ← pow_mul]))
  have h2eq : ∀ x y : F, x ^ 2 = y ^ 2 → x = y := fun x y hxy => frobenius_inj F 2 hxy
  -- Helper: `unit` pair cannot share `c0` with `twoR` pair (`α ∈ {0, b}`).
  have hno_alpha_eq_b : ∀ (t : F) (ht : t ≠ 0) (c₁ c₂ : Bool),
      (if c₁ then b * t ^ 4 else 0) + (if c₂ then b * t ^ 4 else 0) = α * t ^ 4 → False :=
    fun t ht c₁ c₂ h => by
      have : α = (if c₁ then b else 0) + (if c₂ then b else 0) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 ht)
        cases c₁ <;> cases c₂ <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add] at h ⊢ <;>
          linear_combination -h
      cases c₁ <;> cases c₂ <;> simp [CharTwo.add_self_eq_zero] at this
      · exact hα0 this
      · exact hαb this
      · exact hαb this
      · exact hα0 this
  -- Helper: `c1` of two units equal, `c0` equal gives `c₁ = c₂`.
  have hbool_eq : ∀ (t : F) (ht : t ≠ 0) (c₁ c₂ : Bool),
      (if c₁ then b * t ^ 4 else 0) = (if c₂ then b * t ^ 4 else 0) → c₁ = c₂ :=
    fun t ht c₁ c₂ h => by
      cases c₁ <;> cases c₂
      · rfl
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact mul_ne_zero hb0 (pow_ne_zero 4 ht) h.symm
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact mul_ne_zero hb0 (pow_ne_zero 4 ht) h
      · rfl
  -- Helper: `unit t₁ + unit t₂ = twoR s₁ + twoR s₂` is impossible by trace.
  have hno_uu_tt : ∀ (t₁ t₂ : F) (ht1 : t₁ ≠ 0) (ht2 : t₂ ≠ 0) (c₁ c₂ : Bool)
      (s₁ s₂ : F),
      t₁ + t₂ = 0 →
      t₁ * t₂ = s₁ + s₂ →
      ((if c₁ then b * t₁ ^ 4 else 0) + (if c₂ then b * t₂ ^ 4 else 0)) + t₁ * t₂ * 0 ^ 2 =
        (α * s₁ ^ 2 + α * s₂ ^ 2) + s₁ * s₂ → False := by
    intro t₁ t₂ ht1 ht2 c₁ c₂ s₁ s₂ hc0 hc1 hc2
    have ht : t₁ = t₂ := CharTwo.add_eq_zero.1 hc0
    subst ht
    have ht2_eq : t₁ ^ 2 = s₁ + s₂ := by simpa [sq] using hc1
    have htr : tr2 d (α + (if c₁ then b else 0) + (if c₂ then b else 0)) = 0 := by
      have hs2' : s₂ = s₁ + t₁ ^ 2 := by
        calc s₂ = (s₁ + s₂) + s₁ := by rw [add_comm s₁ s₂, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = t₁ ^ 2 + s₁ := by rw [← ht2_eq]
          _ = s₁ + t₁ ^ 2 := add_comm _ _
      have hsq : α * s₁ ^ 2 + α * s₂ ^ 2 = α * t₁ ^ 4 := by
        rw [hs2', add_sq]; ring_nf; simp [h2]
      have hprod : s₁ * s₂ = s₁ ^ 2 + s₁ * t₁ ^ 2 := by rw [hs2']; ring
      have hc2' : (if c₁ then b * t₁ ^ 4 else 0) + (if c₂ then b * t₁ ^ 4 else 0) =
          α * t₁ ^ 4 + s₁ ^ 2 + s₁ * t₁ ^ 2 := by
        simpa [hsq, hprod, add_assoc] using hc2
      have hx : (s₁ / t₁ ^ 2) ^ 2 + s₁ / t₁ ^ 2 =
          α + (if c₁ then b else 0) + (if c₂ then b else 0) := by
        have ht4 : t₁ ^ 4 ≠ 0 := pow_ne_zero 4 ht1
        apply mul_right_cancel₀ ht4
        have hLHS : ((s₁ / t₁ ^ 2) ^ 2 + s₁ / t₁ ^ 2) * t₁ ^ 4 = s₁ ^ 2 + s₁ * t₁ ^ 2 := by
          field_simp [pow_ne_zero 2 ht1]
        have hRHS : (α + (if c₁ then b else 0) + (if c₂ then b else 0)) * t₁ ^ 4 =
            α * t₁ ^ 4 + (if c₁ then b * t₁ ^ 4 else 0) + (if c₂ then b * t₁ ^ 4 else 0) := by
          cases c₁ <;> cases c₂ <;> simp <;> ring
        rw [hLHS, hRHS, add_assoc (α * t₁ ^ 4), hc2']
        calc s₁ ^ 2 + s₁ * t₁ ^ 2
            = (α * t₁ ^ 4 + α * t₁ ^ 4) + (s₁ ^ 2 + s₁ * t₁ ^ 2) := by
                rw [CharTwo.add_self_eq_zero, zero_add]
          _ = α * t₁ ^ 4 + (α * t₁ ^ 4 + s₁ ^ 2 + s₁ * t₁ ^ 2) := by ring
      rw [← hx]; exact tr2_artinSchreier hcard (s₁ / t₁ ^ 2)
    rw [tr2_add, tr2_add, htrα] at htr
    cases c₁ <;> cases c₂ <;> simp [htrb, tr2_zero] at htr
  -- Helper: `unit t₁ + unit t₂ = unit t₃ + unit t₄`.
  have huu_uu : ∀ (t₁ t₂ t₃ t₄ : F) (ht1 : t₁ ≠ 0) (ht2 : t₂ ≠ 0) (ht3 : t₃ ≠ 0) (ht4 : t₄ ≠ 0)
      (c₁ c₂ c₃ c₄ : Bool),
      let p₁ : SidonTwoOrbits.WittEight F := ⟨t₁, 0, if c₁ then b * t₁ ^ 4 else 0⟩
      let p₂ : SidonTwoOrbits.WittEight F := ⟨t₂, 0, if c₂ then b * t₂ ^ 4 else 0⟩
      let p₃ : SidonTwoOrbits.WittEight F := ⟨t₃, 0, if c₃ then b * t₃ ^ 4 else 0⟩
      let p₄ : SidonTwoOrbits.WittEight F := ⟨t₄, 0, if c₄ then b * t₄ ^ 4 else 0⟩
      p₁ + p₂ = p₃ + p₄ →
      (p₁ = p₃ ∧ p₂ = p₄) ∨ (p₁ = p₄ ∧ p₂ = p₃) ∨ (p₁ = p₂ ∧ p₃ = p₄) := by
    intro t₁ t₂ t₃ t₄ ht1 ht2 ht3 ht4 c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ heq
    have hc0 : t₁ + t₂ = t₃ + t₄ := by simpa [p₁, p₂, p₃, p₄] using congrArg SidonTwoOrbits.WittEight.c0 heq
    have hc1 : t₁ * t₂ = t₃ * t₄ := by simpa [p₁, p₂, p₃, p₄] using congrArg SidonTwoOrbits.WittEight.c1 heq
    have hc2 : ((if c₁ then b * t₁ ^ 4 else 0) + (if c₂ then b * t₂ ^ 4 else 0)) +
        t₁ * t₂ * (t₁ + t₂) ^ 2 =
        ((if c₃ then b * t₃ ^ 4 else 0) + (if c₄ then b * t₄ ^ 4 else 0)) +
        t₃ * t₄ * (t₃ + t₄) ^ 2 := by
      simpa [p₁, p₂, p₃, p₄] using congrArg SidonTwoOrbits.WittEight.c2 heq
    have hpair : (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃) := by
      have hfac : (t₁ - t₃) * (t₁ - t₄) = 0 := by linear_combination t₁ * hc0 - hc1
      rcases mul_eq_zero.1 hfac with h | h
      · exact .inl ⟨sub_eq_zero.1 h, add_left_cancel (sub_eq_zero.1 h ▸ hc0)⟩
      · exact .inr ⟨sub_eq_zero.1 h, add_left_cancel (by rw [sub_eq_zero.1 h, add_comm t₃] at hc0; exact hc0)⟩
    have h2eq' : (if c₁ then t₁ ^ 4 else 0) + (if c₂ then t₂ ^ 4 else 0) =
        (if c₃ then t₃ ^ 4 else 0) + (if c₄ then t₄ ^ 4 else 0) := by
      apply mul_left_cancel₀ hb0
      have hcb : ∀ (c : Bool) (t : F), b * (if c then t ^ 4 else 0) = if c then b * t ^ 4 else 0 :=
        fun c t => by cases c <;> simp
      rw [mul_add, mul_add, hcb, hcb, hcb, hcb]
      rw [hc0, hc1] at hc2; linear_combination hc2
    have hbool : ∀ (x y : F) (b₁ b₂ b₃ b₄ : Bool),
        (if b₁ then x else 0) + (if b₂ then y else 0) =
          (if b₃ then x else 0) + (if b₄ then y else 0) →
        ((if b₁ then x else 0) = (if b₃ then x else 0) ∧
          (if b₂ then y else 0) = (if b₄ then y else 0)) ∨
        (x = y ∧ (if b₁ then x else 0) = (if b₄ then y else 0) ∧
          (if b₂ then y else 0) = (if b₃ then x else 0)) ∨
        (x = y ∧ (if b₁ then x else 0) = (if b₂ then y else 0) ∧
          (if b₃ then x else 0) = (if b₄ then y else 0)) := by
      intro x y b₁ b₂ b₃ b₄ hh
      cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
        simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add] at hh
      · exact .inl ⟨by simp, by simp⟩
      · exact .inl ⟨by simp, by simpa using hh⟩
      · exact .inl ⟨by simpa using hh, by simp⟩
      · exact .inr (.inr ⟨CharTwo.add_eq_zero.1 hh.symm, by simp,
          by simp [CharTwo.add_eq_zero.1 hh.symm]⟩)
      · exact .inl ⟨by simp, by simpa using hh⟩
      · exact .inl ⟨by simp, by simp⟩
      · exact .inr (.inl ⟨hh.symm, by simp, by simpa using hh⟩)
      · exact .inl ⟨by simp; linear_combination hh, by simp⟩
      · exact .inl ⟨by simpa using hh, by simp⟩
      · exact .inr (.inl ⟨hh, by simpa using hh, by simp⟩)
      · exact .inl ⟨by simp, by simp⟩
      · exact .inl ⟨by simp, by simp; linear_combination hh⟩
      · exact .inr (.inr ⟨CharTwo.add_eq_zero.1 hh,
          by simp [CharTwo.add_eq_zero.1 hh], by simp⟩)
      · exact .inl ⟨by simp; linear_combination hh, by simp⟩
      · exact .inl ⟨by simp, by simp; linear_combination hh⟩
      · exact .inl ⟨by simp, by simp⟩
    have hmk : ∀ (t : F) (ht : t ≠ 0) (c c' : Bool),
        (if c then t ^ 4 else 0) = (if c' then t ^ 4 else 0) →
        (⟨t, 0, if c then b * t ^ 4 else 0⟩ : SidonTwoOrbits.WittEight F) =
          ⟨t, 0, if c' then b * t ^ 4 else 0⟩ :=
      fun t ht c c' h => by
        cases c <;> cases c'
        · rfl
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact pow_ne_zero 4 ht h.symm
        · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact pow_ne_zero 4 ht h
        · rfl
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hbool (t₁ ^ 4) (t₂ ^ 4) c₁ c₂ c₃ c₄ h2eq' with ⟨e1, e2⟩ | ⟨heq4, e1, e2⟩ | ⟨heq4, e1, e2⟩
      · exact .inl ⟨hmk t₁ ht1 c₁ c₃ e1, hmk t₂ ht2 c₂ c₄ e2⟩
      · obtain rfl := h4eq t₁ t₂ heq4
        exact .inr (.inl ⟨hmk t₁ ht1 c₁ c₄ e1, hmk t₁ ht1 c₂ c₃ e2⟩)
      · obtain rfl := h4eq t₁ t₂ heq4
        exact .inr (.inr ⟨hmk t₁ ht1 c₁ c₂ e1, hmk t₁ ht1 c₃ c₄ e2⟩)
    · rw [add_comm (if c₃ then t₂ ^ 4 else 0) (if c₄ then t₁ ^ 4 else 0)] at h2eq'
      rcases hbool (t₁ ^ 4) (t₂ ^ 4) c₁ c₂ c₄ c₃ h2eq' with ⟨e1, e2⟩ | ⟨heq4, e1, e2⟩ | ⟨heq4, e1, e2⟩
      · exact .inr (.inl ⟨hmk t₁ ht1 c₁ c₄ e1, hmk t₂ ht2 c₂ c₃ e2⟩)
      · obtain rfl := h4eq t₁ t₂ heq4
        exact .inl ⟨hmk t₁ ht1 c₁ c₃ e1, hmk t₁ ht1 c₂ c₄ e2⟩
      · obtain rfl := h4eq t₁ t₂ heq4
        exact .inr (.inr ⟨hmk t₁ ht1 c₁ c₂ e1, hmk t₁ ht1 c₃ c₄ e2.symm⟩)
  -- Helper that handles ordered pairs `(x₁, x₂)` where `x₁ ≤ x₂` in `{zero < unit < twoR}`.
  let ord : Piece F → Nat
    | .zero => 0 | .unit _ _ _ => 1 | .twoR _ _ => 2
  have hcheck_ord : ∀ x₁ x₂ x₃ x₄ : Piece F, ord x₁ ≤ ord x₂ → ord x₃ ≤ ord x₄ →
      evalPiece b α x₁ + evalPiece b α x₂ = evalPiece b α x₃ + evalPiece b α x₄ →
      (evalPiece b α x₁ = evalPiece b α x₃ ∧ evalPiece b α x₂ = evalPiece b α x₄) ∨
      (evalPiece b α x₁ = evalPiece b α x₄ ∧ evalPiece b α x₂ = evalPiece b α x₃) ∨
      (evalPiece b α x₁ = evalPiece b α x₂ ∧ evalPiece b α x₃ = evalPiece b α x₄) := by
    intro x₁ x₂ x₃ x₄ h12 h34 heq
    have hc0 := congrArg SidonTwoOrbits.WittEight.c0 heq
    have hc1 := congrArg SidonTwoOrbits.WittEight.c1 heq
    have hc2 := congrArg SidonTwoOrbits.WittEight.c2 heq
    have hswap : ∀ {p₁ p₂ p₃ p₄ : SidonTwoOrbits.WittEight F},
        ((p₃ = p₁ ∧ p₄ = p₂) ∨ (p₃ = p₂ ∧ p₄ = p₁) ∨ (p₃ = p₄ ∧ p₁ = p₂)) →
        ((p₁ = p₃ ∧ p₂ = p₄) ∨ (p₁ = p₄ ∧ p₂ = p₃) ∨ (p₁ = p₂ ∧ p₃ = p₄)) := by
      rintro _ _ _ _ (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact .inl ⟨h1.symm, h2.symm⟩
      · exact .inr (.inl ⟨h2.symm, h1.symm⟩)
      · exact .inr (.inr ⟨h2, h1⟩)
    -- Reduce the 6 ordered pairs `(x₁, x₂)` against the 6 ordered pairs `(x₃, x₄)` (36 total, 15 invalid by `ord`).
    -- Actually, just prove `ord x₁ ≤ ord x₂ ∧ ord x₃ ≤ ord x₄` by checking `x₁, x₂` against `x₃, x₄`:
    cases x₁ <;> cases x₂ <;>
      first
      | (simp only [ord] at h12; omega)
      | (cases x₃ <;> cases x₄ <;>
          first
          | (simp only [ord] at h34; omega)
          | simp only [evalPiece, SidonTwoOrbits.WittEight.add_c0, SidonTwoOrbits.WittEight.add_c1,
              SidonTwoOrbits.WittEight.add_c2, SidonTwoOrbits.WittEight.zero_c0,
              SidonTwoOrbits.WittEight.zero_c1, SidonTwoOrbits.WittEight.zero_c2,
              add_zero, zero_add, mul_zero, zero_mul] at hc0 hc1 hc2)
    -- 1. (0, 0) vs all 6
    · exact .inl ⟨rfl, rfl⟩
    · rename_i t ht c; exact absurd hc0.symm ht
    · rename_i s hs; exact absurd hc1.symm hs
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂
      have ht : t₁ = t₂ := CharTwo.add_eq_zero.1 hc0.symm
      subst ht; exact absurd (sq_eq_zero_iff.1 (by simpa [sq] using hc1.symm)) ht1
    · rename_i t ht c s hs; exact absurd hc0.symm ht
    · rename_i s₁ hs1 s₂ hs2
      have hs : s₁ = s₂ := CharTwo.add_eq_zero.1 hc1.symm
      subst hs
      exact absurd (sq_eq_zero_iff.1 (by
        have : α * s₁ ^ 2 + α * s₁ ^ 2 + s₁ * s₁ = 0 := by simpa using hc2.symm
        rw [CharTwo.add_self_eq_zero, zero_add, ← sq] at this; exact this)) hs1
    -- 2. (0, unit) vs all 6
    · rename_i t ht c; exact absurd hc0 ht
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂
      subst hc0
      obtain rfl := hbool_eq t₁ ht1 c₁ c₂ hc2
      exact .inl ⟨rfl, rfl⟩
    · rename_i t ht c s hs; exact absurd hc0 ht
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂ t₃ ht3 c₃
      exact absurd (mul_eq_zero.1 hc1.symm) (not_or.2 ⟨ht2, ht3⟩)
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂ s hs
      subst hc0; subst hc1
      exact absurd rfl hs
    · rename_i t ht c s₁ hs1 s₂ hs2; exact absurd hc0 ht
    -- 3. (0, twoR) vs all 6
    · rename_i s hs; exact absurd hc1 hs
    · rename_i s hs t ht c; exact absurd hc0.symm ht
    · rename_i s₁ hs1 s₂ hs2; subst hc1; exact .inl ⟨rfl, rfl⟩
    · rename_i s hs t₁ ht1 c₁ t₂ ht2 c₂
      have ht : t₁ = t₂ := CharTwo.add_eq_zero.1 hc0.symm
      subst ht; subst hc1
      exact absurd (hno_alpha_eq_b t₁ ht1 c₁ c₂ (by
        have h' : α * t₁ ^ 4 = (if c₁ then b * t₁ ^ 4 else 0) + (if c₂ then b * t₁ ^ 4 else 0) := by
          simpa [sq, pow_succ, mul_assoc, CharTwo.add_self_eq_zero] using hc2
        exact h'.symm)) id
    · rename_i s₁ hs1 t ht c s₂ hs2; exact absurd hc0.symm ht
    · rename_i s₁ hs1 s₂ hs2 s₃ hs3
      have hsq : α * s₁ ^ 2 = α * s₂ ^ 2 + α * s₃ ^ 2 := by
        rw [hc1, add_sq]; ring_nf; simp [h2]
      have hm : s₂ * s₃ = 0 := by
        rw [hsq] at hc2
        have h' := congrArg (· + (α * s₂ ^ 2 + α * s₃ ^ 2)) hc2
        calc s₂ * s₃
            = (α * s₂ ^ 2 + α * s₃ ^ 2 + s₂ * s₃) + (α * s₂ ^ 2 + α * s₃ ^ 2) := by
                rw [add_comm (α * s₂ ^ 2 + α * s₃ ^ 2) (s₂ * s₃), add_assoc,
                  CharTwo.add_self_eq_zero, add_zero]
          _ = (α * s₂ ^ 2 + α * s₃ ^ 2) + (α * s₂ ^ 2 + α * s₃ ^ 2) := h'.symm
          _ = 0 := CharTwo.add_self_eq_zero _
      exact absurd (mul_eq_zero.1 hm) (not_or.2 ⟨hs2, hs3⟩)
    -- 4. (unit, unit) vs all 6
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂
      have ht : t₁ = t₂ := CharTwo.add_eq_zero.1 hc0
      subst ht; exact absurd (sq_eq_zero_iff.1 (by simpa [sq] using hc1)) ht1
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂ t₃ ht3 c₃
      exact absurd (mul_eq_zero.1 hc1) (not_or.2 ⟨ht1, ht2⟩)
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂ s hs
      have ht : t₁ = t₂ := CharTwo.add_eq_zero.1 hc0
      subst ht; subst hc1
      exact absurd (hno_alpha_eq_b t₁ ht1 c₁ c₂ (by
        simpa [sq, pow_succ, mul_assoc, CharTwo.add_self_eq_zero] using hc2)) id
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂ t₃ ht3 c₃ t₄ ht4 c₄
      exact huu_uu t₁ t₂ t₃ t₄ ht1 ht2 ht3 ht4 c₁ c₂ c₃ c₄ heq
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂ t₃ ht3 c₃ s hs
      subst hc1; rw [hc0] at hc2
      exact absurd (no_unit_twoR_eq_unit_unit hcard hα1 htrαinv htrαb hcub
        ht1 ht2 ht3 c₁ c₂ c₃ hc0 (by simpa [mul_pow] using hc2)) id
    · rename_i t₁ ht1 c₁ t₂ ht2 c₂ s₁ hs1 s₂ hs2
      rw [hc0] at hc2
      exact absurd (hno_uu_tt t₁ t₂ ht1 ht2 c₁ c₂ s₁ s₂ hc0 hc1 hc2) id
    -- 5. (unit, twoR) vs all 6
    · rename_i t ht c s hs; exact absurd hc0 ht
    · rename_i t₁ ht1 c₁ s hs t₂ ht2 c₂
      subst hc0; subst hc1
      exact absurd rfl hs
    · rename_i t ht c s₁ hs1 s₂ hs2; exact absurd hc0 ht
    · rename_i t₁ ht1 c₁ s hs t₂ ht2 c₂ t₃ ht3 c₃
      subst hc1; rw [hc0.symm] at hc2
      exact absurd (no_unit_twoR_eq_unit_unit hcard hα1 htrαinv htrαb hcub
        ht2 ht3 ht1 c₂ c₃ c₁ hc0.symm (by simpa [mul_pow] using hc2.symm)) id
    · rename_i t₁ ht1 c₁ s₁ hs1 t₂ ht2 c₂ s₂ hs2
      subst hc0; subst hc1
      obtain rfl := hbool_eq t₁ ht1 c₁ c₂ (add_right_cancel hc2)
      exact .inl ⟨rfl, rfl⟩
    · rename_i t ht c s₁ hs1 s₂ hs2 s₃ hs3; exact absurd hc0 ht
    -- 6. (twoR, twoR) vs all 6
    · rename_i s₁ hs1 s₂ hs2
      have hs : s₁ = s₂ := CharTwo.add_eq_zero.1 hc1
      subst hs
      exact absurd (sq_eq_zero_iff.1 (by
        have : α * s₁ ^ 2 + α * s₁ ^ 2 + s₁ * s₁ = 0 := by simpa using hc2
        rw [CharTwo.add_self_eq_zero, zero_add, ← sq] at this; exact this)) hs1
    · rename_i s₁ hs1 s₂ hs2 t ht c; exact absurd hc0.symm ht
    · rename_i s₁ hs1 s₂ hs2 s₃ hs3
      have hsq : α * s₃ ^ 2 = α * s₁ ^ 2 + α * s₂ ^ 2 := by
        rw [← hc1, add_sq]; ring_nf; simp [h2]
      have hm : s₁ * s₂ = 0 := by
        rw [hsq] at hc2
        calc s₁ * s₂
            = (α * s₁ ^ 2 + α * s₂ ^ 2 + s₁ * s₂) + (α * s₁ ^ 2 + α * s₂ ^ 2) := by
                rw [add_comm (α * s₁ ^ 2 + α * s₂ ^ 2) (s₁ * s₂), add_assoc,
                  CharTwo.add_self_eq_zero, add_zero]
          _ = (α * s₁ ^ 2 + α * s₂ ^ 2) + (α * s₁ ^ 2 + α * s₂ ^ 2) := by rw [hc2]
          _ = 0 := CharTwo.add_self_eq_zero _
      exact absurd (mul_eq_zero.1 hm) (not_or.2 ⟨hs1, hs2⟩)
    · rename_i s₁ hs1 s₂ hs2 t₁ ht1 c₁ t₂ ht2 c₂
      rw [hc0.symm] at hc2
      exact absurd (hno_uu_tt t₁ t₂ ht1 ht2 c₁ c₂ s₁ s₂ hc0.symm hc1.symm hc2.symm) id
    · rename_i s₁ hs1 s₂ hs2 t ht c s₃ hs3; exact absurd hc0.symm ht
    · rename_i s₁ hs1 s₂ hs2 s₃ hs3 s₄ hs4
      have hprod : s₁ * s₂ = s₃ * s₄ := by
        have hsq : α * s₁ ^ 2 + α * s₂ ^ 2 = α * s₃ ^ 2 + α * s₄ ^ 2 := by
          have hs12 : α * s₁ ^ 2 + α * s₂ ^ 2 = α * (s₁ + s₂) ^ 2 := by
            rw [add_sq]; ring_nf; simp [h2]
          have hs34 : α * s₃ ^ 2 + α * s₄ ^ 2 = α * (s₃ + s₄) ^ 2 := by
            rw [add_sq]; ring_nf; simp [h2]
          rw [hs12, hs34, hc1]
        rw [hsq] at hc2
        exact add_left_cancel hc2
      have hfac : (s₁ - s₃) * (s₁ - s₄) = 0 := by linear_combination s₁ * hc1 - hprod
      rcases mul_eq_zero.1 hfac with h | h
      · have e1 : s₁ = s₃ := sub_eq_zero.1 h
        have e2 : s₂ = s₄ := add_left_cancel (e1 ▸ hc1)
        exact .inl ⟨by subst e1; rfl, by subst e2; rfl⟩
      · have e1 : s₁ = s₄ := sub_eq_zero.1 h
        have e2 : s₂ = s₃ := add_left_cancel (by rw [e1, add_comm s₃] at hc1; exact hc1)
        exact .inr (.inl ⟨by subst e1; rfl, by subst e2; rfl⟩)
  -- Remove unused `sumTag` / `hsum_c0_zero` by dispatching directly on `ord`.
  intro p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ heq
  obtain ⟨x₁, rfl⟩ := mem_threeOrbitZeroFinset_iff.1 hp₁
  obtain ⟨x₂, rfl⟩ := mem_threeOrbitZeroFinset_iff.1 hp₂
  obtain ⟨x₃, rfl⟩ := mem_threeOrbitZeroFinset_iff.1 hp₃
  obtain ⟨x₄, rfl⟩ := mem_threeOrbitZeroFinset_iff.1 hp₄
  rcases le_total (ord x₁) (ord x₂) with h12 | h12 <;>
    rcases le_total (ord x₃) (ord x₄) with h34 | h34
  · exact hcheck_ord x₁ x₂ x₃ x₄ h12 h34 heq
  · rcases hcheck_ord x₁ x₂ x₄ x₃ h12 h34 (by rwa [add_comm (evalPiece b α x₄)]) with
      ⟨a, b'⟩ | ⟨a, b'⟩ | ⟨a, b'⟩
    · exact .inr (.inl ⟨a, b'⟩)
    · exact .inl ⟨a, b'⟩
    · exact .inr (.inr ⟨a, b'.symm⟩)
  · rcases hcheck_ord x₂ x₁ x₃ x₄ h12 h34 (by rwa [add_comm (evalPiece b α x₂)]) with
      ⟨a, b'⟩ | ⟨a, b'⟩ | ⟨a, b'⟩
    · exact .inr (.inl ⟨b', a⟩)
    · exact .inl ⟨b', a⟩
    · exact .inr (.inr ⟨a.symm, b'⟩)
  · rcases hcheck_ord x₂ x₁ x₄ x₃ h12 h34
      (by rwa [add_comm (evalPiece b α x₂), add_comm (evalPiece b α x₄)]) with
      ⟨a, b'⟩ | ⟨a, b'⟩ | ⟨a, b'⟩
    · exact .inl ⟨b', a⟩
    · exact .inr (.inl ⟨b', a⟩)
    · exact .inr (.inr ⟨a.symm, b'.symm⟩)

/-- **Universal three-orbit + `{0}` theorem in `(ℤ / 8) ^ d` for all `d ≥ 8`:**
for every `d ≥ 8` (even or odd), `(ℤ / 8) ^ d` contains a Babai–Sós Sidon set of size
`3 * 2 ^ d - 2 = 3 * (2 ^ d - 1) + 1` (beating `SidonTwoOrbits`'s `2 * 2 ^ d - 1` for all `d`
and `SidonThreeOrbits`'s `3 * (2 ^ d - 1)` by `+1` while removing the odd-`d` restriction). -/
theorem exists_isBabaiSosSidon_pi_zmod_eight_three_orbits_of_eight_le (d : ℕ) (hd : 8 ≤ d) :
    ∃ S : Finset (Fin d → ZMod 8), S.IsBabaiSosSidon ∧ #S = 3 * 2 ^ d - 2 := by
  classical
  let F := GaloisField 2 d
  have := Fintype.ofFinite F
  have hrank : Module.finrank (ZMod 2) F = d := GaloisField.finrank 2 (by omega)
  have hcard : Fintype.card F = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d (by omega)]
  obtain ⟨α, b, hα1, htrα, htrb, htrαinv, htrαb, hcub⟩ :=
    exists_params_of_eight_le (F := F) hd hcard
  have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero, tr2_zero] at htrαb; exact one_ne_zero htrαb.symm
  let e := (SidonTwoOrbits.WittEight.addEquivPiZModEight hrank).symm
  refine ⟨(threeOrbitZeroFinset b α).image e,
    (isBabaiSosSidon_threeOrbitZeroFinset hcard hα1 htrα htrb htrαinv htrαb
      hcub).image_of_injective e.toAddMonoidHom e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, card_threeOrbitZeroFinset hb0, hcard]

end SidonThreeOrbitsAll
