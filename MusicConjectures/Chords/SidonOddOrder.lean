module

public import KnownResults.Combinatorics.Additive.SidonBox
public import KnownResultsPaperLib.Combinatorics.Additive.SidonElementary
public import MusicConjectures.Chords.SidonInterval
public import MusicConjectures.Chords.SidonPairing
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-!
# Sidon sets above the cube root in groups of odd order

In a product of note clocks `ZMod m₁ × ⋯ × ZMod m_k`, the box of
`KnownResults/Combinatorics/Additive/SidonBox.lean` gives a Sidon set `S`, in the sense of Babai
and Sós, with `⌈m₁ / 2⌉ ⋯ ⌈m_k / 2⌉ ≤ 4 |S| ^ 2`. For an odd `m ≥ 5`, `⌈m / 2⌉ ^ 25 ≥ m ^ 17`, so
`n ^ 17 ≤ 4 ^ 25 |S| ^ 50` for the order `n`: at least `n ^ 0.34 / 2` elements, above the cube root
of `n`, whatever the number of factors.

The factors `ZMod 3` are below the cube root in the box (`⌈3 / 2⌉ = 2 < 3 ^ (2 / 3)`). They are
first merged with factors `ZMod 5` and `ZMod 7` (`ZMod 15` and `ZMod 21` carry intervals of 8 and
11 whole numbers, `MusicConjectures/Chords/SidonInterval.lean`). If factors `ZMod 3` remain, the
group is `(ZMod 3) ^ a × K` with an interval of length `N` in `K`, where `|K| ^ 8 ≤ N ^ 11`, and one
of three sets is large enough:

* when `N ^ 3 ≤ 3 ^ a`: the Sidon set of `(ZMod 3) ^ a` alone, of at least `√(3 ^ a / 3)` elements;
* when `9 ^ a < N ^ 3`: the interval in every factor, of length `2 ^ a * N`;
* otherwise: a Sidon set `X` of `K`, the parabola of the field `F` with `3 ^ ⌊a / 3⌋` elements, and
  a pairing coordinate in `F`, by `MusicConjectures/Chords/SidonPairing.lean`, the three copies of
  `F` being inside `(ZMod 3) ^ a`.

In every case `n ^ 672 ≤ 9 ^ 1288 * 4 ^ 1000 * |S| ^ 2000`: at least `n ^ 0.336 / 9` elements.

* `Finset.exists_isBabaiSosSidon_pow_le_of_addEquiv_pi_zmod`: the first bound for a product of
  cyclic groups of odd orders at least 5;
* `Finset.exists_isBabaiSosSidon_pow_le_of_not_dvd`: so for every finite abelian group whose order
  is divisible neither by 2 nor by 3;
* `Finset.exists_isBabaiSosSidon_of_complement`: the three sets, for a group that contains a
  finite vector space over `ZMod 3` next to a Sidon set coming from an interval;
* `Finset.exists_isBabaiSosSidon_pi_zmod_of_odd`: the second bound for a product of cyclic groups
  of odd orders;
* `Finset.exists_isBabaiSosSidon_pow_le_of_odd_card`: so for every finite abelian group of odd
  order.

This is theorem 2 of `notes/problems/green31-above-cube-root.md`, with the exponent `0.336` in
place of `0.3409`: the pairing is used with one size of field only.

## Sources

* `notes/problems/green31-above-cube-root.md`, theorem 2.
* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, Corollary 5.4 p. 107 (the box in `(ℤ / m) ^ k`) and Proposition 5.1
  p. 106 (the parabola).
-/

@[expose] public section

namespace Finset

/-- For an odd `m ≥ 5`, `m ^ 17 ≤ ⌈m / 2⌉ ^ 25`: the box keeps more than the cube root of each
factor. -/
private theorem pow_seventeen_le (m : ℕ) (h5 : 5 ≤ m) (hodd : m % 2 = 1) :
    m ^ 17 ≤ ((m + 1) / 2) ^ 25 := by
  rcases lt_or_ge m 9 with h9 | h9
  · interval_cases m
    all_goals omega
  · have h1 : m ≤ 2 * ((m + 1) / 2) := by omega
    have h2 : (2 : ℕ) ^ 25 ≤ m ^ 8 := le_trans (by norm_num) (Nat.pow_le_pow_left h9 8)
    have h3 : m ^ 25 ≤ 2 ^ 25 * ((m + 1) / 2) ^ 25 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 25
    have h4 : 2 ^ 25 * m ^ 17 ≤ 2 ^ 25 * ((m + 1) / 2) ^ 25 :=
      calc 2 ^ 25 * m ^ 17 ≤ m ^ 8 * m ^ 17 := Nat.mul_le_mul_right _ h2
        _ = m ^ 25 := by ring
        _ ≤ 2 ^ 25 * ((m + 1) / 2) ^ 25 := h3
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

/-- **Products of cyclic groups of odd orders at least 5.** Such a group of order `n` has a Sidon
set `S` in the sense of Babai and Sós with `n ^ 17 ≤ 4 ^ 25 * |S| ^ 50`, that is, with at least
`n ^ 0.34 / 2` elements, whatever the number of factors. -/
theorem exists_isBabaiSosSidon_pow_le_of_addEquiv_pi_zmod {G : Type*} [AddCommGroup G] {k : ℕ}
    (m : Fin k → ℕ) (hodd : ∀ i, Odd (m i)) (h5 : ∀ i, 5 ≤ m i)
    (e : G ≃+ ((i : Fin k) → ZMod (m i))) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ Nat.card G ^ 17 ≤ 4 ^ 25 * #S ^ 50 := by
  classical
  have hm : ∀ i, NeZero (m i) := fun i => ⟨by have := h5 i; omega⟩
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_pi_zmod m
  have he : Function.Injective e.symm := e.symm.injective
  refine ⟨S.image e.symm, hS.image_of_injective e.symm he, ?_⟩
  rw [card_image_of_injective _ he, Nat.card_congr e.toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod]
  calc (∏ i, m i) ^ 17 = ∏ i, m i ^ 17 := (prod_pow _ _ _).symm
    _ ≤ ∏ i, ((m i + 1) / 2) ^ 25 :=
      prod_le_prod fun i _ => pow_seventeen_le (m i) (h5 i) (Nat.odd_iff.1 (hodd i))
    _ = (∏ i, (m i + 1) / 2) ^ 25 := prod_pow _ _ _
    _ ≤ (4 * #S ^ 2) ^ 25 := Nat.pow_le_pow_left hcard 25
    _ = 4 ^ 25 * #S ^ 50 := by ring

/-- **Order prime to 6.** A finite abelian group whose order `n` is divisible neither by 2 nor by
3 has a Sidon set `S` in the sense of Babai and Sós with `n ^ 17 ≤ 4 ^ 25 * |S| ^ 50`, that is,
with at least `n ^ 0.34 / 2` elements. -/
theorem exists_isBabaiSosSidon_pow_le_of_not_dvd {G : Type*} [AddCommGroup G] [Finite G]
    (h2 : ¬ 2 ∣ Nat.card G) (h3 : ¬ 3 ∣ Nat.card G) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ Nat.card G ^ 17 ≤ 4 ^ 25 * #S ^ 50 := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  -- the direct sum as a product indexed by `Fin k`
  let σ := Fintype.equivFin ι
  let m : Fin (Fintype.card ι) → ℕ := fun j => n (σ.symm j)
  let e₁ := (DirectSum.linearEquivFunOnFintype ℕ ι fun i => ZMod (n i)).toAddEquiv
  let e₂ : ((i : ι) → ZMod (n i)) ≃+ ((j : Fin (Fintype.card ι)) → ZMod (m j)) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (n i)) σ
      map_add' := fun _ _ => rfl }
  let e' : G ≃+ ((j : Fin (Fintype.card ι)) → ZMod (m j)) := (e.trans e₁).trans e₂
  have hcard : Nat.card G = ∏ j, m j := by
    rw [Nat.card_congr e'.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
  have hdvd : ∀ j, m j ∣ Nat.card G := fun j => by
    rw [hcard]
    exact dvd_prod_of_mem m (mem_univ j)
  have h1 : ∀ j, 1 < m j := fun j => hn _
  have h2' : ∀ j, ¬ 2 ∣ m j := fun j h => h2 (h.trans (hdvd j))
  have h3' : ∀ j, ¬ 3 ∣ m j := fun j h => h3 (h.trans (hdvd j))
  refine exists_isBabaiSosSidon_pow_le_of_addEquiv_pi_zmod m (fun j => ?_) (fun j => ?_) e'
  · have := h1 j
    have := h2' j
    exact Nat.odd_iff.2 (by omega)
  · have := h1 j
    have := h2' j
    have := h3' j
    omega

/-- For an odd `m ≥ 9`, `m ^ 8 ≤ ⌈m / 2⌉ ^ 11`. -/
private theorem pow_eight_le (m : ℕ) (h9 : 9 ≤ m) (hodd : m % 2 = 1) :
    m ^ 8 ≤ ((m + 1) / 2) ^ 11 := by
  rcases lt_or_ge m 13 with h13 | h13
  · interval_cases m
    all_goals omega
  · have h1 : m ≤ 2 * ((m + 1) / 2) := by omega
    have h2 : (2 : ℕ) ^ 11 ≤ m ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left h13 3)
    have h3 : m ^ 11 ≤ 2 ^ 11 * ((m + 1) / 2) ^ 11 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 11
    have h4 : 2 ^ 11 * m ^ 8 ≤ 2 ^ 11 * ((m + 1) / 2) ^ 11 :=
      calc 2 ^ 11 * m ^ 8 ≤ m ^ 3 * m ^ 8 := Nat.mul_le_mul_right _ h2
        _ = m ^ 11 := by ring
        _ ≤ 2 ^ 11 * ((m + 1) / 2) ^ 11 := h3
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

/-! ### The arithmetic of the exponent

Below, `A` is the order `3 ^ a` of the factors `ZMod 3`, `N` the length of the interval in the
other factors, of order `M` with `M ^ 8 ≤ N ^ 11`, and the bound aimed at is
`(A * M) ^ 672 ≤ C * s ^ 2000`. The constants stay letters, so that no large power of a numeral is
ever computed. -/

/-- `Nat.pow_le_pow_left`, stated with letters. -/
private theorem pow_le_left {a b : ℕ} (h : a ≤ b) (e : ℕ) : a ^ e ≤ b ^ e :=
  Nat.pow_le_pow_left h e

/-- `Nat.pow_le_pow_right`, stated with letters. -/
private theorem pow_le_right {a e f : ℕ} (ha : 0 < a) (h : e ≤ f) : a ^ e ≤ a ^ f :=
  Nat.pow_le_pow_right ha h

private theorem pos_of_le_mul_sq {c A s : ℕ} (hA : 0 < A) (h : A ≤ c * s ^ 2) : 0 < s := by
  refine Nat.pos_of_ne_zero fun hs => ?_
  rw [hs] at h
  simp at h
  omega

/-- The box alone: `n ^ 17 ≤ N ^ 25` and `N ≤ d s ^ 2`. -/
private theorem num_box {d n N s : ℕ} (hn : 0 < n) (h : n ^ 17 ≤ N ^ 25) (hs : N ≤ d * s ^ 2) :
    n ^ 672 ≤ d ^ 1000 * s ^ 2000 :=
  calc n ^ 672 ≤ n ^ 680 := pow_le_right hn (by norm_num)
    _ = (n ^ 17) ^ 40 := by ring
    _ ≤ (N ^ 25) ^ 40 := pow_le_left h 40
    _ = N ^ 1000 := by ring
    _ ≤ (d * s ^ 2) ^ 1000 := pow_le_left hs 1000
    _ = d ^ 1000 * s ^ 2000 := by ring

/-- The field alone, when `N ^ 3 ≤ A`. -/
private theorem num_field {c A N s : ℕ} (hA : 0 < A) (h1 : N ^ 3 ≤ A) (h2 : A ≤ c * s ^ 2) :
    A ^ 672 * N ^ 924 ≤ c ^ 980 * s ^ 2000 := by
  have hs : 0 < s := pos_of_le_mul_sq hA h2
  calc A ^ 672 * N ^ 924 = A ^ 672 * (N ^ 3) ^ 308 := by ring
    _ ≤ A ^ 672 * A ^ 308 := Nat.mul_le_mul_left _ (pow_le_left h1 308)
    _ = A ^ 980 := by ring
    _ ≤ (c * s ^ 2) ^ 980 := pow_le_left h2 980
    _ = c ^ 980 * s ^ 1960 := by ring
    _ ≤ c ^ 980 * s ^ 2000 := Nat.mul_le_mul_left _ (pow_le_right hs (by norm_num))

/-- The interval in every factor, when `A ^ 2 ≤ N ^ 3`; `D` is `2 ^ a`. -/
private theorem num_interval {d A D N s : ℕ} (hA : 0 < A) (hN : 0 < N) (hAD : A ^ 5 ≤ D ^ 8)
    (h2 : A ^ 2 ≤ N ^ 3) (hs : D * N ≤ d * s ^ 2) :
    A ^ 672 * N ^ 924 ≤ d ^ 1000 * s ^ 2000 := by
  have e1 : A ^ 622 ≤ D ^ 1000 :=
    calc A ^ 622 ≤ A ^ 625 := pow_le_right hA (by norm_num)
      _ = (A ^ 5) ^ 125 := by ring
      _ ≤ (D ^ 8) ^ 125 := pow_le_left hAD 125
      _ = D ^ 1000 := by ring
  have e2 : A ^ 50 ≤ N ^ 75 :=
    calc A ^ 50 = (A ^ 2) ^ 25 := by ring
      _ ≤ (N ^ 3) ^ 25 := pow_le_left h2 25
      _ = N ^ 75 := by ring
  have e3 : N ^ 999 ≤ N ^ 1000 := pow_le_right hN (by norm_num)
  calc A ^ 672 * N ^ 924 = A ^ 622 * A ^ 50 * N ^ 924 := by ring
    _ ≤ D ^ 1000 * N ^ 75 * N ^ 924 := Nat.mul_le_mul_right _ (Nat.mul_le_mul e1 e2)
    _ = D ^ 1000 * N ^ 999 := by ring
    _ ≤ D ^ 1000 * N ^ 1000 := Nat.mul_le_mul_left _ e3
    _ = (D * N) ^ 1000 := by ring
    _ ≤ (d * s ^ 2) ^ 1000 := pow_le_left hs 1000
    _ = d ^ 1000 * s ^ 2000 := by ring

/-- The Sidon set of the interval alone, when `A ≤ c`. -/
private theorem num_small {c d A N s : ℕ} (hd : 0 < d) (hA : A ≤ c) (hN : 0 < N)
    (hs : N ≤ d * s ^ 2) : A ^ 672 * N ^ 924 ≤ c ^ 672 * d ^ 1000 * s ^ 2000 := by
  have hs0 : 0 < s := pos_of_le_mul_sq hN hs
  calc A ^ 672 * N ^ 924 ≤ c ^ 672 * (d * s ^ 2) ^ 924 :=
        Nat.mul_le_mul (pow_le_left hA 672) (pow_le_left hs 924)
    _ = c ^ 672 * d ^ 924 * s ^ 1848 := by ring
    _ ≤ c ^ 672 * d ^ 1000 * s ^ 2000 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (pow_le_right hd (by norm_num)))
          (pow_le_right hs0 (by norm_num))

/-- The pairing with the whole Sidon set `X₀` of the interval, of `x` elements, and the parabola of
a field of `T` elements, when `T ≤ N`. -/
private theorem num_pairing {c d A N T x : ℕ} (hT : 0 < T) (hA : A ≤ c * T ^ 3) (hTN : T ≤ N)
    (hx : N ≤ d * x ^ 2) : A ^ 672 * N ^ 924 ≤ c ^ 672 * d ^ 1000 * (x * T) ^ 2000 := by
  have hN : 0 < N := lt_of_lt_of_le hT hTN
  have e1 : T ^ 16 ≤ N ^ 76 :=
    calc T ^ 16 ≤ N ^ 16 := pow_le_left hTN 16
      _ ≤ N ^ 76 := pow_le_right hN (by norm_num)
  calc A ^ 672 * N ^ 924 ≤ (c * T ^ 3) ^ 672 * N ^ 924 :=
        Nat.mul_le_mul_right _ (pow_le_left hA 672)
    _ = c ^ 672 * T ^ 2000 * N ^ 924 * T ^ 16 := by ring
    _ ≤ c ^ 672 * T ^ 2000 * N ^ 924 * N ^ 76 := Nat.mul_le_mul_left _ e1
    _ = c ^ 672 * T ^ 2000 * N ^ 1000 := by ring
    _ ≤ c ^ 672 * T ^ 2000 * (d * x ^ 2) ^ 1000 :=
        Nat.mul_le_mul_left _ (pow_le_left hx 1000)
    _ = c ^ 672 * d ^ 1000 * (x * T) ^ 2000 := by ring

/-- The pairing with `T` elements of `X₀` and the parabola of a field of `T` elements, when
`N ^ 3 ≤ A ^ 2`. -/
private theorem num_parabola {c A N T : ℕ} (hT : 0 < T) (hA : A ≤ c * T ^ 3)
    (h3 : N ^ 3 ≤ A ^ 2) : A ^ 672 * N ^ 924 ≤ c ^ 1288 * (T * T) ^ 2000 :=
  calc A ^ 672 * N ^ 924 = A ^ 672 * (N ^ 3) ^ 308 := by ring
    _ ≤ A ^ 672 * (A ^ 2) ^ 308 := Nat.mul_le_mul_left _ (pow_le_left h3 308)
    _ = A ^ 1288 := by ring
    _ ≤ (c * T ^ 3) ^ 1288 := pow_le_left hA 1288
    _ = c ^ 1288 * T ^ 3864 := by ring
    _ ≤ c ^ 1288 * T ^ 4000 := Nat.mul_le_mul_left _ (pow_le_right hT (by norm_num))
    _ = c ^ 1288 * (T * T) ^ 2000 := by ring

/-- From `A` and `N` to the order `n = A * M`, with `M ^ 8 ≤ N ^ 11`. -/
private theorem num_order {n A M N C s : ℕ} (hn : n = A * M) (hM : M ^ 8 ≤ N ^ 11)
    (h : A ^ 672 * N ^ 924 ≤ C * s ^ 2000) : n ^ 672 ≤ C * s ^ 2000 := by
  rw [hn]
  calc (A * M) ^ 672 = A ^ 672 * (M ^ 8) ^ 84 := by ring
    _ ≤ A ^ 672 * (N ^ 11) ^ 84 := Nat.mul_le_mul_left _ (pow_le_left hM 84)
    _ = A ^ 672 * N ^ 924 := by ring
    _ ≤ C * s ^ 2000 := h

private theorem pow_le_pow_mul_pow {a b c e f g : ℕ} (hab : a ≤ b) (hb : 0 < b) (hef : e ≤ f)
    (hc : 0 < c) : a ^ e ≤ b ^ f * c ^ g :=
  (pow_le_left hab e).trans
    ((pow_le_right hb hef).trans (Nat.le_mul_of_pos_right _ (pow_pos hc g)))

private theorem const_field : (3 : ℕ) ^ 980 ≤ 9 ^ 1288 * 4 ^ 1000 :=
  pow_le_pow_mul_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem const_interval : (4 : ℕ) ^ 1000 ≤ 9 ^ 1288 * 4 ^ 1000 :=
  Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) 1288)

private theorem const_pairing : (9 : ℕ) ^ 672 * 4 ^ 1000 ≤ 9 ^ 1288 * 4 ^ 1000 :=
  Nat.mul_le_mul_right _ (pow_le_right (by norm_num) (by norm_num))

private theorem const_parabola : (9 : ℕ) ^ 1288 ≤ 9 ^ 1288 * 4 ^ 1000 :=
  Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) 1000)

/-! ### The three sets -/

/-- **A vector space over `ZMod 3` next to an interval.** Let `Ψ` embed a finite vector space `U`
over `ZMod 3`, of `3 ^ a` elements, in the abelian group `P`. Let `X₀` be a Sidon set of `P`, in
the sense of Babai and Sós, with no two elements of the same double, with `N ≤ 4 |X₀| ^ 2`, and
independent of `U`: `x + y + Ψ w = x' + y' + Ψ w'` only if `x + y = x' + y'` and `w = w'`. Let `SE`
be a Sidon set of `P` with `2 ^ a * N ≤ 4 |SE| ^ 2`. Then `P` has a Sidon set `S` with
`(3 ^ a) ^ 672 * N ^ 924 ≤ 9 ^ 1288 * 4 ^ 1000 * |S| ^ 2000`: the image of a Sidon set of `U`, or
`SE`, or `X₀`, or the points `x + Ψ (θ (y, i x * j y))` for `x` in a part of `X₀` and `y` on the
parabola of the field `F` with `3 ^ ⌊a / 3⌋` elements, `θ` embedding `(F × F) × F` in `U`. -/
theorem exists_isBabaiSosSidon_of_complement {P U : Type*} [AddCommGroup P] [AddCommGroup U]
    [Finite U] [Module (ZMod 3) U] (Ψ : U → P) (hΨadd : ∀ w w', Ψ (w + w') = Ψ w + Ψ w')
    (hΨinj : Function.Injective Ψ) {a N : ℕ} (hU : Nat.card U = 3 ^ a) (hN : 1 ≤ N)
    {X₀ : Finset P} (hX₀ : X₀.IsBabaiSosSidon)
    (hX₀2 : ∀ x ∈ X₀, ∀ y ∈ X₀, x + x = y + y → x = y) (hNX : N ≤ 4 * #X₀ ^ 2)
    (hind : ∀ x ∈ X₀, ∀ y ∈ X₀, ∀ x' ∈ X₀, ∀ y' ∈ X₀, ∀ w w' : U,
      x + y + Ψ w = x' + y' + Ψ w' → x + y = x' + y' ∧ w = w')
    {SE : Finset P} (hSE : SE.IsBabaiSosSidon) (hE : 2 ^ a * N ≤ 4 * #SE ^ 2) :
    ∃ S : Finset P, S.IsBabaiSosSidon ∧
      (3 ^ a) ^ 672 * N ^ 924 ≤ 9 ^ 1288 * 4 ^ 1000 * #S ^ 2000 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA : 0 < 3 ^ a := pow_pos (by norm_num) a
  by_cases h1 : N ^ 3 ≤ 3 ^ a
  · -- the field alone
    obtain ⟨SF, hSF, hcard⟩ := exists_isBabaiSosSidon_of_module_zmod 3 U
    rw [hU] at hcard
    refine ⟨SF.image Ψ, hSF.image fun x _ y _ z _ w _ h =>
      hΨinj (by rw [hΨadd, hΨadd]; exact h), ?_⟩
    rw [card_image_of_injective _ hΨinj]
    exact (num_field hA h1 hcard).trans (Nat.mul_le_mul_right _ const_field)
  have h1' : 3 ^ a < N ^ 3 := not_le.1 h1
  by_cases h2 : (3 ^ a) ^ 2 < N ^ 3
  · -- the interval in every factor
    have h35 : (3 ^ a) ^ 5 ≤ (2 ^ a) ^ 8 := by
      rw [← pow_mul, ← pow_mul, mul_comm a 5, mul_comm a 8, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) a
    exact ⟨SE, hSE, (num_interval hA hN h35 h2.le hE).trans
      (Nat.mul_le_mul_right _ const_interval)⟩
  have h2' : N ^ 3 ≤ (3 ^ a) ^ 2 := not_lt.1 h2
  obtain ⟨u, hu⟩ : ∃ u, a / 3 = u := ⟨_, rfl⟩
  rcases Nat.eq_zero_or_pos u with hu0 | hupos
  · -- at most two factors `ZMod 3`
    have h9 : 3 ^ a ≤ 9 :=
      calc 3 ^ a ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 9 := by norm_num
    exact ⟨X₀, hX₀, (num_small (by norm_num) h9 hN hNX).trans
      (Nat.mul_le_mul_right _ const_pairing)⟩
  -- the pairing, with the field of `3 ^ u` elements
  let B := GaloisField 3 u
  have : Fintype B := Fintype.ofFinite B
  have hBcard : Fintype.card B = 3 ^ u :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 u hupos.ne')
  have hB : ringChar B ≠ 2 := by
    rw [ringChar.eq_iff.2 (inferInstance : CharP B 3)]
    norm_num
  have hT : 0 < 3 ^ u := pow_pos (by norm_num) u
  have hT3 : (3 ^ u) ^ 3 ≤ 3 ^ a := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA9 : 3 ^ a ≤ 9 * (3 ^ u) ^ 3 := by
    rw [← pow_mul]
    calc 3 ^ a ≤ 3 ^ (2 + u * 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 3 ^ 2 * 3 ^ (u * 3) := pow_add 3 2 (u * 3)
      _ = 9 * 3 ^ (u * 3) := by norm_num
  obtain ⟨hY, hYcard⟩ := isBabaiSosSidon_parabolaSidonFinset B hB
  obtain ⟨X, hXsub, hXcard⟩ := exists_subset_card_eq (min_le_left #X₀ (3 ^ u))
  obtain ⟨S, hS, hScard, hSmem⟩ := (hX₀.mono hXsub).exists_pairing_field_of_forall (F := B) hY
    (fun x hx x' hx' => hX₀2 x (hXsub hx) x' (hXsub hx'))
    (fun y _ y' _ h => injective_add_self_prod B hB h)
    (by rw [hXcard, hBcard]; exact min_le_right _ _) hYcard.le
  -- the three copies of the field inside `U`
  have hd : Module.finrank (ZMod 3) U = a := by
    have hc : Nat.card U = 3 ^ Module.finrank (ZMod 3) U := by
      simpa using Module.natCard_eq_pow_finrank (K := ZMod 3) (V := U)
    rw [hU] at hc
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 3) hc).symm
  have hF : Module.finrank (ZMod 3) ((B × B) × B) ≤ a := by
    rw [Module.finrank_prod, Module.finrank_prod, GaloisField.finrank 3 hupos.ne']
    omega
  obtain ⟨θ, hθ⟩ : ∃ θ : ((B × B) × B) →ₗ[ZMod 3] U, Function.Injective θ :=
    ⟨_, (Module.finBasis (ZMod 3) ((B × B) × B)).injective_constr_of_linearIndependent (R₂ := ℕ)
      ((Module.finBasisOfFinrankEq (ZMod 3) U hd).linearIndependent.comp _
        (Fin.castLE_injective hF))⟩
  have hmemX : ∀ q ∈ S, q.1 ∈ X₀ := fun q hq => hXsub (hSmem q hq).1
  have hinj : Set.InjOn (fun q : P × (B × B) × B => q.1 + Ψ (θ q.2)) S := by
    intro q hq q' hq' hqq
    have hqq' : q.1 + Ψ (θ q.2) = q'.1 + Ψ (θ q'.2) := hqq
    have e : q.1 + q.1 + Ψ (θ (q.2 + q.2)) = q'.1 + q'.1 + Ψ (θ (q'.2 + q'.2)) := by
      rw [map_add, map_add, hΨadd, hΨadd, add_add_add_comm, hqq', add_add_add_comm]
    have hx : q.1 = q'.1 := hX₀2 _ (hmemX q hq) _ (hmemX q' hq')
      (hind _ (hmemX q hq) _ (hmemX q hq) _ (hmemX q' hq') _ (hmemX q' hq') _ _ e).1
    rw [hx] at hqq'
    exact Prod.ext hx (hθ (hΨinj (add_left_cancel hqq')))
  refine ⟨S.image fun q : P × (B × B) × B => q.1 + Ψ (θ q.2),
    hS.image fun q₁ h₁ q₂ h₂ q₃ h₃ q₄ h₄ hsum => ?_, ?_⟩
  · have hsum' : q₁.1 + Ψ (θ q₁.2) + (q₂.1 + Ψ (θ q₂.2)) =
        q₃.1 + Ψ (θ q₃.2) + (q₄.1 + Ψ (θ q₄.2)) := hsum
    have e : q₁.1 + q₂.1 + Ψ (θ (q₁.2 + q₂.2)) = q₃.1 + q₄.1 + Ψ (θ (q₃.2 + q₄.2)) := by
      rw [map_add, map_add, hΨadd, hΨadd, add_add_add_comm, hsum', add_add_add_comm]
    obtain ⟨e1, e2⟩ := hind _ (hmemX q₁ h₁) _ (hmemX q₂ h₂) _ (hmemX q₃ h₃) _ (hmemX q₄ h₄) _ _ e
    exact Prod.ext e1 (hθ e2)
  · rw [card_image_of_injOn hinj, hScard, hXcard, hYcard, hBcard]
    rcases le_total #X₀ (3 ^ u) with hle | hle
    · rw [min_eq_left hle]
      have hTN : 3 ^ u ≤ N := by
        by_contra hcon
        have hNT : N ≤ 3 ^ u := by omega
        have := Nat.pow_le_pow_left hNT 3
        omega
      exact (num_pairing hT hA9 hTN hNX).trans (Nat.mul_le_mul_right _ const_pairing)
    · rw [min_eq_right hle]
      exact (num_parabola hT hA9 h2').trans (Nat.mul_le_mul_right _ const_parabola)

/-- The factors `ZMod 3` of a set `J` of coordinates, as a subgroup of the product: an additive
embedding of `J → ZMod 3`, zero outside `J`. -/
private theorem exists_embedding_three {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (J : Finset ι)
    (hJ : ∀ i ∈ J, n i = 3) :
    ∃ Ψ : ({i // i ∈ J} → ZMod 3) → ((i : ι) → ZMod (n i)),
      (∀ w w', Ψ (w + w') = Ψ w + Ψ w') ∧ Function.Injective Ψ ∧ ∀ w i, i ∉ J → Ψ w i = 0 := by
  have key : ∀ m : ℕ, m = 3 → ∃ c : ZMod 3 → ZMod m,
      (∀ x y, c (x + y) = c x + c y) ∧ Function.Injective c := by
    rintro m rfl
    exact ⟨id, fun _ _ => rfl, fun _ _ h => h⟩
  choose c hcadd hcinj using fun i : {i // i ∈ J} => key (n i.1) (hJ i.1 i.2)
  refine ⟨fun w i => if h : i ∈ J then c ⟨i, h⟩ (w ⟨i, h⟩) else 0, ?_, ?_, ?_⟩
  · intro w w'
    funext i
    by_cases h : i ∈ J
    · simp only [Pi.add_apply, h, ↓reduceDIte]
      exact hcadd ⟨i, h⟩ _ _
    · simp only [Pi.add_apply, h, ↓reduceDIte, add_zero]
  · intro w w' hww
    funext j
    have hj := congrFun hww j.1
    simp only [j.2, ↓reduceDIte] at hj
    exact hcinj j hj
  · intro w i hi
    simp only [hi, ↓reduceDIte]

/-- A set with at most as many elements as `T` maps into `T` by a map injective on it. -/
private theorem exists_injOn_self {ι : Type*} [DecidableEq ι] (X T : Finset ι) (h : #X ≤ #T) :
    ∃ φ : ι → ι, Set.InjOn φ X ∧ ∀ x ∈ X, φ x ∈ T := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨b₀, -⟩
  · exact ⟨id, by simp, by simp⟩
  · exact exists_injOn_of_card_le X T b₀ h

/-- **Products of cyclic groups of odd orders.** A product of note clocks `ZMod (n i)` with every
`n i` odd, of order `n`, has a Sidon set `S` in the sense of Babai and Sós with
`n ^ 672 ≤ 9 ^ 1288 * 4 ^ 1000 * |S| ^ 2000`. -/
theorem exists_isBabaiSosSidon_pi_zmod_of_odd {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hodd : ∀ i, n i % 2 = 1) (h1 : ∀ i, 1 < n i) :
    ∃ S : Finset ((i : ι) → ZMod (n i)), S.IsBabaiSosSidon ∧
      (∏ i, n i) ^ 672 ≤ 9 ^ 1288 * 4 ^ 1000 * #S ^ 2000 := by
  classical
  have h0 : ∀ i, n i ≠ 0 := fun i => by have := h1 i; omega
  have hprod : 0 < ∏ i, n i := Finset.prod_pos fun i _ => by have := h1 i; omega
  obtain ⟨I₃, hI₃⟩ : ∃ I : Finset ι, ∀ i, i ∈ I ↔ n i = 3 :=
    ⟨univ.filter fun i => n i = 3, fun i => by
      rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  obtain ⟨S₅, hS₅⟩ : ∃ I : Finset ι, ∀ i, i ∈ I ↔ (n i = 5 ∨ n i = 7) :=
    ⟨univ.filter fun i => n i = 5 ∨ n i = 7, fun i => by
      rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
  rcases Nat.lt_or_ge #S₅ #I₃ with hlt | hge
  · -- factors `ZMod 3` remain after the merging
    obtain ⟨φ, hφinj, hφmem⟩ := exists_injOn_self S₅ I₃ hlt.le
    obtain ⟨JV, hJV⟩ : ∃ J : Finset ι, ∀ i, i ∈ J ↔ (n i = 3 ∧ ∀ j ∈ S₅, φ j ≠ i) :=
      ⟨univ.filter fun i => n i = 3 ∧ ∀ j ∈ S₅, φ j ≠ i, fun i => by
        rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ i, h⟩⟩⟩
    have hpairs : SidonIntervalPow n 8 11 (S₅ ∪ S₅.image φ) :=
      SidonIntervalPow.of_pairs S₅ φ hφinj
        (fun i hi h => by
          have h3 := (hI₃ _).1 (hφmem i hi)
          have h5 := (hS₅ _).1 h
          omega)
        (fun i hi => by
          have h5 := (hS₅ i).1 hi
          have h3 := (hI₃ _).1 (hφmem i hi)
          refine ⟨?_, h0 i, h0 _, ?_⟩
          · rcases h5 with h5 | h5 <;> rw [h3, h5] <;> decide
          · rcases h5 with h5 | h5 <;> rw [h3, h5] <;>
              exact pow_eight_le _ (by norm_num) (by norm_num))
    have hsub : S₅ ∪ S₅.image φ ⊆ JVᶜ := by
      intro i hi
      rw [mem_compl, hJV]
      rintro ⟨h3, hno⟩
      rcases mem_union.1 hi with h | h
      · have := (hS₅ i).1 h
        omega
      · obtain ⟨j, hj, hji⟩ := mem_image.1 h
        exact hno j hj hji
    have hrest : SidonIntervalPow n 8 11 (JVᶜ \ (S₅ ∪ S₅.image φ)) :=
      SidonIntervalPow.of_forall _ fun i hi => by
        obtain ⟨hiK, hiJ⟩ := mem_sdiff.1 hi
        rw [mem_compl, hJV] at hiK
        rw [mem_union, not_or] at hiJ
        have h57 : ¬ (n i = 5 ∨ n i = 7) := fun h => hiJ.1 ((hS₅ i).2 h)
        have h3 : n i ≠ 3 := fun h =>
          hiK ⟨h, fun j hj hji => hiJ.2 (mem_image.2 ⟨j, hj, hji⟩)⟩
        have := hodd i
        have := h1 i
        exact ⟨h0 i, pow_eight_le _ (by omega) (hodd i)⟩
    have hK := SidonIntervalPow.union disjoint_sdiff_self_right hpairs hrest
    rw [union_sdiff_of_subset hsub] at hK
    obtain ⟨N, hN, hint, hle⟩ := hK
    have hV3 : ∀ i ∈ JV, n i = 3 := fun i hi => ((hJV i).1 hi).1
    have hprodV : ∏ i ∈ JV, n i = 3 ^ #JV := by
      rw [prod_congr rfl hV3, prod_const]
    have hhalf : ∀ i ∈ JV, (n i + 1) / 2 = 2 := fun i hi => by
      have := hV3 i hi
      omega
    have hintV : SidonInterval n JV (2 ^ #JV) := by
      have h := SidonInterval.prod JV fun i _ => h0 i
      rwa [prod_congr rfl hhalf, prod_const] at h
    have h2pos : 0 < 2 ^ #JV := pow_pos (by norm_num) _
    have hintE : SidonInterval n univ (2 ^ #JV * N) := by
      have h := SidonInterval.mul disjoint_compl_right h2pos hintV hint
      rwa [union_compl] at h
    obtain ⟨SE, hSE, -, -, hE⟩ := hintE.exists_isBabaiSosSidon (Nat.mul_pos h2pos hN)
    obtain ⟨X₀, hX₀, hX₀supp, hX₀2, hNX⟩ := hint.exists_isBabaiSosSidon hN
    obtain ⟨Ψ, hΨadd, hΨinj, hΨsupp⟩ := exists_embedding_three n JV hV3
    have hU : Nat.card ({i // i ∈ JV} → ZMod 3) = 3 ^ #JV := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hXV : ∀ x ∈ X₀, ∀ i ∈ JV, x i = 0 := fun x hx i hi =>
      hX₀supp x hx i fun h => mem_compl.1 h hi
    have hind : ∀ x ∈ X₀, ∀ y ∈ X₀, ∀ x' ∈ X₀, ∀ y' ∈ X₀, ∀ w w' : {i // i ∈ JV} → ZMod 3,
        x + y + Ψ w = x' + y' + Ψ w' → x + y = x' + y' ∧ w = w' := by
      intro x hx y hy x' hx' y' hy' w w' heq
      have hfirst : x + y = x' + y' := by
        funext i
        by_cases hi : i ∈ JV
        · simp only [Pi.add_apply, hXV x hx i hi, hXV y hy i hi, hXV x' hx' i hi,
            hXV y' hy' i hi]
        · have h := congrFun heq i
          simp only [Pi.add_apply, hΨsupp w i hi, hΨsupp w' i hi, add_zero] at h
          exact h
      rw [← hfirst] at heq
      exact ⟨hfirst, hΨinj (add_left_cancel heq)⟩
    obtain ⟨S, hS, hle'⟩ := exists_isBabaiSosSidon_of_complement Ψ hΨadd hΨinj hU hN hX₀ hX₀2
      hNX hind hSE hE
    exact ⟨S, hS, num_order (by rw [← prod_mul_prod_compl JV n, hprodV]) hle hle'⟩
  · -- every factor `ZMod 3` is merged with a factor `ZMod 5` or `ZMod 7`
    obtain ⟨φ, hφinj, hφmem⟩ := exists_injOn_self I₃ S₅ hge
    have hpairs : SidonIntervalPow n 17 25 (I₃ ∪ I₃.image φ) :=
      SidonIntervalPow.of_pairs I₃ φ hφinj
        (fun i hi h => by
          have h5 := (hS₅ _).1 (hφmem i hi)
          have h3 := (hI₃ _).1 h
          omega)
        (fun i hi => by
          have h3 := (hI₃ i).1 hi
          have h5 := (hS₅ _).1 (hφmem i hi)
          refine ⟨?_, h0 i, h0 _, ?_⟩
          · rcases h5 with h5 | h5 <;> rw [h3, h5] <;> decide
          · rcases h5 with h5 | h5 <;> rw [h3, h5] <;>
              exact pow_seventeen_le _ (by norm_num) (by norm_num))
    have hrest : SidonIntervalPow n 17 25 (I₃ ∪ I₃.image φ)ᶜ :=
      SidonIntervalPow.of_forall _ fun i hi => by
        have h3 : n i ≠ 3 := fun h => mem_compl.1 hi (mem_union_left _ ((hI₃ i).2 h))
        have := hodd i
        have := h1 i
        exact ⟨h0 i, pow_seventeen_le _ (by omega) (hodd i)⟩
    have hall := SidonIntervalPow.union disjoint_compl_right hpairs hrest
    rw [union_compl] at hall
    obtain ⟨N, hN, hint, hle⟩ := hall
    obtain ⟨X, hX, -, -, hcard⟩ := hint.exists_isBabaiSosSidon hN
    exact ⟨X, hX, (num_box hprod hle hcard).trans (Nat.mul_le_mul_right _ const_interval)⟩

/-- **Odd order.** A finite abelian group of odd order `n` has a Sidon set `S` in the sense of
Babai and Sós with `n ^ 672 ≤ 9 ^ 1288 * 4 ^ 1000 * |S| ^ 2000`, that is, with at least
`n ^ 0.336 / 9` elements. -/
theorem exists_isBabaiSosSidon_pow_le_of_odd_card {G : Type*} [AddCommGroup G] [Finite G]
    (h2 : ¬ 2 ∣ Nat.card G) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧
      Nat.card G ^ 672 ≤ 9 ^ 1288 * 4 ^ 1000 * #S ^ 2000 := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let e₁ := (DirectSum.linearEquivFunOnFintype ℕ ι fun i => ZMod (n i)).toAddEquiv
  let e' : G ≃+ ((i : ι) → ZMod (n i)) := e.trans e₁
  have hcard : Nat.card G = ∏ i, n i := by
    rw [Nat.card_congr e'.toEquiv, Nat.card_pi]
    simp only [Nat.card_zmod]
  have hodd : ∀ i, n i % 2 = 1 := fun i => by
    have hdvd : n i ∣ Nat.card G := by
      rw [hcard]
      exact dvd_prod_of_mem n (mem_univ i)
    have h2' : ¬ 2 ∣ n i := fun h => h2 (h.trans hdvd)
    omega
  obtain ⟨S, hS, hle⟩ := exists_isBabaiSosSidon_pi_zmod_of_odd n hodd hn
  have he : Function.Injective e'.symm := e'.symm.injective
  refine ⟨S.image e'.symm, hS.image_of_injective e'.symm he, ?_⟩
  rw [card_image_of_injective _ he, hcard]
  exact hle

end Finset
