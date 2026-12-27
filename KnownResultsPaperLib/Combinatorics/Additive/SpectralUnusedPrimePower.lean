module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrime

/-!
# An odd prime power that does not divide the size of a spectral set can be removed

Let `p` be an odd prime, `e ≥ 1` and `b` prime to `p`. If a nonempty spectral set of `ℤ/p^e b`
has a size prime to `p`, then reduction modulo `b` is one to one on it and its image is spectral
in `ℤ/b`; so it tiles when Fuglede's conjecture holds on `ℤ/b`
(`TilingCanons.exists_isTiling_of_not_dvd_card_pow`; `exists_isTiling_of_not_dvd_card` is the case
`e = 1`).

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint, doi:10.5281/zenodo.25109611, Lemma 1 p. 4. The argument is his, written here as sums
over the sets.

**The proof.** Write a point of `A` in coordinates `(z, x)` modulo `p^e` and `b`, a frequency
of `B` as `(w, y)`, so that the character is `χ(z w) χ(x y)`; let `C(a, a', β) = χ((x - x') y)`.
The aim is `∑_{β} C(a, a', β) = 0` for `a ≠ a'`. By induction on `e`, for index sets with only
the two orthogonality relations, the rows for every twist `u` prime to `p`
(`UnusedPrimePow.RowOrth`) and the columns (`UnusedPrimePow.ColOrth`). For `e = 0` it is the
orthogonality of the rows. For `e + 1`, call `z mod p` the block of a row, and let
`Q_{w₀}(a, a')` be the sum of `C(a, a', β)` over the `β` with `w = w₀`.

1. For rows in different blocks, `Q_{w₀}` depends only on `w₀ mod p^e`: a function
   whose sums against the twists by units vanish is constant on these classes
   (`mul_sum_filter_eq_of_twist`, `mul_Qs_eq_Ts`).
2. Within a class `g` of `w` modulo `p^e`, the sums `S(a, a') = ∑_{w ↦ g} Q_w(a, a')` of rows of
   one block satisfy `S² = k S` (`sum_Ts_mul_Ts`); a vector in the kernel of `S` is orthogonal to
   every column of the class, so `E S = k E` for `E = Q_{w₀}` between two blocks (`sum_Qs_mul_Ts`).
3. With `Q_{w₀}² = k Q_{w₀}`, this gives `k (p - 2) E = p ∑ E E`, over the rows in neither block
   (`card_mul_Qs_eq_sum`), and `E = 0` by the argument with powers of `p` of
   `SpectralUnusedPrime.lean`.
4. Remove the lowest digit of `z` and the highest of `w`: the same relations hold for `e`
   (`rowOrth_reduce`, `colOrth_reduce`, the columns from the rows as the matrix is square).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

namespace UnusedPrimePow

open UnusedPrime

/-! ### Arithmetic in `ℤ/p^(n+1)` -/

section Arith

variable {p n : ℕ} [hp : Fact p.Prime]

/-- Reduction from `p ^ (n + 1)` to `p ^ n`. -/
noncomputable abbrev red (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) :=
  ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))

/-- Reduction modulo `p`. -/
noncomputable abbrev low (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

instance : NeZero p := ⟨hp.out.ne_zero⟩

theorem low_eq_zero_iff (x : ZMod (p ^ (n + 1))) : low p n x = 0 ↔ p ∣ x.val :=
  (dvd_val_iff _ x).symm

theorem red_eq_zero_iff (x : ZMod (p ^ (n + 1))) : red p n x = 0 ↔ p ^ n ∣ x.val :=
  (dvd_val_iff _ x).symm

theorem natCast_mul_eq_zero_iff (x : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * x = 0 ↔ red p n x = 0 := by
  rw [red_eq_zero_iff, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.val_natCast, Nat.mod_eq_of_lt x.val_lt]
  generalize x.val = v
  rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.out.pos]

theorem mul_eq_zero_of_low_of_red {x₁ x₂ : ZMod (p ^ (n + 1))} (h₁ : low p n x₁ = 0)
    (h₂ : red p n x₂ = 0) : x₁ * x₂ = 0 := by
  rw [low_eq_zero_iff] at h₁
  rw [red_eq_zero_iff] at h₂
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, hc₁, hc₂, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, pow_succ']
  exact ⟨c₁ * c₂, by ring⟩

theorem isUnit_of_low_ne_zero {δ : ZMod (p ^ (n + 1))} (hδ : low p n δ ≠ 0) : IsUnit δ := by
  rw [Ne, low_eq_zero_iff] at hδ
  rw [← ZMod.natCast_zmod_val δ, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hδ).symm

/-- Two multiples of a unit agree modulo `p ^ n` when the numbers do. -/
theorem natCast_mul_mul_sub_eq_zero_iff {δ : ZMod (p ^ (n + 1))} (hδ : IsUnit δ)
    (t t₀ : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * (δ * t - δ * t₀) = 0 ↔ red p n t = red p n t₀ := by
  rw [← mul_sub, mul_left_comm, hδ.mul_right_eq_zero, natCast_mul_eq_zero_iff, map_sub, sub_eq_zero]

/-- The fibres of the reduction have `p` elements. -/
theorem card_filter_red_eq (g : ZMod (p ^ n)) :
    (Finset.univ.filter fun w : ZMod (p ^ (n + 1)) => red p n w = g).card = p := by
  have h := Finset.card_eq_sum_card_fiberwise (f := red p n) (s := Finset.univ)
    (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  have h1 (g' : ZMod (p ^ n)) : (Finset.univ.filter fun w => red p n w = g').card =
      (Finset.univ.filter fun w => red p n w = g).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range (red p n) (ZMod.castHom_surjective _ g')
      (ZMod.castHom_surjective _ g)
  rw [Finset.sum_congr rfl fun g' _ => h1 g'] at h
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, pow_succ] at h
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) h).symm

end Arith

/-! ### Averages over the twists -/

section Twist

variable {κ : Type*} {p n : ℕ} [hp : Fact p.Prime] {B : Finset κ} {v : κ → ZMod (p ^ (n + 1))}
  {F : κ → ℂ}

/-- **Averaging over the twists `1 + p r`.** If the sum of `F` with the character at `u v` is zero
for every `u` prime to `p`, so is its part over one class of `v` modulo `p ^ n`. -/
theorem sum_filter_twist_eq_zero
    (h : ∀ u : ℕ, ¬ p ∣ u → ∑ β ∈ B, stdAddChar ((u : ZMod (p ^ (n + 1))) * v β) * F β = 0)
    (v₀ : ZMod (p ^ (n + 1))) {t : ℕ} (ht : ¬ p ∣ t) :
    ∑ β ∈ B with (p : ZMod (p ^ (n + 1))) * (v β - v₀) = 0,
      stdAddChar ((t : ZMod (p ^ (n + 1))) * v β) * F β = 0 := by
  have h0 : ∑ r ∈ Finset.range (p ^ n), stdAddChar (-(((p * r : ℕ) : ZMod (p ^ (n + 1))) * v₀)) *
      ∑ β ∈ B, stdAddChar (((t + p * r : ℕ) : ZMod (p ^ (n + 1))) * v β) * F β = 0 :=
    Finset.sum_eq_zero fun r _ => by
      rw [h _ fun hd => ht ((Nat.dvd_add_left (dvd_mul_right p r)).1 hd), mul_zero]
  have h1 (β : κ) (r : ℕ) : stdAddChar (-(((p * r : ℕ) : ZMod (p ^ (n + 1))) * v₀)) *
      (stdAddChar (((t + p * r : ℕ) : ZMod (p ^ (n + 1))) * v β) * F β) =
        stdAddChar ((t : ZMod (p ^ (n + 1))) * v β) * F β *
          stdAddChar (r • ((p : ZMod (p ^ (n + 1))) * (v β - v₀))) := by
    rw [mul_right_comm, ← AddChar.map_add_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    push_cast
    ring
  simp only [Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  simp only [h1, ← Finset.mul_sum] at h0
  have h2 (x : ZMod (p ^ (n + 1))) : p ^ n • ((p : ZMod (p ^ (n + 1))) * x) = 0 := by
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← pow_succ, ZMod.natCast_self, zero_mul]
  simp only [sum_range_stdAddChar_nsmul _ (h2 _), mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_right (Nat.cast_ne_zero.2 (pow_pos hp.out.pos n).ne')

/-- **The child test.** Then the sum of `F` over a class of `v` modulo `p ^ n` is `p` times its sum
over one value of `v` in the class. -/
theorem mul_sum_filter_eq_of_twist
    (h : ∀ u : ℕ, ¬ p ∣ u → ∑ β ∈ B, stdAddChar ((u : ZMod (p ^ (n + 1))) * v β) * F β = 0)
    (v₀ : ZMod (p ^ (n + 1))) :
    (p : ℂ) * ∑ β ∈ B with v β = v₀, F β =
      ∑ β ∈ B with (p : ZMod (p ^ (n + 1))) * (v β - v₀) = 0, F β := by
  set C := B.filter fun β => (p : ZMod (p ^ (n + 1))) * (v β - v₀) = 0
  -- the sum over the multiples `t < p` of the character, for each column
  have h1 : ∑ β ∈ C, ∑ t ∈ Finset.range p, stdAddChar (t • (v β - v₀)) * F β =
      p * ∑ β ∈ B with v β = v₀, F β := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs with h2 h3 h3
    · simp [h3]
    · rw [← Finset.sum_mul, sum_range_stdAddChar_nsmul _ (by rwa [nsmul_eq_mul]),
        ite_eq_right (sub_ne_zero.2 h3), zero_mul]
    · simp [h3] at h2
    · rfl
  rw [← h1, Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hp.out.pos)]
  · simp
  · intro t ht ht0
    have h2 := sum_filter_twist_eq_zero h v₀ (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0)
      (Finset.mem_range.1 ht))
    rw [← mul_zero (stdAddChar (-((t : ZMod (p ^ (n + 1))) * v₀))), ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 2
    ring

/-- A twist by a unit can be undone. -/
theorem twist_of_isUnit {δ : ZMod (p ^ (n + 1))} (hδ : IsUnit δ)
    (h : ∀ u : ℕ, ¬ p ∣ u → ∑ β ∈ B, stdAddChar ((u : ZMod (p ^ (n + 1))) * (δ * v β)) * F β = 0)
    {u : ℕ} (hu : ¬ p ∣ u) :
    ∑ β ∈ B, stdAddChar ((u : ZMod (p ^ (n + 1))) * v β) * F β = 0 := by
  obtain ⟨δ, rfl⟩ := hδ
  have hu' : IsUnit (u : ZMod (p ^ (n + 1))) := (ZMod.isUnit_iff_coprime _ _).2
    ((hp.out.coprime_iff_not_dvd.2 hu).symm.pow_right _)
  have h1 := h ((u : ZMod (p ^ (n + 1))) * ↑δ⁻¹).val (by
    rw [← hp.out.coprime_iff_not_dvd, Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos,
      ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hu'.mul δ⁻¹.isUnit)
  simpa only [ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul_cancel_left] using h1

end Twist

/-! ### The induction step on index sets -/

section Abstract

variable {ι κ : Type*} {p b : ℕ} [NeZero p] [NeZero b] (A : Finset ι) (B : Finset κ)
  (x : ι → ZMod b) (y : κ → ZMod b)

/-- The part modulo `b` of the product of two rows at a column. -/
noncomputable def cc (a a' : ι) (β : κ) : ℂ := stdAddChar ((x a - x a') * y β)

/-- The rows are orthogonal for every twist `u` prime to `p`. -/
def RowOrth (m : ℕ) (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) : Prop :=
  ∀ u : ℕ, ¬ p ∣ u → ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
    ∑ β ∈ B, stdAddChar ((u : ZMod (p ^ m)) * (z a - z a') * w β) * cc x y a a' β = 0

/-- The columns are orthogonal. -/
def ColOrth (m : ℕ) (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) : Prop :=
  ∀ β ∈ B, ∀ β' ∈ B, β ≠ β' →
    ∑ a ∈ A, stdAddChar (z a * (w β - w β')) * stdAddChar (x a * (y β - y β')) = 0

variable {A B x y}

theorem RowOrth.twist {m : ℕ} {z : ι → ZMod (p ^ m)} {w : κ → ZMod (p ^ m)}
    (h : RowOrth A B x y m z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A) (haa : a ≠ a') (u : ℕ)
    (hu : ¬ p ∣ u) :
    ∑ β ∈ B, stdAddChar ((u : ZMod (p ^ m)) * ((z a - z a') * w β)) * cc x y a a' β = 0 := by
  simpa only [mul_assoc] using h u hu a ha a' ha' haa

/-- The Gram sum of the rows over a set of columns. -/
noncomputable def gram {m : ℕ} (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) (Bs : Finset κ)
    (a a' : ι) : ℂ :=
  ∑ β ∈ Bs, stdAddChar ((z a - z a') * w β) * cc x y a a' β

variable (x y) in
/-- The entry of the matrix at a row and a column. -/
noncomputable def entry {m : ℕ} (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) (a : ι) (β : κ) : ℂ :=
  stdAddChar (z a * w β) * stdAddChar (x a * y β)

theorem entry_mul_conj {m : ℕ} (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) (a a' : ι) (β : κ) :
    entry x y z w a β * starRingEnd ℂ (entry x y z w a' β) =
      stdAddChar ((z a - z a') * w β) * cc x y a a' β := by
  rw [entry, entry, cc, sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, AddChar.map_neg_eq_conj,
    map_mul (starRingEnd ℂ)]
  ring

theorem entry_mul_conj' {m : ℕ} (z : ι → ZMod (p ^ m)) (w : κ → ZMod (p ^ m)) (a : ι) (β β' : κ) :
    entry x y z w a β * starRingEnd ℂ (entry x y z w a β') =
      stdAddChar (z a * (w β - w β')) * stdAddChar (x a * (y β - y β')) := by
  rw [entry, entry, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, AddChar.map_neg_eq_conj,
    map_mul (starRingEnd ℂ)]
  ring

/-- **Orthogonal columns.** The Gram sum over any set of columns squares to `k` times itself. -/
theorem sum_gram_mul_gram {m : ℕ} {z : ι → ZMod (p ^ m)} {w : κ → ZMod (p ^ m)}
    (hcol : ColOrth A B x y m z w) {Bs : Finset κ} (hBs : Bs ⊆ B) (a a' : ι) :
    ∑ a'' ∈ A, gram (x := x) (y := y) z w Bs a a'' * gram (x := x) (y := y) z w Bs a'' a' =
      A.card * gram (x := x) (y := y) z w Bs a a' := by
  classical
  have h (a'' : ι) (β β' : κ) : entry x y z w a β * starRingEnd ℂ (entry x y z w a'' β) *
      (entry x y z w a'' β' * starRingEnd ℂ (entry x y z w a' β')) =
        entry x y z w a β * starRingEnd ℂ (entry x y z w a' β') *
          (stdAddChar (z a'' * (w β' - w β)) * stdAddChar (x a'' * (y β' - y β))) := by
    rw [← entry_mul_conj']; ring
  simp only [gram, ← entry_mul_conj, Finset.sum_mul_sum, h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem β hβ fun β' hβ' hne => by
    rw [← Finset.mul_sum, hcol β' (hBs hβ') β (hBs hβ) hne, mul_zero]]
  simp [mul_comm]

end Abstract


/-! ### One step: the top digit of the columns -/

section Step

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι}
  {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (n + 1))}
  {w : κ → ZMod (p ^ (n + 1))}

variable (B x y w) in
/-- The sum of `C(a, a', β)` over the columns with `w = w₀`. -/
noncomputable def Qs (w₀ : ZMod (p ^ (n + 1))) (a a' : ι) : ℂ :=
  ∑ β ∈ B.filter (fun β => w β = w₀), cc x y a a' β

variable (B x y w) in
/-- The sum of `C(a, a', β)` over the columns with `w ≡ g` modulo `p ^ n`. -/
noncomputable def Ts (g : ZMod (p ^ n)) (a a' : ι) : ℂ :=
  ∑ β ∈ B.filter (fun β => red p n (w β) = g), cc x y a a' β

theorem stdAddChar_ne_zero {N : ℕ} [NeZero N] (t : ZMod N) : stdAddChar t ≠ 0 := fun h => by
  have := AddChar.map_add_eq_mul (stdAddChar (N := N)) t (-t)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

omit [NeZero b] in
/-- A sum over the columns of a class modulo `p ^ n`, split by the value of `w`. -/
theorem sum_filter_red_eq (F : κ → ℂ) (g : ZMod (p ^ n)) :
    ∑ β ∈ B.filter (fun β => red p n (w β) = g), F β =
      ∑ w₀ ∈ Finset.univ.filter (fun w₀ : ZMod (p ^ (n + 1)) => red p n w₀ = g),
        ∑ β ∈ B.filter (fun β => w β = w₀), F β := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := B.filter (fun β => red p n (w β) = g))
    (t := Finset.univ.filter (fun w₀ : ZMod (p ^ (n + 1)) => red p n w₀ = g)) (g := w)
    (fun β hβ => Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hβ).2⟩))]
  refine Finset.sum_congr rfl fun w₀ hw₀ => Finset.sum_congr ?_ fun _ _ => rfl
  ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀ ⊢
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [h2, hw₀]⟩, h2⟩

theorem sum_Qs_fiber (g : ZMod (p ^ n)) (a a' : ι) :
    ∑ w₀ ∈ Finset.univ.filter (fun w₀ : ZMod (p ^ (n + 1)) => red p n w₀ = g),
      Qs B x y w w₀ a a' = Ts B x y w g a a' := by
  rw [Ts, sum_filter_red_eq (B := B) (w := w)]
  rfl

/-- **Step 1.** Rows in different blocks: averaging over the twists. -/
theorem mul_Qs_eq_Ts (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : low p n (z a) ≠ low p n (z a')) (w₀ : ZMod (p ^ (n + 1))) :
    (p : ℂ) * Qs B x y w w₀ a a' = Ts B x y w (red p n w₀) a a' := by
  have hu := isUnit_of_low_ne_zero (δ := z a - z a') (by rwa [map_sub, sub_ne_zero])
  have h := mul_sum_filter_eq_of_twist (hrow.twist ha ha' fun h => hne (by rw [h]))
    ((z a - z a') * w₀)
  simp only [hu.mul_right_inj, natCast_mul_mul_sub_eq_zero_iff hu] at h
  exact h

theorem Qs_eq_of_red_eq (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (hne : low p n (z a) ≠ low p n (z a')) {w₀ w₁ : ZMod (p ^ (n + 1))}
    (h : red p n w₀ = red p n w₁) : Qs B x y w w₀ a a' = Qs B x y w w₁ a a' := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have h0 := mul_Qs_eq_Ts hrow ha ha' hne w₀
  rw [h, ← mul_Qs_eq_Ts hrow ha ha' hne w₁] at h0
  exact mul_left_cancel₀ hp0 h0

/-- **Step 3, one value of `w`.** -/
theorem sum_Qs_mul_Qs (hcol : ColOrth A B x y (n + 1) z w) (w₀ : ZMod (p ^ (n + 1)))
    (a a' : ι) : ∑ a'' ∈ A, Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a' =
      A.card * Qs B x y w w₀ a a' := by
  have hg : ∀ a a', gram (x := x) (y := y) z w (B.filter fun β => w β = w₀) a a' =
      stdAddChar ((z a - z a') * w₀) * Qs B x y w w₀ a a' := by
    intro a a'
    rw [gram, Qs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.1 hβ).2]
  have h := sum_gram_mul_gram hcol (Finset.filter_subset (fun β => w β = w₀) B) a a'
  simp only [hg] at h
  have h2 : ∀ a'', stdAddChar ((z a - z a'') * w₀) * Qs B x y w w₀ a a'' *
      (stdAddChar ((z a'' - z a') * w₀) * Qs B x y w w₀ a'' a') =
        stdAddChar ((z a - z a') * w₀) * (Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a') := by
    intro a''
    rw [show (z a - z a') * w₀ = (z a - z a'') * w₀ + (z a'' - z a') * w₀ by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun a'' _ => h2 a'', ← Finset.mul_sum, mul_left_comm] at h
  exact mul_left_cancel₀ (stdAddChar_ne_zero _) h

theorem gram_filter_red_of_low_ne (hrow : RowOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A)
    (ha' : a' ∈ A) (hne : low p n (z a) ≠ low p n (z a')) (g : ZMod (p ^ n)) :
    gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a a' = 0 := by
  have hu := isUnit_of_low_ne_zero (δ := z a - z a') (by rwa [map_sub, sub_ne_zero])
  obtain ⟨w₀, rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow p n.le_succ) g
  have h := sum_filter_twist_eq_zero (hrow.twist ha ha' fun h => hne (by rw [h]))
    ((z a - z a') * w₀) hp.out.not_dvd_one
  simp only [natCast_mul_mul_sub_eq_zero_iff hu, Nat.cast_one, one_mul] at h
  exact h

theorem gram_filter_red_of_low_eq {a a' : ι} (heq : low p n (z a) = low p n (z a'))
    (g : ZMod (p ^ n)) :
    gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a a' =
      stdAddChar ((z a - z a') * ((g.val : ℕ) : ZMod (p ^ (n + 1)))) * Ts B x y w g a a' := by
  rw [gram, Ts, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have h0 : (z a - z a') * (w β - ((g.val : ℕ) : ZMod (p ^ (n + 1)))) = 0 :=
    mul_eq_zero_of_low_of_red (by rw [map_sub, heq, sub_self])
      (by rw [map_sub, (Finset.mem_filter.1 hβ).2, map_natCast, ZMod.natCast_zmod_val, sub_self])
  rw [show (z a - z a') * w β = (z a - z a') * ((g.val : ℕ) : ZMod (p ^ (n + 1))) by
    linear_combination h0]

/-- **Step 2.** Within one block, the sums over a class of columns square to `k` times
themselves. -/
theorem sum_Ts_mul_Ts (hrow : RowOrth A B x y (n + 1) z w) (hcol : ColOrth A B x y (n + 1) z w)
    {a a' : ι} (ha : a ∈ A) (heq : low p n (z a) = low p n (z a')) (g : ZMod (p ^ n)) :
    ∑ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a)),
      Ts B x y w g a a'' * Ts B x y w g a'' a' = A.card * Ts B x y w g a a' := by
  classical
  set g' : ZMod (p ^ (n + 1)) := ((g.val : ℕ) : ZMod (p ^ (n + 1)))
  have h := sum_gram_mul_gram hcol (Finset.filter_subset (fun β => red p n (w β) = g) B) a a'
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a'' => low p n (z a'') = low p n (z a)),
    Finset.sum_eq_zero (s := A.filter fun a'' => ¬ low p n (z a'') = low p n (z a))
      fun a'' ha'' => by
        rw [gram_filter_red_of_low_ne hrow ha (Finset.mem_filter.1 ha'').1
          (Ne.symm (Finset.mem_filter.1 ha'').2), zero_mul], add_zero,
    gram_filter_red_of_low_eq heq] at h
  have h2 : ∀ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a)),
      gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a a'' *
        gram (x := x) (y := y) z w (B.filter fun β => red p n (w β) = g) a'' a' =
      stdAddChar ((z a - z a') * g') * (Ts B x y w g a a'' * Ts B x y w g a'' a') := by
    intro a'' ha''
    have h3 := (Finset.mem_filter.1 ha'').2
    rw [gram_filter_red_of_low_eq h3.symm, gram_filter_red_of_low_eq (h3.trans heq),
      show (z a - z a') * g' = (z a - z a'') * g' + (z a'' - z a') * g' by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, mul_left_comm] at h
  exact mul_left_cancel₀ (stdAddChar_ne_zero _) h

theorem conj_cc (a a' : ι) (β : κ) : starRingEnd ℂ (cc x y a a' β) = cc x y a' a β := by
  rw [cc, cc, ← AddChar.map_neg_eq_conj]
  congr 1
  ring

omit hp in
theorem conj_Qs (w₀ : ZMod (p ^ (n + 1))) (a a' : ι) :
    starRingEnd ℂ (Qs B x y w w₀ a a') = Qs B x y w w₀ a' a := by
  simp only [Qs, map_sum, conj_cc]

omit hp in
theorem conj_Ts (g : ZMod (p ^ n)) (a a' : ι) :
    starRingEnd ℂ (Ts B x y w g a a') = Ts B x y w g a' a := by
  simp only [Ts, map_sum, conj_cc]

open scoped ComplexOrder in
/-- **Step 2, the kernel.** `E S = k E` between two blocks. -/
theorem sum_Qs_mul_Ts (hrow : RowOrth A B x y (n + 1) z w) (hcol : ColOrth A B x y (n + 1) z w)
    {a a' : ι} (ha' : a' ∈ A) (w₀ : ZMod (p ^ (n + 1))) :
    ∑ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a')),
      Qs B x y w w₀ a a'' * Ts B x y w (red p n w₀) a'' a' = A.card * Qs B x y w w₀ a a' := by
  classical
  set g := red p n w₀
  set s' := A.filter (fun a'' => low p n (z a'') = low p n (z a'))
  -- `S = W Wᴴ` on the block, for the characters `W` of the columns of the class
  let W : Matrix s' {β // β ∈ B.filter fun β => red p n (w β) = g} ℂ :=
    Matrix.of fun i β => stdAddChar (x i * y β)
  let T : Matrix s' s' ℂ := Matrix.of fun i j => Ts B x y w g i j
  have hcc (i j : ι) (β : κ) : cc x y i j β =
      stdAddChar (x i * y β) * starRingEnd ℂ (stdAddChar (x j * y β)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, cc, sub_mul, sub_eq_add_neg]
  have hT : W * W.conjTranspose = T := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, W, T,
      Ts, ← hcc]
    exact Finset.sum_coe_sort (B.filter fun β => red p n (w β) = g) (cc x y i j)
  have hTT : T * T = (A.card : ℂ) • T := by
    ext i j
    obtain ⟨hi, hib⟩ := Finset.mem_filter.1 i.2
    have h := sum_Ts_mul_Ts hrow hcol hi (hib.trans (Finset.mem_filter.1 j.2).2.symm) g
    rw [hib, ← Finset.sum_coe_sort] at h
    exact h
  have h0 : W.conjTranspose * (T - (A.card : ℂ) • 1) = 0 :=
    (Matrix.self_mul_conjTranspose_mul_eq_zero W _).1 (by
      rw [hT, mul_sub, hTT, Matrix.mul_smul, mul_one, sub_self])
  -- so the columns with `w = w₀`, which are in the class, are eigenvectors of `S`
  have h1 : ∀ β ∈ B.filter (fun β => w β = w₀), ∑ a'' ∈ s', cc x y a a'' β * Ts B x y w g a'' a' =
      A.card * cc x y a a' β := fun β hβ => by
    obtain ⟨hβ, hβw⟩ := Finset.mem_filter.1 hβ
    have h := congrFun (congrFun h0 ⟨β, Finset.mem_filter.2 ⟨hβ, by rw [hβw]⟩⟩)
      ⟨a', Finset.mem_filter.2 ⟨ha', rfl⟩⟩
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.zero_apply, sub_eq_zero] at h
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, W, T, smul_eq_mul] at h
    rw [Finset.sum_coe_sort s' fun i => starRingEnd ℂ (stdAddChar (x i * y β)) * Ts B x y w g i a']
      at h
    simp only [hcc, mul_assoc, ← Finset.mul_sum]
    rw [h]
    ring
  simp only [Qs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl h1

theorem sum_Ts_mul_Qs (hrow : RowOrth A B x y (n + 1) z w) (hcol : ColOrth A B x y (n + 1) z w)
    {a a' : ι} (ha : a ∈ A) (w₀ : ZMod (p ^ (n + 1))) :
    ∑ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a)),
      Ts B x y w (red p n w₀) a a'' * Qs B x y w w₀ a'' a' = A.card * Qs B x y w w₀ a a' := by
  have h := congrArg (starRingEnd ℂ) (sum_Qs_mul_Ts (a := a') hrow hcol ha w₀)
  simp only [map_sum, map_mul, conj_Qs, conj_Ts, map_natCast] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Step 3.** `k (p - 2) E = p ∑ E E` over the rows in neither block. -/
theorem card_mul_Qs_eq_sum (hrow : RowOrth A B x y (n + 1) z w)
    (hcol : ColOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : low p n (z a) ≠ low p n (z a')) (w₀ : ZMod (p ^ (n + 1))) :
    (A.card : ℂ) * (p - 2) * Qs B x y w w₀ a a' = p *
      ∑ a'' ∈ (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
        (fun a'' => ¬ low p n (z a'') = low p n (z a')),
        Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a' := by
  classical
  set W := Finset.univ.filter fun w₁ : ZMod (p ^ (n + 1)) => red p n w₁ = red p n w₀
  have hW : W.card = p := card_filter_red_eq _
  have hL : ∑ w₁ ∈ W, ∑ a'' ∈ A, Qs B x y w w₁ a a'' * Qs B x y w w₁ a'' a' =
      A.card * p * Qs B x y w w₀ a a' := by
    simp only [sum_Qs_mul_Qs hcol]
    rw [Finset.sum_congr rfl fun w₁ hw₁ => by
      rw [Qs_eq_of_red_eq hrow ha ha' hne (Finset.mem_filter.1 hw₁).2], Finset.sum_const, hW,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not A
      (fun a'' => low p n (z a'') = low p n (z a)),
    ← Finset.sum_filter_add_sum_filter_not (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a))
      (fun a'' => low p n (z a'') = low p n (z a'))] at hL
  have h1 : ∑ a'' ∈ A.filter (fun a'' => low p n (z a'') = low p n (z a)),
      ∑ w₁ ∈ W, Qs B x y w w₁ a a'' * Qs B x y w w₁ a'' a' = A.card * Qs B x y w w₀ a a' := by
    rw [← sum_Ts_mul_Qs (a' := a') hrow hcol ha w₀]
    refine Finset.sum_congr rfl fun a'' ha'' => ?_
    obtain ⟨ha''A, h2⟩ := Finset.mem_filter.1 ha''
    rw [Finset.sum_congr rfl fun w₁ hw₁ => by
      rw [Qs_eq_of_red_eq hrow ha''A ha' (by rwa [h2]) (Finset.mem_filter.1 hw₁).2],
      ← Finset.sum_mul, sum_Qs_fiber]
  have h2 : ∑ a'' ∈ (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
      (fun a'' => low p n (z a'') = low p n (z a')),
      ∑ w₁ ∈ W, Qs B x y w w₁ a a'' * Qs B x y w w₁ a'' a' = A.card * Qs B x y w w₀ a a' := by
    have hfil : (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
        (fun a'' => low p n (z a'') = low p n (z a')) =
          A.filter (fun a'' => low p n (z a'') = low p n (z a')) := by
      ext a''
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h3, -⟩, h4⟩
        exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨⟨h3, by rw [h4]; exact Ne.symm hne⟩, h4⟩
    rw [hfil, ← sum_Qs_mul_Ts (a := a) hrow hcol ha' w₀]
    refine Finset.sum_congr rfl fun a'' ha'' => ?_
    obtain ⟨ha''A, h3⟩ := Finset.mem_filter.1 ha''
    rw [Finset.sum_congr rfl fun w₁ hw₁ => by
      rw [Qs_eq_of_red_eq hrow ha ha''A (by rwa [h3]) (Finset.mem_filter.1 hw₁).2],
      ← Finset.mul_sum, sum_Qs_fiber]
  have h3 : ∑ a'' ∈ (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
      (fun a'' => ¬ low p n (z a'') = low p n (z a')),
      ∑ w₁ ∈ W, Qs B x y w w₁ a a'' * Qs B x y w w₁ a'' a' = p *
        ∑ a'' ∈ (A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
          (fun a'' => ¬ low p n (z a'') = low p n (z a')),
          Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a'' ha'' => ?_
    obtain ⟨⟨ha''A, h4⟩, h5⟩ := Finset.mem_filter.1 ha'' |>.imp_left Finset.mem_filter.1
    rw [Finset.sum_congr rfl fun w₁ hw₁ => by
      rw [Qs_eq_of_red_eq hrow ha ha''A (Ne.symm h4) (Finset.mem_filter.1 hw₁).2,
        Qs_eq_of_red_eq hrow ha''A ha' h5 (Finset.mem_filter.1 hw₁).2], Finset.sum_const, hW,
      nsmul_eq_mul]
  rw [h1, h2, h3] at hL
  linear_combination -hL

/-- **Step 3, the end.** Between two blocks, `E = 0`. -/
theorem Qs_eq_zero (hp2 : p ≠ 2) (hk : ¬ p ∣ A.card) (hrow : RowOrth A B x y (n + 1) z w)
    (hcol : ColOrth A B x y (n + 1) z w) {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : low p n (z a) ≠ low p n (z a')) (w₀ : ZMod (p ^ (n + 1))) :
    Qs B x y w w₀ a a' = 0 := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; lia
  have hcop : ∀ l, IsCoprime ((A.card * (p - 2) : ℕ) : ℤ) ((p : ℤ) ^ l) := fun l => by
    rw [← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_mul_iff_left.2 ⟨?_, ?_⟩)
    · exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hk).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
        (Nat.not_dvd_of_pos_of_lt (by lia) (by lia))).symm
  have h0 : ∀ w₀ a a', IsPMul b p 0 (Qs B x y w w₀ a a') := fun _ _ _ =>
    isPMul_sum _ fun _ _ => isPMul_zero_stdAddChar _
  have hall : ∀ l, ∀ w₀, ∀ a ∈ A, ∀ a' ∈ A, low p n (z a) ≠ low p n (z a') →
      IsPMul b p l (Qs B x y w w₀ a a') := by
    intro l
    induction l with
    | zero => exact fun w₀ a _ a' _ _ => h0 w₀ a a'
    | succ l ih =>
      intro w₀ a ha a' ha' hne
      have hsum := isPMul_sum ((A.filter fun a'' => ¬ low p n (z a'') = low p n (z a)).filter
          (fun a'' => ¬ low p n (z a'') = low p n (z a'))) (N := b) (c := p) (l := l + l)
        (g := fun a'' => Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a') fun a'' ha'' => by
          obtain ⟨⟨ha''A, h1⟩, h2⟩ := Finset.mem_filter.1 ha'' |>.imp_left Finset.mem_filter.1
          exact (ih w₀ a ha a'' ha''A (Ne.symm h1)).mul (ih w₀ a'' ha''A a' ha' h2)
      have hsum' : IsPMul b p (l + l + 1) ((p : ℂ) * ∑ a'' ∈ (A.filter fun a'' =>
          ¬ low p n (z a'') = low p n (z a)).filter (fun a'' => ¬ low p n (z a'') = low p n (z a')),
          Qs B x y w w₀ a a'' * Qs B x y w w₀ a'' a') := by
        obtain ⟨f, hf⟩ := hsum
        exact ⟨f, by rw [hf, pow_succ]; ring⟩
      rw [← card_mul_Qs_eq_sum hrow hcol ha ha' hne w₀] at hsum'
      have h3 : (A.card : ℂ) * (p - 2) = ((A.card * (p - 2) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by lia : 2 ≤ p)]
        ring
      rw [h3] at hsum'
      exact (IsPMul.of_intCast_mul (hcop _) (h0 w₀ a a') hsum').mono (by lia)
  exact eq_zero_of_forall_isPMul hp.out.two_le fun l => hall l w₀ a ha a' ha' hne

/-- **Step 4, the rows.** Removing the lowest digit of `z` and the highest of `w` keeps the
orthogonality of the rows. -/
theorem rowOrth_reduce (hp2 : p ≠ 2) (hk : ¬ p ∣ A.card) (hrow : RowOrth A B x y (n + 1) z w)
    (hcol : ColOrth A B x y (n + 1) z w) :
    RowOrth A B x y n (fun a => (((z a).val / p : ℕ) : ZMod (p ^ n))) (fun β => red p n (w β)) := by
  classical
  intro u hu a ha a' ha' haa
  beta_reduce
  by_cases heq : low p n (z a) = low p n (z a')
  · have hmod : (z a).val % p = (z a').val % p :=
      (dvd_val_sub_iff (dvd_pow_self p n.succ_ne_zero) _ _).1
        ((low_eq_zero_iff _).1 (by rw [map_sub, heq, sub_self]))
    have hsplit : ∀ t : ZMod (p ^ (n + 1)), t = (p : ZMod (p ^ (n + 1))) *
        ((t.val / p : ℕ) : ZMod (p ^ (n + 1))) + ((t.val % p : ℕ) : ZMod (p ^ (n + 1))) := by
      intro t
      have h := congrArg (Nat.cast : ℕ → ZMod (p ^ (n + 1))) (Nat.div_add_mod t.val p)
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at h
      exact h.symm
    have hz : z a - z a' = ((p : ZMod (p ^ (n + 1))) *
        ((((z a).val / p : ℕ) : ZMod (p ^ (n + 1))) - (((z a').val / p : ℕ) : ZMod (p ^ (n + 1))))) := by
      conv_lhs => rw [hsplit (z a), hsplit (z a')]
      rw [hmod]
      ring
    have hchar : ∀ β, stdAddChar ((u : ZMod (p ^ n)) *
        ((((z a).val / p : ℕ) : ZMod (p ^ n)) - (((z a').val / p : ℕ) : ZMod (p ^ n))) *
          red p n (w β)) = stdAddChar ((u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) := by
      intro β
      have h1 := stdAddChar_mul_mul (N := p ^ (n + 1)) (M := p ^ n) (l := p) (pow_succ' p n)
        (pow_dvd_pow p n.le_succ) ((u : ZMod (p ^ (n + 1))) *
          ((((z a).val / p : ℕ) : ZMod (p ^ (n + 1))) - (((z a').val / p : ℕ) : ZMod (p ^ (n + 1)))) *
            w β) 1
      simp only [Int.cast_one, mul_one, map_mul, map_sub, map_natCast] at h1
      rw [hz, ← h1]
      congr 1
      push_cast
      ring
    simp_rw [hchar]
    exact hrow u hu a ha a' ha' haa
  · rw [← Finset.sum_fiberwise B (fun β => red p n (w β))]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.1 hβ).2], ← Finset.mul_sum]
    have hT : Ts B x y w g a a' = 0 := by
      rw [← sum_Qs_fiber]
      exact Finset.sum_eq_zero fun w₀ _ => Qs_eq_zero hp2 hk hrow hcol ha ha' heq w₀
    rw [Ts] at hT
    rw [hT, mul_zero]

end Step

/-! ### The induction -/

section Induction

variable {ι κ : Type*} {p b : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι}
  {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b}

/-- **Step 4, the columns.** Orthogonal rows give orthogonal columns: the matrix is square. -/
theorem colOrth_of_rowOrth {m : ℕ} (hcard : A.card = B.card) {z : ι → ZMod (p ^ m)}
    {w : κ → ZMod (p ^ m)} (hrow : RowOrth A B x y m z w) : ColOrth A B x y m z w := by
  classical
  by_cases hk0 : A.card = 0
  · intro β _ β' _ _
    rw [Finset.card_eq_zero.1 hk0, Finset.sum_empty]
  have hk : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  let M : Matrix A B ℂ := Matrix.of fun i j => entry x y z w i j
  have hMM : M * M.conjTranspose = (A.card : ℂ) • 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, M, entry_mul_conj]
    rw [Finset.sum_coe_sort B (fun β => stdAddChar ((z i - z i') * w β) * cc x y i i' β)]
    split_ifs with hii
    · simp [hii, cc, hcard]
    · simpa using hrow 1 hp.out.not_dvd_one i i.2 i' i'.2 (fun h => hii (Subtype.ext h))
  have h1 : ((A.card : ℂ)⁻¹ • M) * M.conjTranspose = 1 := by
    rw [Matrix.smul_mul, hMM, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simpa using hcard))).1 h1
  intro β hβ β' hβ' hne
  have h3 := congrFun (congrFun h2 ⟨β', hβ'⟩) ⟨β, hβ⟩
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply,
    ite_eq_right (fun h => hne (congrArg Subtype.val h).symm), Matrix.mul_apply, smul_eq_mul,
    mul_eq_zero] at h3
  rw [← h3.resolve_left (inv_ne_zero hk), ← Finset.sum_coe_sort A]
  exact Finset.sum_congr rfl fun a _ => by rw [← entry_mul_conj', mul_comm]; rfl

/-- **The induction on the power of `p`.** -/
theorem sum_cc_eq_zero (hp2 : p ≠ 2) (hk : ¬ p ∣ A.card) (hcard : A.card = B.card) :
    ∀ (n : ℕ) (z : ι → ZMod (p ^ n)) (w : κ → ZMod (p ^ n)), RowOrth A B x y n z w →
      ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∑ β ∈ B, cc x y a a' β = 0 := by
  intro n
  induction n with
  | zero =>
    intro z w hrow a ha a' ha' haa
    have h0 : ∀ t : ZMod (p ^ 0), t = 0 := fun t => (ZMod.val_eq_zero t).1
      (Nat.lt_one_iff.1 (lt_of_lt_of_eq (ZMod.val_lt t) (pow_zero p)))
    have := hrow 1 (Nat.Prime.not_dvd_one hp.out) a ha a' ha' haa
    rw [Finset.sum_congr rfl fun β _ => by
      rw [h0 (((1 : ℕ) : ZMod (p ^ 0)) * (z a - z a') * w β), AddChar.map_zero_eq_one,
        one_mul]] at this
    exact this
  | succ n ih =>
    intro z w hrow a ha a' ha' haa
    have hcol := colOrth_of_rowOrth hcard hrow
    exact ih _ _ (rowOrth_reduce hp2 hk hrow hcol) a ha a' ha' haa

end Induction

/-! ### Back to the cycle `ℤ/p^e b` -/

section Cycle

variable {p e b : ℕ} [hp : Fact p.Prime] [NeZero b]

/-- An inverse of `b` modulo `p ^ e`, as a number. -/
noncomputable def invB (p e b : ℕ) : ℕ := ((b : ZMod (p ^ e))⁻¹).val

theorem one_sub_eB (hpb : p.Coprime b) :
    1 - eB (p ^ e) b = ((b * invB p e b : ℕ) : ZMod (p ^ e * b)) := by
  have hpb' : (p ^ e).Coprime b := hpb.pow_left e
  rw [eq_iff_modP_modB hpb', map_sub, map_sub, map_one, map_one, modP_eB, modB_eB hpb',
    map_natCast, map_natCast, Nat.cast_mul, Nat.cast_mul, invB, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, sub_zero, sub_self]
  exact ⟨(ZMod.coe_mul_inv_eq_one b hpb'.symm).symm, rfl⟩

/-- The character of `ℤ/p^e b`, in coordinates modulo `p ^ e` and `b`. -/
theorem stdAddChar_eq_mul (hpb : p.Coprime b) (t : ZMod (p ^ e * b)) :
    stdAddChar t = stdAddChar (modP (p ^ e) b t * (invB p e b : ZMod (p ^ e))) *
      stdAddChar (modB (p ^ e) b t * (invP (p ^ e) b : ZMod b)) := by
  have h1 : t = t * (1 - eB (p ^ e) b) + t * eB (p ^ e) b := by ring
  have h2 := stdAddChar_mul_mul (N := p ^ e * b) (M := p ^ e) (l := b) (mul_comm _ _)
    (dvd_mul_right _ _) t (invB p e b : ℤ)
  push_cast at h2
  conv_lhs => rw [h1]
  rw [AddChar.map_add_eq_mul, stdAddChar_mul_eB, one_sub_eB hpb, Nat.cast_mul, h2]

theorem dvd_card_of_modB_eq_zero_pow {X : Finset (ZMod (p ^ e * b))} {ξ : ZMod (p ^ e * b)}
    (hξ : ξ ≠ 0) (hb : modB (p ^ e) b ξ = 0) (h : ∑ y ∈ X, stdAddChar (y * ξ) = 0) :
    p ∣ X.card := by
  have h1 : ∑ y ∈ X, stdAddChar (-(y * -ξ)) = 0 := by simpa using h
  rw [sum_stdAddChar_neg_eq_zero_iff] at h1
  have hbv : b ∣ (-ξ).val := (dvd_val_iff (dvd_mul_left b (p ^ e)) _).2
    (by rw [map_neg, hb, neg_zero])
  obtain ⟨v, hv, -, hq⟩ := exists_gcd_eq_of_dvd hp.out (Nat.pos_of_ne_zero (NeZero.ne b))
    (neg_ne_zero.2 hξ) hbv
  rw [hq] at h1
  obtain ⟨j, hj⟩ : ∃ j, e - v = j + 1 := ⟨e - v - 1, by lia⟩
  rw [hj] at h1
  have hev := Polynomial.eval_dvd (x := (1 : ℤ)) h1
  rw [eval_one_cyclotomic_prime_pow, eval_one_setMaskPoly] at hev
  exact_mod_cast hev

theorem injOn_modB_of_not_dvd_pow {X Y : Finset (ZMod (p ^ e * b))}
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∑ x ∈ X, stdAddChar (x * (y - y')) = 0)
    (hk : ¬ p ∣ X.card) : Set.InjOn (modB (p ^ e) b) Y := by
  intro y hy y' hy' hyy
  by_contra hne
  exact hk (dvd_card_of_modB_eq_zero_pow (sub_ne_zero.2 hne) (by rw [map_sub, hyy, sub_self])
    (h y hy y' hy' hne))

/-- The orthogonality of the rows of `X` over `Y` in `ℤ/p^e b`, in coordinates, for every twist
`u` prime to `p`: the columns carry the inverses of `b` and `p ^ e` (`invB`, `invP`). -/
theorem rowOrth_coords (hpb : p.Coprime b) {X Y : Finset (ZMod (p ^ e * b))}
    (ho : ∀ s ∈ X, ∀ s' ∈ X, s ≠ s' → ∑ t ∈ Y, stdAddChar (t * (s - s')) = 0) :
    RowOrth X Y (modB (p ^ e) b) (fun t => modB (p ^ e) b t * (invP (p ^ e) b : ZMod b)) e
      (modP (p ^ e) b) (fun t => modP (p ^ e) b t * (invB p e b : ZMod (p ^ e))) := by
  have hpb' : (p ^ e).Coprime b := hpb.pow_left e
  intro u hu a ha a' ha' haa
  obtain ⟨U, hUp, hUb⟩ : ∃ U, U ≡ u [MOD p ^ e] ∧ U ≡ 1 [MOD b] :=
    ⟨_, (Nat.chineseRemainder hpb' u 1).2⟩
  have hcop : U.Coprime (p ^ e * b) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hUp.gcd_eq]
      exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hu).symm
    · rw [Nat.Coprime, hUb.gcd_eq, Nat.gcd_one_left]
  have hU1 : modP (p ^ e) b (U : ZMod (p ^ e * b)) = (u : ZMod (p ^ e)) := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hUp
  have hU2 : modB (p ^ e) b (U : ZMod (p ^ e * b)) = 1 := by
    rw [map_natCast, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hUb
  have h0 := sum_stdAddChar_mul_natCast_mul hcop (ho a ha a' ha' haa)
  rw [← h0]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [stdAddChar_eq_mul hpb, cc]
  simp only [map_mul, map_sub, hU1, hU2]
  congr 1 <;> congr 1 <;> ring

/-- The same with the inverses on the rows. -/
theorem rowOrth_coords' (hpb : p.Coprime b) {X Y : Finset (ZMod (p ^ e * b))}
    (ho : ∀ s ∈ X, ∀ s' ∈ X, s ≠ s' → ∑ t ∈ Y, stdAddChar (t * (s - s')) = 0) :
    RowOrth X Y (fun t => modB (p ^ e) b t * (invP (p ^ e) b : ZMod b)) (modB (p ^ e) b) e
      (fun t => modP (p ^ e) b t * (invB p e b : ZMod (p ^ e))) (modP (p ^ e) b) := by
  intro u hu a ha a' ha' haa
  rw [← rowOrth_coords hpb ho u hu a ha a' ha' haa]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [cc, cc]
  congr 1 <;> congr 1 <;> ring

/-- The two relations of a spectral pair, in coordinates. -/
theorem rowOrth_of_isSpectralPair (hpb : p.Coprime b) {A B : Finset (ZMod (p ^ e * b))}
    (h : ZMod.IsSpectralPair A B) :
    RowOrth A B (modB (p ^ e) b) (fun t => modB (p ^ e) b t * (invP (p ^ e) b : ZMod b)) e
      (modP (p ^ e) b) (fun t => modP (p ^ e) b t * (invB p e b : ZMod (p ^ e))) ∧
    RowOrth B A (fun t => modB (p ^ e) b t * (invP (p ^ e) b : ZMod b)) (modB (p ^ e) b) e
      (fun t => modP (p ^ e) b t * (invB p e b : ZMod (p ^ e))) (modP (p ^ e) b) :=
  ⟨rowOrth_coords hpb fun _ hs _ hs' => h.symm.sum_stdAddChar_sub_eq_zero hs hs',
    rowOrth_coords' hpb fun _ hs _ hs' => h.sum_stdAddChar_sub_eq_zero hs hs'⟩

/-- **The image modulo `b` of a spectral set of `ℤ/p^e b` is spectral**, if `p` is odd and does
not divide its size; the spectrum of the image depends only on that of the set. -/
theorem isSpectralPair_image_modB_pow (hp2 : p ≠ 2) (hpb : p.Coprime b)
    {A B : Finset (ZMod (p ^ e * b))} (h : ZMod.IsSpectralPair A B) (hk : ¬ p ∣ A.card) :
    Set.InjOn (modB (p ^ e) b) A ∧ ZMod.IsSpectralPair (A.image (modB (p ^ e) b))
      (B.image fun β => modB (p ^ e) b β * (invP (p ^ e) b : ZMod b)) := by
  classical
  have hpb' : (p ^ e).Coprime b := hpb.pow_left e
  have hkB : ¬ p ∣ B.card := h.card_eq ▸ hk
  have hinjA := injOn_modB_of_not_dvd_pow (fun y hy y' hy' hne =>
    h.symm.sum_stdAddChar_sub_eq_zero hy hy' hne) hkB
  have hinjB := injOn_modB_of_not_dvd_pow (fun y hy y' hy' hne =>
    h.sum_stdAddChar_sub_eq_zero hy hy' hne) hk
  -- the coordinates
  set v := (invB p e b : ZMod (p ^ e))
  set v' := (invP (p ^ e) b : ZMod b)
  have hrow := (rowOrth_of_isSpectralPair hpb h).1
  have hsum := sum_cc_eq_zero hp2 hk h.card_eq e _ _ hrow
  set w : ZMod b := v'
  have hw : IsUnit w := by
    rw [show w = ((p ^ e : ℕ) : ZMod b)⁻¹ by simp [w, v', invP]]
    exact IsUnit.of_mul_eq_one ((p ^ e : ℕ) : ZMod b)
      (by rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one _ hpb')
  have hinjΛ : Set.InjOn (fun β => modB (p ^ e) b β * w) B := fun β hβ β' hβ' hbb =>
    hinjB hβ hβ' (hw.mul_left_injective hbb)
  refine ⟨hinjA, ZMod.IsSpectralPair.symm (ZMod.isSpectralPair_iff.2 ⟨?_, ?_⟩)⟩
  · rw [Finset.card_image_of_injOn hinjΛ, Finset.card_image_of_injOn hinjA, h.card_eq]
  · intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl₁
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hl₂
    have hne' : a ≠ a' := fun h' => hne (by rw [h'])
    rw [Finset.sum_image hinjΛ, ← hsum a ha a' ha' hne']
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [cc]
    congr 1
    ring

end Cycle

end UnusedPrimePow

open UnusedPrime UnusedPrimePow in
/-- **An odd prime power that does not divide the size can be removed.** On a pulse cycle of
`N = p ^ e * b` pulses, `p` an odd prime prime to `b`, a nonempty spectral rhythm whose number of
onsets is prime to `p` tiles, if Fuglede's conjecture holds on `b` pulses. -/
theorem exists_isTiling_of_not_dvd_card_pow {N p e b : ℕ} [NeZero N] [NeZero b]
    (hN : N = p ^ e * b) (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b)
    (hF : FugledeOnClock b) {A B : Finset (ZMod N)} (hA : A.Nonempty)
    (h : ZMod.IsSpectralPair A B) (hk : ¬ p ∣ A.card) : ∃ C, IsTiling A C := by
  subst hN
  have := Fact.mk hp
  obtain ⟨hinj, hspec⟩ := isSpectralPair_image_modB_pow hp2 hpb h hk
  obtain ⟨T, hT⟩ := (hF _ (hA.image _)).2
    ((isSpectral_iff_zmod_isSpectral _).2 (ZMod.isSpectral_iff.2 ⟨_, hspec⟩))
  exact ⟨_, isTiling_of_image_castHom (dvd_mul_left b (p ^ e)) hinj hT⟩

/-- **An odd prime that does not divide the size can be removed.** On a pulse cycle of `N = p b`
pulses, `p` an odd prime prime to `b`, a nonempty spectral rhythm whose number of onsets is prime
to `p` tiles, if Fuglede's conjecture holds on `b` pulses. -/
theorem exists_isTiling_of_not_dvd_card {N p b : ℕ} [NeZero N] [NeZero b] (hN : N = p * b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpb : p.Coprime b) (hF : FugledeOnClock b)
    {A B : Finset (ZMod N)} (hA : A.Nonempty) (h : ZMod.IsSpectralPair A B)
    (hk : ¬ p ∣ A.card) : ∃ C, IsTiling A C :=
  exists_isTiling_of_not_dvd_card_pow (e := 1) (by rw [hN, pow_one]) hp hp2 hpb hF hA h hk

end TilingCanons
