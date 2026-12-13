module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Combinatorics.Additive.Convolution

/-!
# The hexachord theorem seen in Fourier space, and Lewin's interval function

In music: on a note clock of `N` notes, the Fourier coefficients of a chord (the discrete Fourier
transform of its indicator) measure how much the chord leans towards each even division of the
octave. The notes a chord leaves out have exactly the opposite coefficients, except the zeroth
one (which counts notes), so the two have coefficients of the same size: when the chord holds
half the notes, a chord and its complement cannot be told apart by the sizes of their
coefficients. Those sizes are exactly the information held by the interval content (Lewin's
lemma), which gives Babbitt's hexachord theorem a second proof.

## Statement here

The indicator of `s : Finset (ZMod N)` is `(s : Set (ZMod N)).indicator 1`, with values in `ℂ`,
and `dft` is Mathlib's `ZMod.dft` (`𝓕 Φ k = ∑ j, e(-j k) Φ j`, the sign convention of Amiot's
book). Lewin's interval function between `A` and `B` (Lewin's `m`, Amiot's `IFunc(A, B)`), which
counts at `i` the pairs `(a, b) ∈ A × B` with `b - a = i`, is Mathlib's
`B.addConvolution (-A)`; the interval content of `A` is `A.addConvolution (-A)`.

* `ZMod.dft_one_apply_of_ne_zero`: the transform of the whole note clock vanishes off `0` (Mathlib's
  `AddChar.sum_mulShift` for the primitive `ZMod.stdAddChar`).
* `ZMod.dft_indicator_compl_apply_of_ne_zero`: at every `k ≠ 0`, the coefficient of the
  complement is minus that of the set.
* `ZMod.norm_dft_indicator_compl_of_ne_zero`, `ZMod.norm_dft_indicator_compl`: equal sizes at
  every `k ≠ 0`, and at every `k` when `2 |s| = N` (Babbitt's theorem as homometry).
* `ZMod.dft_addConvolution_neg`: Lewin's lemma, the transform of the interval function between
  `A` and `B` is `conj (𝓕 1_A) * 𝓕 1_B`; `ZMod.dft_addConvolution_neg_self`: the transform of the
  interval content of `A` is `‖𝓕 1_A‖²`. The one-set form is the Wiener–Khinchin identity on
  `ZMod N`, which PaperLib v4.36.0 has for any complex sequence, with its own conventions (a
  positive-frequency transform `ZMod.posDFT` and the autocorrelation `∑ g, X g * conj (X (g + k))`):
  `ZMod.dft_periodicAutocorr` in
  [`PaperLib/Combinatorics/LegendrePair/Autocorrelation.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/LegendrePair/Autocorrelation.lean).
  `KnownResults` cannot import PaperLib: ours is the Mathlib-only version, for indicators of sets
  and for two sets.
* `ZMod.addConvolution_neg_self_eq_iff_norm_dft_eq`: two sets have the same interval content iff
  their coefficients have the same sizes at every frequency (homometry).
* `ZMod.eq_of_addConvolution_neg_eq`: Lewin's 1959 theorem in its Fourier form: if `Q` and `R`
  have the same interval function with respect to `P`, and both have zero coefficients wherever
  `P` has, then `Q = R`. `ZMod.eq_of_addConvolution_neg_eq_of_dft_ne_zero`: a `P` whose
  coefficients never vanish recognises every set by its interval function with respect to `P`.

Lewin states his theorem for `N = 12` with five named properties of `P` (whole-tone scale,
diminished seventh chord, augmented triad, tritone, "exceptional"); his sketch identifies each
with the vanishing of coefficients of `P` (`k = 6, 4, 3, 2`; `k = 1` and `k = 5` together for
the exceptional one). We state the form with coefficients, for every `N`, and leave the
translation into the five properties (a finite computation on 12 notes) out.

## Sources

* D. Lewin, "Re: Intervallic relations between two collections of notes", *J. Music Theory* 3
  (1959) 298-301, [jstor 842856](https://www.jstor.org/stable/842856): the interval
  function `m` between two collections p. 299; the question (does the interval function with
  respect to `P` determine `Q`?) p. 299; the five properties and the
  theorem p. 300; the sketch of proof p. 301 (the interval function is a convolution in the
  group algebra of the residues mod 12, so its transform is the product of the transforms; the
  answer is yes where the transform of `P` does not vanish). Lewin's statement is for 12 notes
  and in terms of the five properties; ours is the Fourier form his sketch reduces it to.
* E. Amiot, *Music Through Fourier Space* (Springer, 2016),
  doi:[10.1007/978-3-319-45581-5](https://doi.org/10.1007/978-3-319-45581-5): Def 1.22 p. 14
  (interval function and interval content); Prop 1.15 pp. 10-11 (the transform of the whole note clock vanishes off `0`, so set and complement have opposite
  coefficients off `0`); Thm 1.24 p. 15 (Lewin's problem: `B` and `IFunc(A, B)` determine `A`
  unless a coefficient of `B` vanishes); Thm 1.25 p. 15-16 (Lewin's lemma, `IC_A` has transform
  `|F_A|²`); Def 1.26 p. 16 (homometry: same interval content, equivalently same `|F_A|`);
  Thm 1.27 and its proof p. 17; Thm 2.26 p. 41. Amiot's proof p. 17 says the complement's
  coefficient is opposite "even for the 0th coefficient" when `#A = n/2`; at `0` both are `n/2`,
  so they are equal, not opposite; the sizes agree, which is what the proof uses.

Ours: the Lean statements and proofs.
-/

@[expose] public section

open scoped Pointwise ComplexConjugate

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- The transform of the whole note clock (the constant `1`) vanishes at every nonzero frequency
(Amiot, Prop 1.15, p. 10). -/
theorem dft_one_apply_of_ne_zero {k : ZMod N} (hk : k ≠ 0) :
    dft (fun _ => (1 : ℂ)) k = 0 := by
  simp only [dft_apply, smul_eq_mul, mul_one, ← mul_neg]
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar N)]
  simp [hk]

/-- The transform of the whole note clock at `0` is the number of notes. -/
theorem dft_one_apply_zero : dft (fun _ => (1 : ℂ)) (0 : ZMod N) = N := by
  rw [dft_apply_zero]
  simp

/-- The transform of an indicator is the sum of the characters over the set (Amiot, p. 10). -/
theorem dft_indicator_apply (s : Finset (ZMod N)) (k : ZMod N) :
    dft ((s : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k =
      ∑ j ∈ s, stdAddChar (-(j * k)) := by
  rw [dft_apply, ← Finset.sum_indicator_subset (fun j => stdAddChar (-(j * k)))
    (Finset.subset_univ s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s <;> simp [hj]

/-- The zeroth coefficient of a set counts its notes (Amiot, Prop 1.15, p. 11). -/
theorem dft_indicator_apply_zero (s : Finset (ZMod N)) :
    dft ((s : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) 0 = s.card := by
  rw [dft_apply_zero, Finset.sum_indicator_subset _ (Finset.subset_univ s)]
  simp

/-- The indicator of the complement is `1` minus the indicator. -/
theorem indicator_compl_eq_sub (s : Finset (ZMod N)) :
    ((sᶜ : Finset (ZMod N)) : Set (ZMod N)).indicator (1 : ZMod N → ℂ) =
      (fun _ => (1 : ℂ)) - (s : Set (ZMod N)).indicator 1 := by
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

/-- **Complement in Fourier space** (Amiot, Prop 1.15, p. 10): at every nonzero frequency the
coefficient of the notes left out is minus the coefficient of the set. -/
theorem dft_indicator_compl_apply_of_ne_zero (s : Finset (ZMod N)) {k : ZMod N} (hk : k ≠ 0) :
    dft (((sᶜ : Finset (ZMod N)) : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k =
      -dft ((s : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k := by
  rw [indicator_compl_eq_sub, map_sub, Pi.sub_apply, dft_one_apply_of_ne_zero hk, zero_sub]

/-- At every nonzero frequency, a set and its complement have coefficients of the same size. -/
theorem norm_dft_indicator_compl_of_ne_zero (s : Finset (ZMod N)) {k : ZMod N} (hk : k ≠ 0) :
    ‖dft (((sᶜ : Finset (ZMod N)) : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k‖ =
      ‖dft ((s : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k‖ := by
  rw [dft_indicator_compl_apply_of_ne_zero s hk, norm_neg]

/-- **Babbitt's hexachord theorem as homometry** (Amiot, Thm 2.26 p. 41, Thm 1.27 p. 17): a set
holding half the note clock and its complement have coefficients of the same size at every
frequency. -/
theorem norm_dft_indicator_compl (s : Finset (ZMod N)) (h : 2 * s.card = N) (k : ZMod N) :
    ‖dft (((sᶜ : Finset (ZMod N)) : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k‖ =
      ‖dft ((s : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k‖ := by
  by_cases hk : k = 0
  · subst hk
    have hc : (sᶜ).card = s.card := by
      rw [Finset.card_compl, ZMod.card]
      omega
    rw [dft_indicator_apply_zero, dft_indicator_apply_zero, hc]
  · exact norm_dft_indicator_compl_of_ne_zero s hk

/-- **Lewin's lemma** (Lewin 1959, p. 301; Amiot, Thm 1.24-1.25 and their proof, pp. 15-16):
the transform of the interval function between `A` and `B` (at `i`, the pairs of `A × B` whose
interval `b - a` is `i`) is `conj (𝓕 1_A) * 𝓕 1_B`. -/
theorem dft_addConvolution_neg (A B : Finset (ZMod N)) (k : ZMod N) :
    dft (fun x => (B.addConvolution (-A) x : ℂ)) k =
      conj (dft ((A : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k) *
        dft ((B : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k := by
  have hcount : ∀ x, (B.addConvolution (-A) x : ℂ) =
      ∑ p ∈ B ×ˢ A, if p.1 + -p.2 = x then (1 : ℂ) else 0 := by
    intro x
    rw [← Finset.card_add_neg_eq_addConvolution_neg, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [dft_indicator_apply, dft_indicator_apply, dft_apply, map_sum (starRingEnd ℂ),
    Finset.sum_mul_sum]
  calc ∑ x, stdAddChar (-(x * k)) • (B.addConvolution (-A) x : ℂ)
      = ∑ x, ∑ p ∈ B ×ˢ A, if p.1 + -p.2 = x then stdAddChar (-(x * k)) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hcount, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
    _ = ∑ p ∈ B ×ˢ A, ∑ x, if p.1 + -p.2 = x then stdAddChar (-(x * k)) else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ B ×ˢ A, stdAddChar (-((p.1 + -p.2) * k)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact Fintype.sum_ite_eq _ _
    _ = ∑ b ∈ B, ∑ a ∈ A, conj (stdAddChar (-(a * k))) * stdAddChar (-(b * k)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        show stdAddChar (-((b + -a) * k)) = _
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
        congr 1
        ring
    _ = ∑ a ∈ A, ∑ b ∈ B, conj (stdAddChar (-(a * k))) * stdAddChar (-(b * k)) :=
        Finset.sum_comm

/-- **Lewin's lemma for one set** (Amiot, Thm 1.25, p. 15): the transform of the interval
content of `A` is the squared size of the coefficients of `A`. -/
theorem dft_addConvolution_neg_self (A : Finset (ZMod N)) (k : ZMod N) :
    dft (fun x => (A.addConvolution (-A) x : ℂ)) k =
      (‖dft ((A : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k‖ : ℂ) ^ 2 := by
  rw [dft_addConvolution_neg, Complex.conj_mul']

/-- **Homometry** (Amiot, Def 1.26, p. 16): two sets have the same interval content iff their
Fourier coefficients have the same sizes at every frequency. -/
theorem addConvolution_neg_self_eq_iff_norm_dft_eq (A B : Finset (ZMod N)) :
    A.addConvolution (-A) = B.addConvolution (-B) ↔
      ∀ k, ‖dft ((A : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k‖ =
        ‖dft ((B : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k‖ := by
  constructor
  · intro h k
    have h2 := dft_addConvolution_neg_self A k
    rw [h, dft_addConvolution_neg_self B k] at h2
    norm_cast at h2
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2).symm
  · intro h
    have hd : dft (fun x => (A.addConvolution (-A) x : ℂ)) =
        dft (fun x => (B.addConvolution (-B) x : ℂ)) := by
      funext k
      rw [dft_addConvolution_neg_self, dft_addConvolution_neg_self, h k]
    have he := (dft : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ)).injective hd
    funext x
    exact Nat.cast_injective (R := ℂ) (congrFun he x)

/-- **Lewin's theorem** (Lewin 1959, p. 300, in the Fourier form of his sketch p. 301; Amiot,
Thm 1.24, p. 15): if `Q` and `R` have the same interval function with respect to `P`, and the
coefficients of `Q` and of `R` vanish wherever those of `P` do, then `Q = R`. -/
theorem eq_of_addConvolution_neg_eq (P Q R : Finset (ZMod N))
    (hQ : ∀ k, dft ((P : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k = 0 →
      dft ((Q : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k = 0)
    (hR : ∀ k, dft ((P : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k = 0 →
      dft ((R : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k = 0)
    (h : Q.addConvolution (-P) = R.addConvolution (-P)) : Q = R := by
  have hF : dft ((Q : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) =
      dft ((R : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) := by
    funext k
    by_cases hk : dft ((P : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k = 0
    · rw [hQ k hk, hR k hk]
    · have h1 := dft_addConvolution_neg P Q k
      rw [h, dft_addConvolution_neg P R k] at h1
      have hc : conj (dft ((P : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k) ≠ 0 :=
        (map_ne_zero _).mpr hk
      exact (mul_left_cancel₀ hc h1).symm
  have hI := (dft : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ)).injective hF
  ext x
  have hx := congrFun hI x
  by_cases hq : x ∈ Q <;> by_cases hr : x ∈ R <;> simp [hq, hr] at hx ⊢

/-- **Lewin's special case** (Lewin 1959, p. 301; Amiot, Thm 1.24, p. 15): when no coefficient
of `P` vanishes, every set is determined by its interval function with respect to `P`. -/
theorem eq_of_addConvolution_neg_eq_of_dft_ne_zero (P Q R : Finset (ZMod N))
    (hP : ∀ k, dft ((P : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) k ≠ 0)
    (h : Q.addConvolution (-P) = R.addConvolution (-P)) : Q = R :=
  eq_of_addConvolution_neg_eq P Q R (fun k hk => absurd hk (hP k))
    (fun k hk => absurd hk (hP k)) h

end ZMod
