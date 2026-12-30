module

public import KnownResults.Analysis.Fourier.FiniteSpectrumRational
public import Mathlib.Data.ZMod.Basic

/-!
# A real spectrum shared by finite sets of integers comes from one cycle

Finitely many sets of `p` integers have the same set `Γ` of `p` real frequencies as a spectrum. Then, for some `N`,
the sets stay apart modulo `N` and their images in `ℤ/N` have one spectrum in common
(`FiniteSpectrum.exists_cyclic_spectrum`). For music: rhythms on the endless line of pulses with one spectrum can
all be wrapped on one pulse cycle, and keep it.

The differences of `Γ` have a common denominator (`exists_denominator`); `N` is a multiple of it, larger than twice
every number in the sets.

## Source

D. E. Dutkay, C.-K. Lai, *Some reductions of the spectral set conjecture to integers*, Math. Proc. Cambridge
Philos. Soc. 156 (2014) 123–135, Thm 1.3(ii) (the rational spectrum); the statement for a family of sets is step
`R1.H4.R1.H1` of `Fuglede.FugledeConjecture.variants.dim_1` on Left to Solve.
-/

public section

namespace FiniteSpectrum

/-- `exp (2 π i a / N)` depends on `a` modulo `N` only. -/
theorem exp_int_div_congr {N : ℕ} [NeZero N] {a b : ℤ} (h : (a : ZMod N) = b) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / N)) =
      Complex.exp (2 * Real.pi * Complex.I * ((b : ℂ) / N)) := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).1 h
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-c, ?_⟩
  have : (b : ℂ) = a + N * c := by exact_mod_cast (by lia : b = a + N * c)
  rw [this]
  push_cast
  field_simp
  ring

/-- **One cycle for a family of finite sets with a common real spectrum.** -/
theorem exists_cyclic_spectrum {p : ℕ} (hp : 0 < p) {Γ : Finset ℝ} {𝒜 : Finset (Finset ℤ)} (hΓ : Γ.card = p)
    (h : ∀ S ∈ 𝒜, S.card = p ∧ ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
      ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (γ₁ - γ₂) * (k : ℝ)) = 0) :
    ∃ (N : ℕ) (_ : NeZero N) (Λ : Finset (ZMod N)), Λ.card = p ∧
      ∀ S ∈ 𝒜, Set.InjOn (fun k : ℤ => (k : ZMod N)) (S : Set ℤ) ∧
        ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
          ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I *
            (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * ((k : ZMod N).val : ℝ) / (N : ℝ))) = 0 := by
  classical
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · have : NeZero p := ⟨hp.ne'⟩
    exact ⟨p, this, Finset.univ, by simp [ZMod.card], by simp⟩
  have hne : Γ.Nonempty := Finset.card_pos.1 (hΓ ▸ hp)
  obtain ⟨N₀, hN₀, hcomm⟩ := exists_denominator hne ((h S₀ hS₀).1.trans hΓ.symm) (h S₀ hS₀).2
  obtain ⟨γ₀, hγ₀⟩ := hne
  -- a bound for the sizes of all the integers of the sets
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ S ∈ 𝒜, ∀ k ∈ S, k.natAbs ≤ m :=
    ⟨(𝒜.biUnion id).sup Int.natAbs, fun S hS k hk =>
      Finset.le_sup (f := Int.natAbs) (Finset.mem_biUnion.2 ⟨S, hS, hk⟩)⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = N₀ * (2 * m + 1) := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hNdef]; positivity
  have hN : NeZero N := ⟨hNpos.ne'⟩
  have hNle : 2 * m + 1 ≤ N := hNdef ▸ Nat.le_mul_of_pos_left _ hN₀
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hint : ∀ x ∈ Γ, ∃ n : ℤ, (N : ℝ) * (x - γ₀) = n := fun x hx => by
    obtain ⟨n, hn⟩ := hcomm x hx γ₀ hγ₀
    exact ⟨n * (2 * m + 1), by rw [hNdef]; push_cast; rw [← hn]; ring⟩
  choose! f hf using hint
  have key : ∀ S : Finset ℤ, ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ u v : ZMod N, u = (f x : ZMod N) →
      v = (f y : ZMod N) →
      ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I *
        (((u.val : ℝ) - (v.val : ℝ)) * ((k : ZMod N).val : ℝ) / (N : ℝ))) =
      ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (x - y) * (k : ℝ)) := by
    intro S x hx y hy u v hu hv
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := exp_int_div_congr (N := N) (a := ((u.val : ℤ) - v.val) * ((k : ZMod N).val : ℤ))
      (b := (f x - f y) * k) (by push_cast; simp [hu, hv])
    have h2 : ((f x : ℝ) - f y) = N * (x - y) := by rw [← hf x hx, ← hf y hy]; ring
    have h3 : ((f x : ℂ) - f y) = N * (x - y) := by exact_mod_cast congrArg Complex.ofReal h2
    push_cast at h1 ⊢
    rw [h1, h3]
    congr 1
    field_simp
  have hinj : Set.InjOn (fun x => (f x : ZMod N)) (Γ : Set ℝ) := fun x hx y hy hxy => by
    by_contra hne
    have h0 := (h S₀ hS₀).2 x hx y hy hne
    rw [← key S₀ x hx y hy (f x : ZMod N) (f x : ZMod N) rfl hxy] at h0
    simp [(h S₀ hS₀).1] at h0
    exact hp.ne' h0
  refine ⟨N, hN, Γ.image fun x => (f x : ZMod N), by rw [Finset.card_image_of_injOn hinj, hΓ],
    fun S hS => ⟨fun k hk l hl hkl => ?_, fun u hu v hv huv => ?_⟩⟩
  · have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub k l N).1 hkl
    have h1 := hm S hS k hk
    have h2 := hm S hS l hl
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> lia)
    lia
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    rw [key S x hx y hy _ _ rfl rfl]
    exact (h S hS).2 x hx y hy fun e => huv (by rw [e])

end FiniteSpectrum
