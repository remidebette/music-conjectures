module

public import MusicConjectures.Chords.BCINotePairs

/-!
# A multiplier for the signs of a half chord

`exists_sign_mul_eq`. Let `n = 2 (p + 1)`, `p` an odd prime that does not divide `n`, and let
`g : ZMod n → ℤ` be `0` at `0` and at half an octave `h`, `1` or `-1` at the other notes, with
`g (x + h) = - g x`, and with `∑ x, g (x + d) g x = 0` for the intervals `d` other than `0`, `h`.
Then `g (p x) = g x` for every `x`, or `g (p x) = - g x` for every `x`.

These are the signs of a half chord (`BCINotePairs.lean`); a row of `g` on `p + 1` successive notes
is the first row of a conference matrix of order `p + 1` that is a negacyclic matrix (P. Delsarte,
J. M. Goethals, J. J. Seidel, *Orthogonal matrices with zero diagonal. II*, Canad. J. Math. 23
(1971), 816–832). The proof is the multiplier argument of
`KnownResults/Combinatorics/Additive/CyclicMultiplier.lean`: the correlations of `x ↦ g (p⁻¹ x)`
with `g` are multiples of `2 p`, and at most `2 p`.

The proof on paper is in `notes/problems/bci-cyclic-step.md`, section 8, lemma 8.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Finset MultiplierAux AddMonoidAlgebra

variable {n w : ℕ} [NeZero n] [NeZero w] {π : ZMod n →+* ZMod w} {h : ZMod n}

/-- **The multiplier `p`** of the signs of a half chord on `2 (p + 1)` notes. -/
theorem exists_sign_mul_eq (hπ : PairMap π h) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : n = 2 * (p + 1)) (hpn : p.Coprime n) {g : ZMod n → ℤ} (hg : ∀ x, g (x + h) = -g x)
    (h0 : ∀ x, π x = 0 → g x = 0) (h1 : ∀ x, π x ≠ 0 → g x = 1 ∨ g x = -1)
    (hc : ∀ d, π d ≠ 0 → ∑ x, g (x + d) * g x = 0) :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ x, g x = η * g (p * x) := by
  classical
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : IsUnit (((p : ℤ)) : ZMod n) := by
    rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime p n).2 hpn
  have hph : (p : ZMod n) * h = h := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    rw [ht]
    push_cast
    linear_combination (t : ZMod n) * hπ.add_self
  -- the sum of the squares
  have hsq : ∑ x, g x * g x = 2 * p := by
    have e1 : ∀ x, g x * g x = if x ∈ ({0, h} : Finset (ZMod n))ᶜ then 1 else 0 := fun x => by
      by_cases hx : π x = 0
      · have := (hπ.ker x).1 hx
        rw [h0 x hx, ite_eq_right (by simpa [← or_iff_not_imp_left] using this)]; rfl
      · have := (hπ.ker x).not.1 hx
        rw [ite_eq_left (by simpa using this)]
        rcases h1 x hx with e | e <;> rw [e] <;> rfl
    simp_rw [e1]
    rw [sum_boole, filter_mem_eq_inter, univ_inter, card_compl, card_pair hπ.ne.symm, ZMod.card, hn]
    push_cast [show 2 ≤ 2 * (p + 1) by omega]
    ring
  set A := ofFun g with hAdef
  have hAB : A * dil (-1) A = ((2 * p : ℤ) : ℤ[ZMod n]) * (single 0 1 - single h 1) := by
    ext d
    rw [hAdef, coeff_mul_dil_neg, coeff_intCast_mul, coeff_sub, sub_apply, coeff_single,
      coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hd : π d = 0
    · rcases (hπ.ker d).1 hd with rfl | rfl
      · simp only [add_zero, hsq, ite_true, ite_eq_right hπ.ne.symm]; ring
      · simp only [hg, neg_mul, sum_neg_distrib, hsq, ite_true, ite_eq_right hπ.ne]; ring
    · have := (hπ.ker d).not.1 hd
      rw [not_or] at this
      rw [hc d hd, ite_eq_right this.1, ite_eq_right this.2]; ring
  -- the function `g (p⁻¹ x)`
  set f : ZMod n → ℤ := fun x => (dil p A).coeff x with hf
  have hfA : ofFun f = dil p A := ofFun_coeff _
  have hfg : ∀ y, f (p * y) = g y := fun y => by
    have := coeff_dil_ofFun hu g y
    rwa [zsmul_eq_mul, Int.cast_natCast] at this
  have hsurj : ∀ x : ZMod n, ∃ y, x = p * y := fun x => by
    obtain ⟨u, hu⟩ := hu
    rw [Int.cast_natCast] at hu
    exact ⟨↑u⁻¹ * x, by rw [← hu, Units.mul_inv_cancel_left]⟩
  have hπp : ∀ y, π (p * y) = 0 ↔ π y = 0 := fun y => by
    constructor
    · intro hy
      rcases (hπ.ker _).1 hy with e | e
      · have := (hu.mul_right_eq_zero (b := y)).1 (by rw [Int.cast_natCast, e])
        rw [this, map_zero]
      · have := (hu.mul_right_eq_zero (b := y - h)).1 (by
          rw [Int.cast_natCast, mul_sub, e, hph, sub_self])
        rw [sub_eq_zero.1 this, hπ.map_half]
    · intro hy; rw [map_mul, hy, mul_zero]
  have hfh : ∀ x, f (x + h) = -f x := fun x => by
    obtain ⟨y, rfl⟩ := hsurj x
    conv_lhs => rw [← hph, ← mul_add, hfg, hg]
    rw [hfg]
  have hf0 : ∀ x, π x = 0 → f x = 0 := fun x hx => by
    obtain ⟨y, rfl⟩ := hsurj x
    rw [hfg, h0 y ((hπp y).1 hx)]
  have hf1 : ∀ x, π x ≠ 0 → f x = 1 ∨ f x = -1 := fun x hx => by
    obtain ⟨y, rfl⟩ := hsurj x
    rw [hfg]
    exact h1 y ((hπp y).not.1 hx)
  -- its correlations with `g`
  let D : ZMod n → ℤ := fun e => ∑ x, f (x + e) * g x
  have hD : ∀ e, (dil p A * dil (-1) A).coeff e = D e := fun e => by
    rw [← hfA, hAdef, coeff_mul_dil_neg]
  have hpD : ∀ e, (p : ℤ) ∣ D e := by
    have hd := pow_dvd_map_mul (S := ℤ[ZMod n]) (p := p) (N := n.totient)
      (Nat.one_lt_pow (Nat.totient_pos.2 (NeZero.pos n)).ne' hp.one_lt)
      (fun x hx => intCast_mul_right_cancel (m := p) hp0 (by rw [Int.cast_natCast, hx, mul_zero]))
      (dil p) (fun x => by simpa using dvd_dil_sub_pow hp 1 x)
      (fun x => by
        have h1 := dvd_dil_sub_pow hp n.totient x
        have h2 : dil ((p ^ n.totient : ℕ) : ℤ) x = x := by
          have h3 : ((p ^ n.totient : ℕ) : ZMod n) = 1 := by
            have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hpn)
            simpa using this
          induction x using induction_linear with
          | zero => simp
          | add x y hx hy =>
            rw [map_add, hx (dvd_dil_sub_pow hp _ x), hy (dvd_dil_sub_pow hp _ y)]
          | single x c => rw [dil_single, natCast_zsmul, nsmul_eq_mul, h3, one_mul]
        rw [h2] at h1
        rwa [← dvd_neg, neg_sub] at h1)
      (dil (-1) A) 1 A ⟨2 * (single 0 1 - single h 1), by rw [hAB]; push_cast; ring⟩
    intro e
    obtain ⟨c, hc⟩ := hd
    have := congrArg (fun z => z.coeff e) hc
    simp only [hD, pow_one] at this
    rw [← Int.cast_natCast (R := ℤ[ZMod n]), coeff_intCast_mul] at this
    exact ⟨_, this⟩
  have h2D : ∀ e, (2 : ℤ) ∣ D e := fun e => by
    obtain ⟨s, -, hs⟩ := hπ.sum_eq (fun x => f (x + e) * g x) fun x => by
      rw [add_right_comm, hfh, hg]; ring
    exact ⟨_, hs⟩
  -- one of them is not 0
  obtain ⟨e, he⟩ : ∃ e, D e ≠ 0 := by
    by_contra! hc0
    have h3 : dil p A * dil (-1) A = 0 := by
      ext e; rw [hD, hc0]; rfl
    have h4 : dil p A * (((2 * p : ℤ) : ℤ[ZMod n]) * (single 0 1 - single h 1)) = 0 := by
      rw [← hAB, mul_left_comm, h3, mul_zero]
    have h5 : ∀ x, f x = 0 := fun x => by
      have h6 : ((2 * p : ℤ) : ℤ[ZMod n]) * (dil p A * single 0 1 - dil p A * single h 1) = 0 := by
        rw [← h4]; ring
      have h7 := congrArg (fun z => z.coeff x) h6
      simp only [coeff_intCast_mul, coeff_sub, sub_apply, coeff_mul_single_apply, mul_one,
        coeff_zero, zero_apply, mul_eq_zero] at h7
      have h8 : f (x - 0) - f (x - h) = 0 := by
        have h9 := h7.resolve_left (by simpa using hp.ne_zero)
        simpa only [hf, sub_zero, sub_eq_add_neg] using h9
      rw [sub_zero, sub_eq_add_neg x, hπ.neg_half, hfh] at h8
      linarith
    have h6 : ∑ x, g x * g x = 0 := sum_eq_zero fun x _ => by rw [← hfg, h5, zero_mul]
    rw [hsq] at h6
    exact hp0 (by linarith)
  -- it is `2 p` or `- 2 p`
  have hle : ∀ x, |f (x + e) * g x| ≤ g x * g x := fun x => by
    by_cases hx : π x = 0
    · simp [h0 x hx]
    · have h3 : f (x + e) = 0 ∨ f (x + e) = 1 ∨ f (x + e) = -1 := by
        by_cases h4 : π (x + e) = 0
        · exact .inl (hf0 _ h4)
        · exact .inr (hf1 _ h4)
      rcases h1 x hx with e1 | e1 <;> rcases h3 with e2 | e2 | e2 <;> rw [e1, e2] <;> decide
  have h2p : (2 * p : ℤ) ∣ D e := by
    have h3 : IsCoprime (2 : ℤ) p := by
      have := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm)
      simpa using this
    exact h3.mul_dvd (h2D e) (hpD e)
  have hpos : (0 : ℤ) < 2 * p := by have := hp.pos; positivity
  have habs : |D e| ≤ 2 * p := by
    rw [← hsq]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hle x)
  obtain ⟨η, hη, hDe⟩ : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ η * D e = 2 * p := by
    obtain ⟨c, hc⟩ := h2p
    rw [hc, abs_mul, abs_of_pos hpos] at habs
    have h3 : |c| ≤ 1 := by nlinarith
    have h4 : c ≠ 0 := by rintro rfl; exact he (by rw [hc, mul_zero])
    rw [abs_le] at h3
    have h5 : c = 1 ∨ c = -1 := by omega
    rcases h5 with rfl | rfl
    · exact ⟨1, .inl rfl, by rw [hc]; ring⟩
    · exact ⟨-1, .inr rfl, by rw [hc]; ring⟩
  -- so all the terms have the same sign
  have hterm : ∀ x, η * (f (x + e) * g x) = g x * g x := by
    have h3 : ∑ x, (g x * g x - η * (f (x + e) * g x)) = 0 := by
      rw [sum_sub_distrib, hsq, ← mul_sum, hDe, sub_self]
    have h4 := (sum_eq_zero_iff_of_nonneg fun x _ => by
      have := abs_le.1 (hle x)
      rcases hη with rfl | rfl <;> linarith).1 h3
    intro x
    linarith [h4 x (mem_univ x)]
  have he0 : π e = 0 := by
    by_contra h3
    have h4 := hterm (-e)
    rw [neg_add_cancel, hf0 0 (map_zero π)] at h4
    rcases h1 (-e) (by rwa [map_neg, neg_eq_zero.ne]) with e1 | e1 <;> rw [e1] at h4 <;>
      norm_num at h4
  have hall : ∀ x, g x = η * f (x + e) := fun x => by
    by_cases hx : π x = 0
    · rw [h0 x hx, hf0 _ (by rw [map_add, hx, he0, add_zero]), mul_zero]
    · have h3 := hterm x
      rcases h1 x hx with e1 | e1 <;> rw [e1] at h3 ⊢ <;> linarith
  have hall' : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ x, g x = η * f x := by
    rcases (hπ.ker e).1 he0 with rfl | rfl
    · exact ⟨η, hη, fun x => by rw [hall x, add_zero]⟩
    · refine ⟨-η, by rcases hη with rfl | rfl <;> simp, fun x => by rw [hall x, hfh]; ring⟩
  obtain ⟨η, hη, hall⟩ := hall'
  refine ⟨η, hη, fun x => ?_⟩
  rw [hall (p * x), hfg, ← mul_assoc]
  rcases hη with rfl | rfl <;> norm_num

end OrbitCover.Squarefree
