module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Multipliers of functions with two correlations on a cyclic group

Let `f : ZMod w → ℤ` have the *correlations* `∑ x, f (x + d) * f x`, equal to `m + l` for `d = 0`
and to `l` for `d ≠ 0`. The indicator function of a difference set with `k` elements and index `l`
is an example, with `m = k - l`. Suppose that the sum of the values of `f` is prime to `w`, and let
`p` be a prime that does not divide `w`. Then some translate of `f` takes the same value at `x` and
`p x`, for every `x`:

* `ZMod.exists_forall_mul_add_eq_of_prime_pow`, if `m = p ^ a` divides `l`;
* `ZMod.exists_forall_mul_add_eq_of_prime`, if `m = p` and `p` does not divide the sum.

`p` is then called a *multiplier*. This follows the argument of M. Hall, *Cyclic projective planes*,
Duke Math. J. 14 (1947), 1079–1090 (difference sets with `l = 1`), for functions with integer values
in place of sets and for every `l`, in the group ring `ℤ[ZMod w]`. The first theorem uses that the
group ring has no nilpotent element modulo `p` (`MultiplierAux.pow_dvd_map_mul`), where the usual
proofs use the prime ideals of a cyclotomic field.
-/

@[expose] public section

namespace MultiplierAux

open AddMonoidAlgebra

/-- Let `σ` be a ring map that is `x ↦ x ^ p` modulo `p`, some power of which is the identity
modulo `p`. If `p ^ a` divides `A * B`, it divides `σ A * B`. -/
theorem pow_dvd_map_mul {S : Type*} [CommRing S] {p N : ℕ} (hN : 1 < p ^ N)
    (hreg : ∀ x : S, (p : S) * x = 0 → x = 0) (σ : S →+* S) (hσ : ∀ x, (p : S) ∣ σ x - x ^ p)
    (hq : ∀ x : S, (p : S) ∣ x ^ p ^ N - x) (B : S) (a : ℕ) :
    ∀ A : S, (p : S) ^ a ∣ A * B → (p : S) ^ a ∣ σ A * B := by
  have hcancel : ∀ (k : ℕ) (x : S), (p : S) ^ (k + 1) ∣ p * x → (p : S) ^ k ∣ x := by
    rintro k x ⟨y, hy⟩
    exact ⟨y, sub_eq_zero.1 (hreg _ (by rw [mul_sub, hy, pow_succ]; ring))⟩
  induction a with
  | zero => simp
  | succ a ih =>
    intro A hA
    obtain ⟨r, hr⟩ : ∃ r, p ^ N = r + 2 := ⟨p ^ N - 2, by omega⟩
    set e0 : S := A ^ (r + 1) with he0
    have hq' : ∀ x : S, (p : S) ∣ x ^ (r + 2) - x := fun x => hr ▸ hq x
    -- `A e ≡ A`
    have hAe : ∀ i : ℕ, (p : S) ∣ A * e0 ^ i - A := by
      intro i
      induction i with
      | zero => simp
      | succ i hi =>
        have := (hi.mul_right e0).add (hq' A)
        convert this using 1
        rw [he0]; ring
    obtain ⟨A', hA'⟩ := hAe (p ^ a)
    -- `e` is a multiple of `A`
    have hp : p ≠ 0 := by
      rintro rfl
      rcases N with _ | N <;> simp at hN
    have heB : (p : S) ^ (a + 1) ∣ e0 ^ p ^ a * B := by
      obtain ⟨i, hi⟩ : ∃ i, (r + 1) * p ^ a = i + 1 :=
        ⟨(r + 1) * p ^ a - 1, by
          have := Nat.pos_of_ne_zero hp
          have : 0 < (r + 1) * p ^ a := by positivity
          omega⟩
      rw [he0, ← pow_mul, hi, pow_succ A, mul_assoc]
      exact hA.mul_left _
    -- the rest `A' = (A e - A) / p`
    have h1 : (p : S) ^ a ∣ A' * B := hcancel a _ (by
      rw [← mul_assoc, ← hA', sub_mul, mul_assoc]
      exact (heB.mul_left A).sub hA)
    have h2 : (p : S) ^ (a + 1) ∣ p * (σ A' * B) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih A' h1)
    have h3 : (p : S) ^ (a + 1) ∣ σ (e0 ^ p ^ a) * B := by
      have h4 := dvd_sub_pow_of_dvd_sub (hσ e0) a
      have h5 : (p : S) ^ (a + 1) ∣ (e0 ^ p) ^ p ^ a * B := by
        obtain ⟨i, hi⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
        rw [← pow_mul, mul_comm p, pow_mul, hi, pow_succ (e0 ^ _), ← hi, mul_assoc]
        exact heB.mul_left _
      have h6 := (h4.mul_right B).add h5
      rwa [← map_pow, sub_mul, sub_add_cancel] at h6
    have h7 := congrArg σ hA'
    rw [map_mul, map_natCast, map_sub, map_mul] at h7
    have h8 : σ A * B = σ A * (σ (e0 ^ p ^ a) * B) - p * (σ A' * B) := by
      rw [← mul_assoc (p : S), ← h7]; ring
    rw [h8]
    exact (h3.mul_left _).sub h2

variable {w : ℕ} [NeZero w]

/-- The element of the group ring with given values. -/
noncomputable def ofFun (f : ZMod w → ℤ) : ℤ[ZMod w] := ∑ x, single x (f x)

/-- The ring map of the group ring induced by `x ↦ t x`. -/
noncomputable def dil (t : ℤ) : ℤ[ZMod w] →+* ℤ[ZMod w] :=
  mapDomainRingHom ℤ (zsmulAddGroupHom t : ZMod w →+ ZMod w)

omit [NeZero w] in
theorem dil_single (t : ℤ) (x : ZMod w) (c : ℤ) : dil t (single x c) = single (t • x) c := by
  simp [dil]

theorem coeff_ofFun (f : ZMod w → ℤ) (d : ZMod w) : (ofFun f).coeff d = f d := by
  classical
  simp [ofFun, coeff_sum, Finsupp.single_apply]

theorem ofFun_coeff (a : ℤ[ZMod w]) : ofFun (fun x => a.coeff x) = a := by
  ext d
  rw [coeff_ofFun]

/-- The correlations are the coefficients of `f f⁻`. -/
theorem coeff_mul_dil_neg (f g : ZMod w → ℤ) (d : ZMod w) :
    (ofFun f * dil (-1) (ofFun g)).coeff d = ∑ x, f (x + d) * g x := by
  rw [ofFun.eq_def g, map_sum, Finset.mul_sum, coeff_sum, sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dil_single, coeff_mul_single_apply, coeff_ofFun]
  congr 2
  simp [add_comm]

omit [NeZero w] in
theorem coeff_intCast_mul (c : ℤ) (a : ℤ[ZMod w]) (d : ZMod w) :
    ((c : ℤ[ZMod w]) * a).coeff d = c * a.coeff d := by
  rw [← zsmul_eq_mul, coeff_smul_apply, smul_eq_mul]

/-- The product by the constant function 1. -/
theorem mul_ofFun_one (a : ℤ[ZMod w]) :
    a * ofFun (fun _ : ZMod w => 1) =
      ((∑ x, a.coeff x : ℤ) : ℤ[ZMod w]) * ofFun (fun _ : ZMod w => 1) := by
  have h : ∀ (x : ZMod w) (c : ℤ), single x c * ofFun (fun _ : ZMod w => 1) =
      (c : ℤ[ZMod w]) * ofFun (fun _ : ZMod w => 1) := fun x c => by
    ext d
    rw [coeff_single_mul_apply, coeff_ofFun, coeff_intCast_mul, coeff_ofFun]
  conv_lhs => rw [← ofFun_coeff a, ofFun, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x _ => h x _, ← Finset.sum_mul, Int.cast_sum]

theorem dil_mul_ofFun_one (t : ℤ) (a : ℤ[ZMod w]) :
    dil t a * ofFun (fun _ : ZMod w => 1) =
      ((∑ x, a.coeff x : ℤ) : ℤ[ZMod w]) * ofFun (fun _ : ZMod w => 1) := by
  have h : ∀ (x : ZMod w) (c : ℤ), single x c * ofFun (fun _ : ZMod w => 1) =
      (c : ℤ[ZMod w]) * ofFun (fun _ : ZMod w => 1) := fun x c => by
    ext d
    rw [coeff_single_mul_apply, coeff_ofFun, coeff_intCast_mul, coeff_ofFun]
  conv_lhs => rw [← ofFun_coeff a, ofFun, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x _ => (congrArg (· * _) (dil_single t x _)).trans (h _ _),
    ← Finset.sum_mul, Int.cast_sum]

omit [NeZero w] in
/-- `x ↦ t x` is a bijection for `t` prime to `w`. -/
theorem zsmul_bijective {t : ℤ} (ht : IsUnit (t : ZMod w)) :
    Function.Bijective fun x : ZMod w => t • x := by
  simp_rw [zsmul_eq_mul]
  exact (IsUnit.isUnit_iff_mulLeft_bijective.1 ht)

theorem dil_ofFun_one {t : ℤ} (ht : IsUnit (t : ZMod w)) :
    dil t (ofFun (w := w) fun _ : ZMod w => 1) = ofFun fun _ => 1 := by
  rw [ofFun, map_sum]
  simp_rw [dil_single]
  exact (zsmul_bijective ht).sum_comp fun y => single y (1 : ℤ)

theorem coeff_dil_ofFun {t : ℤ} (ht : IsUnit (t : ZMod w)) (f : ZMod w → ℤ) (y : ZMod w) :
    (dil t (ofFun f)).coeff (t • y) = f y := by
  classical
  rw [ofFun, map_sum, coeff_sum, sum_apply]
  simp_rw [dil_single, coeff_single, Finsupp.single_apply, (zsmul_bijective ht).injective.eq_iff]
  simp

omit [NeZero w] in
theorem dil_dil (t u : ℤ) (a : ℤ[ZMod w]) : dil t (dil u a) = dil (t * u) a := by
  induction a using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x c => rw [dil_single, dil_single, dil_single, mul_smul]

omit [NeZero w] in
theorem dil_one (a : ℤ[ZMod w]) : dil 1 a = a := by
  induction a using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x c => rw [dil_single, one_smul]

omit [NeZero w] in
/-- `dil (p ^ N)` is the power `p ^ N`, modulo `p`. -/
theorem dvd_dil_sub_pow {p : ℕ} (hp : p.Prime) (N : ℕ) (a : ℤ[ZMod w]) :
    (p : ℤ[ZMod w]) ∣ dil ((p ^ N : ℕ) : ℤ) a - a ^ p ^ N := by
  have : Fact p.Prime := ⟨hp⟩
  induction a using induction_linear with
  | zero => simp [hp.ne_zero]
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp x y N
    rw [map_add, hr]
    have := (hx.add hy).sub (Dvd.intro (x * y * r) rfl)
    convert this using 1
    ring
  | single x c =>
    have h : (p : ℤ) ∣ c - c ^ p ^ N := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.pow_card_pow, sub_self]
    obtain ⟨b, hb⟩ := h
    refine ⟨single (p ^ N • x) b, ?_⟩
    rw [dil_single, single_pow, natCast_zsmul, ← single_sub, hb]
    ext d
    rw [← Int.cast_natCast (R := ℤ[ZMod w]), coeff_intCast_mul, coeff_single, coeff_single,
      Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs <;> simp

omit [NeZero w] in
theorem intCast_mul_right_cancel {m : ℤ} (hm : m ≠ 0) {a b : ℤ[ZMod w]}
    (h : (m : ℤ[ZMod w]) * a = m * b) : a = b := by
  ext d
  have := congrArg (fun z => z.coeff d) h
  simp only [coeff_intCast_mul] at this
  exact mul_left_cancel₀ hm this

theorem eq_of_intCast_mul_ofFun_one {a b : ℤ}
    (h : (a : ℤ[ZMod w]) * ofFun (fun _ : ZMod w => 1) = b * ofFun (fun _ : ZMod w => 1)) :
    a = b := by
  have := congrArg (fun z => z.coeff 0) h
  simpa only [coeff_intCast_mul, coeff_ofFun, mul_one] using this

/-- **The multiplier argument.** -/
theorem exists_eq_single_mul {f : ZMod w → ℤ} {m l t : ℤ} (hm : m ≠ 0) (ht : IsUnit (t : ZMod w))
    (hf : ofFun f * dil (-1) (ofFun f) = (m : ℤ[ZMod w]) + l * ofFun (fun _ : ZMod w => 1))
    (hd : (m : ℤ[ZMod w]) ∣
      dil t (ofFun f) * dil (-1) (ofFun f) - l * ofFun (fun _ : ZMod w => 1)) :
    ∃ g : ZMod w, dil t (ofFun f) = single g 1 * ofFun f := by
  classical
  obtain ⟨G, hG⟩ := hd
  have hGG := hG
  rw [sub_eq_iff_eq_add] at hG
  set F := ofFun f
  set J : ℤ[ZMod w] := ofFun (fun _ : ZMod w => 1) with hJ
  have hneg : IsUnit (((-1 : ℤ)) : ZMod w) := by simp
  -- the products by `J`
  have hs1 : F * J = ((∑ x, F.coeff x : ℤ) : ℤ[ZMod w]) * J := mul_ofFun_one F
  have hs2 : dil (-1) F * J = ((∑ x, F.coeff x : ℤ) : ℤ[ZMod w]) * J := dil_mul_ofFun_one _ F
  have hs3 : dil t F * J = ((∑ x, F.coeff x : ℤ) : ℤ[ZMod w]) * J := dil_mul_ofFun_one _ F
  have hg1 : G * J = ((∑ x, G.coeff x : ℤ) : ℤ[ZMod w]) * J := mul_ofFun_one G
  have hg2 : dil (-1) G * J = ((∑ x, G.coeff x : ℤ) : ℤ[ZMod w]) * J := dil_mul_ofFun_one _ G
  set s : ℤ := ∑ x, F.coeff x
  -- the sum of the values of `G` is 1
  have hγ : ∑ x, G.coeff x = 1 := by
    set γ : ℤ := ∑ x, G.coeff x
    have h1 : (m : ℤ[ZMod w]) * (γ * J) = m * ((1 : ℤ) * J) := by
      rw [← hg1, Int.cast_one, one_mul]
      have h2 : dil t F * dil (-1) F * J = F * dil (-1) F * J := by
        calc dil t F * dil (-1) F * J = dil (-1) F * (dil t F * J) := by ring
          _ = dil (-1) F * (F * J) := by rw [hs3, hs1]
          _ = _ := by ring
      rw [hG, hf] at h2
      linear_combination h2
    exact eq_of_intCast_mul_ofFun_one (intCast_mul_right_cancel hm h1)
  rw [hγ, Int.cast_one, one_mul] at hg1 hg2
  -- `G G⁻ = 1`
  have hcG : dil t (dil (-1) F) * F = m * dil (-1) G + l * J := by
    have := congrArg (dil (-1)) hG
    rw [map_mul, dil_dil, dil_dil, map_add, map_mul, map_mul, map_intCast, map_intCast,
      dil_ofFun_one hneg] at this
    rw [dil_dil, ← this]
    norm_num [dil_one]
  have hGG' : G * dil (-1) G = 1 := by
    have h1 := congrArg (dil t) hf
    rw [map_mul, map_add, map_mul, map_intCast, map_intCast, dil_ofFun_one ht] at h1
    refine intCast_mul_right_cancel hm (intCast_mul_right_cancel hm ?_)
    linear_combination (-(dil t (dil (-1) F) * F)) * hG - (m * G + l * J) * hcG +
      (F * dil (-1) F) * h1 + (m + l * J) * hf - l * m * hg1 - l * m * hg2
  -- so `G` is one element of the group
  have hsq : ∑ x, G.coeff x * G.coeff x = 1 := by
    have h1 := congrArg (fun z => z.coeff 0) hGG'
    rw [← ofFun_coeff G] at h1
    simp only [coeff_mul_dil_neg, add_zero] at h1
    simpa [coeff_ofFun] using h1
  have h01 : ∀ x, G.coeff x * (G.coeff x - 1) = 0 := by
    have h1 : ∑ x, G.coeff x * (G.coeff x - 1) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsq, hγ, sub_self]
    refine fun x => (Finset.sum_eq_zero_iff_of_nonneg fun y _ => ?_).1 h1 x (Finset.mem_univ x)
    rcases le_or_gt (G.coeff y) 0 with h | h
    · nlinarith
    · nlinarith
  obtain ⟨g, -, hg⟩ : ∃ g ∈ Finset.univ, G.coeff g ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hγ]; exact one_ne_zero)
  have hgg : G.coeff g = 1 := by
    rcases mul_eq_zero.1 (h01 g) with h | h
    · exact absurd h hg
    · linarith
  have hGs : G = single g 1 := by
    ext x
    rw [coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [h, hgg]
    · have h1 : ∑ y ∈ Finset.univ.erase g, G.coeff y = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun y => G.coeff y) (Finset.mem_univ g)
        simp only [hγ, hgg] at this
        linarith
      refine (Finset.sum_eq_zero_iff_of_nonneg fun y _ => ?_).1 h1 x (by simpa using h)
      rcases mul_eq_zero.1 (h01 y) with h | h <;> omega
  refine ⟨g, hGs ▸ intCast_mul_right_cancel hm ?_⟩
  linear_combination F * hG - dil t F * hf - l * hs3 + l * hs1

/-- From the group ring to functions. -/
theorem exists_forall_mul_add_eq {f : ZMod w → ℤ} {t : ℤ} (ht : IsUnit (t : ZMod w))
    (hs : IsUnit ((∑ x, f x : ℤ) : ZMod w))
    (h : ∃ g : ZMod w, dil t (ofFun f) = single g 1 * ofFun f) :
    ∃ h : ZMod w, ∀ x, f (t * x + h) = f (x + h) := by
  obtain ⟨g, hg⟩ := h
  have h1 : ∀ x, f (t * x - g) = f x := fun x => by
    have := congrArg (fun z => z.coeff (t • x)) hg
    simp only [coeff_dil_ofFun ht, coeff_single_mul_apply, one_mul, coeff_ofFun] at this
    rw [this, zsmul_eq_mul]
    congr 1
    ring
  -- the sum of the elements
  set μ : ZMod w := ∑ x, (f x : ZMod w) * x with hμ
  have h2 : μ = t * μ - (∑ x, f x : ℤ) * g := by
    have hb : Function.Bijective fun x : ZMod w => (t : ZMod w) * x - g :=
      (Equiv.subRight g).bijective.comp (IsUnit.isUnit_iff_mulLeft_bijective.1 ht)
    calc μ = ∑ x, (f (t * x - g) : ZMod w) * (t * x - g) :=
          (hb.sum_comp fun y => (f y : ZMod w) * y).symm
      _ = _ := by
          simp_rw [h1, mul_sub, Finset.sum_sub_distrib, hμ, Finset.mul_sum, Int.cast_sum,
            Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by ring
  obtain ⟨u, hu⟩ := hs
  refine ⟨↑u⁻¹ * μ, fun x => ?_⟩
  rw [← h1 (x + _)]
  congr 1
  have h3 : g = ↑u⁻¹ * ((t - 1) * μ) := by
    rw [Units.eq_inv_mul_iff_mul_eq, hu]
    linear_combination h2
  rw [h3]
  ring

theorem hf_of_corr {f : ZMod w → ℤ} {m l : ℤ}
    (h : ∀ d, ∑ x, f (x + d) * f x = (if d = 0 then m else 0) + l) :
    ofFun f * dil (-1) (ofFun f) = (m : ℤ[ZMod w]) + l * ofFun (fun _ : ZMod w => 1) := by
  ext d
  rw [coeff_mul_dil_neg, h, coeff_add, add_apply, coeff_intCast_mul, coeff_ofFun,
    ← mul_one (m : ℤ[ZMod w]), coeff_intCast_mul, one_def, coeff_single, Finsupp.single_apply]
  simp

end MultiplierAux

namespace ZMod

open MultiplierAux AddMonoidAlgebra

variable {w : ℕ} [NeZero w]

/-- **Multipliers, `m` a power of a prime `p` and a divisor of `l`.** -/
theorem exists_forall_mul_add_eq_of_prime_pow {f : ZMod w → ℤ} {p a : ℕ} {l : ℤ} (hp : p.Prime)
    (hpw : p.Coprime w) (hl : (p : ℤ) ^ a ∣ l)
    (h : ∀ d, ∑ x, f (x + d) * f x = (if d = 0 then (p : ℤ) ^ a else 0) + l)
    (hs : IsUnit ((∑ x, f x : ℤ) : ZMod w)) : ∃ h : ZMod w, ∀ x, f (p * x + h) = f (x + h) := by
  have ht : IsUnit (((p : ℤ)) : ZMod w) := by
    rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime p w).2 hpw
  have hf := hf_of_corr h
  have hl' : ((p : ℤ[ZMod w])) ^ a ∣ l * ofFun (fun _ : ZMod w => 1) := by
    obtain ⟨b, rfl⟩ := hl
    push_cast
    rw [mul_assoc]
    exact dvd_mul_right _ _
  have hd := pow_dvd_map_mul (S := ℤ[ZMod w]) (p := p) (N := w.totient)
    (Nat.one_lt_pow (Nat.totient_pos.2 (NeZero.pos w)).ne' hp.one_lt)
    (fun x hx => intCast_mul_right_cancel (m := p) (by exact_mod_cast hp.ne_zero)
      (by rw [Int.cast_natCast, hx, mul_zero])) (dil p)
    (fun x => by simpa using dvd_dil_sub_pow hp 1 x)
    (fun x => by
      have h1 := dvd_dil_sub_pow hp w.totient x
      have h2 : dil ((p ^ w.totient : ℕ) : ℤ) x = x := by
        have h3 : ((p ^ w.totient : ℕ) : ZMod w) = 1 := by
          have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hpw)
          simpa using this
        induction x using induction_linear with
        | zero => simp
        | add x y hx hy =>
          rw [map_add, hx (dvd_dil_sub_pow hp _ x), hy (dvd_dil_sub_pow hp _ y)]
        | single x c => rw [dil_single, natCast_zsmul, nsmul_eq_mul, h3, one_mul]
      rw [h2] at h1
      rwa [← dvd_neg, neg_sub] at h1)
    (dil (-1) (ofFun f)) a (ofFun f) (by
      rw [hf]; push_cast; exact (dvd_refl _).add hl')
  simpa using exists_forall_mul_add_eq ht hs (exists_eq_single_mul
    (m := (p : ℤ) ^ a) (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) ht hf (by
      push_cast; exact hd.sub hl'))

/-- **Multipliers, `m` a prime that does not divide the sum of the values.** -/
theorem exists_forall_mul_add_eq_of_prime {f : ZMod w → ℤ} {p : ℕ} {l : ℤ} (hp : p.Prime)
    (hpw : p.Coprime w) (hps : ¬ (p : ℤ) ∣ ∑ x, f x)
    (h : ∀ d, ∑ x, f (x + d) * f x = (if d = 0 then (p : ℤ) else 0) + l)
    (hs : IsUnit ((∑ x, f x : ℤ) : ZMod w)) : ∃ h : ZMod w, ∀ x, f (p * x + h) = f (x + h) := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : IsUnit (((p : ℤ)) : ZMod w) := by
    rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime p w).2 hpw
  have hf := hf_of_corr h
  refine (exists_forall_mul_add_eq ht hs (exists_eq_single_mul (m := (p : ℤ))
    (by exact_mod_cast hp.ne_zero) ht hf ?_)).imp fun _ h => by simpa using h
  set F := ofFun f
  set J : ℤ[ZMod w] := ofFun (fun _ : ZMod w => 1)
  have hsF : ∑ x, F.coeff x = ∑ x, f x := Finset.sum_congr rfl fun x _ => coeff_ofFun f x
  have hpow : ∀ i : ℕ, F ^ i * J = (((∑ x, f x) ^ i : ℤ) : ℤ[ZMod w]) * J := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : F * J = ((∑ x, f x : ℤ) : ℤ[ZMod w]) * J := hsF ▸ mul_ofFun_one F
      rw [pow_succ, mul_assoc, h1, mul_left_comm, ih, pow_succ]
      push_cast
      ring
  have h1 : (p : ℤ) ∣ (∑ x, f x) ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← Int.cast_sum, ZMod.pow_card_sub_one_eq_one, sub_self]
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨b, hb⟩ := h1
  have h2 : (p : ℤ[ZMod w]) ∣ dil p F - F ^ p := by simpa using dvd_dil_sub_pow hp 1 F
  obtain ⟨c, hc⟩ := h2
  obtain ⟨i, hi⟩ : ∃ i, p = i + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have h3 := hpow i
  have h4 : (((∑ x, f x) ^ i : ℤ) : ℤ[ZMod w]) = 1 + p * b := by
    have : (∑ x, f x) ^ i = 1 + p * b := by
      rw [show p - 1 = i by omega] at hb
      linarith
    rw [this]; push_cast; ring
  rw [h4] at h3
  have h5 : F ^ p = F ^ i * F := by rw [hi, pow_succ]
  refine ⟨c * dil (-1) F + F ^ i + l * b * J, ?_⟩
  push_cast at hf ⊢
  rw [h5] at hc
  linear_combination dil (-1) F * hc + F ^ i * hf + l * h3

end ZMod
