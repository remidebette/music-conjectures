module

public import KnownResults.Combinatorics.Additive.CovenMeyerowitzT2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Complement
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# One spectrum for all the complements of a set in a cyclic group

For each `A ⊆ ℤ/L` there is one set `Γ` that is a spectrum of every `B` with `A ⊕ B = ℤ/L`
(`CyclicTiling.exists_common_spectrum`; `exists_common_spectrum_exp` writes the exponentials out). For music: all
the partners of one rhythm in a canon on `L` pulses share one spectrum.

**The proof.** Of the prime powers `s ∣ L`, `B` has those at which its mask vanishes, and they are the ones that `A`
leaves (`powers`): they do not depend on `B`. The spectrum consists of the sums `∑ s, c s * (L / s)` over these `s`
with digits `0 ≤ c s < p`, `p` the prime of `s` (`freq`). The primes of these `s` have the product `#B`
(`IsPair.prod_powers`). A difference of two such sums has an order whose exact prime powers are among these `s`
(`addOrderOf_freq_sub`), so the mask of `B` vanishes there by (T2), `IsPair.hasT2`.

## Sources

* The spectrum: I. Łaba, *The spectral set conjecture and multiplicative properties of roots of polynomials*, J.
  London Math. Soc. 65 (2002) 661–671, https://arxiv.org/abs/math/0010169, Thm 1.5(i) p. 3.
* The count of the primes: E. M. Coven, A. Meyerowitz, *Tiling the integers with translates of one finite set*, J.
  Algebra 212 (1999) 161–174, https://arxiv.org/abs/math/9802122, Lemma 2.1 p. 5.
* Universal spectra: J. C. Lagarias, S. Szabó, *Universal spectra and Tijdeman's conjecture on factorization of
  cyclic groups*, J. Fourier Anal. Appl. 7 (2001) 63–70, https://arxiv.org/abs/math/0008132.
* The statement with exponentials is step `R1.H2` of `Fuglede.FugledeConjecture.variants.dim_1` on Left to Solve.
-/

@[expose] public section

open Finset Polynomial

namespace CyclicTiling

/-! ### Masks of a tiling of a cyclic group -/

section Tiling

variable {L : ℕ}

/-- The mask of a set of residues. -/
noncomputable def mask (B : Finset (ZMod L)) : ℕ[X] := ∑ b ∈ B, X ^ b.val

theorem ev_mask (B : Finset (ZMod L)) (z : ℂ) : ev z (mask B) = ∑ b ∈ B, z ^ b.val := by
  simp only [mask, ev, map_sum, map_pow, aeval_X]

theorem eval_one_mask (B : Finset (ZMod L)) : (mask B).eval 1 = B.card := by
  simp [mask, eval_finsetSum]

/-- The masks of the two sets of a tiling are a pair. -/
theorem isPair_mask [NeZero L] {A B : Finset (ZMod L)}
    (h : AddSubgroup.IsComplement (A : Set (ZMod L)) B) :
    IsPair L (mask A) (mask B) := by
  have hbij : Function.Bijective fun p : {a // a ∈ A} × {b // b ∈ B} => p.1.1 + p.2.1 :=
h
  have key : ∀ z : ℂ, z ^ L = 1 → ev z (mask A) * ev z (mask B) = ∑ i ∈ range L, z ^ i := by
    intro z hz
    have h1 : ∑ x : ZMod L, z ^ x.val = ∑ i ∈ range L, z ^ i :=
      sum_nbij' (fun r => r.val) (fun i => (i : ZMod L)) (fun r _ => mem_range.2 (ZMod.val_lt r))
        (fun _ _ => mem_univ _) (fun r _ => ZMod.natCast_zmod_val r)
        (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) fun r _ => rfl
    rw [← h1, ← hbij.sum_comp fun x : ZMod L => z ^ x.val, Fintype.sum_prod_type, ev_mask, ev_mask,
      sum_mul_sum, ← sum_coe_sort A]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_coe_sort B]
    refine sum_congr rfl fun b _ => ?_
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add]
  refine ⟨?_, fun z hz hz1 => ?_⟩
  · rw [key 1 (one_pow _)]; simp
  · rw [key z hz, sum_pow_eq_zero hz hz1]

/-! ### Counting with the prime powers -/

/-- The primes of the prime powers at which `a` vanishes have a product that divides `a(1)`. -/
theorem prod_minFac_dvd (a : ℕ[X]) (S : Finset ℕ) (hS : ∀ s ∈ S, IsPrimePow s)
    (h : ∀ s ∈ S, Vanishes a s) : ∏ s ∈ S, s.minFac ∣ a.eval 1 := by
  have h1 : ∏ s ∈ S, cyclotomic s ℤ ∣ a.map (Nat.castRingHom ℤ) := by
    refine Finset.prod_dvd_of_isRelPrime (fun i hi j hj hij => ?_) fun s hs =>
      (vanishes_iff_dvd (hS s hs).pos).1 (h s hs)
    refine (cyclotomic.irreducible (hS i hi).pos).isRelPrime_iff_not_dvd.2 fun hd => hij ?_
    exact cyclotomic_injective (eq_of_monic_of_associated (cyclotomic.monic _ ℤ) (cyclotomic.monic _ ℤ)
      ((cyclotomic.irreducible (hS i hi).pos).associated_of_dvd (cyclotomic.irreducible (hS j hj).pos) hd))
  have h2 := eval_dvd (x := (1 : ℤ)) h1
  have h3 : ∀ s ∈ S, eval 1 (cyclotomic s ℤ) = (s.minFac : ℤ) := fun s hs => by
    obtain ⟨q, k, hq, hk, rfl⟩ := hS s hs
    have hq := hq.nat_prime
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have := Fact.mk hq
    rw [hq.pow_minFac (Nat.succ_ne_zero k)]
    exact eval_one_cyclotomic_prime_pow k
  have h4 : (a.map (Nat.castRingHom ℤ)).eval 1 = (a.eval 1 : ℕ) := by
    rw [eval_one_map]; rfl
  rw [eval_prod, prod_congr rfl h3, h4, ← Nat.cast_prod] at h2
  exact Int.natCast_dvd_natCast.1 h2

/-- The primes of all the prime powers that divide `n` have the product `n`. -/
theorem prod_minFac_primePow {n : ℕ} (hn : n ≠ 0) :
    ∏ s ∈ n.divisors with IsPrimePow s, s.minFac = n := by
  have h1 := ArithmeticFunction.vonMangoldt_sum (n := n)
  have h2 : ∑ s ∈ n.divisors, ArithmeticFunction.vonMangoldt s =
      Real.log ((∏ s ∈ n.divisors with IsPrimePow s, s.minFac : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun s _ => Nat.cast_ne_zero.2 s.minFac_pos.ne', sum_filter]
    exact sum_congr rfl fun s _ => ArithmeticFunction.vonMangoldt_apply
  rw [h2] at h1
  have h3 := Real.log_injOn_pos (Set.mem_Ioi.2 (Nat.cast_pos.2 (prod_pos fun s _ => s.minFac_pos)))
    (Set.mem_Ioi.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))) h1
  exact_mod_cast h3

/-- The prime powers that divide `L` at which `a` does not vanish. -/
noncomputable def powers (L : ℕ) (a : ℕ[X]) : Finset ℕ := by
  classical exact {s ∈ L.divisors | IsPrimePow s ∧ ¬ Vanishes a s}

theorem mem_powers {a : ℕ[X]} {s : ℕ} (hL : L ≠ 0) :
    s ∈ powers L a ↔ s ∣ L ∧ IsPrimePow s ∧ ¬ Vanishes a s := by
  simp [powers, hL]

/-- The size of the second factor, from the prime powers that the first one leaves. -/
theorem IsPair.prod_powers {a b : ℕ[X]} (hL : 0 < L) (h : IsPair L a b) :
    ∏ s ∈ powers L a, s.minFac = b.eval 1 := by
  classical
  set S := powers L a with hS
  set S' := {s ∈ L.divisors | IsPrimePow s ∧ Vanishes a s} with hS'
  have h1 : ∏ s ∈ S, s.minFac ∣ b.eval 1 := prod_minFac_dvd b S
    (fun s hs => ((mem_powers hL.ne').1 hs).2.1) fun s hs => by
      obtain ⟨hd, hp, hv⟩ := (mem_powers hL.ne').1 hs
      exact (h.vanishes_or hL hd hp.ne_one).resolve_left hv
  have h2 : ∏ s ∈ S', s.minFac ∣ a.eval 1 := prod_minFac_dvd a S'
    (fun s hs => (mem_filter.1 hs).2.1) fun s hs => (mem_filter.1 hs).2.2
  have h3 : (∏ s ∈ S', s.minFac) * ∏ s ∈ S, s.minFac = L := by
    have h := prod_filter_mul_prod_filter_not {s ∈ L.divisors | IsPrimePow s} (fun s => Vanishes a s) Nat.minFac
    rw [filter_filter, filter_filter, prod_minFac_primePow hL.ne'] at h
    have hS2 : S = {s ∈ L.divisors | IsPrimePow s ∧ ¬ Vanishes a s} := by
      ext s; rw [hS, mem_powers hL.ne']; simp [hL.ne']
    rw [hS2]
    exact h
  have h4 : a.eval 1 * b.eval 1 = L := by
    have := h.one
    rw [ev_one, ev_one] at this
    exact_mod_cast this
  have h5 : 0 < a.eval 1 * b.eval 1 := h4 ▸ hL
  refine (Nat.dvd_antisymm h1 ?_)
  refine Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_mul_pos_right h5) ?_
  rw [h4, ← h3]
  exact Nat.mul_dvd_mul_right h2 _

/-! ### The spectrum: one digit for each prime power -/

/-- The frequency with the digits `c`. -/
def freq (L : ℕ) (S : Finset ℕ) (c : S → ℕ) : ZMod L := ((∑ s : S, c s * (L / s.1) : ℕ) : ZMod L)

/-- The power of `q` in the order of a difference of two frequencies: the largest one among the prime powers at
which the digits differ. -/
theorem factorization_addOrderOf [NeZero L] {S : Finset ℕ} (hS : ∀ s ∈ S, s ∣ L ∧ IsPrimePow s)
    {c c' : S → ℕ} (hc : ∀ s, c s < s.1.minFac) (hc' : ∀ s, c' s < s.1.minFac) {q : ℕ} (hq : q.Prime)
    {t : S} (ht : c t ≠ c' t)
    (hmax : ∀ s, c s ≠ c' s → s.1.factorization q ≤ t.1.factorization q) :
    (addOrderOf (freq L S c - freq L S c')).factorization q = t.1.factorization q := by
  have hL : L ≠ 0 := NeZero.ne L
  set k := freq L S c - freq L S c' with hk
  set K := L.factorization q with hK
  set j := t.1.factorization q with hj
  have hS0 : ∀ s : S, s.1 ≠ 0 := fun s => (hS s s.2).2.ne_zero
  have hle : ∀ s : S, s.1.factorization q ≤ K := fun s =>
    (Nat.factorization_le_iff_dvd (hS0 s) hL).2 (hS s s.2).1 q
  have hquot : ∀ s : S, (L / s.1).factorization q = K - s.1.factorization q := fun s => by
    rw [Nat.factorization_div (hS s s.2).1]; rfl
  have hquot0 : ∀ s : S, L / s.1 ≠ 0 := fun s =>
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) (hS s s.2).1) (Nat.pos_of_ne_zero (hS0 s))).ne'
  -- divisibility of `k` by a divisor of `L`, on the sum
  have hsum : ∀ i ≤ K, (q ^ i ∣ k.val ↔ ((q ^ i : ℕ) : ℤ) ∣ ∑ s : S, ((c s : ℤ) - c' s) * ((L / s.1 : ℕ) : ℤ)) := by
    intro i hi
    have hiL : q ^ i ∣ L := (hq.pow_dvd_iff_le_factorization hL).2 hi
    have h1 : ((k.val : ℤ) : ZMod L) =
        ((∑ s : S, ((c s : ℤ) - c' s) * ((L / s.1 : ℕ) : ℤ) : ℤ) : ZMod L) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, hk, freq, freq]
      simp only [Nat.cast_sum, Nat.cast_mul, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 h1
    have h3 : ((q ^ i : ℕ) : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.2 hiL
    rw [← Int.natCast_dvd_natCast]
    exact (dvd_iff_dvd_of_dvd_sub (h3.trans h2)).symm
  have hterm : ∀ i, ∀ s : S, (c s ≠ c' s → i ≤ K - s.1.factorization q) →
      ((q ^ i : ℕ) : ℤ) ∣ ((c s : ℤ) - c' s) * ((L / s.1 : ℕ) : ℤ) := by
    intro i s h
    by_cases hs : c s = c' s
    · simp [hs]
    · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2
        ((hq.pow_dvd_iff_le_factorization (hquot0 s)).2 ((h hs).trans_eq (hquot s).symm))) _
  have hlow : q ^ (K - j) ∣ k.val := (hsum _ (Nat.sub_le _ _)).2 <| dvd_sum fun s _ =>
    hterm _ s fun hs => Nat.sub_le_sub_left (hmax s hs) K
  have hup : 0 < j → ¬ q ^ (K - j + 1) ∣ k.val := by
    intro hj0 hd
    have hjK : j ≤ K := hle t
    have hpow : ∀ s : S, 0 < s.1.factorization q → s.1 = q ^ s.1.factorization q := fun s h0 => by
      obtain ⟨r, m, hr, hm, hs⟩ := (hS s s.2).2
      have hr := hr.nat_prime
      have h1 : q ∣ s.1 := Nat.dvd_of_factorization_pos h0.ne'
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow (hs ▸ h1))
      conv_rhs => rw [← hs, hq.factorization_pow, Finsupp.single_eq_same]
      exact hs.symm
    rw [hsum _ (by omega), ← add_sum_erase _ _ (mem_univ t)] at hd
    have hrest : ((q ^ (K - j + 1) : ℕ) : ℤ) ∣
        ∑ s ∈ univ.erase t, ((c s : ℤ) - c' s) * ((L / s.1 : ℕ) : ℤ) := by
      refine dvd_sum fun s hs => hterm _ s fun hne => ?_
      have h1 := hmax s hne
      have h2 : s.1.factorization q ≠ j := fun h => (mem_erase.1 hs).1 <| Subtype.ext <| by
        rw [hpow s (by omega), hpow t hj0, h]
      omega
    have h1 := (dvd_add_left hrest).1 hd
    have h2 : (L / t.1) = q ^ (K - j) * (L / t.1 / q ^ (K - j)) :=
      (Nat.mul_div_cancel' ((hq.pow_dvd_iff_le_factorization (hquot0 t)).2 (hquot t).ge)).symm
    rw [h2, pow_succ] at h1
    push_cast at h1
    rw [mul_left_comm] at h1
    have h3 := (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.2 hq.ne_zero))).1 h1
    rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd h3 with h4 | h4
    · have h5 : t.1.minFac = q := by
        rw [hpow t hj0]; exact hq.pow_minFac hj0.ne'
      have h6 := hc t
      have h7 := hc' t
      rw [h5] at h6 h7
      have := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
      omega
    · have h5 : q ^ (K - j + 1) ∣ L / t.1 := by
        rw [h2, pow_succ]
        exact Nat.mul_dvd_mul_left _ (by exact_mod_cast h4)
      have := (hq.pow_dvd_iff_le_factorization (hquot0 t)).1 h5
      rw [hquot t] at this
      omega
  have hg0 : L.gcd k.val ≠ 0 := Nat.gcd_ne_zero_left hL
  have hord : addOrderOf k = L / L.gcd k.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k]
    exact ZMod.addOrderOf_coe _ hL
  have hgK : (L.gcd k.val).factorization q ≤ K :=
    (Nat.factorization_le_iff_dvd hg0 hL).2 (Nat.gcd_dvd_left _ _) q
  have hg1 : K - j ≤ (L.gcd k.val).factorization q := (hq.pow_dvd_iff_le_factorization hg0).1
    (Nat.dvd_gcd ((hq.pow_dvd_iff_le_factorization hL).2 (Nat.sub_le _ _)) hlow)
  have hg2 : 0 < j → (L.gcd k.val).factorization q < K - j + 1 := fun h0 => by
    by_contra h
    exact hup h0 (((hq.pow_dvd_iff_le_factorization hg0).2 (not_lt.1 h)).trans (Nat.gcd_dvd_right _ _))
  have hjK : j ≤ K := hle t
  have h1 : (L / L.gcd k.val).factorization q = K - (L.gcd k.val).factorization q := by
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _)]; rfl
  rw [hord, h1]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · omega
  · have := hg2 h0
    omega

/-- The order of a difference of two frequencies is not 1, and its exact prime powers are among the given ones. -/
theorem addOrderOf_freq_sub [NeZero L] {S : Finset ℕ} (hS : ∀ s ∈ S, s ∣ L ∧ IsPrimePow s)
    {c c' : S → ℕ} (hc : ∀ s, c s < s.1.minFac) (hc' : ∀ s, c' s < s.1.minFac) (hne : c ≠ c') :
    addOrderOf (freq L S c - freq L S c') ≠ 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ addOrderOf (freq L S c - freq L S c') →
        q ^ (addOrderOf (freq L S c - freq L S c')).factorization q ∈ S := by
  classical
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hne
  have hex : ∀ q : ℕ, ∃ t : S, c t ≠ c' t ∧
      ∀ s, c s ≠ c' s → s.1.factorization q ≤ t.1.factorization q := fun q => by
    obtain ⟨t, ht, hm⟩ := exists_max_image (univ.filter fun s => c s ≠ c' s) (fun s : S => s.1.factorization q)
      ⟨u, by simpa using hu⟩
    exact ⟨t, by simpa using ht, fun s hs => hm s (by simpa using hs)⟩
  refine ⟨fun h1 => ?_, fun q hq hqd => ?_⟩
  · have hu1 := (hS u u.2).2.ne_one
    have hq := Nat.minFac_prime hu1
    obtain ⟨t, ht, hm⟩ := hex u.1.minFac
    have h2 := factorization_addOrderOf hS hc hc' hq ht hm
    have h3 := hm u hu
    have h4 := hq.factorization_pos_of_dvd (hS u u.2).2.ne_zero (Nat.minFac_dvd _)
    rw [h1, Nat.factorization_one] at h2
    have h5 : (0 : ℕ) = t.1.factorization u.1.minFac := h2
    omega
  · obtain ⟨t, ht, hm⟩ := hex q
    have h2 := factorization_addOrderOf hS hc hc' hq ht hm
    have h3 := hq.factorization_pos_of_dvd (addOrderOf_pos _).ne' hqd
    rw [h2] at h3 ⊢
    obtain ⟨r, m, hr, hm, hs⟩ := (hS t t.2).2
    have h1 : q ∣ t.1 := Nat.dvd_of_factorization_pos h3.ne'
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr.nat_prime).1 (hq.dvd_of_dvd_pow (hs ▸ h1))
    rw [← hs, hq.factorization_pow, Finsupp.single_eq_same, hs]
    exact t.2

/-- **One spectrum for all the complements of a set.** -/
theorem exists_common_spectrum [NeZero L] (A : Finset (ZMod L)) :
    ∃ Γ : Finset (ZMod L), ∀ B : Finset (ZMod L),
      AddSubgroup.IsComplement (A : Set (ZMod L)) B →
      Γ.card = B.card ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y →
        ∀ z : ℂ, IsPrimitiveRoot z (addOrderOf (x - y)) → ∑ b ∈ B, z ^ b.val = 0 := by
  classical
  have hL : 0 < L := NeZero.pos L
  set S := powers L (mask A) with hSdef
  have hS : ∀ s ∈ S, s ∣ L ∧ IsPrimePow s := fun s hs =>
    ⟨((mem_powers hL.ne').1 hs).1, ((mem_powers hL.ne').1 hs).2.1⟩
  set D : Finset (S → ℕ) := Fintype.piFinset fun s => range s.1.minFac with hD
  have hDlt : ∀ c ∈ D, ∀ s, c s < s.1.minFac := fun c hc s => mem_range.1 (Fintype.mem_piFinset.1 hc s)
  have hinj : Set.InjOn (freq L S) (D : Set (S → ℕ)) := fun c hc c' hc' h => by
    by_contra hne
    refine (addOrderOf_freq_sub hS (hDlt c hc) (hDlt c' hc') hne).1 ?_
    rw [h, sub_self, addOrderOf_zero]
  refine ⟨D.image (freq L S), fun B h => ⟨?_, ?_⟩⟩
  · rw [card_image_of_injOn hinj, hD, Fintype.card_piFinset]
    simp only [card_range]
    rw [prod_coe_sort S fun s => s.minFac, hSdef, (isPair_mask h).prod_powers hL, eval_one_mask]
  · intro x hx y hy hxy z hz
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hy
    obtain ⟨h1, h2⟩ := addOrderOf_freq_sub hS (hDlt c hc) (hDlt c' hc') fun h => hxy (by rw [h])
    rw [← ev_mask]
    refine (isPair_mask h).symm.hasT2 hL _ ?_ h1 (fun q hq hqd => ?_) z hz
    · simpa using addOrderOf_dvd_card (x := freq L S c - freq L S c')
    · obtain ⟨hd, hp, hv⟩ := (mem_powers hL.ne').1 (h2 q hq hqd)
      exact ((isPair_mask h).vanishes_or hL hd hp.ne_one).resolve_left hv

/-- The value of the standard character at `k` has the order of `k`. -/
theorem isPrimitiveRoot_stdAddChar [NeZero L] (k : ZMod L) :
    IsPrimitiveRoot (ZMod.stdAddChar k) (addOrderOf k) := by
  refine ⟨by rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [← AddChar.map_nsmul_eq_pow] at hl
  exact addOrderOf_dvd_of_nsmul_eq_zero
    (ZMod.injective_stdAddChar (hl.trans (AddChar.map_zero_eq_one _).symm))

/-- The standard character at a difference, written out. -/
theorem stdAddChar_sub_eq_exp [NeZero L] (x y : ZMod L) :
    ZMod.stdAddChar (x - y) =
      Complex.exp (2 * Real.pi * Complex.I * (((x.val : ℝ) - (y.val : ℝ)) / (L : ℝ))) := by
  have := ZMod.stdAddChar_coe (N := L) ((x.val : ℤ) - (y.val : ℤ))
  push_cast at this
  simp only [ZMod.natCast_zmod_val] at this
  rw [this]
  congr 1
  push_cast
  ring

/-- **One spectrum for all the complements of a set**, with the exponentials written out. -/
theorem exists_common_spectrum_exp [NeZero L] (A : Finset (ZMod L)) :
    ∃ Γ : Finset (ZMod L), ∀ B : Finset (ZMod L), AddSubgroup.IsComplement (A : Set (ZMod L)) B →
      Γ.card = B.card ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y →
        ∑ b ∈ B, Complex.exp (2 * Real.pi * Complex.I *
          (((x.val : ℝ) - (y.val : ℝ)) * (b.val : ℝ) / (L : ℝ))) = 0 := by
  obtain ⟨Γ, hΓ⟩ := exists_common_spectrum A
  refine ⟨Γ, fun B hB => ⟨(hΓ B hB).1, fun x hx y hy hxy => ?_⟩⟩
  rw [← (hΓ B hB).2 x hx y hy hxy _ (isPrimitiveRoot_stdAddChar (x - y))]
  refine sum_congr rfl fun b _ => ?_
  rw [stdAddChar_sub_eq_exp, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

end Tiling

end CyclicTiling
