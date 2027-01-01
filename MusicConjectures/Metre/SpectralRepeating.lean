module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralReduction
public import MusicConjectures.Metre.SpectralSinglePrimeBlocks
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spectral pairs that repeat, and a prime that occurs once in the length

A pulse cycle of `N = p M` pulses, `p` a prime that does not divide `M`, and a prime `q` that divides `M = q M'`. The
open statement of `SpectralSinglePrimeBlocks.lean` says that the classes modulo `p` of a spectral pair are spectral
pairs (`ClassesShareSpectrum p M`). Here it is reduced for the pairs `(A, L)` where `A`, or `L`, repeats after `N / q`
pulses.

* `card_le_of_orthogonal`: at most `|A|` frequencies are pairwise orthogonal on a nonempty rhythm `A`.
* `isSpectralPair_image_castHom_of_repeats`: if `A` repeats after `N' = N / q` pulses, let `A'` be `A` read modulo
  `N'`. For every `l`, the `y` with `l + q y` in `L` are a spectrum of `A'`.
* `isSpectralPair_residueClass_of_repeats`: if `A` repeats after `p M'` pulses and `ClassesShareSpectrum p M'` holds,
  the classes of `A` and `L` modulo `p` are spectral pairs. `isSpectralPair_residueClass_of_repeats_right` is the same
  when `L` repeats.

* `classesShareSpectrum_prime_pow`: the open statement holds when `M` is a power of a prime. So on `p q ^ k r` pulses,
  `r` a prime, it holds for the pairs where `A` or `L` repeats after `p q ^ k` pulses.

* `isSpectralPair_residueClass_of_mod_eq`, `isSpectralPair_residueClass_of_mod_eq_right`: the same reduction when `A`, or
  `L`, lies in one class modulo `q`. If `L` does, `A` keeps its size when it is read modulo `p M'`, with the spectrum `L`
  moved to the multiples of `q` and divided by `q`.
* `classesShareSpectrum_mul_of_forall`: so only the pairs with none of these four properties are left.

So in a smallest counterexample, for any prime `q` that divides `M`, neither `A` nor `L` repeats after `N / q` pulses or
lies in one class modulo `q`.

**Sources.** The frequencies of one class modulo `q` as a spectrum of the shorter rhythm: G. Kiss, R. D. Malikiosis,
G. Somlai, M. Vizer, *On the discrete Fuglede and Pompeiu problems*, Analysis & PDE 13 (2020), arXiv:1807.02844v3,
Proposition 4.8 p. 13. For a power of a prime, the sizes and cyclotomic divisors of the classes are
`cyclotomic_dvd_class` (`SpectralCoprimeFactor.lean`, with its sources). The use for the classes modulo `p`: not found
in the sources checked.
-/

@[expose] public section

namespace TilingCanons

open ZMod UnusedPrime

/-! ### Orthogonal frequencies -/

/-- **At most `|A|` orthogonal frequencies** on a nonempty rhythm `A`. -/
theorem card_le_of_orthogonal {n : ℕ} [NeZero n] {A Λ : Finset (ZMod n)} (hA : A.Nonempty)
    (h : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ∑ a ∈ A, stdAddChar (a * (l - l')) = 0) : Λ.card ≤ A.card := by
  classical
  let v : Λ → EuclideanSpace ℂ A := fun l => WithLp.toLp 2 fun a => stdAddChar ((a : ZMod n) * (l : ZMod n))
  have hv : LinearIndependent ℂ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun l h0 => ?_) fun l l' hne => ?_
    · obtain ⟨a, ha⟩ := hA
      have h1 := congrArg (fun w : EuclideanSpace ℂ A => ‖w ⟨a, ha⟩‖) h0
      simp [v] at h1
    · have h1 := h l' l'.2 l l.2 fun he => hne (Subtype.ext he.symm)
      change inner ℂ (v l) (v l') = 0
      rw [PiLp.inner_apply, ← h1, ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [v, RCLike.inner_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
  simpa using hv.fintype_card_le_finrank

/-! ### Rhythms that repeat -/

section Repeats

variable {n n' q : ℕ} [NeZero n] [NeZero n']

/-- On `n = q n'` pulses, a sum over a rhythm that repeats after `n'` pulses is `q` times the sum over the rhythm read
modulo `n'`. -/
theorem sum_comp_castHom_of_repeats (hn : n = q * n') (hd : n' ∣ n) {S : Finset (ZMod n)}
    (hS : ∀ a ∈ S, ∀ x, castHom hd (ZMod n') x = castHom hd (ZMod n') a → x ∈ S) (f : ZMod n' → ℂ) :
    ∑ a ∈ S, f (castHom hd (ZMod n') a) = q * ∑ b ∈ S.image (castHom hd (ZMod n')), f b := by
  classical
  have hcast (x y : ZMod n) : castHom hd (ZMod n') x = castHom hd (ZMod n') y ↔ x.val % n' = y.val % n' := by
    rw [← natCast_val_eq_castHom hd, ← natCast_val_eq_castHom hd, ZMod.natCast_eq_natCast_iff']
  rw [← Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem (castHom hd (ZMod n')) ha),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  have h1 : (S.filter fun x => castHom hd (ZMod n') x = castHom hd (ZMod n') a) = grid a n' := by
    ext x
    rw [Finset.mem_filter, mem_grid_iff_mod_eq hd, hcast]
    exact ⟨fun hx => hx.2, fun hx => ⟨hS a ha x ((hcast x a).2 hx), hx⟩⟩
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, h1, card_grid _ hd,
    show n / n' = q from Nat.div_eq_of_eq_mul_left (NeZero.pos n') hn, nsmul_eq_mul]

theorem card_of_repeats (hn : n = q * n') (hd : n' ∣ n) {S : Finset (ZMod n)}
    (hS : ∀ a ∈ S, ∀ x, castHom hd (ZMod n') x = castHom hd (ZMod n') a → x ∈ S) :
    S.card = q * (S.image (castHom hd (ZMod n'))).card := by
  have h := sum_comp_castHom_of_repeats hn hd hS fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- The transform of a rhythm that repeats after `n'` pulses is `0` outside the multiples of `q`. -/
theorem sum_stdAddChar_eq_zero_of_repeats (hn : n = q * n') (hd : n' ∣ n) {S : Finset (ZMod n)}
    (hS : ∀ a ∈ S, ∀ x, castHom hd (ZMod n') x = castHom hd (ZMod n') a → x ∈ S) {ξ : ZMod n} (hξ : ¬ q ∣ ξ.val) :
    ∑ a ∈ S, stdAddChar (a * ξ) = 0 := by
  have h0 : castHom hd (ZMod n') (n' : ZMod n) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have h1 : ∑ a ∈ S, stdAddChar (a * ξ) = stdAddChar ((n' : ZMod n) * ξ) * ∑ a ∈ S, stdAddChar (a * ξ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun a _ => a - n') (fun a _ => a + n')
      (fun a ha => hS a ha _ (by rw [map_sub, h0, sub_zero])) (fun a ha => hS a ha _ (by rw [map_add, h0, add_zero])) (by simp) (by simp) fun a _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h2 : stdAddChar ((n' : ZMod n) * ξ) ≠ (1 : ℂ) := fun h => hξ <| by
    rw [← AddChar.map_zero_eq_one (stdAddChar (N := n))] at h
    have h3 := ZMod.injective_stdAddChar h
    rw [← ZMod.natCast_zmod_val ξ, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h3
    refine Nat.dvd_of_mul_dvd_mul_left (NeZero.pos n') ?_
    rwa [mul_comm n' q, ← hn]
  by_contra h3
  exact h2 (mul_right_cancel₀ h3 (by rw [one_mul]; exact h1.symm))

/-- The transform at `q t` of a rhythm that repeats after `n'` pulses. -/
theorem sum_stdAddChar_mul_of_repeats (hn : n = q * n') (hd : n' ∣ n) {S : Finset (ZMod n)}
    (hS : ∀ a ∈ S, ∀ x, castHom hd (ZMod n') x = castHom hd (ZMod n') a → x ∈ S) (t : ℤ) :
    ∑ a ∈ S, stdAddChar (a * ((q * t : ℤ) : ZMod n)) =
      q * ∑ b ∈ S.image (castHom hd (ZMod n')), stdAddChar (b * (t : ZMod n')) := by
  rw [← sum_comp_castHom_of_repeats hn hd hS fun b => stdAddChar (b * (t : ZMod n'))]
  exact Finset.sum_congr rfl fun a _ => stdAddChar_mul_mul hn hd a t

omit [NeZero n] in
private theorem natCast_mul_val_injective (hn : n = q * n') (hq : 0 < q) :
    Function.Injective fun y : ZMod n' => ((q * y.val : ℕ) : ZMod n) := fun y y' hy => by
  have hlt (y : ZMod n') : q * y.val < n := hn ▸ Nat.mul_lt_mul_of_pos_left y.val_lt hq
  have h1 := congrArg ZMod.val hy
  simp only [ZMod.val_natCast_of_lt (hlt _)] at h1
  exact ZMod.val_injective n' (Nat.eq_of_mul_eq_mul_left hq h1)

/-- **A rhythm that repeats after `n'` of `n = q n'` pulses**, read modulo `n'`, has as a spectrum the `y`
with `l + q y` in `L`, for every `l`. -/
theorem isSpectralPair_image_castHom_of_repeats (hn : n = q * n') (hd : n' ∣ n) {A L : Finset (ZMod n)}
    (hA : A.Nonempty) (h : IsSpectralPair A L)
    (hS : ∀ a ∈ A, ∀ x, castHom hd (ZMod n') x = castHom hd (ZMod n') a → x ∈ A) (l : ZMod n) :
    IsSpectralPair (A.image (castHom hd (ZMod n')))
      (Finset.univ.filter fun y : ZMod n' => l + ((q * y.val : ℕ) : ZMod n) ∈ L) := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero fun h0 => NeZero.ne n (by rw [hn, h0, zero_mul])
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  set F : ZMod n → Finset (ZMod n') := fun l => Finset.univ.filter fun y => l + ((q * y.val : ℕ) : ZMod n) ∈ L with hF
  have hinj := natCast_mul_val_injective (n' := n') hn hq
  have horth (l) : ∀ y ∈ F l, ∀ y' ∈ F l, y ≠ y' →
      ∑ a ∈ A.image (castHom hd (ZMod n')), stdAddChar (a * (y - y')) = 0 := fun y hy y' hy' hne => by
    have h1 := (isSpectralPair_iff.1 h).2 _ (Finset.mem_filter.1 hy).2 _ (Finset.mem_filter.1 hy').2
      fun he => hne (hinj (add_left_cancel he))
    rw [show l + ((q * y.val : ℕ) : ZMod n) - (l + ((q * y'.val : ℕ) : ZMod n)) =
      ((q * ((y.val : ℤ) - y'.val) : ℤ) : ZMod n) by push_cast; ring, sum_stdAddChar_mul_of_repeats hn hd hS] at h1
    simpa using (mul_eq_zero.1 h1).resolve_left hqC
  have hle (l) : (F l).card ≤ (A.image (castHom hd (ZMod n'))).card := card_le_of_orthogonal (hA.image _) (horth l)
  -- the `q` classes of `L` modulo `q` have together `q |A'|` elements
  have hcount : ∑ s ∈ Finset.range q, (F (s : ZMod n)).card = L.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1 : ZMod n) + ((q * x.2.val : ℕ) : ZMod n)) (fun x hx => ?_)
      (fun x hx x' hx' he => ?_) fun b hb => ?_
    · exact (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
    · obtain ⟨s, y⟩ := x
      obtain ⟨s', y'⟩ := x'
      have hs := Finset.mem_range.1 (Finset.mem_sigma.1 hx).1
      have hs' := Finset.mem_range.1 (Finset.mem_sigma.1 hx').1
      have hlt {s : ℕ} (hs : s < q) (y : ZMod n') : s + q * y.val < n := by
        have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt y.val_lt)
        rw [← hn] at this
        lia
      have h1 := congrArg ZMod.val he
      simp only [← Nat.cast_add, ZMod.val_natCast_of_lt (hlt hs y), ZMod.val_natCast_of_lt (hlt hs' y')] at h1
      have h2 := congrArg (· % q) h1
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at h2
      subst h2
      rw [ZMod.val_injective n' (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h1))]
    · have h1 : b.val / q < n' := Nat.div_lt_of_lt_mul (hn ▸ b.val_lt)
      have h2 : ((b.val % q : ℕ) : ZMod n) + ((q * ((b.val / q : ℕ) : ZMod n').val : ℕ) : ZMod n) = b := by
        rw [ZMod.val_natCast_of_lt h1, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
      exact ⟨⟨b.val % q, ((b.val / q : ℕ) : ZMod n')⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hq),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.symm ▸ hb⟩⟩, h2⟩
  have heq : ∀ s ∈ Finset.range q, (F (s : ZMod n)).card = (A.image (castHom hd (ZMod n'))).card := by
    refine (Finset.sum_eq_sum_iff_of_le fun s _ => hle _).1 ?_
    rw [hcount, ← h.card_eq, card_of_repeats hn hd hS, Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine isSpectralPair_iff.2 ⟨?_, horth l⟩
  -- `l` and `l % q` give translates of one set
  rw [← heq (l.val % q) (Finset.mem_range.2 (Nat.mod_lt _ hq))]
  have hl : l = ((l.val % q : ℕ) : ZMod n) + ((q * (l.val / q) : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
  have hq' (y : ZMod n') (k : ℕ) : ((q * (y + (k : ZMod n')).val : ℕ) : ZMod n) =
      ((q * y.val : ℕ) : ZMod n) + ((q * k : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff', hn, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    congr 1
    rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val]
  refine (Finset.card_bij (fun y _ => y + ((l.val / q : ℕ) : ZMod n')) (fun y hy => ?_)
    (fun y _ y' _ he => add_right_cancel he) fun y hy => ⟨y - ((l.val / q : ℕ) : ZMod n'), ?_, sub_add_cancel _ _⟩).symm
  · have h1 := (Finset.mem_filter.1 hy).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hq']
    convert h1 using 1
    linear_combination -hl
  · have h1 := (Finset.mem_filter.1 hy).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h2 := hq' (y - ((l.val / q : ℕ) : ZMod n')) (l.val / q)
    rw [sub_add_cancel] at h2
    rw [h2] at h1
    convert h1 using 1
    linear_combination hl

end Repeats

/-! ### The classes modulo `p` -/

section Classes

variable {p q M' : ℕ} [NeZero M'] [NeZero (q * M')] [NeZero (p * M')] [NeZero (p * (q * M'))]
  {A L : Finset (ZMod (p * (q * M')))}

/-- The step from `p M'` to `p q M'` pulses, from what the cases below have in common: `A` read modulo `p M'` has as a
spectrum the `y` with `l + q y` in `L`, for every `l` in `L`; the sums over the classes of `A` at the multiples of `q` are,
up to a factor, those of the shorter rhythm; those at the other differences are `0`. -/
private theorem isSpectralPair_residueClass_of_shorter (hp : p.Prime) (hpM : p.Coprime (q * M'))
    (H : ClassesShareSpectrum p M') (h : IsSpectralPair A L) (hne : A.Nonempty) (hd : p * M' ∣ p * (q * M'))
    (hdM : M' ∣ q * M') (hA'p : p ∣ (A.image (castHom hd (ZMod (p * M')))).card)
    (hpair : ∀ l ∈ L, IsSpectralPair (A.image (castHom hd (ZMod (p * M'))))
      (Finset.univ.filter fun y : ZMod (p * M') => l + ((q * y.val : ℕ) : ZMod (p * (q * M'))) ∈ L))
    (h0 : ∀ i j, ∀ y ∈ residueClass p (q * M') j L, ∀ y' ∈ residueClass p (q * M') j L, ¬ q ∣ (y - y').val →
      ∑ a ∈ residueClass p (q * M') i A, stdAddChar (a * (y - y')) = 0) {C : ℂ}
    (hmul : ∀ i, ∀ t : ℤ, ∑ a ∈ residueClass p (q * M') i A, stdAddChar (a * ((q * t : ℤ) : ZMod (q * M'))) =
      C * ∑ b ∈ (residueClass p (q * M') i A).image (castHom hdM (ZMod M')), stdAddChar (b * (t : ZMod M')))
    (i j : ZMod p) : IsSpectralPair (residueClass p (q * M') i A) (residueClass p (q * M') j L) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpM' : p.Coprime M' := hpM.coprime_mul_left_right
  have hpq : p.Coprime q := hpM.coprime_mul_right_right
  have hn : p * (q * M') = q * (p * M') := by ring
  set A' := A.image (castHom hd (ZMod (p * M'))) with hA'
  have hP (x) : modP p M' (castHom hd (ZMod (p * M')) x) = modP p (q * M') x :=
    RingHom.congr_fun (Subsingleton.elim ((modP p M').comp (castHom hd (ZMod (p * M')))) (modP p (q * M'))) x
  have hB (x) : modB p M' (castHom hd (ZMod (p * M')) x) = castHom hdM (ZMod M') (modB p (q * M') x) :=
    RingHom.congr_fun (Subsingleton.elim ((modB p M').comp (castHom hd (ZMod (p * M'))))
      ((castHom hdM (ZMod M')).comp (modB p (q * M')))) x
  -- the classes of `A` repeat after `M'` pulses, and read modulo `M'` they are the classes of `A'`
  have himg (i) : (residueClass p (q * M') i A).image (castHom hdM (ZMod M')) = residueClass p M' i A' := by
    ext y
    simp only [Finset.mem_image, mem_residueClass, hA']
    constructor
    · rintro ⟨_, ⟨a, ha, hi, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, by rw [hP, hi], hB a⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hi, rfl⟩
      exact ⟨_, ⟨a, ha, by rw [← hP, hi], rfl⟩, (hB a).symm⟩
  obtain ⟨l₀, hl₀⟩ : L.Nonempty := Finset.card_pos.1 (h.card_eq ▸ Finset.card_pos.2 hne)
  have key := (classesShareSpectrum_iff_forall hp hpM').1 H A'
  -- no class is empty
  have hpos (i) : (residueClass p (q * M') i A).Nonempty := by
    have h1 := key _ hA'p (hpair l₀ hl₀)
    rw [← Finset.image_nonempty (f := castHom hdM (ZMod M')), himg, ← Finset.card_pos, (h1 i 0).card_eq]
    refine Nat.pos_of_ne_zero fun h0 => (hne.image (castHom hd (ZMod (p * M')))).card_ne_zero ?_
    rw [← hA', ← sum_card_residueClass hpM' A']
    exact Finset.sum_eq_zero fun i _ => by rw [(h1 i 0).card_eq, h0]
  have horth (i j) : ∀ y ∈ residueClass p (q * M') j L, ∀ y' ∈ residueClass p (q * M') j L, y ≠ y' →
      ∑ a ∈ residueClass p (q * M') i A, stdAddChar (a * (y - y')) = 0 := fun y hy y' hy' hyy => by
    by_cases hqd : q ∣ (y - y').val
    swap
    · exact h0 i j _ hy _ hy' hqd
    obtain ⟨l, hl, hlj, rfl⟩ := mem_residueClass.1 hy
    obtain ⟨l', hl', hlj', rfl⟩ := mem_residueClass.1 hy'
    have hql : q ∣ (l - l').val := by
      have h1 := (dvd_val_iff (dvd_mul_right q M') _).1 hqd
      refine (dvd_val_iff (⟨p * M', by ring⟩ : q ∣ p * (q * M')) _).2 ?_
      rw [← h1, ← map_sub]
      exact RingHom.congr_fun (Subsingleton.elim _ ((castHom (dvd_mul_right q M') (ZMod q)).comp (modB p (q * M')))) _
    obtain ⟨t, ht⟩ := hql
    have hdiff : l - l' = ((q * t : ℕ) : ZMod (p * (q * M'))) := by rw [← ht, ZMod.natCast_zmod_val]
    have hval : ((t : ZMod (p * M')).val) = t := ZMod.val_natCast_of_lt
      (Nat.lt_of_mul_lt_mul_left (a := q) (by rw [← ht, ← hn]; exact ZMod.val_lt _))
    have hpair' := key _ hA'p (hpair l' hl') i 0
    have hdB : modB p (q * M') l - modB p (q * M') l' = ((q * t : ℤ) : ZMod (q * M')) := by
      rw [← map_sub, hdiff, map_natCast]
      push_cast
      rfl
    have hm : ((t : ℕ) : ZMod M') ∈ residueClass p M' 0 (Finset.univ.filter fun y : ZMod (p * M') =>
        l' + ((q * y.val : ℕ) : ZMod (p * (q * M'))) ∈ L) := by
      refine mem_residueClass.2 ⟨(t : ZMod (p * M')), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_, map_natCast _ _⟩
      · rw [hval, ← hdiff, add_sub_cancel]
        exact hl
      · have h1 : modP p (q * M') (l - l') = 0 := by rw [map_sub, hlj, hlj', sub_self]
        rw [hdiff, map_natCast, ZMod.natCast_eq_zero_iff] at h1
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact hpq.dvd_of_dvd_mul_left h1
    have hm0 : (0 : ZMod M') ∈ residueClass p M' 0 (Finset.univ.filter fun y : ZMod (p * M') =>
        l' + ((q * y.val : ℕ) : ZMod (p * (q * M'))) ∈ L) :=
      mem_residueClass.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hl'⟩, map_zero _, map_zero _⟩
    have h3 := (isSpectralPair_iff.1 hpair').2 _ hm _ hm0 fun h0 => hyy (sub_eq_zero.1 (by
      rw [ZMod.natCast_eq_zero_iff] at h0
      rw [hdB]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 (Nat.mul_dvd_mul_left q h0)))
    rw [hdB, hmul i, himg]
    rw [sub_zero] at h3
    rw [Int.cast_natCast, h3, mul_zero]
  -- `p` classes on each side, with the same sum, and none of `L` larger than one of `A`
  have hle (i j) : (residueClass p (q * M') j L).card ≤ (residueClass p (q * M') i A).card :=
    card_le_of_orthogonal (hpos i) (horth i j)
  refine isSpectralPair_iff.2 ⟨?_, horth i j⟩
  have hsum : ∑ u : ZMod p, (residueClass p (q * M') (u + j - i) L).card =
      ∑ u, (residueClass p (q * M') u A).card := by
    rw [sum_card_residueClass hpM A, h.card_eq, ← sum_card_residueClass hpM L]
    exact Fintype.sum_equiv (Equiv.addRight (j - i)) _ _ fun u => by simp [add_sub_assoc]
  have := (Finset.sum_eq_sum_iff_of_le fun u _ => hle u _).1 hsum i (Finset.mem_univ _)
  rw [← this, add_sub_cancel_left]

/-- **Rhythms that repeat.** On `p q M'` pulses, `p` a prime that does not divide `q M'`: if `A` repeats after
`p M'` pulses and the classes of the spectral pairs on `p M'` pulses are spectral pairs, those of `A` and `L` are too. -/
theorem isSpectralPair_residueClass_of_repeats (hp : p.Prime) (hpM : p.Coprime (q * M'))
    (H : ClassesShareSpectrum p M') (h : IsSpectralPair A L) (hA : p ∣ A.card)
    (hrep : ∀ a ∈ A, ∀ x : ZMod (p * (q * M')), x.val % (p * M') = a.val % (p * M') → x ∈ A) (i j : ZMod p) :
    IsSpectralPair (residueClass p (q * M') i A) (residueClass p (q * M') j L) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain rfl | hne := A.eq_empty_or_nonempty
  · have hL : L = ∅ := Finset.card_eq_zero.1 (by rw [← h.card_eq, Finset.card_empty])
    subst hL
    have h0 (i) : residueClass p (q * M') i (∅ : Finset (ZMod (p * (q * M')))) = ∅ := by
      rw [residueClass, Finset.filter_empty, Finset.image_empty]
    rw [h0, h0]
    exact isSpectralPair_iff.2 ⟨rfl, by simp⟩
  have hpM' : p.Coprime M' := hpM.coprime_mul_left_right
  have hpq : p.Coprime q := hpM.coprime_mul_right_right
  have hn : p * (q * M') = q * (p * M') := by ring
  have hd : p * M' ∣ p * (q * M') := ⟨q, by ring⟩
  have hdM : M' ∣ q * M' := dvd_mul_left _ _
  have hcast (x y : ZMod (p * (q * M'))) : castHom hd (ZMod (p * M')) x = castHom hd (ZMod (p * M')) y ↔
      x.val % (p * M') = y.val % (p * M') := by
    rw [← natCast_val_eq_castHom hd, ← natCast_val_eq_castHom hd, ZMod.natCast_eq_natCast_iff']
  have hS : ∀ a ∈ A, ∀ x, castHom hd (ZMod (p * M')) x = castHom hd (ZMod (p * M')) a → x ∈ A :=
    fun a ha x hx => hrep a ha x ((hcast x a).1 hx)
  have hP (x) : modP p M' (castHom hd (ZMod (p * M')) x) = modP p (q * M') x :=
    RingHom.congr_fun (Subsingleton.elim ((modP p M').comp (castHom hd (ZMod (p * M')))) (modP p (q * M'))) x
  have hB (x) : modB p M' (castHom hd (ZMod (p * M')) x) = castHom hdM (ZMod M') (modB p (q * M') x) :=
    RingHom.congr_fun (Subsingleton.elim ((modB p M').comp (castHom hd (ZMod (p * M'))))
      ((castHom hdM (ZMod M')).comp (modB p (q * M')))) x
  -- the classes of `A` repeat after `M'` pulses
  have hSi (i) : ∀ a ∈ residueClass p (q * M') i A, ∀ x, castHom hdM (ZMod M') x = castHom hdM (ZMod M') a →
      x ∈ residueClass p (q * M') i A := fun a ha x hx => by
    obtain ⟨b, hb, hbi, rfl⟩ := mem_residueClass.1 ha
    have hc : modP p (q * M') (i.val * (1 - eB p (q * M')) + x.val * eB p (q * M')) = i ∧
        modB p (q * M') (i.val * (1 - eB p (q * M')) + x.val * eB p (q * M')) = x := by
      simp only [map_add, map_mul, map_sub, map_one, modP_eB, modB_eB hpM, map_natCast, ZMod.natCast_zmod_val]
      constructor <;> ring
    set c := (i.val * (1 - eB p (q * M')) + x.val * eB p (q * M') : ZMod (p * (q * M')))
    refine mem_residueClass.2 ⟨c, hS b hb c ((eq_iff_modP_modB hpM').2 ⟨?_, ?_⟩), hc.1, hc.2⟩
    · rw [hP, hP, hc.1, hbi]
    · rw [hB, hB, hc.2, hx]
  exact isSpectralPair_residueClass_of_shorter hp hpM H h hne hd hdM
    (hpq.dvd_of_dvd_mul_left (card_of_repeats hn hd hS ▸ hA))
    (fun l _ => isSpectralPair_image_castHom_of_repeats hn hd hne h hS l)
    (fun i _ _ _ _ _ hqd => sum_stdAddChar_eq_zero_of_repeats rfl hdM (hSi i) hqd)
    (fun i t => sum_stdAddChar_mul_of_repeats rfl hdM (hSi i) t) i j

/-- **Spectra that repeat**: the same when `L` repeats after `p M'` pulses. -/
theorem isSpectralPair_residueClass_of_repeats_right (hp : p.Prime) (hpM : p.Coprime (q * M'))
    (H : ClassesShareSpectrum p M') (h : IsSpectralPair A L) (hA : p ∣ A.card)
    (hrep : ∀ l ∈ L, ∀ x : ZMod (p * (q * M')), x.val % (p * M') = l.val % (p * M') → x ∈ L) (i j : ZMod p) :
    IsSpectralPair (residueClass p (q * M') i A) (residueClass p (q * M') j L) :=
  (isSpectralPair_residueClass_of_repeats hp hpM H h.symm (h.card_eq ▸ hA) hrep j i).symm

/-! ### A side in one class -/

/-- **A spectrum in one class modulo `q`.** On `p q M'` pulses, `p` a prime that does not divide `q M'`: if the
frequencies of `L` agree modulo `q` and the classes of the spectral pairs on `p M'` pulses are spectral pairs, those of `A`
and `L` are too. -/
theorem isSpectralPair_residueClass_of_mod_eq_right (hp : p.Prime) (hpM : p.Coprime (q * M'))
    (H : ClassesShareSpectrum p M') (h : IsSpectralPair A L) (hA : p ∣ A.card)
    (hL : ∀ l ∈ L, ∀ l' ∈ L, l.val % q = l'.val % q) (i j : ZMod p) :
    IsSpectralPair (residueClass p (q * M') i A) (residueClass p (q * M') j L) := by
  classical
  obtain rfl | hne := A.eq_empty_or_nonempty
  · have hL : L = ∅ := Finset.card_eq_zero.1 (by rw [← h.card_eq, Finset.card_empty])
    subst hL
    have h0 (i) : residueClass p (q * M') i (∅ : Finset (ZMod (p * (q * M')))) = ∅ := by
      rw [residueClass, Finset.filter_empty, Finset.image_empty]
    rw [h0, h0]
    exact isSpectralPair_iff.2 ⟨rfl, by simp⟩
  have hpM' : p.Coprime M' := hpM.coprime_mul_left_right
  have hn : p * (q * M') = q * (p * M') := by ring
  have hd : p * M' ∣ p * (q * M') := ⟨q, by ring⟩
  have hdM : M' ∣ q * M' := dvd_mul_left _ _
  have hqn : q ∣ p * (q * M') := ⟨p * M', by ring⟩
  have hq : 0 < q := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (q * M')))
  have hdiv : ∀ l ∈ L, ∀ l' ∈ L, castHom hqn (ZMod q) (l - l') = 0 := fun l hl l' hl' => by
    rw [map_sub, sub_eq_zero, ← natCast_val_eq_castHom hqn, ← natCast_val_eq_castHom hqn, ZMod.natCast_eq_natCast_iff']
    exact hL l hl l' hl'
  -- a difference of two frequencies is `q` times a number
  have hsurj : ∀ l ∈ L, ∀ l' ∈ L, ∃ y : ZMod (p * M'), l + ((q * y.val : ℕ) : ZMod (p * (q * M'))) = l' :=
    fun l hl l' hl' => by
      obtain ⟨t, ht⟩ := (dvd_val_iff hqn _).2 (hdiv l' hl' l hl)
      have ht1 : t < p * M' := Nat.lt_of_mul_lt_mul_left (a := q) (by rw [← ht, ← hn]; exact ZMod.val_lt _)
      exact ⟨t, by rw [ZMod.val_natCast_of_lt ht1, ← ht, ZMod.natCast_zmod_val, add_sub_cancel]⟩
  have hinj : Set.InjOn (castHom hd (ZMod (p * M'))) A := by
    intro a ha a' ha' haa
    by_contra hne'
    obtain ⟨l, hl⟩ : L.Nonempty := Finset.card_pos.1 (h.card_eq ▸ Finset.card_pos.2 hne)
    have h1 := (isSpectralPair_iff.1 h.symm).2 a ha a' ha' hne'
    have h2 : ∀ l' ∈ L, stdAddChar (l' * (a - a')) = (stdAddChar (l * (a - a')) : ℂ) := fun l' hl' => by
      obtain ⟨y, rfl⟩ := hsurj l hl l' hl'
      obtain ⟨t, ht⟩ := (dvd_val_iff hd (a - a')).2 (by rw [map_sub, haa, sub_self])
      have h3 : ((q * y.val : ℕ) : ZMod (p * (q * M'))) * (a - a') = 0 := by
        rw [← ZMod.natCast_zmod_val (a - a'), ht, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact ⟨y.val * t, by ring⟩
      rw [add_mul, h3, add_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h1
    refine (mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hl)) fun h3 => ?_) h1
    have h4 := (stdAddChar (N := p * (q * M'))).map_add_eq_mul (l * (a - a')) (-(l * (a - a')))
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h3, zero_mul] at h4
    exact one_ne_zero h4
  have hP (x) : modP p M' (castHom hd (ZMod (p * M')) x) = modP p (q * M') x :=
    RingHom.congr_fun (Subsingleton.elim ((modP p M').comp (castHom hd (ZMod (p * M')))) (modP p (q * M'))) x
  have hB (x) : modB p M' (castHom hd (ZMod (p * M')) x) = castHom hdM (ZMod M') (modB p (q * M') x) :=
    RingHom.congr_fun (Subsingleton.elim ((modB p M').comp (castHom hd (ZMod (p * M'))))
      ((castHom hdM (ZMod M')).comp (modB p (q * M')))) x
  have hinjB (i) : Set.InjOn (castHom hdM (ZMod M')) (residueClass p (q * M') i A) := by
    intro y hy y' hy' he
    obtain ⟨a, ha, hi, rfl⟩ := mem_residueClass.1 (Finset.mem_coe.1 hy)
    obtain ⟨a', ha', hi', rfl⟩ := mem_residueClass.1 (Finset.mem_coe.1 hy')
    rw [hinj ha ha' ((eq_iff_modP_modB hpM').2 ⟨by rw [hP, hP, hi, hi'], by rw [hB, hB, he]⟩)]
  refine isSpectralPair_residueClass_of_shorter (C := 1) hp hpM H h hne hd hdM
    (by rwa [Finset.card_image_of_injOn hinj]) (fun l hl => isSpectralPair_iff.2 ⟨?_, fun y hy y' hy' hyy => ?_⟩)
    (fun i j y hy y' hy' hqd => absurd ?_ hqd) (fun i t => ?_) i j
  · rw [Finset.card_image_of_injOn hinj, h.card_eq]
    refine (Finset.card_bij (fun y _ => l + ((q * y.val : ℕ) : ZMod (p * (q * M'))))
      (fun y hy => (Finset.mem_filter.1 hy).2) (fun y _ y' _ he => natCast_mul_val_injective hn hq (add_left_cancel he))
      fun l' hl' => ?_).symm
    obtain ⟨y, hy⟩ := hsurj l hl l' hl'
    exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.symm ▸ hl'⟩, hy⟩
  · have h1 := (isSpectralPair_iff.1 h).2 _ (Finset.mem_filter.1 hy).2 _ (Finset.mem_filter.1 hy').2
      fun he => hyy (natCast_mul_val_injective hn hq (add_left_cancel he))
    rw [show l + ((q * y.val : ℕ) : ZMod (p * (q * M'))) - (l + ((q * y'.val : ℕ) : ZMod (p * (q * M')))) =
      ((q * ((y.val : ℤ) - y'.val) : ℤ) : ZMod (p * (q * M'))) by push_cast; ring,
      Finset.sum_congr rfl fun a _ => stdAddChar_mul_mul hn hd a _] at h1
    rw [Finset.sum_image hinj, ← h1]
    simp
  · obtain ⟨l, hl, -, rfl⟩ := mem_residueClass.1 hy
    obtain ⟨l', hl', -, rfl⟩ := mem_residueClass.1 hy'
    refine (dvd_val_iff (dvd_mul_right q M') _).2 ?_
    rw [← hdiv l hl l' hl', ← map_sub]
    exact RingHom.congr_fun (Subsingleton.elim ((castHom (dvd_mul_right q M') (ZMod q)).comp (modB p (q * M'))) _) _
  · rw [one_mul, Finset.sum_image (hinjB i)]
    exact Finset.sum_congr rfl fun a _ => stdAddChar_mul_mul rfl hdM a t

/-- **A rhythm in one class modulo `q`**: the same when the onsets of `A` agree modulo `q`. -/
theorem isSpectralPair_residueClass_of_mod_eq (hp : p.Prime) (hpM : p.Coprime (q * M'))
    (H : ClassesShareSpectrum p M') (h : IsSpectralPair A L) (hA : p ∣ A.card)
    (hmod : ∀ a ∈ A, ∀ a' ∈ A, a.val % q = a'.val % q) (i j : ZMod p) :
    IsSpectralPair (residueClass p (q * M') i A) (residueClass p (q * M') j L) :=
  (isSpectralPair_residueClass_of_mod_eq_right hp hpM H h.symm (h.card_eq ▸ hA) hmod j i).symm

/-- **The pairs that are left.** On `p q M'` pulses, the classes of all the spectral pairs whose size `p` divides are
spectral pairs if this holds on `p M'` pulses, and on `p q M'` pulses for the pairs where neither side repeats after `p M'`
pulses and neither side lies in one class modulo `q`. -/
theorem classesShareSpectrum_mul_of_forall (hp : p.Prime) (hpM : p.Coprime (q * M')) (H : ClassesShareSpectrum p M')
    (h : ∀ A L : Finset (ZMod (p * (q * M'))), p ∣ A.card → IsSpectralPair A L →
      (∀ X ∈ ({A, L} : Set (Finset (ZMod (p * (q * M'))))),
        (∃ a ∈ X, ∃ x : ZMod (p * (q * M')), x.val % (p * M') = a.val % (p * M') ∧ x ∉ X) ∧
        ∃ a ∈ X, ∃ a' ∈ X, a.val % q ≠ a'.val % q) →
      ∀ i j, IsSpectralPair (residueClass p (q * M') i A) (residueClass p (q * M') j L)) :
    ClassesShareSpectrum p (q * M') := by
  refine (classesShareSpectrum_iff_forall hp hpM).2 fun A L hA hAL i j => ?_
  by_cases h1 : ∀ a ∈ A, ∀ x : ZMod (p * (q * M')), x.val % (p * M') = a.val % (p * M') → x ∈ A
  · exact isSpectralPair_residueClass_of_repeats hp hpM H hAL hA h1 i j
  by_cases h2 : ∀ l ∈ L, ∀ x : ZMod (p * (q * M')), x.val % (p * M') = l.val % (p * M') → x ∈ L
  · exact isSpectralPair_residueClass_of_repeats_right hp hpM H hAL hA h2 i j
  by_cases h3 : ∀ a ∈ A, ∀ a' ∈ A, a.val % q = a'.val % q
  · exact isSpectralPair_residueClass_of_mod_eq hp hpM H hAL hA h3 i j
  by_cases h4 : ∀ l ∈ L, ∀ l' ∈ L, l.val % q = l'.val % q
  · exact isSpectralPair_residueClass_of_mod_eq_right hp hpM H hAL hA h4 i j
  push Not at h1 h2 h3 h4
  refine h A L hA hAL (fun X hX => ?_) i j
  obtain rfl | rfl := hX
  exacts [⟨h1, h3⟩, ⟨h2, h4⟩]

end Classes

/-! ### A power of one prime -/

section PrimePow

private theorem class_of_prime_pow {N q k r : ℕ} [NeZero N] (hN : N = q ^ k * r) (hq : q.Prime) (hr : 0 < r)
    (hqr : q.Coprime r) {A L : Finset (ZMod N)} (hA : A.Nonempty) (h : IsSpectralPair A L) (hrA : r ∣ A.card) {y : ℕ}
    (hy : y < r) : r * (A.filter fun a => a.val % r = y).card = A.card ∧
      ∀ i, 1 ≤ i → i ≤ k → Polynomial.cyclotomic (q ^ i) ℤ ∣ setMaskPoly A →
        Polynomial.cyclotomic (q ^ i) ℤ ∣ setMaskPoly (A.filter fun a => a.val % r = y) := by
  subst hN
  obtain ⟨h1, h2⟩ := cyclotomic_dvd_class hq hr hqr hA h hrA hy
  exact ⟨by rw [h1, ← card_eq_of_dvd_card hq hr hqr hA h hrA], fun i hi hik hd => h2 i (mem_levels.2 ⟨⟨hi, hik⟩, hd⟩)⟩

/-- **The statement for `M` a power of a prime**: on `p q ^ k` pulses, `p` and `q` two primes, the classes modulo `p`
of a spectral pair whose size `p` divides are spectral pairs. -/
theorem classesShareSpectrum_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ)
    [NeZero (q ^ k)] [NeZero (p * q ^ k)] : ClassesShareSpectrum p (q ^ k) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hpM : p.Coprime (q ^ k) := hc.pow_right k
  have hN : p * q ^ k = q ^ k * p := mul_comm _ _
  refine (classesShareSpectrum_iff_forall hp hpM).2 fun A L hA h i j => ?_
  have hfil (i : ZMod p) (X : Finset (ZMod (p * q ^ k))) :
      (X.filter fun x => modP p (q ^ k) x = i) = X.filter fun x => x.val % p = i.val :=
    Finset.filter_congr fun x _ => by
      rw [← natCast_val_eq_castHom (dvd_mul_right p (q ^ k)), ← ZMod.val_natCast, (ZMod.val_injective p).eq_iff]
  obtain rfl | hne := A.eq_empty_or_nonempty
  · have hL : L = ∅ := Finset.card_eq_zero.1 (by rw [← h.card_eq, Finset.card_empty])
    subst hL
    have h0 (i) : residueClass p (q ^ k) i (∅ : Finset (ZMod (p * q ^ k))) = ∅ := by
      rw [residueClass, Finset.filter_empty, Finset.image_empty]
    rw [h0, h0]
    exact isSpectralPair_iff.2 ⟨rfl, by simp⟩
  have hLne : L.Nonempty := Finset.card_pos.1 (h.card_eq ▸ hne.card_pos)
  obtain ⟨h1, h2⟩ := class_of_prime_pow hN hq hp.pos hc.symm hne h hA i.val_lt
  have h3 := (class_of_prime_pow hN hq hp.pos hc.symm hLne h.symm (h.card_eq ▸ hA) j.val_lt).1
  refine isSpectralPair_iff.2 ⟨?_, fun y hy y' hy' hyy => ?_⟩
  · rw [card_residueClass hpM, card_residueClass hpM, hfil, hfil]
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h1, h3, h.card_eq])
  obtain ⟨l, hl, hlj, rfl⟩ := mem_residueClass.1 hy
  obtain ⟨l', hl', hlj', rfl⟩ := mem_residueClass.1 hy'
  have hll : l' ≠ l := fun h0 => hyy (by rw [h0])
  obtain ⟨t, ht⟩ : p ∣ (l' - l).val :=
    (dvd_val_iff (dvd_mul_right p (q ^ k)) _).2 (by rw [map_sub, hlj, hlj', sub_self])
  -- the order of `l' - l` is a power of `q`
  have hord : p * q ^ k / Nat.gcd (l' - l).val (p * q ^ k) = q ^ k / Nat.gcd t (q ^ k) := by
    rw [ht, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hp.pos]
  obtain ⟨v, hvk, hv⟩ := (Nat.dvd_prime_pow hq).1 (Nat.gcd_dvd_right t (q ^ k))
  have hvlt : v < k := by
    refine lt_of_le_of_ne hvk fun h0 => hll (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 ?_))
    refine Nat.eq_zero_of_dvd_of_lt (ht ▸ Nat.mul_dvd_mul_left p ?_) (ZMod.val_lt (l' - l))
    rw [← h0, ← hv]
    exact Nat.gcd_dvd_left _ _
  rw [hv, Nat.pow_div hvk hq.pos] at hord
  have h4 := cyclotomic_dvd_of_isSpectralPair h hl' hl hll
  rw [hord] at h4
  have h5 := h2 (k - v) (by lia) (Nat.sub_le _ _) h4
  rw [← hord, ← sum_stdAddChar_neg_eq_zero_iff, ← hfil] at h5
  have hdiff : l - l' = ((p * (-t : ℤ) : ℤ) : ZMod (p * q ^ k)) := by
    rw [← neg_sub l' l, ← ZMod.natCast_zmod_val (l' - l), ht]
    push_cast
    ring
  have h6 : ∑ a ∈ residueClass p (q ^ k) i A, stdAddChar (a * ((-t : ℤ) : ZMod (q ^ k))) = 0 := by
    rw [residueClass, Finset.sum_image fun x hx y hy he => (eq_iff_modP_modB hpM).2
      ⟨(Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm, he⟩, ← h5]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_neg, neg_sub, hdiff]
    exact (stdAddChar_mul_mul rfl (dvd_mul_left (q ^ k) p) a (-t)).symm
  have h7 := sum_stdAddChar_mul_natCast_mul hpM h6
  rw [← map_sub, hdiff, map_intCast]
  push_cast at h7 ⊢
  exact h7

end PrimePow

end TilingCanons
