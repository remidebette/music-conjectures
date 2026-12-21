module

public import MusicConjectures.Chords.BCIPrimeProductSpecial

/-!
# Fiber translations as Sylow subgroups, for any number of classes below `p`

Let `p` be a prime, `q < p` and `n = q p`; the classes modulo `q` hold `p` notes each. The
fiber translations (`fib`, `BCIPrimeProductSpecial.lean`) form a Sylow `p`-subgroup of all
bijections of `ZMod n`. Here:

1. **Every group of bijections of order a power of `p` that contains adding `q` consists of
   fiber translations** (`le_fib_of_isPGroup`). It lies in a conjugate `g F g⁻¹` of the fiber
   translations `F`; then `g⁻¹` sends adding `q` to a fiber translation, so it sends classes into
   classes and is affine along each class (`cols`), and such a bijection keeps `F` under
   conjugation (`conj_mem_fib`).
2. So **a bijection carrying one family kept by adding `q` onto another can be chosen to send
   adding `q` to a fiber translation** (`exists_conj_fib'`), whatever the chords.
3. **A fiber translation keeping the blocks of a chord with a split class moves every block along
   its own classes, and moves all the split classes of a block by one amount**
   (`exists_emb_of_isSplit`). The fiber translations keeping the blocks form a group of order a
   power of `p` containing adding `q`; the orbit of a block under it holds the `p` distinct
   blocks reached by adding multiples of `q`, and has at most `q p < p²` elements, so it is no
   larger.

Our own argument. With `q = 4` it settles the `4 p` chords whose block-keeping group has order
divisible by `p²` (`BCIFourPTheorem.lean`).
-/

@[expose] public section

open Finset

namespace OrbitCover.PrimeProduct

open TwicePrime

variable {q p : ℕ} [NeZero q] [hp : Fact p.Prime]

/-- **A bijection sending adding `q` to a fiber translation keeps the fiber translations under
conjugation.** -/
theorem conj_mem_fib {f : Equiv.Perm (ZMod (q * p))}
    (hf : f * Equiv.addRight (q : ZMod (q * p)) * f⁻¹ ∈ fib) {h : Equiv.Perm (ZMod (q * p))}
    (hh : h ∈ fib) : f * h * f⁻¹ ∈ fib := by
  obtain ⟨hcls, haff⟩ := cols hf
  have hfi : ∀ w, f (f⁻¹ w) = w := fun w => by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hif : ∀ w, f⁻¹ (f w) = w := fun w => by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  refine ⟨fun y => ?_, fun y => ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    rw [hcls (f⁻¹ y) (h (f⁻¹ y)) (hh.1 _), hfi]
  · simp only [Equiv.Perm.mul_apply]
    set z := f⁻¹ y with hz
    have hy : f z = y := hfi y
    obtain ⟨d, hd0, hdne, hdm⟩ := haff z
    obtain ⟨j, hj⟩ := exists_nsmul_eq_of_ne (h := (q : ZMod (q * p))) hd0 hdne red_q
    have hinv : f⁻¹ (y + q) = z + j • (q : ZMod (q * p)) := by
      rw [← hif (z + j • (q : ZMod (q * p))), hdm j, hy, ← hj]
    obtain ⟨m, hm⟩ := exists_nsmul_of_red_eq (hh.1 z)
    rw [hinv, step_nsmul h _ hh.2 j z, hm, add_assoc, ← add_nsmul, hdm, hdm, add_nsmul, ← hj,
      add_assoc]

/-- The power of `p` in the number of bijections of `ZMod (q p)` is `q`. -/
theorem factorization_card_perm (hlt : q < p) :
    (Nat.card (Equiv.Perm (ZMod (q * p)))).factorization p = q := by
  refine le_antisymm ?_ ?_
  · have := factorization_card_le hlt ⊤
    rwa [Subgroup.card_top] at this
  · have hd : p ^ q ∣ Nat.card (Equiv.Perm (ZMod (q * p))) := by
      rw [← card_fib hlt]; exact Subgroup.card_subgroup_dvd_card _
    exact (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd

/-- **A group of bijections of order a power of `p` containing adding `q` consists of fiber
translations.** -/
theorem le_fib_of_isPGroup (hlt : q < p) {H : Subgroup (Equiv.Perm (ZMod (q * p)))}
    (hH : IsPGroup p H) (hτ : Equiv.addRight (q : ZMod (q * p)) ∈ H) : H ≤ fib := by
  obtain ⟨P, hP⟩ := hH.exists_le_sylow
  let F : Sylow p (Equiv.Perm (ZMod (q * p))) :=
    Sylow.ofCard fib (by rw [card_fib hlt, factorization_card_perm hlt])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (ZMod (q * p))) F P
  have hmemP : ∀ x ∈ (P : Subgroup (Equiv.Perm (ZMod (q * p)))), g⁻¹ * x * g ∈ fib := by
    intro x hx
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have : g⁻¹ * (MulAut.conj g • k) * g = k := by
      rw [MulAut.smul_def, MulAut.conj_apply]; group
    rw [this]; exact hk
  have hcol : g⁻¹ * Equiv.addRight (q : ZMod (q * p)) * g⁻¹⁻¹ ∈ fib := by
    rw [inv_inv]; exact hmemP _ (hP hτ)
  intro x hx
  let φ : ↥(fib : Subgroup (Equiv.Perm (ZMod (q * p)))) →
      ↥(fib : Subgroup (Equiv.Perm (ZMod (q * p)))) :=
    fun k => ⟨g⁻¹ * k * g⁻¹⁻¹, conj_mem_fib hcol k.2⟩
  have hinj : Function.Injective φ := fun a b h => Subtype.ext (by
    have := congrArg Subtype.val h
    simpa [φ] using this)
  obtain ⟨k', hk'⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨_, hmemP x (hP hx)⟩
  have : (k' : Equiv.Perm (ZMod (q * p))) = x := by
    have := congrArg Subtype.val hk'
    simpa [φ] using this
  rw [← this]; exact k'.2

/-- **A bijection carrying one family kept by adding `q` onto another can be chosen to send adding
`q` to a fiber translation.** -/
theorem exists_conj_fib' (hlt : q < p) (S S' : Finset (Finset (ZMod (q * p))))
    (hS : Equiv.addRight (q : ZMod (q * p)) ∈ keepGroup S)
    (hS' : Equiv.addRight (q : ZMod (q * p)) ∈ keepGroup S')
    (e : Equiv.Perm (ZMod (q * p))) (he : permImg e S = S') :
    ∃ f : Equiv.Perm (ZMod (q * p)), permImg f S = S' ∧
      f * Equiv.addRight (q : ZMod (q * p)) * f⁻¹ ∈ fib := by
  set τq := Equiv.addRight (q : ZMod (q * p))
  set G := keepGroup S'
  have heS : permImg e⁻¹ S' = S := by
    rw [← he, ← permImg_mul, inv_mul_cancel, permImg_one]
  have hxG : e * τq * e⁻¹ ∈ G := by
    rw [mem_keepGroup, permImg_mul, permImg_mul, heS, mem_keepGroup.mp hS, he]
  have hτp : τq ^ p = 1 := by
    have := pow_orderOf_eq_one τq
    rwa [orderOf_addRight_q] at this
  have hzp : ∀ y : G, y ^ p = 1 → IsPGroup p (Subgroup.zpowers y) := by
    intro y hy
    refine IsPGroup.of_card (n := (orderOf y).factorization p) ?_
    rw [Nat.card_zpowers]
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp
      (show orderOf y ∣ p ^ 1 by rw [pow_one]; exact orderOf_dvd_of_pow_eq_one hy)
    rw [hk, hp.out.factorization_pow, Finsupp.single_eq_same]
  set x : G := ⟨_, hxG⟩
  have hxp : x ^ p = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    change (e * τq * e⁻¹) ^ p = 1
    rw [conj_pow, hτp, mul_one, mul_inv_cancel]
  set t : G := ⟨τq, hS'⟩
  have htp : t ^ p = 1 := Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact hτp)
  obtain ⟨P, hP⟩ := (hzp x hxp).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (hzp t htp).exists_le_sylow
  have hQfib : (Q : Subgroup G).map G.subtype ≤ fib :=
    le_fib_of_isPGroup hlt (Q.isPGroup.map G.subtype)
      ⟨t, hQ (Subgroup.mem_zpowers t), rfl⟩
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G P Q
  have hmem : h * x * h⁻¹ ∈ (Q : Subgroup G) := by
    rw [← hh, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    exact ⟨x, hP (Subgroup.mem_zpowers x), rfl⟩
  refine ⟨h.1 * e, ?_, ?_⟩
  · rw [permImg_mul, he]; exact h.2
  · have : (h * x * h⁻¹ : G).1 ∈ fib := hQfib ⟨_, hmem, rfl⟩
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, x]
    group

end OrbitCover.PrimeProduct
