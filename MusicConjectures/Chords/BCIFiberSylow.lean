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

omit [NeZero q] hp in
/-- Adding `c` carries the block at `x` to the block at `x + c`. -/
theorem act_addRight_blk (A : Finset (ZMod (q * p))) (x c : ZMod (q * p)) :
    TwicePrime.act (Equiv.addRight c) (blk A x) = blk A (x + c) := by
  ext z
  simp only [TwicePrime.mem_act, mem_blk, Equiv.addRight_symm, Equiv.coe_addRight]
  rw [show x - (z + -c) = x + c - z by ring]

omit [NeZero q] hp in
/-- Adding a multiple of `q` is a fiber translation. -/
theorem addRight_emb_mem_fib (m : ZMod p) :
    Equiv.addRight (emb (q := q) m) ∈ (fib : Subgroup (Equiv.Perm (ZMod (q * p)))) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · simp only [Equiv.coe_addRight, map_add, red_emb, add_zero]
  · simp only [Equiv.coe_addRight]; ring

/-- With a split class, the blocks at `x` plus distinct multiples of `q` are distinct. -/
theorem blk_add_emb_injective {A : Finset (ZMod (q * p))} {j₀ : ZMod q} (hj₀ : IsSplit A j₀)
    (x : ZMod (q * p)) : Function.Injective fun m : ZMod p => blk A (x + emb (q := q) m) := by
  intro m m' h
  have hd := eq_zero_of_isSplit hj₀ (d := emb (q := q) (m' - m)) (red_emb _) (fun b _ => by
    have := congrArg (fun s => x + emb (q := q) m - b ∈ s) h
    simp only [mem_blk] at this
    rw [show x + emb (q := q) m - (x + emb (q := q) m - b) = b by ring,
      show x + emb (q := q) m' - (x + emb (q := q) m - b) = b + emb (q := q) (m' - m) by
        rw [show emb (q := q) m' = emb (q := q) (m' - m) + emb m by
          rw [← emb_add, sub_add_cancel]]; ring] at this
    exact iff_of_eq this)
  rw [← emb_zero (q := q) (p := p)] at hd
  exact (sub_eq_zero.mp (emb_injective hd)).symm

/-- **A fiber translation keeping the blocks of a chord with a split class moves every block along
its own classes, and all the split classes of the block by one amount.** -/
theorem exists_emb_of_isSplit (hlt : q < p) {A : Finset (ZMod (q * p))}
    {g : Equiv.Perm (ZMod (q * p))} (hg : g ∈ fib) (hgA : g ∈ keepGroup (blocks A))
    {j₀ : ZMod q} (hj₀ : IsSplit A j₀) (x : ZMod (q * p)) :
    ∃ m : ZMod p, ∀ j, IsSplit A j → ∀ a, red a = j → g (x - a) - (x - a) = emb m := by
  set P := (fib : Subgroup (Equiv.Perm (ZMod (q * p)))) ⊓ keepGroup (blocks A)
  have hPp : IsPGroup p P := isPGroup_fib.to_le inf_le_left
  let _ : MulAction (Equiv.Perm (ZMod (q * p))) (Finset (ZMod (q * p))) :=
    Finset.mulActionFinset
  have hsm : ∀ (h : P) (s : Finset (ZMod (q * p))),
      h • s = TwicePrime.act (h : Equiv.Perm (ZMod (q * p))) s := by
    intro h s
    show (h : Equiv.Perm (ZMod (q * p))) • s = _
    rw [Finset.smul_finset_def, TwicePrime.act, Finset.map_eq_image]
    rfl
  have htr : ∀ m : ZMod p, Equiv.addRight (emb (q := q) m) ∈ P := fun m =>
    ⟨addRight_emb_mem_fib m, blocks_image_add A _⟩
  set O := MulAction.orbit P (blk A x)
  set T := univ.image fun m : ZMod p => blk A (x + emb (q := q) m)
  have hTcard : T.card = p := by
    rw [card_image_of_injective _ (blk_add_emb_injective hj₀ x), card_univ, ZMod.card]
  have hTO : (T : Set (Finset (ZMod (q * p)))) ⊆ O := by
    intro s hs
    obtain ⟨m, -, rfl⟩ := mem_image.mp hs
    refine ⟨⟨_, htr m⟩, ?_⟩
    change (⟨_, htr m⟩ : P) • blk A x = _
    rw [hsm]
    exact act_addRight_blk A x _
  have hOB : O ⊆ (blocks A : Set (Finset (ZMod (q * p)))) := by
    rintro s ⟨h, rfl⟩
    change h • blk A x ∈ _
    rw [hsm]
    have hmem : TwicePrime.act (h : Equiv.Perm (ZMod (q * p))) (blk A x) ∈
        permImg (h : Equiv.Perm (ZMod (q * p))) (blocks A) :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))
    rw [mem_keepGroup.mp h.2.2] at hmem
    exact hmem
  have hOfin : O.Finite := (blocks A).finite_toSet.subset hOB
  have : Finite O := hOfin.to_subtype
  obtain ⟨k, hk⟩ := hPp.card_orbit (blk A x)
  rw [Nat.card_coe_set_eq] at hk
  have hle : O.ncard ≤ q * p := by
    calc O.ncard ≤ (blocks A : Set (Finset (ZMod (q * p)))).ncard :=
          Set.ncard_le_ncard hOB (blocks A).finite_toSet
      _ = (blocks A).card := Set.ncard_coe_finset _
      _ ≤ (univ : Finset (ZMod (q * p))).card := card_image_le
      _ = q * p := by rw [card_univ, ZMod.card]
  have hge : p ≤ O.ncard := by
    calc p = (T : Set (Finset (ZMod (q * p)))).ncard := by rw [Set.ncard_coe_finset, hTcard]
      _ ≤ O.ncard := Set.ncard_le_ncard hTO hOfin
  have hk1 : k = 1 := by
    have h1 : p ^ 1 ≤ p ^ k := by rw [pow_one, ← hk]; exact hge
    have h2 : p ^ k < p ^ 2 := by
      rw [← hk]; calc O.ncard ≤ q * p := hle
        _ < p * p := Nat.mul_lt_mul_of_pos_right hlt hp.out.pos
        _ = p ^ 2 := (sq p).symm
    have := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h1
    have := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp h2
    omega
  have hOT : (T : Set (Finset (ZMod (q * p)))) = O :=
    Set.eq_of_subset_of_ncard_le hTO (by rw [hk, hk1, pow_one, Set.ncard_coe_finset, hTcard])
      hOfin
  have hgO : TwicePrime.act g (blk A x) ∈ O := ⟨⟨g, hg, hgA⟩, hsm _ _⟩
  rw [← hOT] at hgO
  obtain ⟨m, -, hm⟩ := mem_image.mp (Finset.mem_coe.mp hgO)
  refine ⟨m, fun j hj a ha => ?_⟩
  have hd := eq_zero_of_isSplit hj (d := emb (q := q) m - (g (x - a) - (x - a)))
    (by rw [map_sub, red_emb, red_fib_sub hg, sub_self]) (fun b hb => by
      have hK : g (x - b) - (x - b) = g (x - a) - (x - a) :=
        fib_sub_eq hg (by rw [map_sub, map_sub, hb, ha])
      have h1 : b ∈ A ↔ g (x - b) ∈ TwicePrime.act g (blk A x) := by
        rw [TwicePrime.mem_act, Equiv.symm_apply_apply, mem_blk, sub_sub_cancel]
      rw [h1, ← hm, mem_blk,
        show x + emb (q := q) m - g (x - b) = b + (emb (q := q) m - (g (x - a) - (x - a))) by
          rw [← hK]; ring])
  rw [sub_eq_zero] at hd
  exact hd.symm

end OrbitCover.PrimeProduct
