module

public import MusicConjectures.Chords.BCIReeF4Steinberg
public import TauCeti.FieldTheory.Finite.SepClosedSubfield

/-!
# Subgroups of small index of the unipotent group of `²F₄(q)`

Let `U` be the group of the fixed points of the Steinberg endomorphism of `F₄` on the product of the
positive root groups, and let `V` be the part of the 18 positive roots that are not in the groups of
the two pairs of simple roots. The file proves that a subgroup of `U` of index at most 4 contains
`V` if `q ≥ 8` (`fixedPart_le_of_index`). The proof gives, pair of roots by pair of roots, enough
commutators of elements of a subgroup of index at most 2.

R. W. Carter, *Simple Groups of Lie Type*, Wiley, 1972, Chapter 13; R. Ree, *A family of simple
groups associated with the simple Lie algebra of type (F₄)*, American Journal of Mathematics 83
(1961), pp. 401-420.
-/

@[expose] public section

open Multiplicative
open scoped commutatorElement

/-! ### Additive subgroups of index at most 2 of a finite field -/

namespace AddSubgroup

variable {F : Type*} [Field F]

theorem card_le_two_mul {A : AddSubgroup F}
    (hA : ∀ x y, x ∉ A → y ∉ A → x + y ∈ A) : Nat.card F ≤ 2 * Nat.card A := by
  have h : A.index ≤ 2 := by
    by_cases h : A = ⊤
    · simp [h]
    obtain ⟨z, hz⟩ : ∃ z, z ∉ A := by
      by_contra hc
      exact h ((AddSubgroup.eq_top_iff' A).2 fun x => by_contra fun hx => hc ⟨x, hx⟩)
    refine (AddSubgroup.index_eq_two_iff.2 ⟨z, fun b => ?_⟩).le
    by_cases hb : b ∈ A
    · exact .inr ⟨hb, fun h1 => hz ((A.add_mem_cancel_left hb).1 h1)⟩
    · exact .inl ⟨hA b z hb hz, hb⟩
  rw [← A.card_mul_index, mul_comm]
  exact Nat.mul_le_mul_right _ h

variable [Finite F]

theorem exists_ne_zero_ne {A : AddSubgroup F} (h8 : 8 ≤ Nat.card F)
    (hA : ∀ x y, x ∉ A → y ∉ A → x + y ∈ A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  have h1 := card_le_two_mul hA
  have h2 : 1 < ((A : Set F) \ {0}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem A.zero_mem]
    have : (A : Set F).ncard = Nat.card A := rfl
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff).1 h2
  exact ⟨a, ha.1, b, hb.1, ha.2, hb.2, hab⟩

/-- The products of the elements of two additive subgroups of index at most 2 of a finite field of
characteristic 2 with at least 8 elements generate it. -/
theorem eq_top_of_mul_mem [CharP F 2] {A B D : AddSubgroup F} (h8 : 8 ≤ Nat.card F)
    (hA : ∀ x y, x ∉ A → y ∉ A → x + y ∈ A) (hB : ∀ x y, x ∉ B → y ∉ B → x + y ∈ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ D) : D = ⊤ := by
  obtain ⟨a, ha, a', ha', h0, h0', hne⟩ := exists_ne_zero_ne h8 hA
  by_contra hD
  obtain ⟨z, hz⟩ : ∃ z, z ∉ D := by
    by_contra hc
    exact hD ((AddSubgroup.eq_top_iff' D).2 fun x => by_contra fun hx => hc ⟨x, hx⟩)
  have hdiv : ∀ x, x ∉ D → x / a ∉ B := fun x hx hx' => hx (by
    have := h a ha _ hx'
    rwa [mul_div_cancel₀ _ h0] at this)
  have hadd : ∀ x y, x ∉ D → y / a ∉ B → x + y ∈ D := fun x y hx hy => by
    have := h a ha _ (hB _ _ (hdiv x hx) hy)
    rwa [← add_div, mul_div_cancel₀ _ h0] at this
  have hB' : ∀ d ∈ D, d / a ∈ B := fun d hd => by
    by_contra hc
    exact hz ((D.add_mem_cancel_right hd).1 (hadd z d hz hc))
  have hr : ∀ d ∈ D, a' / a * d ∈ D := fun d hd => by
    have := h a' ha' _ (hB' d hd)
    rwa [mul_div_assoc', mul_div_right_comm] at this
  have hr0 : a' / a ≠ 0 := div_ne_zero h0' h0
  have hr' : ∀ d, a' / a * d ∈ D → d ∈ D := fun d hd => by
    have hinj : Function.Injective fun e : D => (⟨a' / a * e, hr e e.2⟩ : D) := fun e e' he =>
      Subtype.ext (mul_left_cancel₀ hr0 (Subtype.ext_iff.1 he))
    obtain ⟨e, he⟩ := Finite.surjective_of_injective hinj ⟨_, hd⟩
    rw [← mul_left_cancel₀ hr0 (Subtype.ext_iff.1 he)]
    exact e.2
  have hr1 : 1 + a' / a ≠ 0 := fun hc => hne (by
    have := CharTwo.add_eq_zero.1 hc
    rw [eq_div_iff h0, one_mul] at this
    exact this)
  refine hz ?_
  have hw : (1 + a' / a) * (z / (1 + a' / a)) = z := mul_div_cancel₀ _ hr1
  rw [← hw, add_mul, one_mul]
  by_cases hzD : z / (1 + a' / a) ∈ D
  · exact D.add_mem hzD (hr _ hzD)
  · exact hadd _ _ hzD (hdiv _ fun hc => hzD (hr' _ hc))

end AddSubgroup

namespace TauCeti.F4ShortRoot

open DynkinType

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] [CharP K 2] {m : ℕ}

/-! ### First coordinates -/

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem exists_mul_eq {i : Fin 48} {l : List (Fin 48)} (h : isChain (i :: l)) (c d : K)
    {n n' : chevalleyDatum.points K} (hn : n ∈ partPoints K l) (hn' : n' ∈ partPoints K l) :
    ∃ s ∈ partPoints K l, x i c * n * (x i d * n') = x i (c + d) * s := by
  have h' := isChain_cons.1 h
  refine ⟨_, mul_mem ((Subgroup.mem_normalizer_iff''.1 (x_mem_normalizer h'.1
    (lt_of_isChain h'.2.2.2) h'.2.2.1 d) _).1 hn) hn', ?_⟩
  rw [x_add]
  group

/-- The first coordinates of the elements of a subgroup that are in the group of a list. -/
def coords (M : Subgroup (chevalleyDatum.points K)) {i : Fin 48} {l : List (Fin 48)}
    (h : isChain (i :: l)) : AddSubgroup K where
  carrier := {c | ∃ n ∈ partPoints K l, x i c * n ∈ M}
  zero_mem' := ⟨1, one_mem _, by rw [x_zero, one_mul]; exact one_mem _⟩
  add_mem' := by
    rintro c d ⟨n, hn, hc⟩ ⟨n', hn', hd⟩
    obtain ⟨s, hs, e⟩ := exists_mul_eq h c d hn hn'
    exact ⟨s, hs, e ▸ mul_mem hc hd⟩
  neg_mem' := by
    rintro c ⟨n, hn, hc⟩
    have h' := isChain_cons.1 h
    refine ⟨x i c * n⁻¹ * (x i c)⁻¹, (Subgroup.mem_normalizer_iff.1 (x_mem_normalizer h'.1
      (lt_of_isChain h'.2.2.2) h'.2.2.1 c) _).1 (inv_mem hn), ?_⟩
    convert inv_mem hc using 1
    rw [x_neg]
    group

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
theorem mem_coords {M : Subgroup (chevalleyDatum.points K)} {i : Fin 48} {l : List (Fin 48)}
    (h : isChain (i :: l)) {c : K} :
    c ∈ coords M h ↔ ∃ n ∈ partPoints K l, x i c * n ∈ M := Iff.rfl

theorem isChain_of_isPaired {i j : Fin 48} {l : List (Fin 48)} (h : isPaired (i :: j :: l)) :
    isChain (i :: j :: l) := (isPaired_cons.1 h).2.1

/-- The fixed points of the Steinberg endomorphism in the group of a list. -/
noncomputable def fixedPart (K : Type) [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] (m : ℕ)
    (l : List (Fin 48)) : Subgroup (chevalleyDatum.points K) :=
  partPoints K l ⊓ fixedSubgroup (reeEnd K m)

omit [CharP K 2] in
theorem mem_fixedPart {l : List (Fin 48)} {g : chevalleyDatum.points K} :
    g ∈ fixedPart K m l ↔ g ∈ partPoints K l ∧ reeEnd K m g = g := Iff.rfl

omit [CharP K 2] in
theorem fixedPart_mono {l l' : List (Fin 48)} (h : l ⊆ l') : fixedPart K m l ≤ fixedPart K m l' :=
  inf_le_inf_right _ (partPoints_mono h)

/-- The first coordinates of the group of the fixed points are the elements of the field with `q`
elements. -/
theorem mem_coords_of_le {M : Subgroup (chevalleyDatum.points K)} {i j : Fin 48}
    {l : List (Fin 48)} (h : isPaired (i :: j :: l)) (hM : fixedPart K m (i :: j :: l) ≤ M) {c : K}
    (hc : c ^ reeOrder m = c) : c ∈ coords M (isChain_of_isPaired h) := by
  obtain ⟨n, hn, hF⟩ := exists_fixed h hc
  exact ⟨n, hn, hM ⟨mul_mem (x_mem_partPoints (by simp) _)
    (partPoints_mono (List.subset_cons_self _ _) hn), hF⟩⟩

/-- A subgroup contains the fixed points of the group of a list if it contains those of the group of
the next pairs and elements with all first coordinates. -/
theorem fixedPart_le_of {M : Subgroup (chevalleyDatum.points K)} {i j : Fin 48}
    {l : List (Fin 48)} (h : isPaired (i :: j :: l)) (hM : M ≤ fixedSubgroup (reeEnd K m))
    (hl : fixedPart K m l ≤ M)
    (hc : ∀ c : K, c ^ reeOrder m = c → c ∈ coords M (isChain_of_isPaired h)) :
    fixedPart K m (i :: j :: l) ≤ M := by
  rintro g ⟨hg, hF⟩
  obtain ⟨c, n, hn, rfl⟩ := exists_eq_mul_of_mem (isChain_of_isPaired h) hg
  obtain ⟨n', hn', hk⟩ := hc c (coord_of_fixed h hn hF).1
  have h1 : (x i c * n')⁻¹ * (x i c * n) ∈ fixedSubgroup (reeEnd K m) :=
    mul_mem (inv_mem (hM hk)) hF
  have h2 : (x i c * n')⁻¹ * (x i c * n) ∈ partPoints K l := by
    refine mem_of_fixed h h1 ?_
    have := mul_mem (inv_mem hn') hn
    convert this using 1
    group
  simpa using mul_mem hk (hl ⟨h2, h1⟩)

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
/-- The products of first coordinates of elements of `M` are first coordinates of elements of a
subgroup that contains the commutators of `M`. -/
theorem mul_mem_coords {M L : Subgroup (chevalleyDatum.points K)}
    (hML : ∀ g ∈ M, ∀ h ∈ M, ⁅g, h⁆ ∈ L) {α β δ : Fin 48} {A B S : List (Fin 48)}
    (h : isLeading α A β B δ S) (hA : isChain (α :: A)) (hB : isChain (β :: B))
    (hS : isChain (δ :: S)) {a b : K} (ha : a ∈ coords M hA) (hb : b ∈ coords M hB) :
    a * b ∈ coords L hS := by
  obtain ⟨n, hn, h1⟩ := ha
  obtain ⟨n', hn', h2⟩ := hb
  obtain ⟨s, hs, e⟩ := exists_commutatorElement_mul_eq h a b hn hn'
  exact ⟨s, hs, e ▸ hML _ h1 _ h2⟩

/-! ### The commutators of a subgroup of index at most 2 -/

/-- One step: the group of a pair is obtained from commutators of one element with the fixed points
of a block. -/
theorem fixedPart_le_step {M L : Subgroup (chevalleyDatum.points K)}
    (hML : ∀ g ∈ M, ∀ h ∈ M, ⁅g, h⁆ ∈ L) (hL : L ≤ fixedSubgroup (reeEnd K m))
    {α β β' δ δ' : Fin 48} {A B l : List (Fin 48)} (hA : isChain (α :: A))
    (hB : isPaired (β :: β' :: B)) (hD : isPaired (δ :: δ' :: l))
    (h : isLeading α A β (β' :: B) δ (δ' :: l)) (hBM : fixedPart K m (β :: β' :: B) ≤ M)
    {a : K} (ha : a ∈ coords M hA) (h0 : a ≠ 0) (haq : a ^ reeOrder m = a)
    (hl : fixedPart K m l ≤ L) : fixedPart K m (δ :: δ' :: l) ≤ L := by
  refine fixedPart_le_of hD hL hl fun c hc => ?_
  have h1 : (c / a) ^ reeOrder m = c / a := by rw [div_pow, hc, haq]
  have := mul_mem_coords hML h hA (isChain_of_isPaired hB) (isChain_of_isPaired hD) ha
    (mem_coords_of_le hB hBM h1)
  rwa [mul_div_cancel₀ _ h0] at this

/-- The 18 positive roots that are not in the groups of the two pairs of simple roots, in an order
where each root group normalises the group of the next ones. -/
def reeV : List (Fin 48) := [4, 10, 11, 9, 6, 13, 8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23]

/-- The pair `6, 13`: a product of two commutators without coordinate at the root 11. -/
theorem fixedPart_le_six {M L : Subgroup (chevalleyDatum.points K)}
    (hML : ∀ g ∈ M, ∀ h ∈ M, ⁅g, h⁆ ∈ L) (hM : M ≤ fixedSubgroup (reeEnd K m))
    (hL : L ≤ fixedSubgroup (reeEnd K m)) (hZ : fixedPart K m [5, 7] ≤ M) {a a' : K}
    (h3 : isChain [3, 0]) (ha : a ∈ coords M h3) (ha' : a' ∈ coords M h3) (h0 : a ≠ 0)
    (h0' : a' ≠ 0) (hne : a ≠ a') (haq : a ^ reeOrder m = a) (haq' : a' ^ reeOrder m = a')
    (hl : fixedPart K m [8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23] ≤ L) :
    fixedPart K m [6, 13, 8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23] ≤ L := by
  have hD : isPaired [6, 13, 8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23] := by decide +kernel
  have hD' : isPaired [11, 9, 6, 13, 8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23] := by
    decide +kernel
  have hD6 : isChain [6, 13, 11, 9, 8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23] := by
    decide +kernel
  have h30 : isPaired [3, 0] := by decide +kernel
  have h5 : isPaired [5, 7] := by decide +kernel
  have l6 : isLeading 3 [0] 5 [7] 6 [13, 11, 9, 8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23] := by
    decide +kernel
  have l11 : isLeading 0 [3] 5 [7] 11
      [9, 6, 13, 8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23] := by
    decide +kernel
  refine fixedPart_le_of hD hL hl fun c hc => ?_
  set e := 2 ^ m * reeExp 3 with he
  have hpow (b : K) (hb : b ^ reeOrder m = b) : (b ^ e) ^ reeOrder m = b ^ e := by
    rw [pow_right_comm, hb]
  -- the coordinate at 6 of the product, without coordinate at 11
  have hκ : a + a' * (a ^ e / a' ^ e) ≠ 0 := by
    intro h
    have h1 : a = a' * (a ^ e / a' ^ e) := CharTwo.add_eq_zero.1 h
    set r := a / a' with hr
    have h2 : r = r ^ e := by
      rw [hr, div_pow, div_eq_iff h0', mul_comm]
      exact h1
    have he2 : e * e = reeOrder m * 2 := by
      rw [he, show reeExp 3 = 2 by decide, reeOrder]
      ring
    have h3 : r ^ 2 = r := by
      calc r ^ 2 = (r ^ reeOrder m) ^ 2 := by
            rw [show r ^ reeOrder m = r by rw [hr, div_pow, haq, haq']]
        _ = (r ^ e) ^ e := by rw [← pow_mul, ← pow_mul, he2]
        _ = r := by rw [← h2, ← h2]
    have hr0 : r ≠ 0 := div_ne_zero h0 h0'
    have h4 : r = 1 := mul_left_cancel₀ hr0 (by rw [mul_one, ← pow_two, h3])
    exact hne ((div_eq_one_iff_eq h0').1 h4)
  set s := c / (a + a' * (a ^ e / a' ^ e)) with hs
  set s' := a ^ e / a' ^ e * s with hs'
  have hsq : s ^ reeOrder m = s := by
    rw [hs, div_pow, hc, reeOrder, add_pow_char_pow, mul_pow, div_pow]
    rw [reeOrder] at haq haq' hpow
    rw [haq, haq', hpow a haq, hpow a' haq']
  have hsq' : s' ^ reeOrder m = s' := by
    rw [hs', mul_pow, div_pow, hsq, hpow a haq, hpow a' haq']
  obtain ⟨n, hn, hy⟩ := ha
  obtain ⟨n', hn', hy'⟩ := ha'
  obtain ⟨z, hz, hZ1⟩ := mem_coords_of_le h5 hZ hsq
  obtain ⟨z', hz', hZ2⟩ := mem_coords_of_le h5 hZ hsq'
  obtain ⟨t, ht, e1⟩ := exists_commutatorElement_mul_eq l6 a s hn hz
  obtain ⟨t', ht', e2⟩ := exists_commutatorElement_mul_eq l6 a' s' hn' hz'
  obtain ⟨p, hp, e3⟩ := (coord_of_fixed h30 hn (hM hy)).2
  obtain ⟨p', hp', e4⟩ := (coord_of_fixed h30 hn' (hM hy')).2
  have hsub : partPoints K [] ≤ partPoints K [3] := partPoints_mono (by simp)
  obtain ⟨u, hu, e5⟩ := exists_commutatorElement_mul_eq l11 (a ^ e) s
    (mul_mem (x_mem_partPoints (i := 3) (l := [3]) (by simp) a) (hsub hp)) hz
  obtain ⟨u', hu', e6⟩ := exists_commutatorElement_mul_eq l11 (a' ^ e) s'
    (mul_mem (x_mem_partPoints (i := 3) (l := [3]) (by simp) a') (hsub hp')) hz'
  rw [← he] at e3 e4
  rw [← e3] at e5
  rw [← e4] at e6
  have hk := mul_mem (hML _ hy _ hZ1) (hML _ hy' _ hZ2)
  obtain ⟨v, hv, e7⟩ := exists_mul_eq hD6 (a * s) (a' * s') ht ht'
  obtain ⟨w, hw, e8⟩ := exists_mul_eq (isChain_of_isPaired hD') (a ^ e * s) (a' ^ e * s') hu hu'
  have h6 : a * s + a' * s' = c := by
    rw [hs', ← mul_assoc, ← add_mul, hs, mul_div_cancel₀ _ hκ]
  have h11 : a ^ e * s + a' ^ e * s' = 0 := by
    rw [hs', ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h0')]
    exact CharTwo.add_self_eq_zero _
  rw [h6] at e7
  rw [h11, x_zero, one_mul] at e8
  have e9 := (congrArg₂ (· * ·) e1 e2).trans e7
  have e10 := (congrArg₂ (· * ·) e5 e6).trans e8
  have hk6 : w ∈ partPoints K [6, 13, 8, 16, 12, 15, 14, 18, 17, 21, 19, 22, 20, 23] :=
    mem_of_fixed hD' (e10 ▸ hL hk) hw
  obtain ⟨d, o, ho, e11⟩ := exists_eq_mul_of_mem (isChain_of_isPaired hD) hk6
  have hd : d = c := x_mul_inj hD6 (partPoints_mono (by decide) ho) hv
    (e11.symm.trans (e10.symm.trans e9))
  subst hd
  exact ⟨o, ho, e11 ▸ e10 ▸ hk⟩

/-- The group of the 18 roots is in a subgroup `L` that contains the commutators of `M`, if `M`
contains this group and that of the pair `5, 7`, and has large enough first coordinates at the
roots 3 and 2. -/
theorem fixedPart_reeV_le_of {M L : Subgroup (chevalleyDatum.points K)} (hq : 8 ≤ reeOrder m)
    (hML : ∀ g ∈ M, ∀ h ∈ M, ⁅g, h⁆ ∈ L) (hM : M ≤ fixedSubgroup (reeEnd K m))
    (hL : L ≤ fixedSubgroup (reeEnd K m)) (hV : fixedPart K m reeV ≤ M)
    (hZ : fixedPart K m [5, 7] ≤ M) (h3 : isChain [3, 0]) (h2 : isChain [2, 1, 5, 7])
    (hI3 : ∀ c d : K, c ^ reeOrder m = c → d ^ reeOrder m = d → c ∉ coords M h3 →
      d ∉ coords M h3 → c + d ∈ coords M h3)
    (hI2 : ∀ c d : K, c ^ reeOrder m = c → d ^ reeOrder m = d → c ∉ coords M h2 →
      d ∉ coords M h2 → c + d ∈ coords M h2) : fixedPart K m reeV ≤ L := by
  let F := frobeniusFixedSubfield K 2 (2 * m + 1)
  have hF : Finite F := finite_frobeniusFixedSubfield K 2 _ (by omega)
  have hpow (c : F) : (c : K) ^ reeOrder m = c := mem_frobeniusFixedSubfield.1 c.2
  have hcard : 8 ≤ Nat.card F := by
    rw [card_frobeniusFixedSubfield K 2 _ (by omega)]
    exact hq
  have : CharP F 2 := (algebraMap F K).charP (algebraMap F K).injective 2
  let A := (coords M h3).comap F.subtype.toAddMonoidHom
  let B := (coords M h2).comap F.subtype.toAddMonoidHom
  have hA : ∀ c d, c ∉ A → d ∉ A → c + d ∈ A := fun c d => hI3 c d (hpow c) (hpow d)
  have hB : ∀ c d, c ∉ B → d ∉ B → c + d ∈ B := fun c d => hI2 c d (hpow c) (hpow d)
  obtain ⟨a, ha, a', ha', h0, h0', hne⟩ := AddSubgroup.exists_ne_zero_ne hcard hA
  obtain ⟨b, hb, -, -, hb0, -, -⟩ := AddSubgroup.exists_ne_zero_ne hcard hB
  have hcoe {c : F} (hc : c ≠ 0) : (c : K) ≠ 0 := fun h => hc (Subtype.ext h)
  have hone {l : List (Fin 48)} (hl : fixedPart K m l ≤ M) {i j : Fin 48} {l' : List (Fin 48)}
      (h : isPaired (i :: j :: l')) (h' : i :: j :: l' ⊆ l) :
      (1 : K) ∈ coords M (isChain_of_isPaired h) :=
    mem_coords_of_le h ((fixedPart_mono h').trans hl) (one_pow _)
  have c0 : fixedPart K m [] ≤ L := by
    refine inf_le_left.trans (le_trans (partPoints_le_iff.2 (by simp)) bot_le)
  have p4 : isPaired [4, 10, 12, 15] := by decide +kernel
  have p11 : isPaired [11, 9, 20, 23] := by decide +kernel
  have c20 := fixedPart_le_step hML hL (β := 17) (β' := 21) (B := []) (δ := 20) (δ' := 23)
    (l := []) (isChain_of_isPaired p4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((fixedPart_mono (by decide)).trans hV) (hone hV p4 (by decide)) one_ne_zero (one_pow _) c0
  have c19 := fixedPart_le_step hML hL (β := 8) (β' := 16) (B := []) (δ := 19) (δ' := 22)
    (isChain_of_isPaired p11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((fixedPart_mono (by decide)).trans hV) (hone hV p11 (by decide)) one_ne_zero (one_pow _) c20
  have c17 := fixedPart_le_step hML hL (β := 6) (β' := 13) (B := [19, 22]) (δ := 17) (δ' := 21)
    (isChain_of_isPaired p11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((fixedPart_mono (by decide)).trans hV) (hone hV p11 (by decide)) one_ne_zero (one_pow _) c19
  have c14 := fixedPart_le_step hML hL (β := 11) (β' := 9) (B := [20, 23]) (δ := 14) (δ' := 18)
    (isChain_of_isPaired p4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((fixedPart_mono (by decide)).trans hV) (hone hV p4 (by decide)) one_ne_zero (one_pow _) c17
  have c12 := fixedPart_le_step hML hL (β := 11) (β' := 9) (B := [20, 23]) (δ := 12) (δ' := 15)
    h3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((fixedPart_mono (by decide)).trans hV) ha (hcoe h0) (hpow a) c14
  have c8 := fixedPart_le_step hML hL (β := 5) (β' := 7) (B := []) (δ := 8) (δ' := 16)
    (isChain_of_isPaired p4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hZ (hone hV p4 (by decide)) one_ne_zero (one_pow _) c12
  have c6 := fixedPart_le_six hML hM hL hZ h3 ha ha' (hcoe h0) (hcoe h0')
    (fun h => hne (Subtype.ext h)) (hpow a) (hpow a') c8
  have c11 := fixedPart_le_step hML hL (β := 10) (β' := 4) (B := [12, 15]) (δ := 11) (δ' := 9)
    h2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((fixedPart_mono (by decide)).trans hV) hb (hcoe hb0) (hpow b) c6
  have p : isPaired reeV := by decide +kernel
  refine fixedPart_le_of p hL c11 fun c hc => ?_
  have hD : (coords L (isChain_of_isPaired p)).comap F.subtype.toAddMonoidHom = ⊤ :=
    AddSubgroup.eq_top_of_mul_mem hcard hA hB fun a ha b hb =>
      mul_mem_coords hML (by decide +kernel) h3 h2 (isChain_of_isPaired p) ha hb
  have : (⟨c, mem_frobeniusFixedSubfield.2 hc⟩ : F) ∈
      (coords L (isChain_of_isPaired p)).comap F.subtype.toAddMonoidHom :=
    hD ▸ AddSubgroup.mem_top _
  exact this

/-- The 24 positive roots. -/
def reeU : List (Fin 48) := [0, 3, 2, 1, 5, 7] ++ reeV

/-- The first coordinates of a subgroup of index at most 2 have index at most 2. -/
theorem add_mem_coords {M : Subgroup (chevalleyDatum.points K)}
    (hM : ∀ g ∈ fixedPart K m reeU, ∀ h ∈ fixedPart K m reeU, g ∉ M → h ∉ M → g * h ∈ M)
    {i j : Fin 48} {l : List (Fin 48)} (h : isPaired (i :: j :: l)) (hU : i :: j :: l ⊆ reeU)
    {c d : K} (hc : c ^ reeOrder m = c) (hd : d ^ reeOrder m = d)
    (hc' : c ∉ coords M (isChain_of_isPaired h)) (hd' : d ∉ coords M (isChain_of_isPaired h)) :
    c + d ∈ coords M (isChain_of_isPaired h) := by
  obtain ⟨n, hn, hF⟩ := exists_fixed h hc
  obtain ⟨n', hn', hF'⟩ := exists_fixed h hd
  have hmem (c : K) {n : chevalleyDatum.points K} (hn : n ∈ partPoints K (j :: l))
      (hF : reeEnd K m (x i c * n) = x i c * n) : x i c * n ∈ fixedPart K m reeU :=
    fixedPart_mono hU ⟨mul_mem (x_mem_partPoints (by simp) _)
      (partPoints_mono (List.subset_cons_self _ _) hn), hF⟩
  obtain ⟨s, hs, e⟩ := exists_mul_eq (isChain_of_isPaired h) c d hn hn'
  exact ⟨s, hs, e ▸ hM _ (hmem c hn hF) _ (hmem d hn' hF') (fun h => hc' ⟨n, hn, h⟩)
    fun h => hd' ⟨n', hn', h⟩⟩

omit [Algebra (ZMod 2) K] [IsAlgClosed K] in
/-- The square of an element of the group of the roots 2, 1, 5, 7. -/
theorem exists_mul_self_eq (a b : K) {n : chevalleyDatum.points K} (hn : n ∈ partPoints K [5, 7]) :
    ∃ s ∈ partPoints K [7], x 1 a * (x 2 b * n) * (x 1 a * (x 2 b * n)) = x 5 (a * b) * s := by
  have h2 (i : Fin 48) (u : K) : x i u * x i u = 1 := by
    rw [← x_add, CharTwo.add_self_eq_zero, x_zero]
  have hb : partPoints K [] ≤ ⊥ := partPoints_le_iff.2 (by simp)
  obtain ⟨p, n₁, hn₁, rfl⟩ := exists_eq_mul_of_mem (i := 5) (l := [7]) (by decide +kernel) hn
  obtain ⟨r, n₂, hn₂, rfl⟩ := exists_eq_mul_of_mem (i := 7) (l := []) (by decide +kernel) hn₁
  obtain rfl := Subgroup.mem_bot.1 (hb hn₂)
  obtain ⟨s, hs, e⟩ := exists_commutatorElement_mul_eq (α := 1) (A := []) (β := 2) (B := [])
    (δ := 5) (S := [7]) (by decide +kernel) a b (one_mem _) (one_mem _)
  refine ⟨s, hs, ?_⟩
  rw [← e, mul_one, mul_one, mul_one, commutatorElement_def, ← x_neg, ← x_neg, CharTwo.neg_eq,
    CharTwo.neg_eq]
  have c15 := x_mul_comm (i := 1) (j := 5) (by decide) (by decide) (by decide +kernel) a p
  have c17 := x_mul_comm (i := 1) (j := 7) (by decide) (by decide) (by decide +kernel) a r
  have c25 := x_mul_comm (i := 2) (j := 5) (by decide) (by decide) (by decide +kernel) b p
  have c27 := x_mul_comm (i := 2) (j := 7) (by decide) (by decide) (by decide +kernel) b r
  have c57 := x_mul_comm (i := 5) (j := 7) (by decide) (by decide) (by decide +kernel) p r
  calc x 1 a * (x 2 b * (x 5 p * x 7 r)) * (x 1 a * (x 2 b * (x 5 p * x 7 r))) =
      x 1 a * x 2 b * x 5 p * (x 7 r * x 1 a) * x 2 b * x 5 p * x 7 r := by group
    _ = x 1 a * x 2 b * (x 5 p * x 1 a) * (x 7 r * x 2 b) * x 5 p * x 7 r := by
      rw [← c17]; group
    _ = x 1 a * x 2 b * x 1 a * (x 5 p * x 2 b) * (x 7 r * x 5 p) * x 7 r := by
      rw [← c15, ← c27]; group
    _ = x 1 a * x 2 b * x 1 a * x 2 b * (x 5 p * x 5 p) * (x 7 r * x 7 r) := by
      rw [← c25, ← c57]; group
    _ = _ := by rw [h2, h2, mul_one, mul_one]

/-- A subgroup of index at most 2 contains the group of the pair `5, 7`, whose elements are
squares. -/
theorem fixedPart_le_of_mul_self {M : Subgroup (chevalleyDatum.points K)}
    (hM : M ≤ fixedSubgroup (reeEnd K m)) (hsq : ∀ g ∈ fixedPart K m reeU, g * g ∈ M) :
    fixedPart K m [5, 7] ≤ M := by
  have p2 : isPaired [2, 1, 5, 7] := by decide +kernel
  refine fixedPart_le_of (by decide +kernel) hM
    (inf_le_left.trans (le_trans (partPoints_le_iff.2 (by simp)) bot_le)) fun c hc => ?_
  let F := frobeniusFixedSubfield K 2 (2 * m + 1)
  have hF : Finite F := finite_frobeniusFixedSubfield K 2 _ (by omega)
  have hpow (c : F) : (c : K) ^ reeOrder m = c := mem_frobeniusFixedSubfield.1 c.2
  set e := 2 ^ m * reeExp 2 with he
  have he0 : e ≠ 0 := two_pow_mul_reeExp_ne_zero 2
  have he2 : e * e = reeOrder m * 2 := by
    rw [he, show reeExp 2 = 2 by decide, reeOrder]
    ring
  have hinj : Function.Injective fun t : F => t ^ e * t := by
    intro t t' h
    have h : t ^ e * t = t' ^ e * t' := h
    by_cases h0 : t' = 0
    · subst h0
      simpa [he0] using h
    have h1 : (t / t') ^ e * (t / t') = 1 := by
      rw [div_pow, div_mul_div_comm, h, div_self (mul_ne_zero (pow_ne_zero _ h0) h0)]
    set r := t / t' with hr
    have hr0 : r ≠ 0 := right_ne_zero_of_mul_eq_one h1
    have h2 : r ^ e = r⁻¹ := eq_inv_of_mul_eq_one_left h1
    have h3 : r ^ 2 = r := by
      calc r ^ 2 = (r ^ reeOrder m) ^ 2 := by rw [Subtype.ext (hpow r) (a1 := r ^ reeOrder m)]
        _ = (r ^ e) ^ e := by rw [← pow_mul, ← pow_mul, he2]
        _ = r := by rw [h2, inv_pow, h2, inv_inv]
    have h4 : r = 1 := mul_left_cancel₀ hr0 (by rw [mul_one, ← pow_two, h3])
    exact (div_eq_one_iff_eq h0).1 h4
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective hinj ⟨c, mem_frobeniusFixedSubfield.2 hc⟩
  have ht : (t : K) ^ e * t = c := congrArg Subtype.val ht
  obtain ⟨n, hn, hF'⟩ := exists_fixed p2 (hpow t)
  obtain ⟨n', hn', e1⟩ := (coord_of_fixed p2 hn hF').2
  have h1 : x 2 (t : K) * n ∈ fixedPart K m reeU :=
    fixedPart_mono (l := [2, 1, 5, 7]) (by decide) ⟨mul_mem (x_mem_partPoints (by simp) _)
      (partPoints_mono (List.subset_cons_self _ _) hn), hF'⟩
  obtain ⟨s, hs, e2⟩ := exists_mul_self_eq ((t : K) ^ e) t hn'
  refine ⟨s, hs, ?_⟩
  rw [← ht, ← e2, ← e1]
  exact hsq _ h1

/-- A subgroup of index at most 4 of the unipotent group of `²F₄(q)`, `q ≥ 8`, contains the group of
the 18 roots. -/
theorem fixedPart_le_of_index (hq : 8 ≤ reeOrder m) [Finite (fixedPart K m reeU)]
    (hp : IsPGroup 2 (fixedPart K m reeU)) {L : Subgroup (chevalleyDatum.points K)} {i : ℕ}
    (hi : i ≤ 2) (hL : L.relIndex (fixedPart K m reeU) = 2 ^ i) : fixedPart K m reeV ≤ L := by
  have hVU : fixedPart K m reeV ≤ fixedPart K m reeU := fixedPart_mono (by decide)
  have hZU : fixedPart K m [5, 7] ≤ fixedPart K m reeU := fixedPart_mono (by decide)
  have p3 : isPaired [3, 0] := by decide +kernel
  have p2 : isPaired [2, 1, 5, 7] := by decide +kernel
  -- a subgroup of index at most 2 contains the commutators
  have key {M L : Subgroup (chevalleyDatum.points K)}
      (hM : ∀ g ∈ fixedPart K m reeU, ∀ h ∈ fixedPart K m reeU, g ∉ M → h ∉ M → g * h ∈ M)
      (hMU : M ≤ fixedPart K m reeU) (hLU : L ≤ fixedPart K m reeU)
      (hML : ∀ g ∈ M, ∀ h ∈ M, ⁅g, h⁆ ∈ L) (hV : fixedPart K m reeV ≤ M)
      (hZ : fixedPart K m [5, 7] ≤ M) : fixedPart K m reeV ≤ L :=
    fixedPart_reeV_le_of hq hML (hMU.trans inf_le_right) (hLU.trans inf_le_right) hV hZ
      (isChain_of_isPaired p3) (isChain_of_isPaired p2)
      (fun c d hc hd => add_mem_coords hM p3 (by decide) hc hd)
      (fun c d hc hd => add_mem_coords hM p2 (by decide) hc hd)
  have hsq {M : Subgroup (chevalleyDatum.points K)}
      (hM : ∀ g ∈ fixedPart K m reeU, ∀ h ∈ fixedPart K m reeU, g ∉ M → h ∉ M → g * h ∈ M) :
      ∀ g ∈ fixedPart K m reeU, g * g ∈ M := fun g hg => by
    by_cases h : g ∈ M
    · exact mul_mem h h
    · exact hM g hg g hg h h
  have key2 {M : Subgroup (chevalleyDatum.points K)}
      (hM : ∀ g ∈ fixedPart K m reeU, ∀ h ∈ fixedPart K m reeU, g ∉ M → h ∉ M → g * h ∈ M)
      (hMU : M ≤ fixedPart K m reeU) : fixedPart K m reeV ≤ M := by
    refine key (M := fixedPart K m reeU) (fun g hg _ _ h => absurd hg h) le_rfl hMU
      (fun g hg h hh => ?_) hVU hZU
    have e : ⁅g, h⁆ = (g * h) * (g * h) * ((h⁻¹ * g⁻¹ * h) * (h⁻¹ * g⁻¹ * h)) *
        (h⁻¹ * h⁻¹) := by
      rw [commutatorElement_def]; group
    rw [e]
    have hh' := inv_mem hh
    exact mul_mem (mul_mem (hsq hM _ (mul_mem hg hh))
      (hsq hM _ (mul_mem (mul_mem hh' (inv_mem hg)) hh))) (hsq hM _ hh')
  -- the subgroups of the group of fixed points
  set U := fixedPart K m reeU with hU
  have idx {M : Subgroup U} (hM : M.index = 2) :
      ∀ g ∈ U, ∀ h ∈ U, g ∉ M.map U.subtype → h ∉ M.map U.subtype → g * h ∈ M.map U.subtype := by
    intro g hg h hh h1 h2
    have h1' : (⟨g, hg⟩ : U) ∉ M := fun h => h1 ⟨_, h, rfl⟩
    have h2' : (⟨h, hh⟩ : U) ∉ M := fun h => h2 ⟨_, h, rfl⟩
    exact ⟨⟨g, hg⟩ * ⟨h, hh⟩, (Subgroup.mul_mem_iff_of_index_two hM).2 (iff_of_false h1' h2'), rfl⟩
  let L' : Subgroup U := L.subgroupOf U
  have hL' : L'.index = 2 ^ i := hL
  have hLL : L'.map U.subtype ≤ L := by
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  refine le_trans ?_ hLL
  interval_cases i
  · rw [pow_zero, Subgroup.index_eq_one] at hL'
    rw [hL']
    exact fun g hg => ⟨⟨g, hVU hg⟩, trivial, rfl⟩
  · exact key2 (idx hL') (Subgroup.map_subtype_le _)
  · obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hp
    have h4 := L'.card_mul_index
    rw [hL', hn] at h4
    obtain ⟨k, hk⟩ : ∃ k, Nat.card L' = 2 ^ k :=
      ((Nat.dvd_prime_pow Nat.prime_two).1 ⟨_, h4.symm⟩).imp fun _ h => h.2
    have hkn : k + 2 = n := by
      rw [hk, ← pow_add] at h4
      exact Nat.pow_right_injective le_rfl h4
    obtain ⟨M, hM, hLM⟩ := Sylow.exists_subgroup_card_pow_succ (G := U) (p := 2) (n := k)
      (by rw [hn]; exact pow_dvd_pow _ (by omega)) hk
    have hM2 : M.index = 2 := by
      have := M.card_mul_index
      rw [hM, hn, ← hkn, show k + 2 = k + 1 + 1 by ring, pow_succ _ (k + 1)] at this
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have hLi : (L'.subgroupOf M).index = 2 := by
      have h5 := (L'.subgroupOf M).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLM).toEquiv, hk, hM, pow_succ] at h5
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h5
    refine key (idx hM2) (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _) ?_
      (key2 (idx hM2) (Subgroup.map_subtype_le _))
      (fixedPart_le_of_mul_self ((Subgroup.map_subtype_le _).trans inf_le_right) (hsq (idx hM2)))
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨⁅g, h⁆, ?_, map_commutatorElement _ _ _⟩
    have hn : (L'.subgroupOf M).Normal := Subgroup.normal_of_index_eq_two hLi
    have h6 : ⁅(⟨g, hg⟩ : M), ⟨h, hh⟩⁆ ∈ L'.subgroupOf M := by
      have hs (a : M) := Subgroup.mul_self_mem_of_index_two hLi a
      rw [show ⁅(⟨g, hg⟩ : M), ⟨h, hh⟩⁆ = _ from commutatorElement_def _ _]
      generalize (⟨g, hg⟩ : M) = a
      generalize (⟨h, hh⟩ : M) = b
      rw [show a * b * a⁻¹ * b⁻¹ = (a * b) * (a * b) * ((b⁻¹ * a⁻¹ * b) * (b⁻¹ * a⁻¹ * b)) *
        (b⁻¹ * b⁻¹) by group]
      exact mul_mem (mul_mem (hs _) (hs _)) (hs _)
    exact h6

end TauCeti.F4ShortRoot
