module

public import Mathlib.RingTheory.ZMod
public import MusicConjectures.Chords.SandpileCirculant
public import MusicConjectures.Chords.SandpileThreeAdic
public import MusicConjectures.Chords.SandpileUlm

/-!
# Theorem H for the notes: the counts on `3^a` notes

The note graph of the offsets `0, t, t'` (`t ≡ 1`, `t' ≡ 2 (mod 3)`) on the note clock of `3^a`
notes has a sandpile group whose 3-part is `(a + 1, a, a − 1)`
(`notes/problems/sandpile-conjecture-h.md`, Step 3). In Lean it is stated through the counts
that `Sandpile.oneFactorTripled_of_card_torsionBy` asks for: the elements killed by `3^j`.

The proof meets the integer side and the 3-adic side modulo `N = 3^j`: for a group `G`, the
index of `N G` in `G` counts what `N` kills when `G` is finite, and it is unchanged when `G` is
replaced by its quotient `ℤ[z]/(z w, z² R)` (`Sandpile.intCokernelLapNoteEquiv`), and that
modulo `N` is `(ZMod N)[z]/(z w, z² R)`, which is also the reduction of the 3-adic ring of
`Sandpile.nonempty_notesThreeAdicEquiv`. The free summand `ℤ` (or `ℤ₃`) gives a factor `N` on
both sides.
-/

@[expose] public section

open Polynomial AddCommGroup
open scoped Matrix

namespace Sandpile

/-! ### Index of `N G` -/

section Index

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem index_nsmulSubgroup_congr (e : G ≃+ H) (N : ℕ) :
    (nsmulSubgroup G N).index = (nsmulSubgroup H N).index := by
  have : nsmulSubgroup G N = (nsmulSubgroup H N).comap e.toAddMonoidHom := by
    ext x
    simp only [AddSubgroup.mem_comap, mem_nsmulSubgroup_iff, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, (map_nsmul e N y).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨e.symm y, by rw [← e.symm_apply_apply x, ← hy, map_nsmul]⟩
  rw [this, AddSubgroup.index_comap_of_surjective _ e.surjective]

theorem index_nsmulSubgroup_prod (N : ℕ) :
    (nsmulSubgroup (G × H) N).index = (nsmulSubgroup G N).index * (nsmulSubgroup H N).index := by
  have : nsmulSubgroup (G × H) N = (nsmulSubgroup G N).prod (nsmulSubgroup H N) := by
    ext ⟨x, y⟩
    simp only [AddSubgroup.mem_prod, mem_nsmulSubgroup_iff, Prod.ext_iff, Prod.smul_fst,
      Prod.smul_snd, Prod.exists]
    constructor
    · rintro ⟨a, b, ha, hb⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨a, b, ha, hb⟩
  rw [this, AddSubgroup.index_prod]

/-- In a finite group, `N G` has as many cosets as `N` kills elements. -/
theorem index_nsmulSubgroup_of_finite [Finite G] (N : ℕ) :
    (nsmulSubgroup G N).index = Nat.card (AddSubgroup.torsionBy G (N : ℤ)) := by
  have h1 := card_nsmulSubgroup_mul_card_torsionBy G N
  have h2 := (nsmulSubgroup G N).card_mul_index
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)

end Index

/-! ### Rings: `N (R/I)` and reduction modulo `N` -/

section Ring

variable {R : Type*} [CommRing R]

/-- For `π : R → G` onto with kernel `I`, `N G` has the index of `I + (N)` in `R`. -/
theorem index_nsmulSubgroup_of_surjective {G : Type*} [AddCommGroup G] (π : R →+ G)
    (hπ : Function.Surjective π) (I : Ideal R) (hI : π.ker = I.toAddSubgroup) (N : ℕ) :
    (nsmulSubgroup G N).index = (I ⊔ Ideal.span {(N : R)}).toAddSubgroup.index := by
  have : (nsmulSubgroup G N).comap π = (I ⊔ Ideal.span {(N : R)}).toAddSubgroup := by
    ext x
    have hmem (z : R) : π z = 0 ↔ z ∈ I := by
      rw [← AddMonoidHom.mem_ker, hI, Submodule.mem_toAddSubgroup]
    simp only [AddSubgroup.mem_comap, mem_nsmulSubgroup_iff, Submodule.mem_toAddSubgroup,
      Submodule.mem_sup, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := hπ y
      refine ⟨x - N • y, (hmem _).mp (by rw [map_sub, map_nsmul, hy, sub_self]), N • y,
        ⟨y, by rw [nsmul_eq_mul, mul_comm]⟩, sub_add_cancel x _⟩
    · rintro ⟨a, ha, _, ⟨r, rfl⟩, hx⟩
      refine ⟨π r, ?_⟩
      rw [← hx, ← map_nsmul, nsmul_eq_mul, map_add, (hmem a).mpr ha, zero_add, mul_comm]
  rw [← this, AddSubgroup.index_comap_of_surjective _ hπ]

theorem index_toAddSubgroup_ker {S : Type*} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) : (RingHom.ker f).toAddSubgroup.index = Nat.card S := by
  have : (RingHom.ker f).toAddSubgroup = f.toAddMonoidHom.ker := by
    ext x; simp [RingHom.mem_ker]
  rw [this, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hf, AddSubgroup.card_top]

/-- **Reduction modulo `N`**: for `φ : A → B` onto with kernel `(N)`, `I + (N)` has in `A[X]` the
index `|B[X] / φ(I)|`. -/
theorem index_sup_span_natCast {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (hs : Function.Surjective φ) (N : ℕ) (hφ : RingHom.ker φ = Ideal.span {(N : A)})
    (I : Ideal A[X]) :
    (I ⊔ Ideal.span {(N : A[X])}).toAddSubgroup.index =
      Nat.card (B[X] ⧸ I.map (mapRingHom φ)) := by
  have hm : Function.Surjective (mapRingHom φ) := map_surjective φ hs
  have hker : RingHom.ker ((Ideal.Quotient.mk (I.map (mapRingHom φ))).comp (mapRingHom φ)) =
      I ⊔ Ideal.span {(N : A[X])} := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective _ hm,
      ← RingHom.ker_eq_comap_bot, Polynomial.ker_mapRingHom, hφ, Ideal.map_span,
      Set.image_singleton, map_natCast]
  rw [← hker]
  exact index_toAddSubgroup_ker _ (Ideal.Quotient.mk_surjective.comp hm)

/-- `N R` is the ideal `(N)`. -/
theorem nsmulSubgroup_eq_span (N : ℕ) :
    nsmulSubgroup R N = (Ideal.span {(N : R)}).toAddSubgroup := by
  ext x
  rw [mem_nsmulSubgroup_iff, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton']
  simp only [nsmul_eq_mul, mul_comm]

theorem index_nsmulSubgroup_of_ker (N : ℕ) [NeZero N] (φ : R →+* ZMod N)
    (hφ : RingHom.ker φ = Ideal.span {(N : R)}) : (nsmulSubgroup R N).index = N := by
  rw [nsmulSubgroup_eq_span, ← hφ, index_toAddSubgroup_ker _ (ZMod.ringHom_surjective φ),
    Nat.card_zmod]

end Ring

/-! ### The count -/

/-- The offsets `0, t, t'` with `t` prime to 3 reach every note of the note clock of `3^(e+1)`
notes. -/
theorem closure_eq_top_three_pow (e t t' : ℕ) (ht : t % 3 = 1) :
    let c : Fin 3 → ZMod (3 ^ (e + 1)) := ![0, (t : ZMod (3 ^ (e + 1))), (t' : ZMod (3 ^ (e + 1)))]
    AddSubgroup.closure {c 1 - c 0, c 2 - c 0} = ⊤ := by
  intro c
  have hcop : Nat.Coprime t (3 ^ (e + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)))
  have h1 : (1 : ZMod (3 ^ (e + 1))) ∈ AddSubgroup.closure {c 1 - c 0, c 2 - c 0} := by
    let u := ZMod.unitOfCoprime t hcop
    have hu : ((u⁻¹ : (ZMod (3 ^ (e + 1)))ˣ) : ZMod (3 ^ (e + 1))).val • (c 1 - c 0) = 1 := by
      have : (u : ZMod (3 ^ (e + 1))) = t := ZMod.coe_unitOfCoprime t hcop
      simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero,
        nsmul_eq_mul, ZMod.natCast_zmod_val, ← this, Units.inv_mul]
    rw [← hu]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_insert _ _)) _
  rw [eq_top_iff]
  intro x _
  rw [← ZMod.natCast_zmod_val x, ← nsmul_one]
  exact AddSubgroup.nsmul_mem _ h1 _

/-- **The notes, the integer side**: on any note clock where the offsets `0, t, t'` reach every
note, the elements of the notes' sandpile group killed by `3^j`, times `3^j` (the free summand),
are counted by `(ZMod 3^j)[z]/(z w, z² R)`. -/
theorem card_torsionBy_lapNote_mul_eq {n : ℕ} [NeZero n] (t t' : ℕ) (R : ℤ[X])
    (hR : (1 + (X + 1) ^ t + (X + 1) ^ t') * ((X + 1) ^ t' + (X + 1) ^ t + (X + 1) ^ (t + t')) -
      9 * (X + 1) ^ (t + t') = X ^ 2 * R)
    (hconn : AddSubgroup.closure {(![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 1 -
      (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 0,
      (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 2 -
      (![0, (t : ZMod n), (t' : ZMod n)] : Fin 3 → ZMod n) 0} = ⊤) (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup
        (lapNote ![0, (t : ZMod n), (t' : ZMod n)])) ((3 ^ j : ℕ) : ℤ)) * 3 ^ j =
      Nat.card ((ZMod (3 ^ j))[X] ⧸ (Ideal.span {X * geomZ n, X * (X * R)}).map
        (mapRingHom (Int.castRingHom (ZMod (3 ^ j))))) := by
  set c : Fin 3 → ZMod n := ![0, (t : ZMod n), (t' : ZMod n)] with hc
  have hdet := det_submatrix_ne_lapNote_ne_zero c hconn
  have hL := eq_sub_of_add_eq' (biadj_mul_add_lapNote c)
  have hsymm : (lapNote c).IsSymm := by
    rw [Matrix.IsSymm, hL, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hker : lapNote c *ᵥ (fun _ => (1 : ℤ)) = 0 := by
    rw [hL, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      biadj_mulVec_one, Matrix.mulVec_smul, biadj_transpose_mulVec_one, smul_smul]
    ext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    norm_num
  have := Matrix.finite_intCokernel_of_det_ne_zero hdet
  have := Matrix.finite_intCriticalGroup (lapNote c)
  have eK := Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe hsymm hker (i := 0) (by simp) hdet
  have eC := Matrix.intCokernelEquivSubmatrixNeProdInt hsymm hker (i := (0 : ZMod n)) (by simp)
  have hZ : (nsmulSubgroup ℤ (3 ^ j)).index = 3 ^ j :=
    index_nsmulSubgroup_of_ker _ (Int.castRingHom (ZMod (3 ^ j))) (ZMod.ker_intCastRingHom _)
  let Iz : Ideal ℤ[X] := Ideal.span {X * geomZ n, X * (X * R)}
  have hp := index_nsmulSubgroup_prod (G := Matrix.intCokernel ((lapNote c).submatrix
    (Subtype.val : {x : ZMod n // x ≠ 0} → ZMod n) Subtype.val)) (H := ℤ) (3 ^ j)
  rw [hZ] at hp
  rw [← index_nsmulSubgroup_of_finite, index_nsmulSubgroup_congr eK, ← hp,
    ← index_nsmulSubgroup_congr eC,
    index_nsmulSubgroup_congr (intCokernelLapNoteEquiv t t' R hR),
    index_nsmulSubgroup_of_surjective (Ideal.Quotient.mk Iz).toAddMonoidHom
      Ideal.Quotient.mk_surjective Iz (by ext; simp [Ideal.Quotient.eq_zero_iff_mem]),
    index_sup_span_natCast _ (ZMod.ringHom_surjective _) _ (ZMod.ker_intCastRingHom _)]

/-- **The notes, the 3-adic side** on `3^(e+1)` notes: `(ZMod 3^j)[z]/(z w, z² R)` has
`3^j · 3^(min (e+2) j + min (e+1) j + min e j)` elements. -/
theorem card_quotient_notes_three_pow (e : ℕ) (R : ℤ[X]) (h0 : R.coeff 0 ≡ 6 [ZMOD 9])
    (h1 : 3 ∣ R.coeff 1) (h2 : R.coeff 2 ≡ 1 [ZMOD 3]) (j : ℕ) :
    Nat.card ((ZMod (3 ^ j))[X] ⧸ (Ideal.span {X * geomZ (3 ^ (e + 1)), X * (X * R)}).map
        (mapRingHom (Int.castRingHom (ZMod (3 ^ j))))) =
      3 ^ j * 3 ^ (min (e + 2) j + min (e + 1) j + min e j) := by
  let Iz : Ideal ℤ[X] := Ideal.span {X * geomZ (3 ^ (e + 1)), X * (X * R)}
  obtain ⟨E3⟩ := nonempty_notesThreeAdicEquiv R h0 h1 h2 e
  have hZ3 : (nsmulSubgroup ℤ_[3] (3 ^ j)).index = 3 ^ j :=
    index_nsmulSubgroup_of_ker _ (PadicInt.toZModPow j) (by
      rw [PadicInt.ker_toZModPow]; push_cast; rfl)
  have hmap : Ideal.span {X * geomW (3 ^ (e + 1)), X * (X * R.map (Int.castRingHom ℤ_[3]))} =
      Iz.map (mapRingHom (Int.castRingHom ℤ_[3])) := by
    rw [Ideal.map_span, Set.image_pair]
    simp [geomZ, geomW, Polynomial.map_sum]
  have hp := index_nsmulSubgroup_prod (G := ℤ_[3])
    (H := ZMod (3 ^ e) × ZMod (3 ^ (e + 2)) × ZMod (3 ^ (e + 1))) (3 ^ j)
  rw [hZ3] at hp
  have hE : (nsmulSubgroup (ZMod (3 ^ e) × ZMod (3 ^ (e + 2)) × ZMod (3 ^ (e + 1)))
      (3 ^ j)).index = 3 ^ (min (e + 2) j + min (e + 1) j + min e j) := by
    rw [index_nsmulSubgroup_of_finite, card_torsionBy_prod, card_torsionBy_prod,
      card_torsionBy_zmod_prime_pow, card_torsionBy_zmod_prime_pow, card_torsionBy_zmod_prime_pow,
      ← pow_add, ← pow_add]
    congr 1
    omega
  rw [← hE, ← hp, ← index_nsmulSubgroup_congr E3,
    index_nsmulSubgroup_of_surjective (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _)
      _ (QuotientAddGroup.ker_mk' _),
    index_sup_span_natCast (PadicInt.toZModPow j) (ZMod.ringHom_surjective _) _ (by
      rw [PadicInt.ker_toZModPow]; push_cast; rfl),
    hmap, Ideal.map_map, Polynomial.mapRingHom_comp,
    show (PadicInt.toZModPow j).comp (Int.castRingHom ℤ_[3]) = Int.castRingHom (ZMod (3 ^ j))
      from RingHom.ext_int _ _]

/-- **Theorem H, the notes**: on the note clock of `3^(e+1)` notes with offsets `0, t, t'`,
`t ≡ 1`, `t' ≡ 2 (mod 3)`, the sandpile group of the note graph has as many elements killed by
`3^j` as `(e + 2, e + 1, e)`, for every `j`. -/
theorem card_torsionBy_lapNote_three_pow (e t t' : ℕ) (ht : t % 3 = 1) (ht' : t' % 3 = 2)
    (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Matrix.intCriticalGroup
        (lapNote ![0, (t : ZMod (3 ^ (e + 1))), (t' : ZMod (3 ^ (e + 1)))])) ((3 ^ j : ℕ) : ℤ)) =
      3 ^ (min (e + 2) j + min (e + 1) j + min e j) := by
  obtain ⟨R, hR, h0, h1, h2⟩ := symbol_eq_X_sq_mul t t' ht ht'
  have := (card_torsionBy_lapNote_mul_eq t t' R hR (closure_eq_top_three_pow e t t' ht) j).trans
    (card_quotient_notes_three_pow e R h0 h1 h2 j)
  rw [mul_comm] at this
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

end Sandpile
