module

public import MusicConjectures.Chords.BCIFlip
public import MusicConjectures.Chords.BCITwicePrime

/-!
# BCI note clocks from the normal form

`isBCI_of_normalForm`: the note clock `ZMod n` is BCI when each of its divisors has the *normal
form* (`NormalForm`) or is BCI for another reason. `isBCI_two_mul_of_normalForm` is the case of
`2 m` notes. These results are **conditional**: the normal form is a hypothesis here.
`BCIOfDihedralStep.lean` proves it from a statement on dihedral groups.

* `NormalForm d` speaks of two chords `A`, `B` without period on `d` notes, and of an isomorphism
  `(e, f)` of their webs. It says that the copy `(e⁻¹ (+1) e, f⁻¹ (+1) f)` of the translation by `1`
  is conjugate, by a symmetry of the web of `A`, to a pair of *uniform* maps (`Uniform`), for the
  coordinates `ZMod d ≃+* ∏ ZMod (p i)` given by distinct primes in some order, the first of which
  may be replaced by 4. Such coordinates exist for `d` squarefree or 4 times an odd squarefree
  number.
* For `d = 2 m`, `m` odd and squarefree, the paper proof
  (`notes/problems/bci-2m-squarefree-proof.md`, section 4) derives the normal form from E. Dobson,
  J. Morris, M. Muzychuk and P. Spiga (arXiv:2602.08802, Theorem 5.4, pp. 12–15) and M. Muzychuk
  (Discrete Math. 197/198 (1999), 589–606, Theorem 1.8, p. 593, and Theorem 4.9, p. 603).

What is proved here: the reduction to chords without period (`isBCI_of_aperiodic`), and the
reduction to conjugacy inside the group of the web, after L. Babai, "Isomorphism problem for a class
of point-symmetric structures", Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1. The
conjugacy itself is `exists_conj_pow_eq_shift`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP TwicePrime Finset

/-! ### The group of a web -/

/-- The group of all the symmetries (notes, blocks) of the web of `A`. -/
def webGroup {G : Type*} [AddCommGroup G] (A : Set G) :
    Subgroup (Equiv.Perm G × Equiv.Perm G) where
  carrier := {g | KeepsWeb A g.1 g.2}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb y z => (hb y z).trans (ha _ _)
  inv_mem' := fun {a} ha y z => by
    have := ha (a.1⁻¹ y) (a.2⁻¹ z)
    simpa using this.symm

/-- The **periods** of a chord. -/
def chordPer {G : Type*} [AddCommGroup G] (A : Set G) : AddSubgroup G where
  carrier := {v | ∀ x, x ∈ A ↔ x + v ∈ A}
  zero_mem' := fun x => by simp
  add_mem' := fun {v w} hv hw x => by rw [hv x, hw (x + v), add_assoc]
  neg_mem' := fun {v} hv x => by simpa using (hv (x + -v)).symm

/-- The copy `(e⁻¹ (+1) e, f⁻¹ (+1) f)` of the translation by `1` is conjugate, in the group of the
web of `A`, to a pair of uniform maps, in the coordinates of `ZMod d` given by pairwise coprime
levels: primes, or 4 and then primes. -/
def HasNormalForm {d : ℕ} [NeZero d] (A : Finset (ZMod d)) (e f : Equiv.Perm (ZMod d)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℕ) (_ : LevelSizes p) (_ : Coprimes p)
    (φ : ZMod d ≃+* Pt p), ∃ g ∈ webGroup (A : Set (ZMod d)),
      Uniform ⇑(φ.toEquiv.permCongrHom (g.1 * (e⁻¹ * Equiv.addRight 1 * e) * g.1⁻¹)) ∧
      Uniform ⇑(φ.toEquiv.permCongrHom (g.2 * (f⁻¹ * Equiv.addRight 1 * f) * g.2⁻¹))

/-- **The normal form** for `d` notes: `HasNormalForm` for each isomorphism `(e, f)` of the webs of
two chords without period. -/
def NormalForm (d : ℕ) [NeZero d] : Prop :=
  ∀ (A B : Finset (ZMod d)) (e f : Equiv.Perm (ZMod d)),
    chordPer (A : Set (ZMod d)) = ⊥ → chordPer (B : Set (ZMod d)) = ⊥ →
    (∀ y z, z - y ∈ A ↔ f z - e y ∈ B) → HasNormalForm A e f

/-! ### Translations of `ZMod d` -/

section Translations

variable {d : ℕ}

theorem addRight_one_pow (k : ℕ) (x : ZMod d) :
    ((Equiv.addRight (1 : ZMod d)) ^ k) x = x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [add_assoc]

theorem exists_conj_pow_apply [NeZero d] (h : Equiv.Perm (ZMod d)) (x y : ZMod d) :
    ∃ k : ℕ, ((h * Equiv.addRight (1 : ZMod d) * h⁻¹) ^ k) x = y := by
  refine ⟨(h⁻¹ y - h⁻¹ x).val, ?_⟩
  rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, addRight_one_pow, ZMod.natCast_zmod_val]
  simp

/-- A permutation that conjugates a power of the translation by `1` to the translation by `1` has an
affine inverse. -/
theorem inv_apply_of_conj [NeZero d] {h : Equiv.Perm (ZMod d)} {u : ℕ}
    (hh : h * Equiv.addRight 1 ^ u * h⁻¹ = Equiv.addRight 1) (x : ZMod d) :
    h⁻¹ x = u * x + h⁻¹ 0 := by
  have step : ∀ x, h⁻¹ (x + 1) = h⁻¹ x + u := fun x => by
    have h1 : x + 1 = (h * Equiv.addRight (1 : ZMod d) ^ u * h⁻¹) x := by rw [hh]; rfl
    rw [h1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, addRight_one_pow]
    simp
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, step, ih]; ring

end Translations

/-! ### Chords without period -/

/-- The renaming `e` of the notes carries the blocks of `A` onto those of `B`. -/
def BlockRel {G : Type*} [AddCommGroup G] (A B : Set G) (e : Equiv.Perm G) : Prop :=
  (∀ x, ∃ y, ∀ w, x - w ∈ A ↔ y - e w ∈ B) ∧ ∀ y, ∃ x, ∀ w, x - w ∈ A ↔ y - e w ∈ B

section Per

variable {G : Type*} [AddCommGroup G] {A B : Set G} {e : Equiv.Perm G}

theorem mem_chordPer_iff_sub {w w' : G} :
    w - w' ∈ chordPer A ↔ ∀ x, x - w ∈ A ↔ x - w' ∈ A := by
  constructor
  · intro h x
    have := h (x - w)
    rwa [sub_add_sub_cancel] at this
  · intro h x
    have := h (x + w)
    rwa [add_sub_cancel_right, add_sub_assoc] at this

/-- Two notes that lie in the same blocks go to two notes that lie in the same blocks. -/
theorem BlockRel.chordPer_iff (h : BlockRel A B e) (w w' : G) :
    w - w' ∈ chordPer A ↔ e w - e w' ∈ chordPer B := by
  rw [mem_chordPer_iff_sub, mem_chordPer_iff_sub]
  constructor
  · intro hA y
    obtain ⟨x, hx⟩ := h.2 y
    rw [← hx, ← hx, hA]
  · intro hB x
    obtain ⟨y, hy⟩ := h.1 x
    rw [hy, hy, hB]

theorem BlockRel.card_chordPer (h : BlockRel A B e) :
    Nat.card (chordPer A) = Nat.card (chordPer B) :=
  Nat.card_congr ((e.trans (Equiv.subRight (e 0))).subtypeEquiv fun v => by
    simpa using h.chordPer_iff v 0)

/-- Without periods, a renaming of the notes gives a renaming of the blocks. -/
theorem BlockRel.exists_blocks [Finite G] (h : BlockRel A B e) (hB : chordPer B = ⊥) :
    ∃ f : Equiv.Perm G, ∀ y z, z - y ∈ A ↔ f z - e y ∈ B := by
  choose f hf using h.1
  have hs : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := h.2 y
    refine ⟨x, sub_eq_zero.1 ?_⟩
    rw [← AddSubgroup.mem_bot, ← hB]
    intro b
    obtain ⟨w, hw⟩ := e.surjective (y - b)
    have h1 := (hx w).symm.trans (hf x w)
    rw [hw, sub_sub_cancel] at h1
    rwa [show b + (f x - y) = f x - (y - b) by abel]
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hs), fun y z => hf z y⟩

end Per

/-- A conjugate of the translation by `1`, uniform in the coordinates `φ`, has a power conjugate to
the translation by `1` in the group of the web. -/
theorem exists_mem_webGroup_conj {d k : ℕ} [NeZero d] {p : Fin k → ℕ} [LevelSizes p]
    (hp : Coprimes p) (φ : ZMod d ≃+* Pt p)
    (T : Equiv.Perm (ZMod d) ≃* Equiv.Perm (Pt p)) (hT : ∀ σ x, T σ x = φ (σ (φ.symm x)))
    {A : Set (ZMod d)} (hA : chordPer A = ⊥) {a b : Equiv.Perm (ZMod d)}
    (ha : Uniform ⇑(T (a * Equiv.addRight 1 * a⁻¹)))
    (hb : Uniform ⇑(T (b * Equiv.addRight 1 * b⁻¹)))
    (hab : (a * Equiv.addRight 1 * a⁻¹, b * Equiv.addRight 1 * b⁻¹) ∈ webGroup A) :
    ∃ w ∈ webGroup A, ∃ u : ℕ,
      w.1 * a * Equiv.addRight 1 ^ u * (w.1 * a)⁻¹ = Equiv.addRight 1 ∧
      w.2 * b * Equiv.addRight 1 ^ u * (w.2 * b)⁻¹ = Equiv.addRight 1 := by
  have hweb : ∀ w : Equiv.Perm (ZMod d) × Equiv.Perm (ZMod d),
      KeepsWeb (φ.symm ⁻¹' A) (T w.1) (T w.2) ↔ w ∈ webGroup A := by
    intro w
    constructor
    · intro hw y z
      simpa [hT] using hw (φ y) (φ z)
    · intro hw y z
      simpa [hT] using hw (φ.symm y) (φ.symm z)
  have hreg : ∀ a : Equiv.Perm (ZMod d), Regular (T (a * Equiv.addRight 1 * a⁻¹)) := by
    intro a x y
    obtain ⟨m, hm⟩ := exists_conj_pow_apply a (φ.symm x) (φ.symm y)
    exact ⟨m, by rw [← map_pow, hT, hm, φ.apply_symm_apply]⟩
  have hN : ∀ i, (Nstar (φ.symm ⁻¹' A) i).Nonempty := by
    intro i
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    have h1 : φ.symm (Pi.single i 1) ∈ chordPer A := fun x => by
      by_contra hx
      have : φ x ∈ Nstar (φ.symm ⁻¹' A) i := ⟨φ x, 1, .refl _ _, by simpa using hx⟩
      rw [hn] at this
      exact this
    rw [hA, AddSubgroup.mem_bot, map_eq_zero_iff _ φ.symm.injective] at h1
    exact one_ne_zero (Pi.single_eq_zero_iff.1 h1)
  obtain ⟨ψ, hψ, u, -, hψu⟩ := exists_conj_pow_eq_shift (A := φ.symm ⁻¹' A)
    (c := (T (a * Equiv.addRight 1 * a⁻¹), T (b * Equiv.addRight 1 * b⁻¹))) hp hN
    ⟨ha, hb, (hweb _).2 hab⟩ (hreg a) (hreg b)
  have hback : ∀ (ψ₁ : Equiv.Perm (Pt p)) (a : Equiv.Perm (ZMod d)),
      ψ₁ * T (a * Equiv.addRight 1 * a⁻¹) ^ u * ψ₁⁻¹ = Equiv.addRight 1 →
      T.symm ψ₁ * a * Equiv.addRight 1 ^ u * (T.symm ψ₁ * a)⁻¹ = Equiv.addRight 1 := by
    intro ψ₁ a h1
    apply T.injective
    have h2 : T (Equiv.addRight 1) = Equiv.addRight 1 := by
      ext1 x; rw [hT]; simp
    rw [h2, ← h1, ← map_pow, conj_pow]
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, mul_inv_rev, mul_assoc]
  exact ⟨(T.symm ψ.1, T.symm ψ.2), (hweb _).1 (by simpa using hψ.2.2), u,
    hback _ _ (congrArg Prod.fst hψu), hback _ _ (congrArg Prod.snd hψu)⟩

/-- **Two chords without period** with isomorphic webs are affine images of each other, given the
normal form for the isomorphisms of their webs. -/
theorem affineEquiv_of_hasNormalForm {d : ℕ} [NeZero d] {A B : Finset (ZMod d)}
    (hA : chordPer (A : Set (ZMod d)) = ⊥) (hB : chordPer (B : Set (ZMod d)) = ⊥)
    {e : Equiv.Perm (ZMod d)} (he : BlockRel (A : Set (ZMod d)) B e)
    (h : ∀ f : Equiv.Perm (ZMod d), (∀ y z, z - y ∈ A ↔ f z - e y ∈ B) → HasNormalForm A e f) :
    AffineEquiv A B := by
  obtain ⟨f, hf⟩ := he.exists_blocks hB
  simp only [mem_coe] at hf
  obtain ⟨k, p, _, hp, φ, g, hg, hu1, hu2⟩ := h f hf
  -- the copy of the translation, a symmetry of the web of `A`
  have hc : (e⁻¹ * Equiv.addRight 1 * e, f⁻¹ * Equiv.addRight 1 * f) ∈
      webGroup (A : Set (ZMod d)) := by
    intro y z
    have h1 := hf y z
    have h2 := hf (e⁻¹ (e y + 1)) (f⁻¹ (f z + 1))
    have e1 : ∀ w, e (e⁻¹ w) = w := fun w => by simp
    have e2 : ∀ w, f (f⁻¹ w) = w := fun w => by simp
    rw [e1, e2, add_sub_add_right_eq_sub] at h2
    exact h1.trans h2.symm
  have assoc : ∀ a b : Equiv.Perm (ZMod d),
      a * (b⁻¹ * Equiv.addRight 1 * b) * a⁻¹ = a * b⁻¹ * Equiv.addRight 1 * (a * b⁻¹)⁻¹ :=
    fun a b => by simp only [mul_inv_rev, inv_inv, mul_assoc]
  have hgc := mul_mem (mul_mem hg hc) (inv_mem hg)
  rw [assoc] at hu1 hu2
  obtain ⟨w, hw, u, h1, h2⟩ := exists_mem_webGroup_conj hp φ φ.toEquiv.permCongrHom
    (fun _ _ => rfl) hA hu1 hu2 (by rw [← assoc, ← assoc]; exact hgc)
  have k1 := inv_apply_of_conj h1
  have k2 := inv_apply_of_conj h2
  have hwg := inv_mem (mul_mem hw hg)
  have e1 : ∀ x, (w.1 * (g.1 * e⁻¹))⁻¹ x = e ((w * g)⁻¹.1 x) := fun x => by simp
  have e2 : ∀ x, (w.2 * (g.2 * f⁻¹))⁻¹ x = f ((w * g)⁻¹.2 x) := fun x => by simp
  obtain ⟨v, hv⟩ := (w.1 * (g.1 * e⁻¹))⁻¹.surjective (1 + (w.1 * (g.1 * e⁻¹))⁻¹ 0)
  have huv : (u : ZMod d) * v = 1 := by rw [k1] at hv; exact add_right_cancel hv
  obtain ⟨t, ht⟩ : ∃ t, t = (w.2 * (g.2 * f⁻¹))⁻¹ 0 - (w.1 * (g.1 * e⁻¹))⁻¹ 0 := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ A ↔ u * x + t ∈ B := by
    intro x
    have h3 := hwg 0 x
    rw [sub_zero, mem_coe, mem_coe] at h3
    rw [h3, hf, ← e1, ← e2, k2, ht, add_sub_assoc]
  refine ⟨u, v, t, huv, ?_⟩
  ext b
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (hmem x).1 hx
  · intro hb
    have hx : (u : ZMod d) * (v * (b - t)) + t = b := by rw [← mul_assoc, huv]; ring
    exact ⟨v * (b - t), (hmem _).2 (by rwa [hx]), hx⟩

/-- **Chords without period**: given the normal form, chords with isomorphic webs are affine images
of each other. -/
theorem affineEquiv_of_normalForm {d : ℕ} [NeZero d] (h : NormalForm d) {A B : Finset (ZMod d)}
    (hA : chordPer (A : Set (ZMod d)) = ⊥) (hB : chordPer (B : Set (ZMod d)) = ⊥)
    {e : Equiv.Perm (ZMod d)} (he : BlockRel (A : Set (ZMod d)) B e) : AffineEquiv A B :=
  affineEquiv_of_hasNormalForm hA hB he fun f hf => h A B e f hA hB hf

/-! ### Reduction to chords without period -/

/-- A subgroup of `ZMod n` is known by its number of elements. -/
theorem addSubgroup_eq_of_card {n : ℕ} [NeZero n] {H K : AddSubgroup (ZMod n)}
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have key : ∀ L : AddSubgroup (ZMod n), ∀ x, x ∈ L ↔ Nat.card L • x = 0 := by
    intro L
    have hsub : (univ.filter fun x => x ∈ L) ⊆ univ.filter fun x => Nat.card L • x = 0 := by
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, hx.2⟩ : L)))⟩
    have hcard : (univ.filter fun x => x ∈ L).card = Nat.card L := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq := eq_of_subset_of_card_le hsub
      (by rw [hcard]; exact IsAddCyclic.card_nsmul_eq_zero_le Nat.card_pos)
    intro x
    have := congrArg (x ∈ ·) heq
    simpa using this
  ext x
  rw [key H, key K, h]

/-- **Reduction to chords without period.** If on each divisor of `n` the chords without period
are determined by their webs up to affine maps, `ZMod n` is a BCI note clock. -/
theorem isBCI_of_aperiodic {n : ℕ} [NeZero n]
    (h : ∀ (d : ℕ) [NeZero d], d ∣ n → ∀ (A B : Finset (ZMod d)) (e : Equiv.Perm (ZMod d)),
      chordPer (A : Set (ZMod d)) = ⊥ → chordPer (B : Set (ZMod d)) = ⊥ →
      BlockRel (A : Set (ZMod d)) B e → AffineEquiv A B) : IsBCI n := by
  intro A B hAB hN
  obtain ⟨e, he1, he2⟩ := (nerveIso_iff_blocks hAB).1 hN
  have hrel : ∀ x y, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·) →
      ∀ w, x - w ∈ (A : Set (ZMod n)) ↔ y - e w ∈ (B : Set (ZMod n)) := by
    intro x y hxy w
    have h1 : e w ∈ (A.image (x - ·)).map e.toEmbedding ↔ e w ∈ B.image (y - ·) := by rw [hxy]
    have h2 : w ∈ A.image (x - ·) ↔ x - w ∈ A := mem_blk
    have h3 : e w ∈ B.image (y - ·) ↔ y - e w ∈ B := mem_blk
    rw [h3, mem_map_equiv, Equiv.symm_apply_apply, h2] at h1
    exact h1
  have hR : BlockRel (A : Set (ZMod n)) B e :=
    ⟨fun x => (he1 x).imp fun y => hrel x y, fun y => (he2 y).imp fun x => hrel x y⟩
  -- the common group of periods is the kernel of the reduction to a divisor
  have hper : chordPer (A : Set (ZMod n)) = chordPer (B : Set (ZMod n)) :=
    addSubgroup_eq_of_card hR.card_chordPer
  obtain ⟨d, hd⟩ : Nat.card (chordPer (A : Set (ZMod n))) ∣ n := by
    simpa using AddSubgroup.card_addSubgroup_dvd_card (chordPer (A : Set (ZMod n)))
  have hdn : d ∣ n := ⟨_, hd.trans (mul_comm _ _)⟩
  have : NeZero d := ⟨fun h0 => NeZero.ne n (by rw [hd, h0, mul_zero])⟩
  let π : ZMod n →+* ZMod d := ZMod.castHom hdn (ZMod d)
  have hπ : Function.Surjective π := ZMod.castHom_surjective hdn
  have hker : π.toAddMonoidHom.ker = chordPer (A : Set (ZMod n)) := by
    apply addSubgroup_eq_of_card
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.toAddMonoidHom.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π.toAddMonoidHom hπ).toEquiv,
      Nat.card_zmod, Nat.card_zmod] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne d))
      (h1.symm.trans (hd.trans (mul_comm _ _)))
  have hA0 : ∀ v, π v = 0 ↔ v ∈ chordPer (A : Set (ZMod n)) := fun v => by rw [← hker]; rfl
  have hB0 : ∀ v, π v = 0 ↔ v ∈ chordPer (B : Set (ZMod n)) := fun v => by rw [hA0, hper]
  have hmem : ∀ D : Finset (ZMod n), (∀ v, π v = 0 ↔ v ∈ chordPer (D : Set (ZMod n))) →
      ∀ x, π x ∈ D.image π ↔ x ∈ D := by
    intro D hD x
    refine ⟨fun hx => ?_, fun hx => mem_image_of_mem _ hx⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    have h1 := (hD (x - y)).1 (by rw [map_sub, hyx, sub_self]) y
    rw [add_sub_cancel] at h1
    exact h1.1 hy
  have hbot : ∀ D : Finset (ZMod n), (∀ v, π v = 0 ↔ v ∈ chordPer (D : Set (ZMod n))) →
      chordPer ((D.image π : Finset (ZMod d)) : Set (ZMod d)) = ⊥ := by
    intro D hD
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨v, rfl⟩ := hπ v
    refine AddSubgroup.mem_bot.2 ((hD v).2 fun x => ?_)
    have h1 := hv (π x)
    rw [← map_add, mem_coe, mem_coe, hmem D hD, hmem D hD] at h1
    exact h1
  -- the renaming goes down to the divisor
  have hwd : ∀ x y, π x = π y ↔ π (e x) = π (e y) := by
    intro x y
    rw [← sub_eq_zero, ← map_sub, hA0, hR.chordPer_iff, ← hB0, map_sub, sub_eq_zero]
  let s := Function.surjInv hπ
  have hs : ∀ x, π (s x) = x := Function.surjInv_eq hπ
  let e' : Equiv.Perm (ZMod d) := Equiv.ofBijective (fun x => π (e (s x)))
    (Finite.injective_iff_bijective.1 fun x y hxy => by rw [← hs x, ← hs y]; exact (hwd _ _).2 hxy)
  have he' : ∀ x, e' (π x) = π (e x) := fun x => (hwd _ _).1 (hs _)
  have hR' : BlockRel ((A.image π : Finset (ZMod d)) : Set (ZMod d))
      ((B.image π : Finset (ZMod d)) : Set (ZMod d)) e' := by
    have key : ∀ x y, (∀ w, x - w ∈ (A : Set (ZMod n)) ↔ y - e w ∈ (B : Set (ZMod n))) →
        ∀ w, π x - w ∈ ((A.image π : Finset (ZMod d)) : Set (ZMod d)) ↔
          π y - e' w ∈ ((B.image π : Finset (ZMod d)) : Set (ZMod d)) := by
      intro x y hxy w
      obtain ⟨w, rfl⟩ := hπ w
      rw [he', ← map_sub, ← map_sub, mem_coe, mem_coe, hmem A hA0, hmem B hB0]
      exact hxy w
    constructor
    · intro x
      obtain ⟨x, rfl⟩ := hπ x
      obtain ⟨y, hy⟩ := hR.1 x
      exact ⟨π y, key x y hy⟩
    · intro y
      obtain ⟨y, rfl⟩ := hπ y
      obtain ⟨x, hx⟩ := hR.2 y
      exact ⟨π x, key x y hx⟩
  obtain ⟨u, v, b, huv, himg⟩ := h d hdn _ _ e' (hbot A hA0) (hbot B hB0) hR'
  -- lift the affine map
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hdn (Units.mk u v huv (by rw [mul_comm, huv]))
  have hUu : π (U : ZMod n) = u := congrArg Units.val hU
  obtain ⟨b, rfl⟩ := hπ b
  refine ⟨U, (U⁻¹ : (ZMod n)ˣ), b, Units.mul_inv U, ?_⟩
  have hsub : A.image (fun x => (U : ZMod n) * x + b) ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [← hmem B hB0, map_add, map_mul, hUu, ← himg]
    exact mem_image_of_mem (fun x => u * x + π b) (mem_image_of_mem _ hx)
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_image_of_injective _ fun x y hxy => U.isUnit.mul_left_cancel (add_right_cancel hxy), hAB]

/-- A renaming of the notes that carries blocks onto blocks is an isomorphism of nerves. -/
theorem BlockRel.nerveIso {d : ℕ} [NeZero d] {A B : Finset (ZMod d)} {e : Equiv.Perm (ZMod d)}
    (h : BlockRel (A : Set (ZMod d)) B e) : A.card = B.card ∧ NerveIso A B := by
  have key : ∀ x y, (∀ w, x - w ∈ (A : Set (ZMod d)) ↔ y - e w ∈ (B : Set (ZMod d))) →
      (A.image (x - ·)).map e.toEmbedding = B.image (y - ·) := by
    intro x y hxy
    ext w
    have h1 : e.symm w ∈ A.image (x - ·) ↔ x - e.symm w ∈ A := mem_blk
    have h2 : w ∈ B.image (y - ·) ↔ y - w ∈ B := mem_blk
    rw [mem_map_equiv, h1, h2]
    simpa using hxy (e.symm w)
  have hcard : A.card = B.card := by
    obtain ⟨y, hy⟩ := h.1 0
    have := congrArg card (key 0 y hy)
    rwa [card_map, card_image_of_injective _ sub_right_injective,
      card_image_of_injective _ sub_right_injective] at this
  exact ⟨hcard, (nerveIso_iff_blocks hcard).2
    ⟨e, fun x => (h.1 x).imp fun y => key x y, fun y => (h.2 y).imp fun x => key x y⟩⟩

/-- **BCI from the normal form** (conditional). If every divisor of `n` has the normal form, or is
a BCI note clock for another reason, then `ZMod n` is a BCI note clock: any two chords of one size
with isomorphic nerves are affine images of each other. -/
theorem isBCI_of_normalForm {n : ℕ} [NeZero n]
    (h : ∀ (d : ℕ) [NeZero d], d ∣ n → NormalForm d ∨ IsBCI d) : IsBCI n :=
  isBCI_of_aperiodic fun d _ hd A B _ hA hB he => (h d hd).elim
    (fun h => affineEquiv_of_normalForm h hA hB he) fun h => h A B he.nerveIso.1 he.nerveIso.2

/-- **BCI for `2 m` notes** (conditional), with the inputs of the paper proof for `m` odd and
squarefree: `ZMod m` is a BCI note clock (I. Kovács and G. Somlai, arXiv:2509.02778, Theorem 1.3,
p. 2), and `2 d` has the normal form for each divisor `d` of `m`. -/
theorem isBCI_two_mul_of_normalForm {m : ℕ} [NeZero m] [NeZero (2 * m)] (hm : IsBCI m)
    (h : ∀ (d : ℕ) [NeZero (2 * d)], d ∣ m → NormalForm (2 * d)) : IsBCI (2 * m) := by
  refine isBCI_of_normalForm fun d _ hd => ?_
  rcases Nat.even_or_odd' d with ⟨k, rfl | hk⟩
  · exact .inl (h k (Nat.dvd_of_mul_dvd_mul_left two_pos hd))
  · refine .inr (hm.of_dvd ((Nat.Coprime.dvd_mul_left ?_).1 hd))
    rw [hk]
    simp

end OrbitCover.Squarefree
