module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet

/-!
# Orbit covers of a chord: morphisms, nerves, and where two printed statements need repair

Number the `n` degrees of a scale by `ZMod n` (a "note clock" of scale degrees: 7 for the
diatonic scale). A **chord** is a finite set `A` of degrees. Its **orbit cover** is the family of
its `n` translates `A + i`: on 7 degrees the cover of `{0, 2, 4}` is the seven diatonic triads.

This follows D. Flieder, *A theory of scales and orbit covers*, arXiv:2604.02373 (cited as S), and
D. Flieder, *Mathematical principles of a generalized tonal practice*, arXiv:2609.22975 (cited
as P). The statements are written here in our own words.

**What is already in a library.** The orbit cover is PaperLib's
`Finset.differenceSetDevelopment` (`PaperLib/Combinatorics/BlockDesign/DifferenceSet.lean`;
PaperLib is AI-written and only agent-reviewed, the definition was read): `orbitCover_eq`.
A translate is Mathlib's pointwise `i +ᵥ A` (`translate_eq_vadd`). The nonempty faces below are
those of PaperLib's `AbstractSimplicialComplex.nerve` of the family of translates
(`OrbitCover.mem_nerve_iff_isFace` in `OrbitCoverLibrary.lean`, with the other links to libraries).

**Morphisms (P, Definition 4.2, p. 27).** A group homomorphism `h` of the degrees is a morphism
from the cover of `A` to the cover of `B` when it sends every translate of `A` into some translate
of `B` (`IsMorphism`).

**Nerves (S, §4, pp. 11–14; the nerve of a covering of a scale by chords is from G. Mazzola,
*The Topos of Music*, Birkhäuser, 2002, §13.2, doi:10.1007/978-3-0348-8141-8_13).** A set `s` of translation indices is a face of the nerve of the
cover of `A` when the translates `A + i`, `i ∈ s`, share a degree (`IsFace`). That is the same as
`s` lying in one of the sets `x - A` (`isFace_iff_subset`): the largest faces are the translates of
`-A`.

## Statements

* `isMorphism_addEquiv_iff` : P, Theorem 5.1 (p. 45), for group **automorphisms**: one of them is
  a morphism from the cover of `A` to the cover of `B` if and only if an affine map `x ↦ u x + b`
  with `u` a unit sends `A` into `B` (`AffineInto`).
* `isMorphism_zero`, `not_affineInto_of_isMorphism` : Definition 4.2 allows every homomorphism,
  and then the "only if" of Theorem 5.1 fails: the zero map is always a morphism, also between
  the two kinds of triads on 7 degrees that no affine map relates.
* `tertian_eq_image_chain` : the tertian triad in degree order is the shape `{0, 1, 4}` of
  `Pivots.lean` in chain-of-fifths order, through the unit 4.
* `card_translationClasses_seven` : S, Theorem 3.1 (p. 10): five kinds of triad on 7 degrees up
  to translation.
* `card_affineClasses_seven` : S, Theorem 4.1 (p. 14): two kinds up to affine maps.
* `faceCount_tertian`, `faceCount_cluster` : the nerves of the two kinds have 7, 14, 7 and
  7, 21, 7 faces of 1, 2, 3 chords and none of 4 (S, p. 11).
* `AffineEquiv.nerveIso` : affinely equivalent chords have isomorphic nerves (the easy direction
  of S, Corollary 4.1, p. 14, and of P, Theorem 4.1, p. 32).
* `nerveIso_iff_affineEquiv_seven` : for triads on 7 degrees the converse holds too, through
  `NerveIso.faceCount_eq` (isomorphic nerves have the same face counts) and the number of edges.
* `affineEquiv_of_nerveIso_step` : the converse holds on every number of degrees when the
  isomorphism respects transposition.
* `nerveIso_twentyFour`, `not_affineEquiv_twentyFour` : the converse also fails on 24 notes, for
  two chords of five notes, a size coprime to 24 (`nerveIso_of_blocks` gives the isomorphism from
  the translates).
* `nerveIso_eight`, `not_affineEquiv_eight` : the converse fails on 8 degrees for the chords
  `{0, 1, 2, 5}` and `{0, 1, 3, 4}`, whose covers are not primitive (`gcd 8 4 ≠ 1`). The counter
  example was found by computer search here.

## When the converse holds (not proved here)

By `isFace_iff_subset` an isomorphism of nerves is a bijection of `ZMod n` carrying the translates
of `-A` onto the translates of `-B`: an isomorphism of two set systems that both have the rotation
of `ZMod n` as an automorphism. Whether such an isomorphism can always be replaced by
multiplication by a unit is the question of P. P. Pálfy, *Isomorphism problem for relational
structures with a cyclic automorphism*, European Journal of Combinatorics 8 (1987), 35–43,
doi:10.1016/S0195-6698(87)80018-5: by its Theorem A it can, for every structure, exactly when
`gcd n (φ n) = 1` or `n = 4`. So the converse holds on 7, 19 and 31 degrees for every chord, with
or without primitivity; on 8, 12 and 24 degrees Pálfy's theorem does not decide it for chord
covers, and on 8 it fails. No Lean library has Pálfy's theorem.
-/

@[expose] public section

namespace OrbitCover

open Finset
open scoped Pointwise

variable {n : ℕ} [NeZero n]

/-- The chord `A` moved up by `i` degrees. -/
def translate (i : ZMod n) (A : Finset (ZMod n)) : Finset (ZMod n) := A.image (· + i)

omit [NeZero n] in
@[simp] theorem mem_translate {i x : ZMod n} {A : Finset (ZMod n)} :
    x ∈ translate i A ↔ x - i ∈ A := by
  simp only [translate, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨x - i, h, by ring⟩

omit [NeZero n] in
/-- A translate is Mathlib's pointwise translate of a finite set. -/
theorem translate_eq_vadd (i : ZMod n) (A : Finset (ZMod n)) : translate i A = i +ᵥ A := by
  ext x
  simp only [translate, mem_image, Finset.mem_vadd_finset, vadd_eq_add]
  constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, add_comm _ _⟩

/-- The orbit cover of a chord: the family of its translates (S, Definition 3.1; P,
Definition 4.1, p. 27). -/
def orbitCover (A : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  univ.image fun i => translate i A

/-- The orbit cover is PaperLib's development of a set in a group. -/
theorem orbitCover_eq (A : Finset (ZMod n)) : orbitCover A = A.differenceSetDevelopment := rfl

theorem mem_orbitCover {A C : Finset (ZMod n)} : C ∈ orbitCover A ↔ ∃ i, translate i A = C := by
  simp [orbitCover]

/-! ### Morphisms of covers -/

/-- `h` sends every chord of the cover of `A` into a chord of the cover of `B`
(P, Definition 4.2, p. 27, with both scales numbered by `ZMod n`). -/
def IsMorphism (h : ZMod n →+ ZMod n) (A B : Finset (ZMod n)) : Prop :=
  ∀ i, ∃ j, (translate i A).image h ⊆ translate j B

/-- An affine map `x ↦ u x + b` with `u` invertible sends `A` into `B`
(the morphisms of the category `C(n)` of P, §5.2, p. 44). Written with an explicit inverse `v` so
that it can be decided on a given note clock. -/
def AffineInto (A B : Finset (ZMod n)) : Prop :=
  ∃ u v b : ZMod n, u * v = 1 ∧ A.image (fun x => u * x + b) ⊆ B

instance (A B : Finset (ZMod n)) : Decidable (AffineInto A B) := by
  unfold AffineInto; infer_instance

/-- A homomorphism of `ZMod n` is multiplication by its value at 1. -/
theorem addMonoidHom_apply (h : ZMod n →+ ZMod n) (x : ZMod n) : h x = h 1 * x := by
  have : x = x.val • (1 : ZMod n) := by simp
  conv_lhs => rw [this, map_nsmul]
  simp [mul_comm]

omit [NeZero n] in
/-- The zero map is a morphism between any two covers, as soon as the target chord is not
empty: it sends everything to the degree 0, which lies in some translate of `B`. -/
theorem isMorphism_zero (A : Finset (ZMod n)) {B : Finset (ZMod n)} (hB : B.Nonempty) :
    IsMorphism 0 A B := by
  obtain ⟨b, hb⟩ := hB
  intro i
  refine ⟨-b, ?_⟩
  intro x hx
  obtain ⟨a, -, rfl⟩ := mem_image.mp hx
  simpa using hb

/-- **P, Theorem 5.1 (p. 45), for automorphisms.** Some group automorphism of the degrees is a
morphism from the cover of `A` to the cover of `B` if and only if some affine map with invertible
slope sends `A` into `B`. -/
theorem isMorphism_addEquiv_iff (A B : Finset (ZMod n)) :
    (∃ h : ZMod n ≃+ ZMod n, IsMorphism h.toAddMonoidHom A B) ↔ AffineInto A B := by
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨j, hj⟩ := hm 0
    have hmul : ∀ x, h x = h 1 * x := fun x => addMonoidHom_apply h.toAddMonoidHom x
    refine ⟨h 1, h.symm 1, -j, ?_, ?_⟩
    · rw [← hmul]; simp
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      have : h a ∈ translate j B := hj (mem_image.mpr ⟨a, by simpa using ha, rfl⟩)
      rw [mem_translate] at this
      rw [← hmul]; simpa [sub_eq_add_neg] using this
  · rintro ⟨u, v, b, huv, hAB⟩
    let h : ZMod n ≃+ ZMod n :=
      { toFun := fun x => u * x
        invFun := fun x => v * x
        left_inv := fun x => by change v * (u * x) = x; rw [← mul_assoc, mul_comm v u, huv, one_mul]
        right_inv := fun x => by change u * (v * x) = x; rw [← mul_assoc, huv, one_mul]
        map_add' := fun x y => mul_add u x y }
    refine ⟨h, fun i => ⟨u * i - b, ?_⟩⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [mem_translate] at hx ⊢
    have := hAB (mem_image.mpr ⟨x - i, hx, rfl⟩)
    have e : h.toAddMonoidHom x - (u * i - b) = u * (x - i) + b := by
      change u * x - (u * i - b) = _; ring
    rw [e]; exact this

/-- The tertian triad on 7 degrees: root, third, fifth. -/
def tertian : Finset (ZMod 7) := {0, 2, 4}

/-- The cluster of three degrees `{0, 1, 3}` on 7 degrees, a triad of the other affine kind. -/
def cluster : Finset (ZMod 7) := {0, 1, 3}

/-- The tertian triad read along the chain of fifths. On 7 degrees a fifth is 4 degrees up, so
the place `p` of the chain is the degree `4 p`, and root, third, fifth are the places 0, 4, 1:
the shape `{0, 1, 4}` of a major triad in `Pivots.lean`. -/
theorem tertian_eq_image_chain : tertian = ({0, 1, 4} : Finset (ZMod 7)).image (4 * ·) := by
  decide

/-- With every homomorphism allowed, as in P, Definition 4.2, the "only if" of P, Theorem 5.1
fails: the zero map is a morphism from the cover of the cluster to the cover of the tertian
triad, and no affine map sends one into the other. -/
theorem not_affineInto_of_isMorphism :
    IsMorphism 0 cluster tertian ∧ ¬ AffineInto cluster tertian :=
  ⟨isMorphism_zero _ ⟨0, by decide⟩, by decide⟩

/-! ### Counting the kinds of triad on 7 degrees -/

/-- All images of a chord under affine maps with invertible slope. -/
def affineOrbit (A : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  (univ.filter fun p : ZMod n × ZMod n × ZMod n => p.1 * p.2.1 = 1).image
    fun p => A.image fun x => p.1 * x + p.2.2

/-- **S, Theorem 3.1 (p. 10).** The 35 triads on 7 degrees fall into five orbit covers: five
kinds of triad up to translation. -/
theorem card_translationClasses_seven :
    (((univ : Finset (ZMod 7)).powersetCard 3).image orbitCover).card = 5 := by
  decide +kernel

/-- **S, Theorem 4.1 (p. 14).** Up to affine maps with invertible slope there are two kinds of
triad on 7 degrees. -/
theorem card_affineClasses_seven :
    (((univ : Finset (ZMod 7)).powersetCard 3).image affineOrbit).card = 2 := by
  decide +kernel

/-! ### The nerve of a cover -/

/-- The translates `A + i`, `i ∈ s`, share a degree: `s` is a face of the nerve of the cover of
`A` (S, §4, p. 11), with the chords of the cover named by their translation index. For a face in
the sense of a simplicial complex ask also `s.Nonempty`. -/
def IsFace (A : Finset (ZMod n)) (s : Finset (ZMod n)) : Prop :=
  ∃ x, ∀ i ∈ s, x ∈ translate i A

instance (A s : Finset (ZMod n)) : Decidable (IsFace A s) := by
  unfold IsFace; infer_instance

omit [NeZero n] in
/-- The faces are the sets of indices inside some `x - A`: the nerve of the cover of `A` is
spanned by the translates of `-A`. -/
theorem isFace_iff_subset {A s : Finset (ZMod n)} :
    IsFace A s ↔ ∃ x, s ⊆ A.image (x - ·) := by
  refine exists_congr fun x => forall₂_congr fun i _ => ?_
  rw [mem_translate, mem_image]
  constructor
  · intro h; exact ⟨x - i, h, by ring⟩
  · rintro ⟨a, ha, rfl⟩; simpa using ha

/-- The number of faces made of `k` chords. -/
def faceCount (A : Finset (ZMod n)) (k : ℕ) : ℕ :=
  ((univ.powersetCard k).filter (IsFace A)).card

/-- The nerve of the seven diatonic triads: 7 chords, 14 pairs with a common tone, 7 triples
(one for each degree), no four chords with a common tone (the Möbius strip of S, p. 11). -/
theorem faceCount_tertian :
    faceCount tertian 1 = 7 ∧ faceCount tertian 2 = 14 ∧ faceCount tertian 3 = 7 ∧
      faceCount tertian 4 = 0 := by
  decide +kernel

/-- The nerve of the cover of the cluster: every two chords share a tone (21 pairs). The cover
is the Fano plane: `cluster` is PaperLib's `Finset.paleySevenDiffSet` moved down one degree. -/
theorem faceCount_cluster :
    faceCount cluster 1 = 7 ∧ faceCount cluster 2 = 21 ∧ faceCount cluster 3 = 7 ∧
      faceCount cluster 4 = 0 := by
  decide +kernel

theorem cluster_eq_translate_paley : cluster = translate (-1) Finset.paleySevenDiffSet := by
  decide

/-- The nerves of the covers of `A` and `B` are isomorphic: a renaming of the chords that keeps
"these chords share a degree". -/
def NerveIso (A B : Finset (ZMod n)) : Prop :=
  ∃ e : Equiv.Perm (ZMod n), ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)

/-- An affine map with invertible slope sends `A` onto `B`. -/
def AffineEquiv (A B : Finset (ZMod n)) : Prop :=
  ∃ u v b : ZMod n, u * v = 1 ∧ A.image (fun x => u * x + b) = B

instance (A B : Finset (ZMod n)) : Decidable (AffineEquiv A B) := by
  unfold AffineEquiv; infer_instance

omit [NeZero n] in
/-- **The easy direction of S, Corollary 4.1 (p. 14).** Affinely equivalent chords have
isomorphic nerves: the chord `A + i` is renamed `B + u i`. -/
theorem AffineEquiv.nerveIso {A B : Finset (ZMod n)} (h : AffineEquiv A B) : NerveIso A B := by
  obtain ⟨u, v, b, huv, rfl⟩ := h
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  let e : Equiv.Perm (ZMod n) :=
    { toFun := fun x => u * x
      invFun := fun x => v * x
      left_inv := fun x => by change v * (u * x) = x; rw [← mul_assoc, hvu, one_mul]
      right_inv := fun x => by change u * (v * x) = x; rw [← mul_assoc, huv, one_mul] }
  have key : ∀ x i : ZMod n, (u * x + b) - u * i ∈ A.image (fun y => u * y + b) ↔ x - i ∈ A := by
    intro x i
    rw [mem_image]
    constructor
    · rintro ⟨a, ha, hab⟩
      have : u * a = u * (x - i) := by linear_combination hab
      have : a = x - i := by
        calc a = v * (u * a) := by rw [← mul_assoc, hvu, one_mul]
          _ = v * (u * (x - i)) := by rw [this]
          _ = x - i := by rw [← mul_assoc, hvu, one_mul]
      rwa [← this]
    · intro h; exact ⟨x - i, h, by ring⟩
  refine ⟨e, fun s => ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨u * x + b, fun j hj => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    rw [mem_translate]
    exact (key x i).mpr (by simpa using hx i hi)
  · rintro ⟨y, hy⟩
    refine ⟨v * (y - b), fun i hi => ?_⟩
    have := hy (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    rw [mem_translate] at this ⊢
    have hy' : y = u * (v * (y - b)) + b := by rw [← mul_assoc, huv, one_mul]; ring
    rw [hy'] at this
    exact (key _ i).mp this

/-- Isomorphic nerves have the same number of faces of each size. -/
theorem NerveIso.faceCount_eq {A B : Finset (ZMod n)} (h : NerveIso A B) (k : ℕ) :
    faceCount A k = faceCount B k := by
  obtain ⟨e, he⟩ := h
  unfold faceCount
  refine Finset.card_bij (fun s _ => s.map e.toEmbedding) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hs ⊢
    exact ⟨by rw [card_map]; exact hs.1, (he s).mp hs.2⟩
  · intro s _ t _ hst
    exact Finset.map_injective _ hst
  · intro t ht
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at ht
    have hmap : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
      ext x; simp
    refine ⟨t.map e.symm.toEmbedding, ?_, hmap⟩
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨by rw [card_map]; exact ht.1, (he _).mpr (by rw [hmap]; exact ht.2)⟩

/-- On 7 degrees two triads whose nerves have the same number of edges are affinely
equivalent. -/
theorem affineEquiv_of_faceCount_two_seven :
    ∀ A ∈ (univ : Finset (ZMod 7)).powersetCard 3, ∀ B ∈ (univ : Finset (ZMod 7)).powersetCard 3,
      faceCount A 2 = faceCount B 2 → AffineEquiv A B := by
  decide +kernel

/-- **S, Corollary 4.1 (p. 14), for triads on 7 degrees.** Two triads have isomorphic nerves if
and only if an affine map with invertible slope sends one onto the other. -/
theorem nerveIso_iff_affineEquiv_seven {A B : Finset (ZMod 7)} (hA : A.card = 3)
    (hB : B.card = 3) : NerveIso A B ↔ AffineEquiv A B :=
  ⟨fun h => affineEquiv_of_faceCount_two_seven A (mem_powersetCard.mpr ⟨subset_univ _, hA⟩) B
      (mem_powersetCard.mpr ⟨subset_univ _, hB⟩) (h.faceCount_eq 2),
    AffineEquiv.nerveIso⟩

/-! ### The converse fails on 8 degrees -/

/-- A four-note chord on 8 degrees. -/
def eightA : Finset (ZMod 8) := {0, 1, 2, 5}

/-- Another four-note chord on 8 degrees. -/
def eightB : Finset (ZMod 8) := {0, 1, 3, 4}

/-- The renaming of chords `0 1 2 3 4 5 6 7 ↦ 0 1 6 7 4 5 2 3`: it swaps 2 with 6 and 3 with 7. -/
def eightPerm : Equiv.Perm (ZMod 8) :=
  { toFun := fun i => if i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 then i + 4 else i
    invFun := fun i => if i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 then i + 4 else i
    left_inv := by decide
    right_inv := by decide }

/-- The nerves of the covers of `{0, 1, 2, 5}` and `{0, 1, 3, 4}` on 8 degrees are isomorphic. -/
theorem nerveIso_eight : NerveIso eightA eightB :=
  ⟨eightPerm, by decide +kernel⟩

/-- No affine map with invertible slope sends `{0, 1, 2, 5}` onto `{0, 1, 3, 4}` on 8 degrees.
With `nerveIso_eight`: isomorphic nerves do not force affinely equivalent chords, so S,
Corollary 4.1 and P, Theorem 4.1 need a hypothesis (here `gcd 8 4 ≠ 1`: the cover is not
primitive in the sense of S, Definition 3.2). -/
theorem not_affineEquiv_eight : ¬ AffineEquiv eightA eightB := by decide +kernel

/-! ### The converse fails on 24 notes for a primitive cover -/

omit [NeZero n] in
/-- A renaming of the chords that sends the sets `x - A` onto the sets `y - B` is an isomorphism
of the nerves. -/
theorem nerveIso_of_blocks {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ x, ∃ y, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·))
    (h' : ∀ y, ∃ x, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·)) : NerveIso A B := by
  refine ⟨e, fun s => ?_⟩
  rw [isFace_iff_subset, isFace_iff_subset]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hy ▸ map_subset_map.mpr hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := h' y
    exact ⟨x, map_subset_map.mp (hx ▸ hy)⟩

/-- A chord of five notes on 24. -/
def quintA : Finset (ZMod 24) := {0, 11, 18, 22, 23}

/-- Another chord of five notes on 24. -/
def quintB : Finset (ZMod 24) := {0, 12, 17, 19, 23}

/-- The renaming `x ↦ -x` on the even indices and `x ↦ 6 - x` on the odd ones. -/
def twentyFourPerm : Equiv.Perm (ZMod 24) :=
  { toFun := fun i => if i.val % 2 = 1 then 6 - i else -i
    invFun := fun i => if i.val % 2 = 1 then 6 - i else -i
    left_inv := by decide
    right_inv := by decide }

/-- The nerves of the covers of `quintA` and `quintB` on 24 notes are isomorphic. -/
theorem nerveIso_twentyFour : NerveIso quintA quintB :=
  nerveIso_of_blocks twentyFourPerm (by decide +kernel) (by decide +kernel)

/-- No affine map with invertible slope sends `quintA` onto `quintB`. With
`nerveIso_twentyFour`: on 24 notes the converse of S, Corollary 4.1 fails even for a primitive
cover (5 is coprime to 24). Since 24 shares a factor with `φ(24) = 8`, this agrees with Pálfy's
Theorem A. -/
theorem not_affineEquiv_twentyFour : ¬ AffineEquiv quintA quintB := by decide +kernel

/-! ### The converse holds when the renaming respects transposition -/

/-- A renaming of the chords that turns "one step up" into "`u` steps up" is `i ↦ e 0 + u * i`. -/
theorem perm_eq_of_step (e : Equiv.Perm (ZMod n)) (u : ZMod n) (he : ∀ i, e (i + 1) = e i + u)
    (i : ZMod n) : e i = e 0 + u * i := by
  have h : ∀ k : ℕ, e (k : ZMod n) = e 0 + u * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; rw [he, ih]; ring
  have := h i.val
  rwa [ZMod.natCast_zmod_val] at this

/-- **The converse of S, Corollary 4.1, repaired.** If an isomorphism of the nerves of the covers
of `A` and `B` respects transposition (moving a chord one step up on one side moves its image a
fixed number `u` of steps on the other), then an affine map with invertible slope sends `A` onto
`B`. This holds on every number of degrees and for every size of chord; `nerveIso_eight` and
`nerveIso_twentyFour` show that the condition cannot be dropped. -/
theorem affineEquiv_of_nerveIso_step {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding))
    (u : ZMod n) (he : ∀ i, e (i + 1) = e i + u) : AffineEquiv A B := by
  have hlin := perm_eq_of_step e u he
  obtain ⟨v, hv⟩ : ∃ v, u * v = 1 := by
    obtain ⟨i, hi⟩ := e.surjective (e 0 + 1)
    rw [hlin i] at hi
    exact ⟨i, add_left_cancel hi⟩
  -- the block `0 - A` is a face, so its image lies in a block `y - B`
  obtain ⟨y, hy⟩ := isFace_iff_subset.mp ((h (A.image (0 - ·))).mp
    (isFace_iff_subset.mpr ⟨0, subset_rfl⟩))
  have hsub : A.image (fun x => u * x + (y - e 0)) ⊆ B := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    have hmem : e (0 - a) ∈ (A.image (0 - ·)).map e.toEmbedding :=
      mem_map_of_mem _ (mem_image_of_mem _ ha)
    obtain ⟨b, hb, hbe⟩ := mem_image.mp (hy hmem)
    have : u * a + (y - e 0) = b := by
      have h1 : e (0 - a) = e 0 + u * (0 - a) := hlin _
      have h2 : y - b = e (0 - a) := hbe
      rw [h1] at h2
      linear_combination h2
    rwa [this]
  -- and the block `0 - B` comes from a face, so `B` is no larger than `A`
  have hcard : B.card ≤ A.card := by
    have hface : IsFace B (((B.image (0 - ·)).map e.symm.toEmbedding).map e.toEmbedding) := by
      have : ((B.image (0 - ·)).map e.symm.toEmbedding).map e.toEmbedding = B.image (0 - ·) := by
        ext z; simp
      rw [this]; exact isFace_iff_subset.mpr ⟨0, subset_rfl⟩
    obtain ⟨x, hx⟩ := isFace_iff_subset.mp ((h _).mpr hface)
    have h1 := card_le_card hx
    rw [card_map, card_image_of_injective _ (sub_right_injective),
      card_image_of_injective _ (sub_right_injective)] at h1
    exact h1
  refine ⟨u, v, y - e 0, hv, eq_of_subset_of_card_le hsub ?_⟩
  rw [card_image_of_injective]
  · exact hcard
  · intro a b hab
    have h1 : u * a = u * b := add_right_cancel hab
    calc a = v * (u * a) := by rw [← mul_assoc, mul_comm v u, hv, one_mul]
      _ = v * (u * b) := by rw [h1]
      _ = b := by rw [← mul_assoc, mul_comm v u, hv, one_mul]

/-! ### Nerve isomorphisms are equivalences of circulant matrices -/

omit [NeZero n] in
/-- An isomorphism of the nerves of two chords of the same size sends every set `x - A` onto a set
`y - B`. -/
theorem blocks_of_nerveIso {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) (x : ZMod n) :
    ∃ y, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·) := by
  obtain ⟨y, hy⟩ := isFace_iff_subset.mp ((h (A.image (x - ·))).mp
    (isFace_iff_subset.mpr ⟨x, subset_rfl⟩))
  refine ⟨y, eq_of_subset_of_card_le hy ?_⟩
  rw [card_map, card_image_of_injective _ sub_right_injective,
    card_image_of_injective _ sub_right_injective, hAB]

omit [NeZero n] in
/-- And every set `y - B` is reached. -/
theorem blocks_of_nerveIso_symm {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) (y : ZMod n) :
    ∃ x, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·) := by
  have hmap : ((B.image (y - ·)).map e.symm.toEmbedding).map e.toEmbedding = B.image (y - ·) := by
    ext z; simp
  have hface : IsFace B (((B.image (y - ·)).map e.symm.toEmbedding).map e.toEmbedding) := by
    rw [hmap]; exact isFace_iff_subset.mpr ⟨y, subset_rfl⟩
  obtain ⟨x, hx⟩ := isFace_iff_subset.mp ((h _).mpr hface)
  refine ⟨x, ?_⟩
  have : (B.image (y - ·)).map e.symm.toEmbedding = A.image (x - ·) := by
    refine eq_of_subset_of_card_le hx ?_
    rw [card_map, card_image_of_injective _ sub_right_injective,
      card_image_of_injective _ sub_right_injective, hAB]
  rw [← this, hmap]

omit [NeZero n] in
/-- **Nerves and circulant matrices.** For two chords of the same size, an isomorphism of nerves
is the same as a renaming of the chords that sends the sets `x - A` onto the sets `y - B`: the
row-and-column equivalence of the circulant 0–1 matrices of `A` and `B`, condition (2) of
D. Wiedemann and M. E. Zieve, "Equivalence of sparse circulants: the bipartite Ádám problem",
arXiv:0706.1567, Theorem 1.1 (p. 2). -/
theorem nerveIso_iff_blocks {A B : Finset (ZMod n)} (hAB : A.card = B.card) :
    NerveIso A B ↔ ∃ e : Equiv.Perm (ZMod n),
      (∀ x, ∃ y, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·)) ∧
      ∀ y, ∃ x, (A.image (x - ·)).map e.toEmbedding = B.image (y - ·) := by
  constructor
  · rintro ⟨e, h⟩
    exact ⟨e, blocks_of_nerveIso hAB e h, blocks_of_nerveIso_symm hAB e h⟩
  · rintro ⟨e, h, h'⟩
    exact nerveIso_of_blocks e h h'

/-- The statement of Wiedemann and Zieve's Theorem 1.1, (2) ⇒ (1), for three notes, in the words
of this file: on `n` degrees, two triads with isomorphic nerves are affinely equivalent. It is a
theorem of theirs for every `n`. This file only states it and proves it for `n = 7`; it is proved
for every `n`, by the Tonnetz, in `TriadThird` (`triadNerveConverse`). -/
def TriadNerveConverse (n : ℕ) : Prop :=
  ∀ A B : Finset (ZMod n), A.card = 3 → B.card = 3 → NerveIso A B → AffineEquiv A B

theorem triadNerveConverse_seven : TriadNerveConverse 7 :=
  fun _ _ hA hB h => (nerveIso_iff_affineEquiv_seven hA hB).mp h

end OrbitCover
