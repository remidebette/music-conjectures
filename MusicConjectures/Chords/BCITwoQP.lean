module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Toward BCI for `2 q p` notes: the proved pieces

The plan for note clocks of `2 q p` notes (42, 66, 78, …) is in
`notes/problems/bci-2qp-draft.md`. This file holds the parts of it that are proved.

A symmetry of the web of a chord `A` (the bipartite graph joining note `y` to block `z` when
`z - y ∈ A`, as in `BCINoteClocks`) is a pair of maps, one on the notes and one on the blocks,
that keeps this relation (`KeepsWeb`). The adding maps and the affine maps `x ↦ u x + b` are
such symmetries. The draft asks when there are others, and finds two ways for a chord to be built
from a smaller note clock:

* **Kind W** (wreath, `IsWreath`): subgroups `L ≤ U` such that `A`, outside `U`, is a union of
  cosets of `L`. Adding an element of `L` on each coset of `U`, the same on notes and blocks, keeps
  the web (`keepsWeb_wreathShift`, `wreathShift_injective`); with three cosets of `U` and `L ≠ 0`
  one such map is not affine (`exists_nonaffine_of_isWreath`). A coset of `L` outside `U` is in
  `A` or out of it, so every split coset of `L` lies in `U` (`mem_of_isSplit`): the coset
  structure of the draft's case B.
* **Kind T** (tensor, `IsTensor`): on a product `E × D`, every fibre `{y | (k, y) ∈ A}` is empty,
  one set `R`, its complement, or everything. A symmetry of the web of `R` acting on the `D`
  coordinate keeps the web of `A` (`keepsWeb_prodMap_of_isTensor`). By the Chinese remainder
  theorem this transfers to `ZMod (e * d)` (`KeepsWeb.comap`), and stays non-affine when it was
  non-affine on `ZMod d` (`not_affine_of_crt`). For `R` a point every permutation of `ZMod d`
  qualifies (`keepsWeb_point`), and on `ZMod 7` the swap of `1` and `2` is not affine
  (`not_affine_swap_seven`): this is the chord `[3,7,9,14,15,21,27,33,39]` on 42 of the draft.

That every chord with a non-affine symmetry is of kind W or T is tested in the draft, not proved.

`ZMod 6` is a DCI group (`z6_dci`, `dci_six`, finite checks), as `ZMod 4` is in
`BCIFourPTheorem`; the endgame of the `q p` and `4 p` proofs needs it for six classes.

**Open** (`WebConjugacy`, `squarefreeWebConjugacyConjecture`): the two-sided form of M. Muzychuk's
Theorem 3.2 ("Ádám's conjecture is true in the square-free case", J. Combin. Theory Ser. A 72
(1995), 118–134, p. 124), on which every remaining gap of the draft rests: a pair of `n`-cycles
keeping the web is conjugate, by a symmetry of the web, to adding a unit on both sides. With
Babai's reduction (L. Babai, "Isomorphism problem for a class of point-symmetric structures",
Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1) it would give BCI on the note
clock. Stated, not proved.
-/

@[expose] public section

open Finset

namespace OrbitCover.TwoQP

/-! ### `ZMod 6` is a DCI group -/

/-- The finite check behind `z6_dci`: a bijection fixing `0` that carries the difference
relation of `SA` onto that of its image. -/
theorem z6_dci_aux : ∀ (SA : Finset (ZMod 6)) (ψ : Equiv.Perm (ZMod 6)), ψ 0 = 0 →
    (∀ z c, z - c ∈ SA ↔ ψ z - ψ c ∈ SA.map ψ.toEmbedding) →
      ∃ u ∈ ({1, 5} : Finset (ZMod 6)), ∀ i ∈ SA, u * i ∈ SA.map ψ.toEmbedding := by
  decide +kernel

/-- **`ZMod 6` is a DCI group**, for difference relations: a bijection carrying the relation
`z - c ∈ SA` onto `z - c ∈ SB` can be replaced by a multiplication by `1` or `5`. -/
theorem z6_dci (SA SB : Finset (ZMod 6)) (ψ : Equiv.Perm (ZMod 6))
    (h : ∀ z c, z - c ∈ SA ↔ ψ z - ψ c ∈ SB) :
    ∃ u ∈ ({1, 5} : Finset (ZMod 6)), ∀ i ∈ SA, u * i ∈ SB := by
  set φ : Equiv.Perm (ZMod 6) := ψ.trans (Equiv.subRight (ψ 0)) with hφ
  have hφa : ∀ x, φ x = ψ x - ψ 0 := fun _ => rfl
  have hφ0 : φ 0 = 0 := by rw [hφa, sub_self]
  have hSB : ∀ w, w ∈ SB ↔ w ∈ SA.map φ.toEmbedding := by
    intro w
    rw [mem_map_equiv]
    have := h (φ.symm w) 0
    rw [sub_zero] at this
    rw [this]
    have e : ψ (φ.symm w) - ψ 0 = w := by rw [← hφa, Equiv.apply_symm_apply]
    rw [e]
  have hrel : ∀ z c, z - c ∈ SA ↔ φ z - φ c ∈ SA.map φ.toEmbedding := by
    intro z c
    rw [h z c, hφa, hφa, sub_sub_sub_cancel_right, hSB]
  obtain ⟨u, hu, hu'⟩ := z6_dci_aux SA φ hφ0 hrel
  exact ⟨u, hu, fun i hi => (hSB _).2 (hu' i hi)⟩

/-- `ZMod 6` is a DCI group, for relations given as predicates (the form `dci_four` has in
`BCIFourPTheorem`). -/
theorem dci_six (FA FB : ZMod 6 → Prop) (ψ : Equiv.Perm (ZMod 6))
    (h : ∀ z c, FA (z - c) ↔ FB (ψ z - ψ c)) :
    ∃ u : ZMod 6, IsUnit u ∧ ∀ i, FA i → FB (u * i) := by
  classical
  obtain ⟨u, hu, hu'⟩ := z6_dci (univ.filter FA) (univ.filter FB) ψ (by simpa using h)
  refine ⟨u, ?_, fun i hi => by simpa using hu' i (by simpa using hi)⟩
  have h1 : ∀ u ∈ ({1, 5} : Finset (ZMod 6)), u * u = 1 := by decide
  exact IsUnit.of_mul_eq_one u (h1 u hu)

/-! ### Symmetries of a web -/

/-- A pair of maps, `σ` on the notes and `τ` on the blocks, **keeps the web** of `A`: note `y`
lies in block `z` (that is, `z - y ∈ A`) exactly when `σ y` lies in `τ z`. -/
def KeepsWeb {G : Type*} [AddCommGroup G] (A : Set G) (σ τ : G → G) : Prop :=
  ∀ y z, z - y ∈ A ↔ τ z - σ y ∈ A

/-- Symmetries of webs transfer along an isomorphism of groups. -/
theorem KeepsWeb.comap {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G ≃+ H)
    {A : Set H} {σ τ : H → H} (h : KeepsWeb A σ τ) :
    KeepsWeb (φ ⁻¹' A) (φ.symm ∘ σ ∘ φ) (φ.symm ∘ τ ∘ φ) := by
  intro y z
  simp only [Set.mem_preimage, map_sub, Function.comp_apply, AddEquiv.apply_symm_apply]
  exact h (φ y) (φ z)

/-! ### Kind W: a chord periodic outside a subgroup -/

section Wreath

variable {G : Type*} [AddCommGroup G]

/-- **Kind W**: `L ≤ U`, and outside `U` the chord `A` is a union of cosets of `L`. (A chord of
the draft's kind W with coset `t + U` is a translate of one of this form.) -/
def IsWreath (A : Set G) (U L : AddSubgroup G) : Prop :=
  L ≤ U ∧ ∀ x, x ∉ U → ∀ l ∈ L, (x ∈ A ↔ x + l ∈ A)

/-- Adding `c x` to `x`: with `c` constant on the cosets of `U` and valued in `L`, this adds one
element of `L` on each coset. -/
def wreathShift (c : G → G) (x : G) : G := x + c x

/-- **Kind W keeps the web**: adding an element of `L` on each coset of `U`, the same on notes and
on blocks. -/
theorem keepsWeb_wreathShift {A : Set G} {U L : AddSubgroup G} (hA : IsWreath A U L)
    {c : G → G} (hcL : ∀ x, c x ∈ L) (hcU : ∀ x, ∀ u ∈ U, c (x + u) = c x) :
    KeepsWeb A (wreathShift c) (wreathShift c) := by
  intro y z
  simp only [wreathShift]
  by_cases hzy : z - y ∈ U
  · have hc : c z = c y := by simpa using hcU y (z - y) hzy
    rw [hc, add_sub_add_right_eq_sub]
  · have hl : c z - c y ∈ L := L.sub_mem (hcL z) (hcL y)
    rw [add_sub_add_comm]
    exact hA.2 _ hzy _ hl

/-- The shift of `keepsWeb_wreathShift` is a bijection (on a finite group). -/
theorem wreathShift_injective {U L : AddSubgroup G} (hLU : L ≤ U) {c : G → G}
    (hcL : ∀ x, c x ∈ L) (hcU : ∀ x, ∀ u ∈ U, c (x + u) = c x) :
    Function.Injective (wreathShift c) := by
  intro x x' h
  simp only [wreathShift] at h
  have hd : x' - x = c x - c x' := by
    rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  have hdU : x' - x ∈ U := hd ▸ hLU (L.sub_mem (hcL x) (hcL x'))
  have hc : c x' = c x := by simpa using hcU x (x' - x) hdU
  rw [hc] at h
  exact add_right_cancel h

/-- **Kind W puts the split cosets in `U`**: a coset `x + L` that meets `A` and its complement
lies in `U`. For `L` of prime order `r` these are the split classes modulo `n / r`. -/
theorem mem_of_isSplit {A : Set G} {U L : AddSubgroup G} (hA : IsWreath A U L) {x l : G}
    (hl : l ∈ L) (hx : x ∈ A) (hxl : x + l ∉ A) : x ∈ U := by
  by_contra hxU
  exact hxl ((hA.2 x hxU l hl).1 hx)

end Wreath

section WreathZMod

variable {n : ℕ}

open scoped Classical in
/-- The indicator shift: add `l` on the coset `g + U`, nothing elsewhere. -/
noncomputable def cosetShift (U : AddSubgroup (ZMod n)) (g l : ZMod n) : ZMod n → ZMod n :=
  fun x => if x - g ∈ U then l else 0

theorem cosetShift_mem {U L : AddSubgroup (ZMod n)} {g l : ZMod n} (hl : l ∈ L) (x : ZMod n) :
    cosetShift U g l x ∈ L := by
  unfold cosetShift
  split_ifs
  · exact hl
  · exact L.zero_mem

theorem cosetShift_add {U : AddSubgroup (ZMod n)} {g l : ZMod n} (x : ZMod n) {u : ZMod n}
    (hu : u ∈ U) : cosetShift U g l (x + u) = cosetShift U g l x := by
  unfold cosetShift
  have e : x + u - g = (x - g) + u := by ring
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((U.add_mem_cancel_right hu).1 (e ▸ h1)) h2
  · exact absurd (e ▸ (U.add_mem_cancel_right hu).2 h2) h1
  · rfl

/-- **A non-affine symmetry**: when `g + U` and `h + U` are two cosets other than `U` and
`l ≠ 0`, adding `l` on `g + U` alone is not an affine map. (Its fixed points would be a subgroup
holding `U`, `h + U` and `g - h + U`, so also `g`.) -/
theorem not_affine_cosetShift {U : AddSubgroup (ZMod n)} {g h l : ZMod n} (hg : g ∉ U)
    (hh : h - g ∉ U) (hhU : h ∉ U) (hl0 : l ≠ 0) :
    ¬ ∃ u b : ZMod n, ∀ x, wreathShift (cosetShift U g l) x = u * x + b := by
  rintro ⟨u, b, hub⟩
  have fix : ∀ x, x - g ∉ U → u * x + b = x := by
    intro x hx
    rw [← hub x]
    simp [wreathShift, cosetShift, hx]
  have h0 : (0 : ZMod n) - g ∉ U := by rwa [zero_sub, U.neg_mem_iff]
  have hb : b = 0 := by simpa using fix 0 h0
  subst hb
  have hgh : (g - h) - g ∉ U := by
    rw [show (g - h) - g = -h by ring, U.neg_mem_iff]; exact hhU
  have e1 := fix h hh
  have e2 := fix (g - h) hgh
  have hug : u * g = g := by
    simp only [add_zero] at e1 e2
    calc u * g = u * (g - h) + u * h := by ring
      _ = g := by rw [e1, e2]; ring
  have := hub g
  simp [wreathShift, cosetShift, hug] at this
  exact hl0 this

/-- **Kind W gives a non-affine symmetry** of the web, when `U` has at least three cosets and
`L ≠ 0`. -/
theorem exists_nonaffine_of_isWreath {A : Set (ZMod n)} {U L : AddSubgroup (ZMod n)}
    (hA : IsWreath A U L) {g h l : ZMod n} (hg : g ∉ U) (hh : h - g ∉ U) (hhU : h ∉ U)
    (hl : l ∈ L) (hl0 : l ≠ 0) :
    ∃ σ : ZMod n → ZMod n, Function.Injective σ ∧ KeepsWeb A σ σ ∧
      ¬ ∃ u b : ZMod n, ∀ x, σ x = u * x + b :=
  ⟨wreathShift (cosetShift U g l),
    wreathShift_injective hA.1 (cosetShift_mem hl) (fun x _ hu => cosetShift_add x hu),
    keepsWeb_wreathShift hA (cosetShift_mem hl) (fun x _ hu => cosetShift_add x hu),
    not_affine_cosetShift hg hh hhU hl0⟩

end WreathZMod

/-! ### Kind T: a chord built on a smaller chord along a factor -/

section Tensor

variable {E D : Type*} [AddCommGroup E] [AddCommGroup D]

/-- **Kind T**: every fibre of `A ⊆ E × D` over `E` is empty, `R`, its complement, or all of
`D`. -/
def IsTensor (A : Set (E × D)) (R : Set D) : Prop :=
  ∀ k : E, {y | (k, y) ∈ A} = ∅ ∨ {y | (k, y) ∈ A} = R ∨ {y | (k, y) ∈ A} = Rᶜ ∨
    {y | (k, y) ∈ A} = Set.univ

/-- **Kind T keeps the web**: a symmetry of the web of `R`, acting on the `D` coordinate of
notes and blocks. -/
theorem keepsWeb_prodMap_of_isTensor {A : Set (E × D)} {R : Set D} (hA : IsTensor A R)
    {σ τ : D → D} (h : KeepsWeb R σ τ) :
    KeepsWeb A (Prod.map id σ) (Prod.map id τ) := by
  rintro ⟨k, a⟩ ⟨j, b⟩
  simp only [Prod.map_apply, id, Prod.mk_sub_mk]
  have key : ∀ F : Set D, {w | (j - k, w) ∈ A} = F → ∀ w, ((j - k, w) ∈ A ↔ w ∈ F) :=
    fun F hF w => by rw [← hF]; rfl
  rcases hA (j - k) with hF | hF | hF | hF <;> rw [key _ hF, key _ hF]
  · simp
  · exact h a b
  · simp only [Set.mem_compl_iff]; exact not_congr (h a b)
  · simp

/-- The web of a single point is kept by every bijection, the same on notes and blocks. -/
theorem keepsWeb_point {σ : D → D} (hσ : Function.Injective σ) :
    KeepsWeb ({0} : Set D) σ σ := by
  intro a b
  simp only [Set.mem_singleton_iff, sub_eq_zero]
  exact hσ.eq_iff.symm

end Tensor

section TensorZMod

/-- **Non-affinity survives the Chinese remainder theorem**: if `σ` on `ZMod d` is not affine,
neither is the map acting as `σ` on the `ZMod d` coordinate of `ZMod (e * d)`. -/
theorem not_affine_of_crt {e d : ℕ} (hed : e.Coprime d) {σ : ZMod d → ZMod d}
    (hσ : ¬ ∃ u b : ZMod d, ∀ a, σ a = u * a + b) :
    ¬ ∃ u b : ZMod (e * d), ∀ x, ((ZMod.chineseRemainder hed).symm ∘ Prod.map id σ ∘
      (ZMod.chineseRemainder hed)) x = u * x + b := by
  rintro ⟨u, b, hub⟩
  set ψ := ZMod.chineseRemainder hed
  refine hσ ⟨(ψ u).2, (ψ b).2, fun a => ?_⟩
  have := congrArg (fun x => (ψ x).2) (hub (ψ.symm (0, a)))
  simpa [Function.comp_apply, RingEquiv.apply_symm_apply, map_add, map_mul] using this

/-- On `ZMod 7`, exchanging `1` and `2` is not affine: with `R` a point (kind T on `ZMod 7`),
the web of the chord on `ZMod (e * 7)` has a non-affine symmetry. -/
theorem not_affine_swap_seven :
    ¬ ∃ u b : ZMod 7, ∀ a, Equiv.swap (1 : ZMod 7) 2 a = u * a + b := by
  decide

end TensorZMod

/-! ### The open statement -/

/-- **Two-sided conjugacy on `n` notes** (open in general): for every chord `A`, a pair `(σ, τ)`
of `n`-cycles keeping the web of `A` (a copy of `ZMod n` acting regularly on notes and on blocks
inside the group of the web) is conjugate, by a symmetry of the web, to adding a unit `k` on both
sides. This is the two-sided form of Muzychuk's Theorem 3.2 (J. Combin. Theory Ser. A 72 (1995),
p. 123), whose one-sided form is about 2-closed groups on one copy of `ZMod n`. -/
def WebConjugacy (n : ℕ) [NeZero n] : Prop :=
  ∀ (A : Finset (ZMod n)) (σ τ : Equiv.Perm (ZMod n)),
    KeepsWeb (A : Set (ZMod n)) σ τ → σ.IsCycle → σ.supportFinset = univ → τ.IsCycle →
      τ.supportFinset = univ →
        ∃ g : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n), KeepsWeb (A : Set (ZMod n)) g.1 g.2 ∧
          ∃ k : ZMod n, IsUnit k ∧ g * (σ, τ) * g⁻¹ = (Equiv.addRight k, Equiv.addRight k)

/-- **Open**: two-sided conjugacy holds on every squarefree note clock. It would give BCI for
every squarefree `n` (by Babai's reduction), in particular `2 q p`. -/
def squarefreeWebConjugacyConjecture : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], Squarefree n → WebConjugacy n

end OrbitCover.TwoQP
