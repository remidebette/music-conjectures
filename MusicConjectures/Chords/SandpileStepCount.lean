module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# H₂, row E3: a step between two quotients, abstractly

For subgroups `A' ≤ A` of an abelian group `G`, the map `G/A' → G/A` is onto. Three
conditions make it a **step** in the sense of `SandpileH2Chain.lean` (kernel the 3-torsion, and
as many elements killed by 3 on both sides):

* (`h3A`) `3A ⊂ A'` (Proposition 2 of `notes/problems/sandpile-h2-pairs.md`, §3),
* (`hcolon`) `3w ∈ A'` only for `w ∈ A` (the colon `(A' : 3) = A`),
* (`hA`) `A ⊂ 3G + A'` (the kernel is divisible by 3 in `G/A'`).

Then `w ↦ 3w` is a bijection `(G/A)[3] → (G/A')[3]`. This replaces the counts of pairs §3
(Proposition 3: orders of finite quotients, Koszul complexes): no quotient need be finite.

* `AddSubgroup.ker_map_eq_torsionBy`: the kernel is `(G/A')[3]`.
* `AddSubgroup.card_torsionBy_quotient_eq`: `|(G/A')[3]| = |(G/A)[3]|`.

Ours (elementary).
-/

@[expose] public section

namespace AddSubgroup

variable {G : Type*} [AddCommGroup G] {A A' : AddSubgroup G}

/-- The map `G/A' → G/A`. -/
abbrev quotientMap (hle : A' ≤ A) : G ⧸ A' →+ G ⧸ A :=
  QuotientAddGroup.map A' A (AddMonoidHom.id G) hle

theorem quotientMap_surjective (hle : A' ≤ A) : Function.Surjective (quotientMap hle) := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨x, rfl⟩

/-- **The kernel is the 3-torsion.** -/
theorem ker_map_eq_torsionBy (hle : A' ≤ A) (h3A : ∀ w ∈ A, 3 • w ∈ A')
    (hcolon : ∀ w : G, 3 • w ∈ A' → w ∈ A) :
    (quotientMap hle).ker = torsionBy (G ⧸ A') ((3 : ℕ) : ℤ) := by
  ext y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [AddMonoidHom.mem_ker, torsionBy.nsmul_iff, ← QuotientAddGroup.mk_nsmul,
    QuotientAddGroup.eq_zero_iff]
  change ((x : G ⧸ A) = 0) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨h3A x, hcolon x⟩

/-- **As many elements killed by 3**: `w ↦ 3w` is a bijection `(G/A)[3] → (G/A')[3]`. -/
theorem card_torsionBy_quotient_eq (hle : A' ≤ A) (h3A : ∀ w ∈ A, 3 • w ∈ A')
    (hcolon : ∀ w : G, 3 • w ∈ A' → w ∈ A) (hA : ∀ w ∈ A, ∃ x, w - 3 • x ∈ A') :
    Nat.card (torsionBy (G ⧸ A') ((3 : ℕ) : ℤ)) = Nat.card (torsionBy (G ⧸ A) ((3 : ℕ) : ℤ)) := by
  -- `x̄ ∈ (G/A)[3]` iff `3x ∈ A`; the map sends it to the class of `3x` in `G/A'`.
  have mem (B : AddSubgroup G) (x : G) :
      (x : G ⧸ B) ∈ torsionBy (G ⧸ B) ((3 : ℕ) : ℤ) ↔ 3 • x ∈ B := by
    rw [torsionBy.nsmul_iff, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  let f : torsionBy (G ⧸ A) ((3 : ℕ) : ℤ) → torsionBy (G ⧸ A') ((3 : ℕ) : ℤ) := fun y =>
    ⟨(3 • (Quotient.out (y : G ⧸ A)) : G), by
      rw [mem, smul_smul]
      have h := (mem A _).1 (by rw [QuotientAddGroup.out_eq']; exact y.2)
      have := h3A _ h
      rwa [smul_smul] at this⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
    simp only [f, Subtype.mk.injEq] at h
    rw [QuotientAddGroup.eq_iff_sub_mem, ← smul_sub] at h
    have := hcolon _ h
    apply Subtype.ext
    change y = y'
    rw [← QuotientAddGroup.out_eq' y, ← QuotientAddGroup.out_eq' y']
    exact (QuotientAddGroup.eq_iff_sub_mem).2 this
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hwA : w ∈ A := hcolon w ((mem A' w).1 hy)
    obtain ⟨x, hx⟩ := hA w hwA
    have hx3 : 3 • x ∈ A := by
      have := A.sub_mem hwA (hle hx)
      rwa [sub_sub_cancel] at this
    refine ⟨⟨(x : G ⧸ A), (mem A x).2 hx3⟩, ?_⟩
    ext
    simp only [f]
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have ha : -x + Quotient.out (x : G ⧸ A) ∈ A :=
      QuotientAddGroup.leftRel_apply.1 (Quotient.exact (Quotient.out_eq (x : G ⧸ A)).symm)
        |> fun h => by simpa using h
    have := A'.sub_mem (h3A _ ha) hx
    convert this using 1
    simp only [smul_add, smul_neg]
    abel

end AddSubgroup
