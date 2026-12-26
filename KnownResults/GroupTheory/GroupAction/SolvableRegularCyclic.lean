module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.GroupAction.Primitive.Basic
public import TauCeti.GroupTheory.GroupAction.Regular.Basic
public import TauCeti.GroupTheory.NormalSubgroup.Lattice
public import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal

/-!
# Primitive solvable groups with a transitive cyclic subgroup

`MulAction.IsPreprimitive.natCard_prime_or_eq_four`: if a solvable group acts primitively on a
finite set, and one of its elements moves all the points in one cycle, then the number of points is
a prime or 4. Both occur: `AGL(1, p)`, and the symmetric group on 4 points.

The core is M. Muzychuk, *On the isomorphism problem for cyclic combinatorial objects*, Discrete
Math. 197/198 (1999), 589–606, Proposition 3.2, pp. 595–596: if a group with a regular cyclic
subgroup has a transitive normal subgroup that is elementary abelian of order `p ^ m`, then `m = 1`,
or `p = 2` and `m = 2`. In a primitive solvable group a minimal normal subgroup is such a subgroup.
The statement for primitive solvable groups is Theorem 3, p. 4, of Y. Burda, A. Khovanskii,
*Polynomials invertible in k-radicals*, arXiv:1209.5137, credited there to J. F. Ritt, Trans. Amer.
Math. Soc. 24 (1922), 21–30. It is also a consequence of G. A. Jones, *Cyclic regular subgroups of
primitive permutation groups*, J. Group Theory 5 (2002), 403–407, Theorem 3, as used by A. Lucchini,
*Solubilizers in profinite groups*, J. Algebra (2024), doi:10.1016/j.jalgebra.2024.01.048
(arXiv:2310.02034, p. 4). All primitive groups with a cycle through all the points are listed in G.
A. Jones, *Primitive permutation groups containing a cycle*, Bull. Aust. Math. Soc. 89 (2014),
159–165, Theorem 1.2 (1), p. 160.

The proof here is elementary, with no list of primitive groups. A minimal normal subgroup `N` is a
vector space `V` of dimension `d` over the field with `p` elements, and it is regular on the points,
so there are `p ^ d` of them. Let `g` be the cycle, `L` its action on `V` by conjugation, and `t ∈
V` the element that moves a chosen point as `g` does. Then `g ^ j` moves that point as `t + L t + ⋯
+ L ^ (j - 1) t`. For `j = p ^ (d - 1)` this sum is `(L - 1) ^ (j - 1) t`, and `L - 1` is nilpotent,
so it is 0 as soon as `j - 1 ≥ d`. As `g ^ j` fixes no point, `p ^ (d - 1) ≤ d`: `d = 1`, or `d = 2`
and `p = 2`.
-/

@[expose] public section

open TauCeti MulAction Polynomial Finset

namespace SolvableRegularCyclicAux

/-- Let `L` be a linear map with `L ^ p ^ m = 1` on a space of dimension less than `p ^ k` over
the field with `p` elements. Then `1 + L + ⋯ + L ^ (p ^ k - 1) = 0`. -/
theorem sum_pow_apply_eq_zero {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] {L : Module.End (ZMod p) V} {m k : ℕ} (hL : L ^ p ^ m = 1)
    (hk : Module.finrank (ZMod p) V < p ^ k) (t : V) :
    ∑ i ∈ range (p ^ k), (L ^ i) t = 0 := by
  have hX : ∀ j, (X - 1 : (ZMod p)[X]) ^ p ^ j = X ^ p ^ j - 1 := fun j => by
    rw [sub_pow_char_pow, one_pow]
  have hnil : IsNilpotent (L - 1) := ⟨p ^ m, by
    have := congrArg (aeval L) (hX m)
    simpa [hL] using this⟩
  have hfin : (L - 1) ^ Module.finrank (ZMod p) V = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (L - 1)
    rwa [(LinearMap.charpoly_eq_X_pow_iff _).2 fun v => by
      obtain ⟨j, hj⟩ := hnil
      exact ⟨j, by rw [hj, LinearMap.zero_apply]⟩, map_pow, aeval_X] at h1
  have hsum : ∑ i ∈ range (p ^ k), (X : (ZMod p)[X]) ^ i = (X - 1) ^ (p ^ k - 1) := by
    have h0 : (X - 1 : (ZMod p)[X]) ≠ 0 := X_sub_C_ne_zero 1
    refine mul_right_cancel₀ h0 ?_
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hk), hX]
  have h2 := congrArg (aeval L) hsum
  simp only [map_sum, map_pow, map_sub, map_one, aeval_X] at h2
  have h3 : (L - 1) ^ (p ^ k - 1) = 0 := pow_eq_zero_of_le (by omega) hfin
  rw [h3] at h2
  simpa using congrArg (fun f : Module.End (ZMod p) V => f t) h2

/-- The case of a faithful action. -/
theorem natCard_prime_or_eq_four_of_faithful {G α : Type*} [Group G] [MulAction G α] [Finite α]
    [Nontrivial α] [FaithfulSMul G α] [Group.IsSolvable G] [IsPreprimitive G α] (g : G)
    [IsPretransitive (Subgroup.zpowers g) α] : (Nat.card α).Prime ∨ Nat.card α = 4 := by
  have : Finite G := Finite.of_injective _ (MulAction.toPerm_injective (α := G) (β := α))
  obtain ⟨x0⟩ : Nonempty α := inferInstance
  have hG : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    obtain ⟨y, hy⟩ := exists_ne x0
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x0 y
    have h1 : a = 1 := Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top a)
    exact hy (by rw [← ha, h1, one_smul])
  obtain ⟨N, hN, -⟩ := Subgroup.exists_isMinimalNormal_le hG
  have := hN.normal
  have hNc := hN.isMulCommutative
  have hNt := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot (X := α) N hN.ne_bot
  have hNf := Subgroup.isCancelSMul_of_normal_of_isMulCommutative (X := α) N
  -- `N` has as many elements as there are points
  have hcard : ∀ (K : Subgroup G) [IsPretransitive K α] [IsCancelSMul K α],
      Nat.card K = Nat.card α := fun K _ _ =>
    Nat.card_congr (Equiv.ofBijective (fun k : K => k • x0)
      ⟨fun a b h => IsCancelSMul.right_cancel a b x0 h, MulAction.surjective_smul K x0⟩)
  have hC : IsCancelSMul (Subgroup.zpowers g) α := isCancelSMul_of_isMulCommutative
  have hgn : orderOf g = Nat.card α := by rw [← Nat.card_zpowers, hcard]
  have hfree : ∀ j : ℕ, g ^ j • x0 = x0 → Nat.card α ∣ j := fun j hj => by
    rw [← hgn]
    refine orderOf_dvd_of_pow_eq_one ?_
    have h1 := IsCancelSMul.right_cancel (⟨g ^ j, j, by simp⟩ : Subgroup.zpowers g) 1 x0
      (by rw [one_smul]; exact hj)
    exact congrArg Subtype.val h1
  -- `N` as a vector space
  obtain ⟨p, hp, d, ⟨e'⟩⟩ := hN.exists_prime_mulEquiv_pi_zmod
  have : Fact p.Prime := ⟨hp⟩
  let e : N ≃* Multiplicative (Fin d → ZMod p) := e'.trans (MulEquiv.funMultiplicative _ _).symm
  have hn : Nat.card α = p ^ d := by
    rw [← hcard N, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
      Nat.card_zmod, Nat.card_fin]
  let L : Module.End (ZMod p) (Fin d → ZMod p) := (AddMonoidHom.mk'
    (fun v => (e (MulAut.conjNormal g (e.symm (.ofAdd v)))).toAdd)
    fun v w => by simp only [ofAdd_add, map_mul, toAdd_mul]).toZModLinearMap p
  have hL1 : ∀ v : N, L (e v).toAdd = (e (MulAut.conjNormal g v)).toAdd := fun v => by
    change (e (MulAut.conjNormal g (e.symm (e v)))).toAdd = _
    rw [e.symm_apply_apply]
  have hLpow : ∀ (j : ℕ) (v : N),
      (L ^ j) (e v).toAdd = (e (MulAut.conjNormal (g ^ j) v)).toAdd := by
    intro j
    induction j with
    | zero => intro v; simp
    | succ j ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih, hL1, pow_succ' g, map_mul, MulAut.mul_apply]
  have hL : L ^ p ^ d = 1 := LinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ : ∃ w, (e w).toAdd = v := ⟨e.symm (.ofAdd v), by simp⟩
    rw [hLpow, ← hn, ← hgn, pow_orderOf_eq_one, map_one]
    rfl
  -- the point `g ^ j • x0`
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq N x0 (g • x0)
  have hpt : ∀ j : ℕ, e.symm (.ofAdd (∑ i ∈ range j, (L ^ i) (e t).toAdd)) • x0 = g ^ j • x0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : ∑ i ∈ range (j + 1), (L ^ i) (e t).toAdd =
          L (∑ i ∈ range j, (L ^ i) (e t).toAdd) + (e t).toAdd := by
        rw [sum_range_succ', map_sum]
        simp [pow_succ']
      obtain ⟨v, hv⟩ : ∃ v, (e v).toAdd = ∑ i ∈ range j, (L ^ i) (e t).toAdd :=
        ⟨e.symm (.ofAdd (∑ i ∈ range j, (L ^ i) (e t).toAdd)), by simp⟩
      rw [← hv] at h1 ih
      rw [ofAdd_toAdd, e.symm_apply_apply] at ih
      rw [h1, hL1, ofAdd_add, ofAdd_toAdd, ofAdd_toAdd, ← map_mul, e.symm_apply_apply, mul_smul, ht,
        pow_succ', mul_smul, ← ih]
      change (g * (v : G) * g⁻¹) • g • x0 = g • (v : G) • x0
      rw [smul_smul, smul_smul, inv_mul_cancel_right]
  have hd0 : d ≠ 0 := fun h => by
    have h3 := Finite.one_lt_card (α := α)
    rw [hn, h, pow_zero] at h3
    exact h3.false
  have hle : p ^ (d - 1) ≤ d := by
    by_contra! hlt
    have h1 := hpt (p ^ (d - 1))
    rw [sum_pow_apply_eq_zero hL (by simpa using hlt), ofAdd_zero, map_one, one_smul] at h1
    have h2 := Nat.le_of_dvd (Nat.pow_pos hp.pos) (hfree _ h1.symm)
    rw [hn, Nat.pow_le_pow_iff_right hp.one_lt] at h2
    omega
  rw [hn]
  match d, hd0, hle with
  | 1, _, _ => exact .inl (by rw [pow_one]; exact hp)
  | 2, _, h =>
    have : p = 2 := le_antisymm (by simpa using h) hp.two_le
    exact .inr (by rw [this]; norm_num)
  | e + 3, _, h =>
    have h1 : 2 ^ (e + 2) ≤ p ^ (e + 2) := Nat.pow_le_pow_left hp.two_le _
    have h2 := Nat.lt_two_pow_self (n := e)
    have h3 : 2 ^ (e + 2) = 4 * 2 ^ e := by ring
    have h4 : p ^ (e + 2) ≤ e + 3 := h
    omega

end SolvableRegularCyclicAux

/-- **A solvable group that acts primitively on `n` points, one element of which moves them in one
cycle: `n` is a prime or 4.** -/
theorem MulAction.IsPreprimitive.natCard_prime_or_eq_four {G α : Type*} [Group G] [MulAction G α]
    [Finite α] [Nontrivial α] [Group.IsSolvable G] [IsPreprimitive G α] (g : G)
    (hg : ∀ x y : α, ∃ k : ℤ, g ^ k • x = y) : (Nat.card α).Prime ∨ Nat.card α = 4 := by
  let f := MulAction.toPermHom G α
  let φ : α →ₑ[f.rangeRestrict] α := { toFun := id, map_smul' := fun _ _ => rfl }
  have : IsPreprimitive f.range α :=
    IsPreprimitive.of_surjective (f := φ) Function.surjective_id
  have : Group.IsSolvable f.range :=
    Group.isSolvable_of_surjective f.rangeRestrict_surjective
  have : IsPretransitive (Subgroup.zpowers (f.rangeRestrict g)) α := ⟨fun x y => by
    obtain ⟨k, hk⟩ := hg x y
    have h1 : f.rangeRestrict g ^ k • x = y := by rw [← map_zpow]; exact hk
    exact ⟨⟨f.rangeRestrict g ^ k, k, rfl⟩, h1⟩⟩
  exact SolvableRegularCyclicAux.natCard_prime_or_eq_four_of_faithful (f.rangeRestrict g)
