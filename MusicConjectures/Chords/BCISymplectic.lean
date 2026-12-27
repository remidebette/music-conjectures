module

public import MusicConjectures.Chords.BCIPSL
public import MusicConjectures.Chords.BCISymplecticSylow
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeB.Two
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeC
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Center

/-!
# The statement on one simple group: `PSp(2 m, q)`, `q` odd

The statement `SimplePrimeOnce T n` is proved for `T = PSp(2 m, q)`, `m ≥ 2`, `q` odd, with no
hypothesis (`simplePrimeOnce_psp`). These are the groups `C_r(q)` of the classification
(`simplePrimeOnce_lie_C`) and the groups `B_2(q)`, `q` odd (`simplePrimeOnce_lie_B_two`). For
`PSp(4, q)`, `q` even, see `BCISymplecticEven.lean`.

*Proof.* Let `q = p ^ f`, let `Γ` be the isometry group of an alternating form on a space `V` of
dimension `N = 2 m`, and let `G` be 2-transitive on `n` points, with `T` as normal subgroup with
trivial centraliser. Suppose that `l ^ 2` divides the order of `G` for each prime `l` of `n`.

* By the theorem of Bang and Zsigmondy there is a prime `r` that divides `p ^ (f N) - 1` and no
  `p ^ i - 1` with `0 < i < f N`. It divides the order of `Γ`, which is transitive on the vectors
  that are not 0.
* `r` does not divide the index of `T` in `G`. For a vector `v`, let `P v` be the image in `T` of
  the group of the transvections with centre `v`. An element of `G` of order `r` that normalises
  `P v` commutes with `T` (`BCISymplecticAutomorphisms.lean`), so it is 1. And `G` is the product of
  `T` and the normaliser of `P v`, for conjugation by an element of `G` permutes these groups as an
  element of `T` does (`BCISymplecticSylow.lean`).
* So `r` divides the order of the stabiliser of each point in `Γ`. An element of order `r` keeps no
  subspace.
* A Sylow `p`-subgroup of `Γ` has an orbit of at most `p` points, as `p ^ 2` does not divide `n`.
  Its commutators fix these points, and among them are all the transvections with some centre `v`.
* So the stabiliser of some point has an element that keeps no subspace, and all the transvections
  with one centre. It is `Γ` (`BCISymplecticSets.lean`), so `n = 1`.

The result is a part of the list of G. A. Jones, *Primitive permutation groups containing a cycle*,
Bull. Aust. Math. Soc. 89 (2014), 159–165, Theorem 1.2, p. 160. The full cycle is not used here.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- A prime `r` for which the prime `p` has order `m`. -/
theorem exists_prime_dvd_pow_sub_one {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2 ∨ m ≠ 6)
    (hm : 3 ≤ m) :
    ∃ r : ℕ, r.Prime ∧ ¬ r ∣ p ∧ ¬ r ∣ 2 ∧ r ∣ p ^ m - 1 ∧
      ∀ i, 0 < i → i < m → ¬ r ∣ p ^ i - 1 := by
  obtain ⟨r, hr, hr'⟩ := (TauCeti.exists_prime_orderOf_eq_iff hp.two_le (by omega : 2 ≤ m)).2
    ⟨by omega, fun h => hp2.elim (· h.1) (· h.2)⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdiv : ∀ i, r ∣ p ^ i - 1 ↔ m ∣ i := fun i => by
    rw [← hr', orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos),
      ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact eq_comm
  have hp0 : (p : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, orderOf_eq_zero_iff'.2 fun m hm => by rw [zero_pow hm.ne']; exact zero_ne_one] at hr'
    omega
  have hlt : m ≤ r - 1 := hr' ▸ Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt)
    (ZMod.orderOf_dvd_card_sub_one hp0)
  refine ⟨r, hr, fun h => hp0 ((ZMod.natCast_eq_zero_iff _ _).2 h), fun h => ?_, (hdiv m).2 dvd_rfl,
    fun i h1 h2 h3 => ?_⟩
  · have := Nat.le_of_dvd two_pos h; omega
  · exact absurd (Nat.le_of_dvd h1 ((hdiv i).1 h3)) (by omega)

/-- **Fixed vectors of an element of prime order.** If `A ^ r = 1` and `A` keeps the subspaces
`U < U'`, with `r` prime to `|U'| - |U|`, then `A` fixes a vector of `U'` that is not in `U`. -/
theorem LinearEquiv.exists_apply_eq_of_lt {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {p f r D : ℕ} (hq : Nat.card K = p ^ f)
    (hr : r.Prime) (hrp : ¬ r ∣ p) (hri : ∀ i, 0 < i → i < f * D → ¬ r ∣ p ^ i - 1) {A : V ≃ₗ[K] V}
    (hA : A ^ r = 1) {U U' : Submodule K V} (hU : ∀ x ∈ U, A x ∈ U) (hU' : ∀ x ∈ U', A x ∈ U')
    (hlt : U < U') (hD : Module.finrank K U' < Module.finrank K U + D) :
    ∃ x ∈ U', x ∉ U ∧ A x = x := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Finite V := Module.finite_of_finite K
  have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hq
    exact Finite.one_lt_card.ne' hq
  have hcard : ∀ U : Submodule K V, Nat.card U = p ^ (f * Module.finrank K U) := fun U => by
    rw [Module.natCard_eq_pow_finrank (K := K), hq, pow_mul]
  -- `A` permutes the difference
  let S : Set V := {x | x ∈ U' ∧ x ∉ U}
  have hUA : U.map A.toLinearMap = U := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨x, hx, rfl⟩; exact hU x hx) (LinearEquiv.finrank_map_eq A U)
  have hS : ∀ x ∈ S, A x ∈ S := fun x hx => ⟨hU' x hx.1, fun h => hx.2 (by
    rw [← hUA] at h
    obtain ⟨y, hy, h1⟩ := h
    rwa [← A.injective h1])⟩
  have hrS : ¬ r ∣ Nat.card S := by
    intro h
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Nat.card S = p ^ (f * Module.finrank K U) *
          (p ^ (f * (Module.finrank K U' - Module.finrank K U)) - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' h1.le, ← hcard, ← hcard]
      exact Set.ncard_sdiff (s := (U : Set V)) (t := (U' : Set V)) hlt.le (Set.toFinite _)
    rw [h2, hr.dvd_mul] at h
    rcases h with h | h
    · exact hrp (hr.dvd_of_dvd_pow h)
    · exact hri _ (Nat.mul_pos hf (by omega)) (Nat.mul_lt_mul_of_pos_left (by omega) hf) h
  have := Fintype.ofFinite S
  let F : S → S := fun x => ⟨A x, hS x x.2⟩
  have hF : ∀ (m : ℕ) (x : S), (F^[m] x).1 = (A ^ m) x := fun m => by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ', Function.comp_apply, pow_succ']
      exact congrArg A (ih x)
  have h1 := card_fixedPoints_modEq (f := F) (p := r) (n := 1)
    (funext fun x => Subtype.ext (by rw [hF, pow_one, hA]; rfl))
  by_contra! hc
  have h2 : IsEmpty (Function.fixedPoints F) :=
    ⟨fun ⟨x, hx⟩ => hc x x.2.1 x.2.2 (congrArg Subtype.val hx)⟩
  rw [Fintype.card_eq_zero_iff.2 h2, Nat.modEq_zero_iff_dvd, ← Nat.card_eq_fintype_card] at h1
  exact hrS h1

/-- **An element of large prime order keeps no subspace.** -/
theorem LinearEquiv.eq_bot_or_eq_top_of_pow_eq_one {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {p f r : ℕ} (hq : Nat.card K = p ^ f)
    (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hri : ∀ i, 0 < i → i < f * Module.finrank K V → ¬ r ∣ p ^ i - 1) {A : V ≃ₗ[K] V}
    (hA : A ^ r = 1) (hA1 : A ≠ 1) (W : Submodule K V) (hW : ∀ x ∈ W, A x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_contra! hc
  let F : Submodule K V := LinearMap.ker (A.toLinearMap - LinearMap.id)
  have hF : ∀ x, x ∈ F ↔ A x = x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  obtain ⟨d, -, hd0, hd⟩ := LinearEquiv.exists_apply_eq_of_lt hq hr hrp hri hA (U := ⊥)
    (fun x hx => by rw [(Submodule.mem_bot K).1 hx, map_zero]; exact zero_mem _) hW
    (bot_lt_iff_ne_bot.2 hc.1) (by
      rw [finrank_bot, zero_add]
      exact Submodule.finrank_lt hc.2)
  have hFtop : F ≠ ⊤ := fun h => hA1 (LinearEquiv.ext fun x => (hF x).1 (h ▸ Submodule.mem_top))
  have hFpos : 0 < Module.finrank K F := Nat.pos_of_ne_zero fun h => by
    have h1 := (hF d).2 hd
    rw [Submodule.finrank_eq_zero.1 h] at h1
    exact hd0 h1
  obtain ⟨x, -, hx, hx'⟩ := LinearEquiv.exists_apply_eq_of_lt hq hr hrp hri hA (U := F)
    (fun x hx => by rwa [(hF x).1 hx]) (fun _ _ => Submodule.mem_top) (lt_top_iff_ne_top.2 hFtop)
    (by rw [finrank_top]; omega)
  exact hx ((hF x).2 hx')

/-- **From a group `Γ` with quotient `T` to the statement for `T`.** Suppose that `Γ` fixes a point
each time it acts on `n` points, transitively, through a homomorphism `π` to a group `G` such that

* the elements of the kernel of `π` are in the kernel of `τ : Γ → T`, and the image of `π` is a
  normal subgroup of `G` with trivial centraliser;
* `n (n - 1)` divides the order of `G`, which divides `n!`;
* `l ^ 2` divides the order of `G` for each prime `l` of `n`;
* if `n` is even, `G` has a homomorphism onto a group with 2 elements (the sign, for `G` has a full
  cycle).

Then the statement holds for `T`. -/
theorem simplePrimeOnce_of_forall_mulAction {Γ : Type*} [Group Γ] {T : Type} [Group T]
    [Nontrivial T] (τ : Γ →* T) (hτ : Function.Surjective τ) {n : ℕ}
    (H : ∀ {G : Type} [Group G] [Finite G] (π : Γ →* G) {X : Type} [Finite X] [Nonempty X]
      [MulAction Γ X] [MulAction.IsPretransitive Γ X], (∀ g ∈ π.ker, g ∈ τ.ker) → π.range.Normal →
      Subgroup.centralizer (π.range : Set G) = ⊥ → Nat.card X = n → n * (n - 1) ∣ Nat.card G →
      Nat.card G ∣ n.factorial → (∀ l : ℕ, l.Prime → l ∣ n → l ^ 2 ∣ Nat.card G) →
      (Even n → ∃ φ : G →* ℤˣ, φ ≠ 1) → ∃ x : X, MulAction.stabilizer Γ x = ⊤) :
    SimplePrimeOnce T n := by
  intro X _ _ G S hG ⟨c, hc, h⟩ hS hcent ⟨e⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
  have hcard : Nat.card X = n := h.card_eq
  by_contra! hcon
  obtain ⟨-, hsq⟩ := hcon
  -- the homomorphism to `G`
  let π : Γ →* G := S.subtype.comp (e.symm.toMonoidHom.comp τ)
  have hπr : π.range = S := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact (e.symm (τ g)).2
    · intro hx
      obtain ⟨g, hg⟩ := hτ (e ⟨x, hx⟩)
      exact ⟨g, by change (e.symm (τ g)).1 = x; rw [hg, e.symm_apply_apply]⟩
  -- the action
  let : MulAction Γ X := MulAction.compHom X π
  have hSbot : S ≠ ⊥ := fun h0 => by
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have := (Subgroup.eq_bot_iff_forall S).1 h0 _ (e.symm t).2
    exact ht ((map_eq_one_iff _ e.symm.injective).1 (Subtype.ext this))
  have hSX : MulAction.IsPretransitive S X := by
    have : MulAction.IsPreprimitive G X := MulAction.isPreprimitive_of_is_two_pretransitive hG
    exact MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot S hSbot
  have : MulAction.IsPretransitive Γ X := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨⟨s, hs⟩, hsx⟩ := MulAction.exists_smul_eq S x y
    obtain ⟨g, rfl⟩ : s ∈ π.range := hπr ▸ hs
    exact ⟨g, hsx⟩
  -- there is more than one point
  have hone : Nontrivial X := by
    by_contra h0
    have := not_nontrivial_iff_subsingleton.1 h0
    refine hSbot ((Subgroup.eq_bot_iff_forall S).2 fun s _ => ?_)
    exact Subtype.ext (Equiv.ext fun y => Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := H π (fun g hg => (map_eq_one_iff _ e.symm.injective).1 (Subtype.ext hg))
    (hπr ▸ hS) (by rw [hπr]; exact hcent) hcard (by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      have h1 := MulAction.IsMultiplyPretransitive.index_of_fixingSubgroup_eq (G := G) {x, y}
        (by rwa [Set.ncard_pair hxy])
      rw [Set.ncard_pair hxy, hcard, Nat.choose_two_right, Nat.factorial_two,
        Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd] at h1
      exact h1 ▸ Subgroup.index_dvd_card _)
    (by have h1 := G.card_subgroup_dvd_card; rwa [Nat.card_perm, hcard] at h1) hsq
    fun h2 => ⟨Equiv.Perm.sign.comp G.subtype, fun h3 => by
      have h4 := h.sign_pow h2 odd_one
      rw [pow_one] at h4
      have h5 : Equiv.Perm.sign c = 1 := congrArg (fun φ : G →* ℤˣ => φ ⟨c, hc⟩) h3
      exact absurd (h4.symm.trans h5) (by decide)⟩
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ x y
  exact hy (hg.symm.trans (hx ▸ Subgroup.mem_top g : g ∈ MulAction.stabilizer Γ x))

/-- A prime that divides the order of `Γ`, and not the index of its image, divides the order of the
stabiliser of a point. -/
theorem dvd_card_stabilizer_of_not_dvd_index {Γ G X : Type*} [Group Γ] [Finite Γ] [Group G]
    [MulAction Γ X] [MulAction.IsPretransitive Γ X] {n r : ℕ} (hn : AlmostSquarefree n)
    (hr : r.Prime) (hr2 : ¬ r ∣ 2) (hrΓ : r ∣ Nat.card Γ) (π : Γ →* G) (hcard : Nat.card X = n)
    (hsq : ∀ l : ℕ, l.Prime → l ∣ n → l ^ 2 ∣ Nat.card G) (hind : ¬ r ∣ π.range.index) (x : X) :
    r ∣ Nat.card (MulAction.stabilizer Γ x) := by
  have hidx : Nat.card Γ = Nat.card (MulAction.stabilizer Γ x) * n := by
    rw [← hcard, ← MulAction.index_stabilizer_of_transitive (G := Γ) x,
      Subgroup.card_mul_index]
  refine dvd_card_stabilizer (f := 1) hr hidx hrΓ hr2 hr.not_dvd_one
    (hn.2 r hr fun h5 => hr2 (h5 ▸ dvd_rfl)) fun h3 => ?_
  have h4 := hsq r hr h3
  rw [← Subgroup.card_mul_index π.range] at h4
  have h5 := (((Nat.Prime.coprime_iff_not_dvd hr).2 hind).pow_left 2).dvd_of_dvd_mul_right h4
  rw [mul_one]
  exact (h5.trans (Subgroup.card_range_dvd π)).mul_left 2

/-- **The common part of the proof for the classical groups.** Let `Γ` be a finite group with a
homomorphism `τ` onto `T`, and `r` a prime that divides the order of `Γ`, such that

* `r` does not divide the index of an image of `Γ` that is a normal subgroup with trivial
  centraliser, if the elements of the kernel are in the kernel of `τ`;
* when `Γ` acts on `n` points and `r` divides the order of each stabiliser, `Γ` fixes a point.

Then the statement holds for `T`. -/
theorem simplePrimeOnce_of_stabilizer_eq_top {Γ : Type*} [Group Γ] [Finite Γ] {T : Type}
    [Group T] [Nontrivial T] (τ : Γ →* T) (hτ : Function.Surjective τ) {n r : ℕ}
    (hn : AlmostSquarefree n) (hr : r.Prime) (hr2 : ¬ r ∣ 2) (hrΓ : r ∣ Nat.card Γ)
    (hind : ∀ {G : Type} [Group G] [Finite G] (π : Γ →* G), (∀ g ∈ π.ker, g ∈ τ.ker) →
      π.range.Normal → Subgroup.centralizer (π.range : Set G) = ⊥ → ¬ r ∣ π.range.index)
    (hstab : ∀ {X : Type} [Finite X] [Nonempty X] [MulAction Γ X], Nat.card X = n →
      (∀ x : X, r ∣ Nat.card (MulAction.stabilizer Γ x)) →
        ∃ x : X, MulAction.stabilizer Γ x = ⊤) :
    SimplePrimeOnce T n := by
  refine simplePrimeOnce_of_forall_mulAction τ hτ
    fun {G} _ _ π {X} _ _ _ _ hker hN hcent hcard _ _ hsq _ => hstab hcard fun x =>
      dvd_card_stabilizer_of_not_dvd_index hn hr hr2 hrΓ π hcard hsq (hind π hker hN hcent) x

section Isometry

open LinearMap.BilinForm LinearMap.BilinForm.IsAlt

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ω : LinearMap.BilinForm K V}

/-- The order of the isometry group. -/
theorem dvd_card_isometryGroup (hω : ω.IsAlt) (hnd : ω.Nondegenerate) [Nontrivial V] :
    Nat.card V - 1 ∣ Nat.card ω.isometryGroup := by
  have : Finite V := Module.finite_of_finite K
  let : MulAction ω.isometryGroup V :=
    { smul := fun g x => g.1 x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 : MulAction.orbit ω.isometryGroup v = {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩ h
      exact hv ((LinearEquiv.map_eq_zero_iff g.1).1 h)
    · intro hx
      exact hω.exists_isometryGroup_apply_eq hnd hv hx
  have h2 := (MulAction.stabilizer ω.isometryGroup v).index_dvd_card
  rwa [MulAction.index_stabilizer, h1, Set.ncard_compl, Set.ncard_singleton] at h2

/-- A subgroup of the isometry group that has all the transvections with one centre, and whose order
a large prime divides, is the whole group. -/
theorem _root_.LinearMap.BilinForm.IsAlt.eq_top_of_forall_symplecticTransvection_mem (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) (h2 : ∃ t : K, t ≠ 0 ∧ t ≠ 1) {p f r : ℕ} (hq : Nat.card K = p ^ f)
    (hr : r.Prime) (hrp : ¬ r ∣ p)
    (hri : ∀ i, 0 < i → i < f * Module.finrank K V → ¬ r ∣ p ^ i - 1)
    {H : Subgroup ω.isometryGroup} (hrH : r ∣ Nat.card H) {v : V} (hv : v ≠ 0)
    (hvH : ∀ s, hω.symplecticTransvection v s ∈ H) : H = ⊤ := by
  have : Fact r.Prime := ⟨hr⟩
  have : Finite V := Module.finite_of_finite K
  have : Finite ω.isometryGroup := Finite.of_injective
    (fun g : ω.isometryGroup => (g.1 : V → V)) fun g h hgh =>
      Subtype.ext (LinearEquiv.ext (congrFun hgh))
  obtain ⟨⟨A, hAH⟩, hA⟩ := exists_prime_orderOf_dvd_card' r hrH
  have hAr : A ^ r = 1 := by
    have := pow_orderOf_eq_one (⟨A, hAH⟩ : H)
    rw [hA] at this
    exact congrArg Subtype.val this
  have hA1 : A.1 ≠ 1 := by
    intro h3
    have : (⟨A, hAH⟩ : H) = 1 := Subtype.ext (Subtype.ext h3)
    rw [this, orderOf_one] at hA
    exact hr.one_lt.ne hA
  have hAr' : A.1 ^ r = 1 := congrArg Subtype.val hAr
  have hall : ∀ u : V, u ≠ 0 → ∀ s, hω.symplecticTransvection u s ∈ H := fun u hu =>
    ((hω.isTransvectionClosed_of_subgroup H).mem_of_irreducible hω h2 hnd hr
      (isometryGroup_apply A) hAr'
      (LinearEquiv.eq_bot_or_eq_top_of_pow_eq_one hq hr hrp hri hAr' hA1)
      (fun w hw => ⟨(LinearEquiv.map_ne_zero_iff _).2 hw.1, fun s => by
        rw [← hω.mul_symplecticTransvection_mul_inv]
        exact H.mul_mem (H.mul_mem hAH (hw.2 s)) (H.inv_mem hAH)⟩) ⟨hv, hvH⟩ hu).2
  exact hω.eq_top_of_symplecticTransvection_mem hnd fun u s => by
    by_cases hu : u = 0
    · rw [hu, hω.symplecticTransvection_zero_left]; exact H.one_mem
    · exact hall u hu s

/-- **The statement for the image of the isometry group of an alternating form**, in odd
characteristic and in dimension at least 3, modulo scalars. -/
theorem simplePrimeOnce_of_isometryGroup (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (h2 : (2 : K) ≠ 0) (hdim : 3 ≤ Module.finrank K V) {T : Type} [Group T] [Nontrivial T]
    (τ : ω.isometryGroup →* T) (hτ : Function.Surjective τ)
    (hker : ∀ g ∈ τ.ker, ∃ c : K, ∀ x, g.1 x = c • x) {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce T n := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Finite V := Module.finite_of_finite K
  have : Finite ω.isometryGroup := Finite.of_injective
    (fun g : ω.isometryGroup => (g.1 : V → V)) fun g h hgh =>
      Subtype.ext (LinearEquiv.ext (congrFun hgh))
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hpp : p.Prime := Fact.out
  have h2' : ∃ t : K, t ≠ 0 ∧ t ≠ 1 :=
    ⟨-1, neg_ne_zero.2 one_ne_zero, fun h0 => h2 (by linear_combination -h0)⟩
  have hp2 : p ≠ 2 := fun h0 => h2 (by
    subst h0; exact_mod_cast CharP.cast_eq_zero K 2)
  obtain ⟨f, hq⟩ : ∃ f : ℕ, Nat.card K = p ^ f := by
    have := Fintype.ofFinite K
    obtain ⟨m, -, hm⟩ := FiniteField.card K p
    exact ⟨m, by rw [Nat.card_eq_fintype_card, hm]⟩
  have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hq
    exact Finite.one_lt_card.ne' hq
  obtain ⟨r, hr, hrp, hr2, hr1, hri⟩ := exists_prime_dvd_pow_sub_one hpp (.inl hp2)
    (hdim.trans (Nat.le_mul_of_pos_left _ hf))
  have : Fact r.Prime := ⟨hr⟩
  refine simplePrimeOnce_of_stabilizer_eq_top τ hτ hn hr hr2 ?_ (fun {G} _ _ π hτπ _ hcent => ?_)
    fun {X} _ _ _ hcard hrH => ?_
  · refine Dvd.dvd.trans ?_ (dvd_card_isometryGroup hω hnd)
    rwa [Module.natCard_eq_pow_finrank (K := K), hq, ← pow_mul]
  · have hπ : ∀ g ∈ π.ker, ∃ c : K, ∀ x, g.1 x = c • x := fun g hg => hker g (hτπ g hg)
    have hperm := fun (y : G) {u : V} (hu : u ≠ 0) =>
      hω.exists_map_conj_eq_of_normal π hnd h2 hπ p y hu
    -- `r` does not divide the index
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hsup := Subgroup.normalizer_sup_eq_top_of_map_conj (S := π.range)
      (U := hω.transvectionImage π v₀) fun y => by
        obtain ⟨g, hg⟩ := hperm y hv₀
        exact ⟨π g, ⟨g, rfl⟩, hg⟩
    intro h3
    obtain ⟨y, hyN, hyr, hy1⟩ := Subgroup.exists_mem_normalizer_pow_eq_one hr
      (h3.trans (Subgroup.index_dvd_card_normalizer hsup))
    refine hy1 ((Subgroup.eq_bot_iff_forall _).1 hcent y (Subgroup.mem_centralizer_iff.2 ?_))
    rintro _ ⟨g, rfl⟩
    refine (hω.commute_of_map_conj_eq π hnd hdim hπ h2' hpp hq hr hrp hri hyr
      (fun g _ u hu => ?_) hv₀ (Subgroup.map_conj_eq_of_mem_normalizer hyN) g).eq.symm
    obtain ⟨k, hk⟩ := hperm g hu
    exact ⟨k.1 u, (LinearEquiv.map_ne_zero_iff _).2 hu, by
      rw [hk, hω.map_conj_transvectionImage]⟩
  -- a point fixed by the transvections with some centre
  let U : Sylow p ω.isometryGroup := default
  obtain ⟨v, hv, hUv⟩ := exists_forall_apply_eq p U.isPGroup
  obtain ⟨x, hx⟩ := U.isPGroup.exists_forall_commutator_smul_eq (X := X)
    (hcard ▸ hn.2 p hpp hp2)
  let H := MulAction.stabilizer ω.isometryGroup x
  have hvH : ∀ s, hω.symplecticTransvection v s ∈ H := fun s => by
    have h3 := hω.symplecticTransvection_mem_commutator U hUv hnd h2 hdim hv s
    rw [← Subgroup.map_subtype_commutator] at h3
    obtain ⟨g, hg, h4⟩ := h3
    rw [← h4]
    exact hx g hg
  exact ⟨x, hω.eq_top_of_forall_symplecticTransvection_mem hnd h2' hq hr hrp hri (hrH x) hv hvH⟩

end Isometry

open TauCeti in
/-- **The statement on `PSp(2 m, q)`**, `m ≥ 2`, `q` odd, with no hypothesis. -/
theorem simplePrimeOnce_psp {m : ℕ} (hm : 2 ≤ m) {F : Type} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : AlmostSquarefree n)
    [Nontrivial (GLSymplecticFin m F ⧸ Subgroup.center (GLSymplecticFin m F))] :
    SimplePrimeOnce (GLSymplecticFin m F ⧸ Subgroup.center (GLSymplecticFin m F)) n := by
  let ω : LinearMap.BilinForm F (Fin (m + m) → F) := Matrix.toBilin' (JFin m F)
  have he : ∀ x y, ω x y = LinearEquiv.refl F (Fin (m + m) → F) x ⬝ᵥ
      (JFin m F).mulVec (LinearEquiv.refl F (Fin (m + m) → F) y) := fun x y =>
    Matrix.toBilin'_apply' _ _ _
  have hω : ω.IsAlt := fun x => (he x x).trans (dotProduct_JFin_mulVec_self x)
  have hnd : ω.Nondegenerate := (nondegenerate_JFin (m := m) (R := F)).toBilin'
  let E := LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin he
  refine simplePrimeOnce_of_isometryGroup hω hnd h2
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
    ((QuotientGroup.mk' _).comp E.toMonoidHom)
    ((QuotientGroup.mk'_surjective _).comp E.surjective) (fun g hg => ?_) hn
  have h3 : E g ∈ Subgroup.center (GLSymplecticFin m F) := (QuotientGroup.eq_one_iff _).1 hg
  obtain ⟨c, hc, -⟩ := (GLSymplecticFin.mem_center_iff _).1 h3
  refine ⟨c, fun x => ?_⟩
  have h4 := LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin_apply_mulVec he g x
  rw [hc] at h4
  refine h4.symm.trans ?_
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

/-- **The statement on the simple groups `C_r(q)` of the classification** (with `r ≥ 3` and `q`
odd), with no hypothesis. -/
theorem simplePrimeOnce_lie_C {n : ℕ} (hn : AlmostSquarefree n) {r : ℕ} {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.C r q).Valid) :
    SimplePrimeOnce (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  have h1 := (TauCeti.LieTypeIndex.inStandardRange_iff _).1
    ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
  let d : TauCeti.TypeCLieIndex := ⟨⟨_, hv⟩, trivial⟩
  have hs := d.isSimpleGroup_group
  have := d.projectiveSymplecticEquivGroup.toEquiv.nontrivial
  have h := simplePrimeOnce_psp (m := d.carrierRank + 1)
    (by rw [d.carrierRank_add_one]; exact le_trans (by norm_num) h1.1)
    (F := GaloisField d.val.characteristic d.val.fieldExponent) (fun h0 => h1.2 ?_) hn
  · unfold TauCeti.ValidLieTypeIndex.Group
    rw [TauCeti.ValidLieTypeIndex.steinberg_C, TauCeti.GraphTwistedIndex.steinberg_C]
    exact h.congr d.projectiveSymplecticEquivGroup
  · have h3 := (CharP.cast_eq_zero_iff (GaloisField d.val.characteristic d.val.fieldExponent)
      d.val.characteristic 2).1 (by exact_mod_cast h0)
    exact (TauCeti.LieTypeIndex.characteristic_C r q).symm.trans
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : d.val.characteristic.Prime) Nat.prime_two).1 h3)

/-- **The statement on the simple groups `B_2(q)` of the classification**, `q` odd, with no
hypothesis. -/
theorem simplePrimeOnce_lie_B_two {n : ℕ} (hn : AlmostSquarefree n) {q : TauCeti.PrimePower}
    (hq : q.p ≠ 2) (hv : (TauCeti.LieTypeIndex.B 2 q).Valid) :
    SimplePrimeOnce (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  let d := TauCeti.TypeB2LieIndex.of q hv
  have hs := d.isSimpleGroup_group
  have := d.projectiveSymplecticEquivGroup.toEquiv.nontrivial
  have h := simplePrimeOnce_psp (m := 2) le_rfl
    (F := GaloisField d.val.val.characteristic d.val.val.fieldExponent) (fun h0 => hq ?_) hn
  · unfold TauCeti.ValidLieTypeIndex.Group
    rw [TauCeti.ValidLieTypeIndex.steinberg_B, TauCeti.GraphTwistedIndex.steinberg_B]
    exact h.congr d.projectiveSymplecticEquivGroup
  · have h3 := (CharP.cast_eq_zero_iff
      (GaloisField d.val.val.characteristic d.val.val.fieldExponent)
      d.val.val.characteristic 2).1 (by exact_mod_cast h0)
    exact (TauCeti.LieTypeIndex.characteristic_B 2 q).symm.trans
      ((Nat.prime_dvd_prime_iff_eq (Fact.out : d.val.val.characteristic.Prime)
        Nat.prime_two).1 h3)

/-- **The whole conjecture from the classification of finite simple groups, the orders of the
sporadic groups, the bound of A. Maróti and the statement on the simple groups of Lie type** other
than `A_r(q) = PSL(r + 1, q)`, `C_r(q) = PSp(2 r, q)` and, for `q` odd, `B_2(q) = PSp(4, q)`. -/
theorem bciNoteClockConjecture_of_lie_ne_AC (hC : TauCeti.ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : TwoTransitiveOrderBound)
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : TauCeti.ValidLieTypeIndex,
      (∀ r q, i.1 ≠ .A r q) → (∀ r q, i.1 ≠ .C r q) → (∀ q, i.1 = .B 2 q → q.p = 2) →
        SimplePrimeOnce i.Group n) : BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie_ne_A hC hO hB fun n hn hp h4 i hA => by
    obtain ⟨i, hv⟩ := i
    by_cases h : ∃ r q, i = .C r q
    · obtain ⟨r, q, rfl⟩ := h
      exact simplePrimeOnce_lie_C hn hv
    by_cases h' : ∃ q, i = .B 2 q ∧ q.p ≠ 2
    · obtain ⟨q, rfl, hq⟩ := h'
      exact simplePrimeOnce_lie_B_two hn hq hv
    · exact hL n hn hp h4 ⟨i, hv⟩ hA (fun r q hq => h ⟨r, q, hq⟩)
        fun q hq => by_contra fun h2 => h' ⟨q, hq, h2⟩

end OrbitCover.Squarefree
