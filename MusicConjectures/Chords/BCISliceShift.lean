module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.Sylow

/-!
# Slices moved by a symmetry of coprime type are constant

The Sylow step of the proof that the shared-note web fixes every chord on a squarefree note clock
(`notes/problems/bci-2m-squarefree-proof.md`; there Lemma S (b), steps 2 and 3, and statement
(K), step 3, in `notes/problems/bci-2m-k5.md` and `bci-2m-k4-rest.md`).

Take a bipartite graph whose two sides are cut into layers indexed by a finite commutative
`q`-group `Q`, each layer a copy of a finite set `W`, and whose edges between the note layer `s`
and the block layer `s'` depend on `s' - s` only: `E (s' - s) v v'`. Suppose a symmetry shifts the
note layers by `a` and the block layers by `a'`, and moves the points inside the layers by
permutations taken in a group `U` of order prime to `q`. Then `E` does not change under the shift
`a' - a` (`slice_add_eq`): the symmetry can be replaced by one that moves no point inside its
layer.

The proof takes a Sylow `q`-subgroup of the group of all such symmetries that holds the common
shifts of both sides. It maps isomorphically into `Q × Q`, so it is commutative, and an element
that commutes with the common shifts moves every layer in the same way, by a permutation whose
order is a power of `q` and divides the order of `U`: the identity.
-/

@[expose] public section

/-- **A commuting lift.** Let `φ : K → R` be a homomorphism from a finite group to a commutative
`q`-group, with kernel of order prime to `q`, and `T` a `q`-subgroup of `K`. Every element of the
image is the image of an element whose order is a power of `q` and which commutes with `T`. -/
theorem MonoidHom.exists_commute_lift {K R : Type*} [Group K] [Finite K] [CommGroup R] {q : ℕ}
    [Fact q.Prime] (φ : K →* R) (hR : IsPGroup q R) (hker : (Nat.card φ.ker).Coprime q)
    {T : Subgroup K} (hT : IsPGroup q T) (g₀ : K) :
    ∃ g : K, φ g = φ g₀ ∧ (∀ t ∈ T, g * t = t * g) ∧ ∃ k, g ^ q ^ k = 1 := by
  obtain ⟨S, hTS⟩ := hT.exists_le_sylow
  have hpow : ∀ g ∈ S, ∃ k, g ^ q ^ k = 1 := fun g hg => by
    obtain ⟨k, hk⟩ := S.isPGroup ⟨g, hg⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  -- `S` meets the kernel trivially
  have hinj : ∀ g ∈ S, φ g = 1 → g = 1 := by
    intro g hg h1
    obtain ⟨k, hk⟩ := hpow g hg
    have h2 : g ^ Nat.card φ.ker = 1 := by
      have := pow_card_eq_one' (x := (⟨g, h1⟩ : φ.ker))
      simpa using congrArg Subtype.val this
    have h3 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hk)
    rw [(hker.pow_right k).gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h3
    exact h3
  -- `S` maps onto the image
  have hsurj : ∃ g ∈ S, φ g = φ g₀ := by
    have hr : IsPGroup q φ.range := hR.to_subgroup _
    let P := S.mapSurjective φ.rangeRestrict_surjective
    have hP : (⊤ : Subgroup φ.range) = P :=
      (P.maximal_isPGroup.eq_of_le (hr.to_subgroup _) le_top).symm
    have : φ.rangeRestrict g₀ ∈ (P : Subgroup φ.range) := hP ▸ Subgroup.mem_top _
    obtain ⟨g, hg, hgg⟩ := Subgroup.mem_map.1 this
    exact ⟨g, hg, by simpa using congrArg Subtype.val hgg⟩
  obtain ⟨g, hg, hgg⟩ := hsurj
  refine ⟨g, hgg, fun t ht => ?_, hpow g hg⟩
  have htS := hTS ht
  have := hinj (g * t * (t * g)⁻¹) (S.mul_mem (S.mul_mem hg htS) (S.inv_mem (S.mul_mem htS hg)))
    (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (φ g), mul_inv_cancel])
  exact mul_inv_eq_one.1 this

namespace OrbitCover.Squarefree

variable {Q W : Type*}

section Mul

variable [CommGroup Q]

/-- The symmetries of the layered graph `E` that shift the layers of each side and act inside the
layers by elements of `U`: a pair (notes, blocks) of elements of the wreath product of `U` by the
group `Q` of layers. -/
def layerGroup (U : Subgroup (Equiv.Perm W)) (E : Q → W → W → Prop) :
    Subgroup ((U ≀ᵣ Q) × (U ≀ᵣ Q)) where
  carrier := {g | ∀ s s' v v', E (s' * s⁻¹) v v' ↔
    E ((g.2.right * s') * (g.1.right * s)⁻¹) ((g.1.left (g.1.right * s)).1 v)
      ((g.2.left (g.2.right * s')).1 v')}
  one_mem' := by intro s s' v v'; simp
  mul_mem' := by
    intro g h hg hh s s' v v'
    rw [hh s s' v v', hg]
    simp [mul_assoc]
  inv_mem' := by
    intro g hg s s' v v'
    have := hg (g.1.right⁻¹ * s) (g.2.right⁻¹ * s') ((g⁻¹.1.left (g⁻¹.1.right * s)).1 v)
      ((g⁻¹.2.left (g⁻¹.2.right * s')).1 v')
    simpa using this.symm

theorem mem_layerGroup {U : Subgroup (Equiv.Perm W)} {E : Q → W → W → Prop}
    {g : (U ≀ᵣ Q) × (U ≀ᵣ Q)} : g ∈ layerGroup U E ↔ ∀ s s' v v', E (s' * s⁻¹) v v' ↔
      E ((g.2.right * s') * (g.1.right * s)⁻¹) ((g.1.left (g.1.right * s)).1 v)
        ((g.2.left (g.2.right * s')).1 v') := Iff.rfl

/-- `slice_add_eq`, with the layers written multiplicatively. -/
theorem slice_mul_eq [Finite Q] [Finite W] {q : ℕ} [Fact q.Prime] (hQ : IsPGroup q Q)
    {U : Subgroup (Equiv.Perm W)} (hU : (Nat.card U).Coprime q) {E : Q → W → W → Prop}
    {g₀ : (U ≀ᵣ Q) × (U ≀ᵣ Q)} (hg₀ : g₀ ∈ layerGroup U E) (e : Q) (v v' : W) :
    E e v v' ↔ E (g₀.2.right * g₀.1.right⁻¹ * e) v v' := by
  let φ : layerGroup U E →* Q × Q :=
    (RegularWreathProduct.rightHom.prodMap RegularWreathProduct.rightHom).comp
      (layerGroup U E).subtype
  have hφ : ∀ g, φ g = (g.1.1.right, g.1.2.right) := fun g => rfl
  have hR : IsPGroup q (Q × Q) := fun x => by
    obtain ⟨k, hk⟩ := hQ x.1
    obtain ⟨l, hl⟩ := hQ x.2
    refine ⟨k + l, Prod.ext ?_ ?_⟩
    · simp [pow_add, pow_mul, hk]
    · simp [pow_add, pow_mul', hl]
  -- the kernel moves no layer: it embeds in a power of `U`
  have hker : (Nat.card φ.ker).Coprime q := by
    let ψ : φ.ker →* (Q → U) × (Q → U) :=
      { toFun := fun g => (g.1.1.1.left, g.1.1.2.left)
        map_one' := rfl
        map_mul' := fun g h => by
          have h1 := (hφ g.1).symm.trans g.2
          have e1 : g.1.1.1.right = 1 := congrArg Prod.fst h1
          have e2 : g.1.1.2.right = 1 := congrArg Prod.snd h1
          ext x <;> simp [e1, e2] }
    have hψ : Function.Injective ψ := fun g h hgh => by
      have h1 := (hφ g.1).symm.trans g.2
      have h2 := (hφ h.1).symm.trans h.2
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · exact RegularWreathProduct.ext (congrArg Prod.fst hgh)
          ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      · exact RegularWreathProduct.ext (congrArg Prod.snd hgh)
          ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
    refine Nat.Coprime.coprime_dvd_left (Subgroup.card_dvd_of_injective ψ hψ) ?_
    rw [Nat.card_prod, Nat.card_fun]
    exact (hU.pow_left _).mul_left (hU.pow_left _)
  -- the common shifts of both sides
  let δ : Q →* layerGroup U E :=
    { toFun := fun t => ⟨(.inl t, .inl t), fun s s' v v' => by simp [mul_comm t, mul_assoc]⟩
      map_one' := rfl
      map_mul' := fun a b => Subtype.ext (by simp) }
  have hT : IsPGroup q δ.range := hQ.of_surjective _ δ.rangeRestrict_surjective
  obtain ⟨g, hg, hcomm, k, hk⟩ := φ.exists_commute_lift hR hker hT ⟨g₀, hg₀⟩
  have r1 : g.1.1.right = g₀.1.right := congrArg Prod.fst hg
  have r2 : g.1.2.right = g₀.2.right := congrArg Prod.snd hg
  -- commuting with the common shifts, `g` acts in the same way in every layer
  have c1 : ∀ t x, g.1.1.left x = g.1.1.left (t⁻¹ * x) := fun t x => by
    have : g.1.1.left x * 1 = 1 * g.1.1.left (t⁻¹ * x) :=
      congrArg (fun z : layerGroup U E => z.1.1.left x) (hcomm (δ t) ⟨t, rfl⟩)
    simpa using this
  have c2 : ∀ t x, g.1.2.left x = g.1.2.left (t⁻¹ * x) := fun t x => by
    have : g.1.2.left x * 1 = 1 * g.1.2.left (t⁻¹ * x) :=
      congrArg (fun z : layerGroup U E => z.1.2.left x) (hcomm (δ t) ⟨t, rfl⟩)
    simpa using this
  have d1 : ∀ x, g.1.1.left x = g.1.1.left 1 := fun x => by simpa using c1 x x
  have d2 : ∀ x, g.1.2.left x = g.1.2.left 1 := fun x => by simpa using c2 x x
  -- so inside the layers it is the identity
  have pw : ∀ (w : U ≀ᵣ Q), (∀ x, w.left x = w.left 1) → ∀ m x, (w ^ m).left x = w.left 1 ^ m := by
    intro w hw m
    induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [pow_succ, pow_succ]; simp [ih, hw (_ * x)]
  have one_of : ∀ u : U, u ^ q ^ k = 1 → u = 1 := fun u hu => by
    have h3 := Nat.dvd_gcd (orderOf_dvd_natCard u) (orderOf_dvd_of_pow_eq_one hu)
    rwa [(hU.pow_right k).gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h3
  have z1 : g.1.1.left 1 = 1 := one_of _ <| by
    rw [← pw _ d1 _ 1]
    exact congrArg (fun z : layerGroup U E => z.1.1.left 1) hk
  have z2 : g.1.2.left 1 = 1 := one_of _ <| by
    rw [← pw _ d2 _ 1]
    exact congrArg (fun z : layerGroup U E => z.1.2.left 1) hk
  have key := mem_layerGroup.1 g.2 1 e v v'
  rw [d1, d2, z1, z2, r1, r2] at key
  simpa [mul_comm, mul_left_comm, mul_assoc] using key

end Mul

/-- **Slices moved by a symmetry of coprime type are constant.** Note layers and block layers are
indexed by a finite commutative `q`-group `Q`, the edges between the note layer `s` and the block
layer `s'` are given by `E (s' - s)`. If `(s, v) ↦ (s + a, α s v)` on the notes and
`(s, v) ↦ (s + a', β s v)` on the blocks keep the edges, with every `α s` and `β s` in a group `U`
of permutations of order prime to `q`, then `E` is unchanged by the shift `a' - a`. -/
theorem slice_add_eq [AddCommGroup Q] [Finite Q] [Finite W] {q : ℕ} [Fact q.Prime]
    (hQ : IsPGroup q (Multiplicative Q)) {U : Subgroup (Equiv.Perm W)}
    (hU : (Nat.card U).Coprime q) {E : Q → W → W → Prop} {α β : Q → Equiv.Perm W}
    (hα : ∀ s, α s ∈ U) (hβ : ∀ s, β s ∈ U) {a a' : Q}
    (h : ∀ s s' v v', E (s' - s) v v' ↔ E ((s' + a') - (s + a)) (α s v) (β s' v'))
    (e : Q) (v v' : W) : E e v v' ↔ E (e + (a' - a)) v v' := by
  let E' : Multiplicative Q → W → W → Prop := fun x => E x.toAdd
  let g₀ : (U ≀ᵣ Multiplicative Q) × (U ≀ᵣ Multiplicative Q) :=
    (⟨fun x => ⟨α (x.toAdd - a), hα _⟩, .ofAdd a⟩, ⟨fun x => ⟨β (x.toAdd - a'), hβ _⟩, .ofAdd a'⟩)
  have hg₀ : g₀ ∈ layerGroup U E' := by
    intro s s' v v'
    have := h s.toAdd s'.toAdd v v'
    simpa [E', g₀, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  have := slice_mul_eq hQ hU hg₀ (.ofAdd e) v v'
  simpa [E', g₀, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

end OrbitCover.Squarefree
