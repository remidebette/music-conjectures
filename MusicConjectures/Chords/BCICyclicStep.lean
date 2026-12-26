module

public import MusicConjectures.Chords.BCIBlockChain

/-!
# The step on dihedral groups from a step on cyclic groups

`DihedralStep N` (`BCIBlockChain.lean`) is a statement on two regular dihedral groups, on two sides
of `N` points each. `CyclicStep N` is the similar statement on **one** side: two regular cyclic
groups of `N` points in a permutation group `H`; a conjugation in `H` makes the orbits of their
subgroups of order `ℓ` equal, `ℓ` the largest prime of `N`. It is a **hypothesis** for general `N`.

`dihedralStep_of_cyclicStep`: `CyclicStep N` implies `DihedralStep N`, for every `N`. The step is
used on the first side, then on the second side in the stabiliser of the partition found on the
first. The proof on paper is Theorem B of `notes/problems/bci-4m-dihedral-step.md`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- **The cyclic step** (a hypothesis for general `N`). Let `c` and `c'` be two permutations in a
group `H` of permutations of a finite set, each with one cycle, of length `N`, and let `ℓ` be the
largest prime of `N`. Then some `h` in `H` makes the orbits of the subgroup of order `ℓ` of `⟨c⟩`
equal to those of the subgroup of order `ℓ` of `⟨h c' h⁻¹⟩`. -/
def CyclicStep (N : ℕ) : Prop :=
  ∀ (Y : Type) [Finite Y] (H : Subgroup (Equiv.Perm Y)) (c c' : Equiv.Perm Y), c ∈ H → c' ∈ H →
    (∀ x y, c.SameCycle x y) → (∀ x y, c'.SameCycle x y) →
    (∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) → (∀ x (k : ℕ), (c' ^ k) x = x ↔ N ∣ k) →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → (∀ q : ℕ, q.Prime → q ∣ N → q ≤ ℓ) →
      ∃ h ∈ H, ∀ x y, (c ^ (N / ℓ)).SameCycle x y ↔ ((h * c' * h⁻¹) ^ (N / ℓ)).SameCycle x y

/-- A group of permutations that keep `S` acts on `S`. -/
def restrictHom {X : Type*} {S : X → Prop} (H : Subgroup (Equiv.Perm X))
    (hS : ∀ g ∈ H, ∀ x, S (g x) ↔ S x) : H →* Equiv.Perm {x // S x} where
  toFun g := g.1.subtypePerm (hS g.1 g.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The cyclic step on a part `S` of the points, for a group that keeps `S`. -/
theorem CyclicStep.on_part {N : ℕ} (hN : CyclicStep N) {X : Type} [Finite X] {S : X → Prop}
    {H : Subgroup (Equiv.Perm X)} (hS : ∀ g ∈ H, ∀ x, S (g x) ↔ S x) {c c' : Equiv.Perm X}
    (hc : c ∈ H) (hc' : c' ∈ H) (ht : ∀ x y, S x → S y → c.SameCycle x y)
    (ht' : ∀ x y, S x → S y → c'.SameCycle x y) (hf : ∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k)
    (hf' : ∀ x (k : ℕ), (c' ^ k) x = x ↔ N ∣ k) {ℓ : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ∣ N)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ N → q ≤ ℓ) :
    ∃ h ∈ H, ∀ x y, S x → S y →
      ((c ^ (N / ℓ)).SameCycle x y ↔ ((h * c' * h⁻¹) ^ (N / ℓ)).SameCycle x y) := by
  have key : ∀ (g : H) (x y : {x // S x}),
      (restrictHom H hS g).SameCycle x y ↔ g.1.SameCycle x.1 y.1 :=
    fun g _ _ => sameCycle_subtypePerm (h := hS g.1 g.2)
  have free : ∀ g : H, (∀ x (k : ℕ), (g.1 ^ k) x = x ↔ N ∣ k) →
      ∀ x (k : ℕ), (restrictHom H hS g ^ k) x = x ↔ N ∣ k := fun g hg x k => by
    rw [← map_pow, Subtype.ext_iff]
    exact hg x.1 k
  obtain ⟨_, ⟨h, -, rfl⟩, hh⟩ := hN {x // S x} ((⊤ : Subgroup H).map (restrictHom H hS))
    (restrictHom H hS ⟨c, hc⟩) (restrictHom H hS ⟨c', hc'⟩)
    (Subgroup.mem_map_of_mem _ trivial) (Subgroup.mem_map_of_mem _ trivial)
    (fun x y => (key _ x y).2 (ht _ _ x.2 y.2)) (fun x y => (key _ x y).2 (ht' _ _ x.2 y.2))
    (free _ hf) (free _ hf') ℓ hℓ hd hmax
  refine ⟨h.1, h.2, fun x y hx hy => ?_⟩
  have := hh ⟨x, hx⟩ ⟨y, hy⟩
  rw [← map_mul, ← map_inv, ← map_mul, ← map_pow, ← map_pow, key, key] at this
  exact this

/-- The conclusion of the cyclic step on a part `S` of the points, for each subgroup of `H`. -/
def StepOn {X : Type*} (N ℓ : ℕ) (H : Subgroup (Equiv.Perm X)) (S : X → Prop) : Prop :=
  ∀ K ≤ H, ∀ c ∈ K, ∀ c' ∈ K, (∀ x y, S x → S y → c.SameCycle x y) →
    (∀ x y, S x → S y → c'.SameCycle x y) → (∀ x (k : ℕ), (c ^ k) x = x ↔ N ∣ k) →
    (∀ x (k : ℕ), (c' ^ k) x = x ↔ N ∣ k) →
      ∃ h ∈ K, ∀ x y, S x → S y →
        ((c ^ (N / ℓ)).SameCycle x y ↔ ((h * c' * h⁻¹) ^ (N / ℓ)).SameCycle x y)

/-- **The step on two sides**, `S` and its complement, from the step on each: first on `S`, then on
the complement in the stabiliser of the partition found on `S`. -/
theorem exists_step_two_sides {X : Type*} {N ℓ : ℕ} {H : Subgroup (Equiv.Perm X)} {S : X → Prop}
    (hS : ∀ g ∈ H, ∀ x, S (g x) ↔ S x) (h0 : StepOn N ℓ H S) (h1 : StepOn N ℓ H fun x => ¬ S x)
    {r r' : Equiv.Perm X} (hr : r ∈ H) (hr' : r' ∈ H) (ht : ∀ x y, (S x ↔ S y) → r.SameCycle x y)
    (ht' : ∀ x y, (S x ↔ S y) → r'.SameCycle x y) (hf : ∀ x (k : ℕ), (r ^ k) x = x ↔ N ∣ k)
    (hf' : ∀ x (k : ℕ), (r' ^ k) x = x ↔ N ∣ k) :
    ∃ g ∈ H, ∀ x y,
      (r ^ (N / ℓ)).SameCycle x y ↔ ((g * r' * g⁻¹) ^ (N / ℓ)).SameCycle x y := by
  have hside : ∀ g ∈ H, ∀ x y, g.SameCycle x y → (S x ↔ S y) := by
    rintro g hg x _ ⟨z, rfl⟩
    exact (hS _ (zpow_mem hg z) x).symm
  have hconj : ∀ a ∈ H, (∀ x y, (S x ↔ S y) → (a * r' * a⁻¹).SameCycle x y) ∧
      ∀ x (k : ℕ), ((a * r' * a⁻¹) ^ k) x = x ↔ N ∣ k := fun a ha =>
    ⟨fun x y hxy => sameCycle_conj.2 (ht' _ _ (by rw [hS _ (inv_mem ha), hS _ (inv_mem ha), hxy])),
      fun x k => by
        rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.eq_inv_iff_eq, hf']⟩
  -- the first side
  obtain ⟨a, ha, e0⟩ := h0 H le_rfl r hr r' hr' (fun x y hx hy => ht x y (iff_of_true hx hy))
    (fun x y hx hy => ht' x y (iff_of_true hx hy)) hf hf'
  obtain ⟨hρt, hρf⟩ := hconj a ha
  set ρ := a * r' * a⁻¹ with hρ
  have hρH : ρ ∈ H := mul_mem (mul_mem ha hr') (inv_mem ha)
  -- the stabiliser of the partition of the first side
  let K : Subgroup (Equiv.Perm X) :=
    { carrier := {g | g ∈ H ∧ ∀ x y, S x → S y →
        ((r ^ (N / ℓ)).SameCycle x y ↔ (r ^ (N / ℓ)).SameCycle (g x) (g y))}
      one_mem' := ⟨one_mem _, fun _ _ _ _ => Iff.rfl⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun x y hx hy => (hb.2 x y hx hy).trans
        (ha.2 _ _ ((hS b hb.1 x).2 hx) ((hS b hb.1 y).2 hy))⟩
      inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun x y hx hy => by
        have h1 := hg.2 (g⁻¹ x) (g⁻¹ y) ((hS _ (inv_mem hg.1) x).2 hx)
          ((hS _ (inv_mem hg.1) y).2 hy)
        simpa using h1.symm⟩ }
  have hkeep : ∀ (c : Equiv.Perm X) (M : ℕ), c ∈ orbKeep (c ^ M) := fun c M =>
    mem_orbKeep_of_conj (.inl (by
      rw [(Commute.pow_right (Commute.refl c) M).eq, mul_inv_cancel_right]))
  have hrK : r ∈ K := ⟨hr, fun x y _ _ => hkeep r _ x y⟩
  have hρK : ρ ∈ K := ⟨hρH, fun x y hx hy => by
    rw [e0 x y hx hy, e0 _ _ ((hS ρ hρH x).2 hx) ((hS ρ hρH y).2 hy)]
    exact hkeep ρ _ x y⟩
  -- the second side
  obtain ⟨b, hb, e1⟩ := h1 K (fun g hg => hg.1) r hrK ρ hρK
    (fun x y hx hy => ht x y (iff_of_false hx hy)) (fun x y hx hy => hρt x y (iff_of_false hx hy))
    hf hρf
  refine ⟨b * a, mul_mem hb.1 ha, fun x y => ?_⟩
  have e : b * a * r' * (b * a)⁻¹ = b * ρ * b⁻¹ := by simp [hρ, mul_assoc]
  rw [e]
  by_cases hxy : S x ↔ S y
  · by_cases hx : S x
    · have hy := hxy.1 hx
      have hbi := inv_mem hb
      rw [conj_pow, sameCycle_conj, ← e0 _ _ ((hS _ hbi.1 x).2 hx) ((hS _ hbi.1 y).2 hy)]
      exact hbi.2 x y hx hy
    · exact e1 x y hx (fun hy => hx (hxy.2 hy))
  · exact ⟨fun h2 => (hxy (hside r hr x y h2.of_pow)).elim, fun h2 => (hxy (hside _
      (mul_mem (mul_mem hb.1 hρH) (inv_mem hb.1)) x y h2.of_pow)).elim⟩

/-- **The dihedral step from the cyclic step**, for every `N`. The conjugation is in the group
generated by the two rotations. -/
theorem dihedralStep_of_cyclicStep {N : ℕ} (hN : CyclicStep N) : DihedralStep N := by
  intro X _ r s r' s' h h' hside ℓ hℓ hd hmax
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨1, one_mem _, fun x => (hX.false x).elim⟩
  -- the group generated by the rotations keeps each side
  have hH : ∀ g ∈ Subgroup.closure {r, r'}, ∀ x, r.SameCycle x (g x) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact fun x => ⟨1, by simp⟩
      · exact fun x => (hside _ _).2 ⟨1, by simp⟩
    | one => exact fun x => SameCycle.refl _ x
    | mul a b _ _ ha hb => exact fun x => (hb x).trans (ha (b x))
    | inv a _ ha => exact fun x => by simpa using (ha (a⁻¹ x)).symm
  have hS : ∀ g ∈ Subgroup.closure {r, r'}, ∀ x, r.SameCycle x0 (g x) ↔ r.SameCycle x0 x :=
    fun g hg x => ⟨fun h1 => h1.trans (hH g hg x).symm, fun h1 => h1.trans (hH g hg x)⟩
  -- two points on one side
  have hs : ∀ x y, (r.SameCycle x0 x ↔ r.SameCycle x0 y) → r.SameCycle x y := by
    intro x y hxy
    by_cases hx : r.SameCycle x0 x
    · exact hx.symm.trans (hxy.1 hx)
    · have key : ∀ z, ¬ r.SameCycle x0 z → r.SameCycle (s x0) z := fun z hz => by
        obtain ⟨k, hk | hk⟩ := h.trans x0 z
        · exact (hz ⟨k, by simpa using hk⟩).elim
        · exact ⟨k, by simpa using hk⟩
      exact (key x hx).symm.trans (key y fun hy => hx (hxy.2 hy))
  have hon : ∀ S : X → Prop, (∀ g ∈ Subgroup.closure {r, r'}, ∀ x, S (g x) ↔ S x) →
      StepOn N ℓ (Subgroup.closure {r, r'}) S := fun S hS K hK c hc c' hc' ht ht' hf hf' =>
    hN.on_part (fun g hg => hS g (hK hg)) hc hc' ht ht' hf hf' hℓ hd hmax
  obtain ⟨g, hg, h1⟩ := exists_step_two_sides hS (hon _ hS)
    (hon _ fun g hg x => not_congr (hS g hg x)) (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)) hs (fun x y hxy => (hside _ _).1 (hs x y hxy))
    h.free h'.free
  exact ⟨g, Subgroup.closure_mono (by rintro x (rfl | rfl) <;> simp) hg, h1⟩

end OrbitCover.Squarefree
