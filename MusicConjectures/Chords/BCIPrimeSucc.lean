module

public import MusicConjectures.Chords.BCICyclicStepBlocks
public import MusicConjectures.Chords.BCIPrimitive

/-!
# BCI for `ℓ (ℓ + 1)` notes, with no hypothesis

`isBCI_of_prime_pred`. Let `ℓ` be a prime and `n = ℓ (ℓ + 1)` squarefree, with `ℓ + 1` not prime and
`n - 1` prime. If `CyclicStep d` holds for the divisors `d` of `ℓ + 1`, then `ZMod n` is a BCI note
clock. This gives **30 = 5 · 6 and 182 = 13 · 14 notes** (`isBCI_30`, `isBCI_182`): there the steps
for the divisors of 6 and of 14 come from Sylow's theorem. No classification of groups is used.

* *The chord is trivial or its group keeps a partition* (`exists_setoid_of_prime_pred`). If the
  group of the bijections that keep the blocks of a chord `A` is primitive, then `A` is a difference
  set (`exists_diffCount_eq_of_isPreprimitive`, which uses the Burnside–Schur theorem), so
  `|A| (|A| - 1)` is a multiple of `n - 1`. As `n - 1` is prime, `|A|` is `0`, `1`, `n - 1` or `n`,
  and such chords of one size are affine images of each other.
* *The first step of the chain* (`webChain_of_prime_pred`). Otherwise the step is made with
  `exists_step_of_blocks`, on the notes and then on the blocks, in the group of the web.
* *The other steps* are on fewer points and use `CyclicStep`.

The proof on paper is in `notes/problems/bci-cyclic-step-lean.md`, sections 2 and 3.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP TwicePrime Equiv.Perm

/-! ### The step on a side with a partition -/

/-- The step on a part `S` of the points, for a group that keeps a partition of `S`. -/
theorem stepOn_of_setoid {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : m < 2 * ℓ) (hℓm : ¬ ℓ ∣ m)
    (h2 : BlockStep ℓ m) {X : Type} [Finite X]
    {H : Subgroup (Equiv.Perm X)} {S : X → Prop} (hS : ∀ g ∈ H, ∀ x, S (g x) ↔ S x) (E : Setoid X)
    (hE : ∀ g ∈ H, ∀ x y, S x → S y → (E x y ↔ E (g x) (g y)))
    (hE1 : ∃ x y, S x ∧ S y ∧ x ≠ y ∧ E x y) (hE2 : ∃ x y, S x ∧ S y ∧ ¬ E x y) :
    StepOn (ℓ * m) ℓ H S := by
  intro K hK c hc c' hc' ht ht' hf hf'
  have hSK : ∀ g ∈ K, ∀ x, S (g x) ↔ S x := fun g hg => hS g (hK hg)
  have key : ∀ (g : K) (x y : {x // S x}),
      (restrictHom K hSK g).SameCycle x y ↔ g.1.SameCycle x.1 y.1 :=
    fun g _ _ => sameCycle_subtypePerm (h := hSK g.1 g.2)
  have full : ∀ g : K, (∀ x y, S x → S y → g.1.SameCycle x y) →
      (∀ x (k : ℕ), (g.1 ^ k) x = x ↔ ℓ * m ∣ k) →
      IsFullCycle (ℓ * m) (restrictHom K hSK g) := fun g h1 h3 =>
    ⟨fun x y => (key g x y).2 (h1 _ _ x.2 y.2), fun x k => by
      rw [← map_pow, Subtype.ext_iff]
      exact h3 x.1 k⟩
  obtain ⟨x1, y1, hx1, hy1, hxy1, he1⟩ := hE1
  obtain ⟨x2, y2, hx2, hy2, he2⟩ := hE2
  obtain ⟨_, ⟨h, -, rfl⟩, hh⟩ := exists_step_of_blocks
    (H := (⊤ : Subgroup K).map (restrictHom K hSK)) hℓ hm hℓm h2 (full ⟨c, hc⟩ ht hf) (full ⟨c', hc'⟩ ht' hf') (Subgroup.mem_map_of_mem _ trivial)
    (Subgroup.mem_map_of_mem _ trivial) (E.comap Subtype.val)
    (by rintro _ ⟨g, -, rfl⟩ x y; exact hE g.1 (hK g.2) x.1 y.1 x.2 y.2)
    ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩, fun h => hxy1 (congrArg Subtype.val h), he1⟩
    ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩, he2⟩
  refine ⟨h.1, h.2, fun x y hx hy => ?_⟩
  have := hh ⟨x, hx⟩ ⟨y, hy⟩
  rw [← map_mul, ← map_inv, ← map_mul, ← map_pow, ← map_pow, key, key] at this
  rw [Nat.mul_div_cancel_left _ hℓ.pos]
  exact this

/-! ### The group of a chord on `n` notes, `n - 1` prime -/

section Chord

variable {n : ℕ} [NeZero n]

/-- Counting the differences of a chord. -/
theorem sum_diffCount (A : Finset (ZMod n)) : ∑ d, diffCount A d = A.card * A.card := by
  have h1 : ∀ d, diffCount A d = ∑ a ∈ A, if a - d ∈ A then 1 else 0 := fun d => by
    rw [diffCount, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.sum_const_nat (m := A.card)]
  intro a _
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun d _ => a - d) (fun d hd => (Finset.mem_filter.1 hd).2)
    (fun d _ d' _ h => sub_right_injective h) fun b hb => ⟨a - b, ?_, sub_sub_cancel a b⟩
  simpa using hb

/-- **For `n - 1` prime, a chord that is a difference set is trivial.** -/
theorem card_of_diffCount_eq (hn : (n - 1).Prime) {A : Finset (ZMod n)} {l : ℕ}
    (hl : ∀ d : ZMod n, d ≠ 0 → diffCount A d = l) : A.card ≤ 1 ∨ n - 1 ≤ A.card := by
  have h1 := sum_diffCount A
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
    Finset.sum_congr rfl fun d hd => hl d (Finset.ne_of_mem_erase hd), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul] at h1
  have h2 : diffCount A 0 = A.card := by simp [diffCount]
  rw [h2] at h1
  by_contra! h
  obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
  rw [hm] at h1 h
  have h3 : n - 1 ∣ (m + 1) * m := ⟨l, by linarith [mul_add_one (m + 1) m]⟩
  rcases (Nat.Prime.dvd_mul hn).1 h3 with h4 | h4
  · exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)

/-- **The group of a chord keeps a partition**, for `n` composite, `n - 1` prime and a chord with
more than one note and fewer than `n - 1`. -/
theorem exists_setoid_of_prime_pred (hn : ¬ n.Prime) (hn1 : (n - 1).Prime) {A : Finset (ZMod n)}
    (hA : 1 < A.card) (hA' : A.card < n - 1) :
    ∃ E : Setoid (ZMod n), (∀ g ∈ keepGroup (blocks A), ∀ x y, E x y ↔ E (g x) (g y)) ∧
      (∃ x y, x ≠ y ∧ E x y) ∧ ∃ x y, ¬ E x y := by
  have hT : MulAction.IsPretransitive (keepGroup (blocks A)) (ZMod n) := ⟨fun x y =>
    ⟨⟨Equiv.addRight (y - x), blocks_image_add A (y - x)⟩, by
      change x + (y - x) = y
      ring⟩⟩
  by_cases hP : MulAction.IsPreprimitive (keepGroup (blocks A)) (ZMod n)
  · obtain ⟨l, hl⟩ := exists_diffCount_eq_of_isPreprimitive (A := A) hn
      (by have := hn1.two_le; omega)
    rcases card_of_diffCount_eq hn1 hl with h | h <;> omega
  exact exists_setoid_of_not_isPreprimitive hP

/-- A symmetry of the web of `A` keeps the blocks of `A`. -/
theorem mem_keepGroup_of_web {A : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
    (h : ∀ y z, z - y ∈ A ↔ b z - a y ∈ A) : a ∈ keepGroup (blocks A) := by
  have key : ∀ z, (blk A z).map a.toEmbedding = blk A (b z) := fun z => by
    ext t
    rw [Finset.mem_map_equiv, mem_blk, mem_blk, h, Equiv.apply_symm_apply]
  change permImg a (blocks A) = blocks A
  ext s
  simp only [permImg, blocks, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨b z, (key z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨b.symm z, rfl⟩, (key _).trans (by rw [Equiv.apply_symm_apply]; rfl)⟩

end Chord

/-! ### The first step for a web -/

/-- **The first step of the chain for two isomorphic webs** on `n = ℓ m` notes, `n - 1`
prime. -/
theorem exists_top_step {ℓ m k : ℕ} (hℓ : ℓ.Prime) (hm : m < 2 * ℓ) (hℓm : ¬ ℓ ∣ m)
    (h2 : BlockStep ℓ m) {n : ℕ} [NeZero n]
    (hnℓ : n = ℓ * m) (hn : ¬ n.Prime) (hn1 : (n - 1).Prime) {p : Fin k → ℕ} [LevelSizes p]
    (hp : Coprimes p) (hcnt : cnt p k = n) (φ : ZMod n ≃+* Pt p) {A : Finset (ZMod n)}
    (hA : 1 < A.card) (hA' : A.card < n - 1) {B : Set (Pt p)} {a b : Equiv.Perm (Pt p)}
    (hab : ∀ y z, z - y ∈ φ.symm ⁻¹' (A : Set (ZMod n)) ↔ b z - a y ∈ B) :
    ∃ g ∈ webAut (φ.symm ⁻¹' (A : Set (ZMod n))), g ∈ orbKeep (shiftSum p) ∧ ∀ u v,
      (shiftSum p ^ m).SameCycle u v ↔ ((g * ((Equiv.sumCongr a b)⁻¹ * shiftSum p *
        Equiv.sumCongr a b) * g⁻¹) ^ m).SameCycle u v := by
  set A' : Set (Pt p) := φ.symm ⁻¹' (A : Set (ZMod n)) with hA'def
  have h := isRegularDihedral_shiftSum hp
  have h' := h.conj_by (Equiv.sumCongr a b)⁻¹
  rw [inv_inv] at h'
  have hsl := sameCycle_shiftSum_iff_isLeft hp
  have hcopy := sameCycle_shiftSum_copy hp a b
  -- the symmetries of the web that keep each side
  let H : Subgroup (Equiv.Perm (Pt p ⊕ Pt p)) :=
    { carrier := {g | g ∈ webAut A' ∧ ∀ u, (g u).isLeft = u.isLeft}
      one_mem' := ⟨one_mem _, fun _ => rfl⟩
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, fun u => (ha.2 _).trans (hb.2 u)⟩
      inv_mem' := fun {g} hg => ⟨inv_mem hg.1, fun u => by simpa using (hg.2 (g⁻¹ u)).symm⟩ }
  have hrH : shiftSum p ∈ H := ⟨sumCongr_addRight_mem A' 1, fun u =>
    ((hsl _ _).1 ⟨1, by simp⟩).symm⟩
  have hrH' : (Equiv.sumCongr a b)⁻¹ * shiftSum p * Equiv.sumCongr a b ∈ H :=
    ⟨conj_mem_webAut hab (sumCongr_addRight_mem B 1), fun u =>
      ((hsl _ _).1 ((hcopy _ _).2 ⟨1, by simp⟩)).symm⟩
  -- an element of `H`, on `ZMod n`
  have hpair : ∀ g ∈ H, ∃ w : Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n),
      (∀ y z, z - y ∈ A ↔ w.2 z - w.1 y ∈ A) ∧ ∀ y : Pt p,
        g (.inl y) = .inl (φ (w.1 (φ.symm y))) ∧ g (.inr y) = .inr (φ (w.2 (φ.symm y))) := by
    intro g hg
    obtain ⟨w, hw, rfl⟩ := exists_pair_of_mem_webAut hg.1 (hg.2 _)
    refine ⟨((φ.toEquiv.trans w.1).trans φ.symm.toEquiv,
      (φ.toEquiv.trans w.2).trans φ.symm.toEquiv),
      fun y z => ?_, fun y => ⟨?_, ?_⟩⟩
    · have h1 := hw (φ y) (φ z)
      simpa [hA'def, map_sub] using h1
    · simp
    · simp
  have hS : ∀ g ∈ H, ∀ u, (g u).isLeft = true ↔ u.isLeft = true := fun g hg u => by rw [hg.2]
  have hS' : ∀ g ∈ H, ∀ u, ¬ (g u).isLeft = true ↔ ¬ u.isLeft = true := fun g hg u => by rw [hg.2]
  -- the partitions of the two sides
  let π : Pt p ⊕ Pt p → ZMod n := Sum.elim φ.symm φ.symm
  have side0 : StepOn (ℓ * m) ℓ H fun u => u.isLeft = true := by
    obtain ⟨E, hE, ⟨x, y, hxy, hE1⟩, x', y', hE2⟩ := exists_setoid_of_prime_pred hn hn1 hA hA'
    refine stepOn_of_setoid hℓ hm hℓm h2 hS (E.comap π) ?_
      ⟨.inl (φ x), .inl (φ y), rfl, rfl, by simpa using hxy, ?_⟩
      ⟨.inl (φ x'), .inl (φ y'), rfl, rfl, ?_⟩
    · rintro g hg (u | u) (v | v) hu hv
      · obtain ⟨w, hw, hgw⟩ := hpair g hg
        change E (φ.symm u) (φ.symm v) ↔ E (π (g (.inl u))) (π (g (.inl v)))
        rw [(hgw u).1, (hgw v).1, hE _ (mem_keepGroup_of_web hw)]
        simp [π]
      all_goals simp at hu hv
    · change E (φ.symm (φ x)) (φ.symm (φ y))
      simpa using hE1
    · change ¬ E (φ.symm (φ x')) (φ.symm (φ y'))
      simpa using hE2
  have side1 : StepOn (ℓ * m) ℓ H fun u => ¬ u.isLeft = true := by
    have hneg : (A.image Neg.neg).card = A.card := Finset.card_image_of_injective _ neg_injective
    obtain ⟨E, hE, ⟨x, y, hxy, hE1⟩, x', y', hE2⟩ :=
      exists_setoid_of_prime_pred (A := A.image Neg.neg) hn hn1 (hneg ▸ hA) (hneg ▸ hA')
    refine stepOn_of_setoid hℓ hm hℓm h2 hS' (E.comap π) ?_
      ⟨.inr (φ x), .inr (φ y), by simp, by simp, by simpa using hxy, ?_⟩
      ⟨.inr (φ x'), .inr (φ y'), by simp, by simp, ?_⟩
    · rintro g hg (u | u) (v | v) hu hv
      case inr.inr =>
        obtain ⟨w, hw, hgw⟩ := hpair g hg
        have hw' : w.2 ∈ keepGroup (blocks (A.image Neg.neg)) :=
          mem_keepGroup_of_web (b := w.1) fun y z => by
            have hm : ∀ t, t ∈ A.image Neg.neg ↔ -t ∈ A := fun t => by simp [neg_eq_iff_eq_neg]
            rw [hm, hm, neg_sub, neg_sub]
            exact hw z y
        change E (φ.symm u) (φ.symm v) ↔ E (π (g (.inr u))) (π (g (.inr v)))
        rw [(hgw u).2, (hgw v).2, hE _ hw']
        simp [π]
      all_goals simp at hu hv
    · change E (φ.symm (φ x)) (φ.symm (φ y))
      simpa using hE1
    · change ¬ E (φ.symm (φ x')) (φ.symm (φ y'))
      simpa using hE2
  have hiff : ∀ u v : Pt p ⊕ Pt p, (u.isLeft = true ↔ v.isLeft = true) →
      (shiftSum p).SameCycle u v := fun u v huv => (hsl u v).2 (Bool.eq_iff_iff.2 huv)
  have hcn : cnt p k = ℓ * m := hcnt.trans hnℓ
  obtain ⟨g, hg, hgs⟩ := exists_step_two_sides hS side0 side1 hrH hrH' hiff
    (fun u v huv => (hcopy u v).1 (hiff u v huv)) (hcn ▸ h.free) (hcn ▸ h'.free)
  rw [Nat.mul_div_cancel_left _ hℓ.pos] at hgs
  exact ⟨g, hg.1, fun u v => by rw [hsl, hsl, hg.2, hg.2], hgs⟩

/-! ### BCI -/

/-- `m` squarefree and composite has two prime divisors. -/
theorem exists_two_primes {m : ℕ} (hm : Squarefree m) (h1 : m ≠ 1) (hp : ¬ m.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ m ∧ r ∣ m := by
  obtain ⟨q, hq, t, rfl⟩ := Nat.exists_prime_and_dvd h1
  have ht : t ≠ 1 := by rintro rfl; exact hp (by rwa [mul_one])
  obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd ht
  refine ⟨q, r, hq, hr, ?_, dvd_mul_right _ _, hrt.mul_left _⟩
  rintro rfl
  exact hq.not_isUnit (hm q (mul_dvd_mul_left q hrt))

/-- **Two chords on `n = ℓ m` notes**, `n - 1` prime, with the same blocks up to a bijection,
in coordinates whose last level is `ℓ`, given the cyclic step for the divisors of `m`. -/
theorem affineEquiv_of_prime_pred {ℓ m n k : ℕ} [NeZero n] (hℓ : ℓ.Prime) (hm1 : 1 < m)
    (hm : m < 2 * ℓ) (hℓm : ¬ ℓ ∣ m)
    (h2 : BlockStep ℓ m)
    (hnℓ : n = ℓ * m) (hn1 : (n - 1).Prime) (hlow : ∀ d, d ∣ m → CyclicStep d)
    {p : Fin k → ℕ} [LevelSizes p] (hk : 0 < k) (hp : Coprimes p)
    (hpr : ∀ i : Fin k, 0 < i.val → (p i).Prime)
    (hmax : ∀ l : Fin k, 0 < l.val → ∀ q : ℕ, q.Prime → q ∣ cnt p (l + 1) → q ≤ p l)
    (hcnt : cnt p k = n) (hlast : p ⟨k - 1, by omega⟩ = ℓ) (φ : ZMod n ≃+* Pt p)
    {A B : Finset (ZMod n)} {e : Equiv.Perm (ZMod n)} (hA : chordPer (A : Set (ZMod n)) = ⊥)
    (hB : chordPer (B : Set (ZMod n)) = ⊥) (he : BlockRel (A : Set (ZMod n)) B e) :
    AffineEquiv A B := by
  have hn : ¬ n.Prime := hnℓ ▸ Nat.not_prime_mul hℓ.one_lt.ne' hm1.ne'
  have hAB := he.nerveIso.1
  -- the trivial chords
  by_cases h1 : A.card ≤ 1
  · exact affineEquiv_of_card_le_one hAB h1
  by_cases h3 : n - 1 ≤ A.card
  · have hcA : Aᶜ.card = n - A.card := by rw [Finset.card_compl, ZMod.card]
    have hcB : Bᶜ.card = n - B.card := by rw [Finset.card_compl, ZMod.card]
    have := (affineEquiv_of_card_le_one (A := Aᶜ) (B := Bᶜ) (by omega) (by omega)).compl
    rwa [compl_compl, compl_compl] at this
  -- the others
  refine affineEquiv_of_hasNormalForm hA hB he fun f hf => ?_
  refine hasNormalForm_of_webChain hp φ hf fun hab => ?_
  have hsucc := cnt_succ (p := p) ⟨k - 1, by omega⟩
  rw [show (⟨k - 1, by omega⟩ : Fin k).val + 1 = k from Nat.sub_add_cancel hk, hcnt] at hsucc
  have hpred : cnt p (k - 1) = m := by
    rw [hlast] at hsucc
    exact Nat.eq_of_mul_eq_mul_right hℓ.pos
      (hsucc.symm.trans (hnℓ.trans (mul_comm ℓ m)))
  have h := isRegularDihedral_shiftSum hp
  have h' := h.conj_by (Equiv.sumCongr (φ.toEquiv.permCongrHom e) (φ.toEquiv.permCongrHom f))⁻¹
  rw [inv_inv] at h'
  have hcopy := sameCycle_shiftSum_copy hp (φ.toEquiv.permCongrHom e) (φ.toEquiv.permCongrHom f)
  obtain ⟨g, hg, hchain⟩ := exists_chain_of_top hpr hmax hk
    (fun i hi _ => dihedralStep_of_cyclicStep (hlow _ (hpred ▸ cnt_dvd (by omega)))) h h' hcopy
    (G := webAut (φ.symm ⁻¹' (A : Set (ZMod n))) ⊓ orbKeep (shiftSum p))
    (le_inf (closure_le_webAut hab) (by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl | rfl | rfl)
      · simpa using (h.mem_orbKeep 1).1
      · simpa using (h.mem_orbKeep 1).2
      · rw [SetLike.mem_coe, orbKeep_congr hcopy]; simpa using (h'.mem_orbKeep 1).1
      · rw [SetLike.mem_coe, orbKeep_congr hcopy]; simpa using (h'.mem_orbKeep 1).2))
    inf_le_right fun _ => by
      obtain ⟨g, hg, hg', hgs⟩ := exists_top_step hℓ hm hℓm h2 hnℓ hn hn1 hp hcnt φ (not_le.1 h1)
        (not_le.1 h3) hab
      exact ⟨g, ⟨hg, hg'⟩, by rw [hpred]; exact hgs⟩
  exact ⟨g, hg.1, hchain⟩

/-- **BCI for `n = ℓ (ℓ + 1)` notes**, `n` squarefree, `ℓ` and `n - 1` prime, `ℓ + 1` not prime,
given the cyclic step for the divisors of `ℓ + 1`. -/
theorem isBCI_of_prime_pred {ℓ n : ℕ} [NeZero n] (hℓ : ℓ.Prime) (hnℓ : n = ℓ * (ℓ + 1))
    (hsq : Squarefree n) (hc : ¬ (ℓ + 1).Prime) (hn1 : (n - 1).Prime)
    (hlow : ∀ d, d ∣ ℓ + 1 → CyclicStep d) : IsBCI n := by
  have hℓ2 := hℓ.two_le
  have hℓm : ¬ ℓ ∣ ℓ + 1 := fun h => by
    have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right dvd_rfl).1 h)
    omega
  have h2 := blockStep_succ hℓ <| exists_two_primes
    (hsq.squarefree_of_dvd (hnℓ ▸ dvd_mul_left _ _)) (by omega) hc
  have hn : ¬ n.Prime := hnℓ ▸ Nat.not_prime_mul (by omega) (by omega)
  -- the step for the proper divisors of `n`
  have hstep : ∀ d, d ∣ n → d ≠ n → CyclicStep d := by
    intro d hd hdn
    by_cases hℓd : ℓ ∣ d
    · obtain ⟨e, rfl⟩ := hℓd
      rw [hnℓ] at hd hdn
      obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left hℓ.pos hd
      have ht1 : t ≠ 1 := by rintro rfl; exact hdn (by rw [ht, mul_one])
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht
      have he : e * 2 ≤ e * t := Nat.mul_le_mul_left e (by omega)
      exact cyclicStep_mul_of_lt hℓ (by omega)
    · exact hlow d ((((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓd).symm).dvd_of_dvd_mul_left
        (hnℓ ▸ hd))
  refine isBCI_of_aperiodic fun d _ hd A B e hA hB he => ?_
  by_cases hdn : d = n
  swap
  · rcases Nat.lt_or_ge 1 d with h1 | h1
    · refine affineEquiv_of_normalForm (normalForm_of_squarefree h1 (hsq.squarefree_of_dvd hd)
        fun d' hd' _ _ _ => dihedralStep_of_cyclicStep (hstep d' (hd'.trans hd) ?_)) hA hB he
      rintro rfl
      exact hdn (Nat.dvd_antisymm hd hd')
    · obtain rfl : d = 1 := le_antisymm h1 (Nat.pos_of_ne_zero (NeZero.ne d))
      exact isBCI_one A B he.nerveIso.1 he.nerveIso.2
  subst hdn
  obtain ⟨k, p, hpr, hmono, hcnt, ⟨φ⟩⟩ := exists_coordinates hsq
  have : ∀ i, Fact (p i).Prime := fun i => ⟨hpr i⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    have := hn1.two_le
    simp [cnt] at hcnt
    omega)
  -- the last prime is `ℓ`
  have hsucc := cnt_succ (p := p) ⟨k - 1, by omega⟩
  rw [show (⟨k - 1, by omega⟩ : Fin k).val + 1 = k from Nat.sub_add_cancel hk, hcnt] at hsucc
  have hlast : p ⟨k - 1, by omega⟩ = ℓ := by
    refine le_antisymm ?_ (le_of_dvd_cnt hpr hmono ⟨k - 1, by omega⟩ ℓ hℓ (by
      rw [show (⟨k - 1, by omega⟩ : Fin k).val + 1 = k from Nat.sub_add_cancel hk, hcnt, hnℓ]
      exact dvd_mul_right _ _))
    have h4 : p ⟨k - 1, by omega⟩ ∣ ℓ * (ℓ + 1) :=
      (Dvd.intro_left _ hsucc.symm).trans (dvd_of_eq hnℓ)
    rcases (Nat.Prime.dvd_mul (hpr _)).1 h4 with h5 | h5
    · exact Nat.le_of_dvd hℓ.pos h5
    · refine Nat.lt_succ_iff.1 (lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) h5) fun h6 => hc ?_)
      have h7 := hpr ⟨k - 1, by omega⟩
      rwa [h6] at h7
  exact affineEquiv_of_prime_pred hℓ (by omega) (by omega) hℓm h2 hnℓ hn1 hlow hk
    (coprimes_of_injective hmono.injective) (fun i _ => hpr i) (fun l _ => le_of_dvd_cnt hpr hmono l) hcnt hlast φ hA hB he

/-- **BCI for `2 q (2 q - 1)` notes** with no hypothesis, `q` an odd prime, `2 q - 1` and
`2 q (2 q - 1) - 1` prime. -/
theorem isBCI_two_mul_mul {q : ℕ} [NeZero ((2 * q - 1) * (2 * q))] (hq : q.Prime) (hq2 : 2 < q)
    (hℓ : (2 * q - 1).Prime) (hn1 : ((2 * q - 1) * (2 * q) - 1).Prime) :
    IsBCI ((2 * q - 1) * (2 * q)) := by
  have hs : 2 * q - 1 + 1 = 2 * q := by omega
  have c1 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 hq2.ne
  have c2 : Nat.Coprime (2 * q - 1) (2 * q) := by
    have := Nat.coprime_self_add_right (m := 2 * q - 1) (n := 1)
    rw [hs] at this
    exact this.2 (Nat.coprime_one_right _)
  refine isBCI_of_prime_pred hℓ (by rw [hs]) ((Nat.squarefree_mul c2).2
    ⟨hℓ.squarefree, (Nat.squarefree_mul c1).2 ⟨Nat.prime_two.squarefree, hq.squarefree⟩⟩)
    (by rw [hs]; exact Nat.not_prime_mul (by omega) (by omega)) hn1 fun d hd => ?_
  rw [hs, Nat.dvd_mul] at hd
  obtain ⟨a, b, ha, hb, rfl⟩ := hd
  rcases (Nat.dvd_prime hq).1 hb with rfl | rfl
  · rcases (Nat.dvd_prime Nat.prime_two).1 ha with rfl | rfl
    · exact cyclicStep_prime_pow Nat.prime_two 0
    · exact cyclicStep_prime_pow Nat.prime_two 1
  · rw [mul_comm]
    exact cyclicStep_mul_of_lt hq ((Nat.le_of_dvd two_pos ha).trans_lt hq2)

/-- 30 notes. -/
theorem isBCI_30 : IsBCI 30 :=
  isBCI_two_mul_mul (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- 182 notes. -/
theorem isBCI_182 : IsBCI 182 :=
  isBCI_two_mul_mul (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OrbitCover.Squarefree
