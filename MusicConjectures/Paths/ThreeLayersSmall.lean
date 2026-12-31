module

public import MusicConjectures.Paths.AnyLayers
public import MusicConjectures.Paths.ThreeChords
public import MusicConjectures.Paths.ThreeLayers1
public import MusicConjectures.Paths.ThreeLayers2
public import MusicConjectures.Paths.ThreeLayers3
public import MusicConjectures.Paths.ThreeLayers4
public import MusicConjectures.Paths.ThreeLayersPair
public import MusicConjectures.Paths.ThreeTours
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Eight neighbours, small layers in any finite commutative group

`ThreeLayers1.lean` to `ThreeLayers4.lean` settle cyclic layers of 7 to 18 places by certificates
that the kernel checks, and `ThreeLayersPair.lean` the layers that are not cyclic. The certificates
speak of the layer only, so they serve in any group.

* `LayerStages.settlesLayer_of_card_le`: they settle every finite commutative group with 18
  elements or fewer. Such a group is a product of note clocks: one, two, three or four. If two of
  their sizes have no common divisor, these two are one note clock. What remains are the six groups
  of `ThreeLayersPair.lean`, and the groups with fewer than six elements that are not their own
  opposite: there, nothing has to be shown.
* **`LayerStages.isHamiltonDecomposableInto_of_small_layers_three`**: a step `a`, and a set of six
  steps, none its own opposite, that generate a subgroup `H` with 18 elements or fewer, of index
  `m ≥ 2`. Together they generate the group. The multiples of `a` have an index of at most
  `3 m - 2`. Then there are four Hamilton cycles, unless parity stands in the way: `m` odd, and a
  subgroup of index 2 that holds `a` and none of the six.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-- The certificates together. -/
theorem settlesThree_le {N : ℕ} (h : 7 ≤ N) (h' : N ≤ 18) : SettlesThree N := by
  interval_cases N
  exacts [settlesThree_7, settlesThree_8, settlesThree_9, settlesThree_10, settlesThree_11,
    settlesThree_12, settlesThree_13, settlesThree_14, settlesThree_15, settlesThree_16,
    settlesThree_17, settlesThree_18]

/-- Six steps of a note clock are three numbers below its half, and their opposites. -/
theorem exists_three_steps {N : ℕ} (hN : 0 < N) {L : Finset (ZMod N)} (six : L.card = 6)
    (zero : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L) : ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ 2 * c < N ∧
      ∀ d, d ∈ L ↔ d ∈ ({(a : ZMod N), (b : ZMod N), (c : ZMod N)} : Set (ZMod N)) ∨
        -d ∈ ({(a : ZMod N), (b : ZMod N), (c : ZMod N)} : Set (ZMod N)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have cast : ∀ m n : ℤ, (m : ZMod N) = n ↔ (N : ℤ) ∣ m - n := fun m n => by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨a, b, c, ha, hab, hbc, hc, m1, m2, m3⟩ := ThreeChords.exists_steps (s := (1 : ZMod N))
    (h := N) (L := L) (by simpa using cast) (fun t => ⟨t.val, by simp⟩) hN six zero neg
  lift a to ℕ using ha.le
  lift b to ℕ using by omega
  lift c to ℕ using by omega
  simp only [zsmul_eq_mul, mul_one, Int.cast_natCast] at m1 m2 m3
  refine ⟨a, b, c, by omega, by omega, by omega, by omega, ?_⟩
  let I : Finset ℤ := {(a : ℤ), (b : ℤ), (c : ℤ), -(a : ℤ), -(b : ℤ), -(c : ℤ)}
  have mI : ∀ z, z ∈ I ↔ z = a ∨ z = b ∨ z = c ∨ z = -a ∨ z = -b ∨ z = -c := by simp [I]
  have cI : I.card = 6 := by
    simp only [I]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    simp
  have inj : Set.InjOn (Int.cast : ℤ → ZMod N) I := by
    intro y hy z hz e
    have h1 := (cast y z).1 e
    rw [Finset.mem_coe, mI] at hy hz
    have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  have eq : I.image (Int.cast : ℤ → ZMod N) = L := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injOn inj, cI, six])
    intro d hd
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hd
    rw [mI] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using m1
    · simpa using m2
    · simpa using m3
    · simpa using neg _ m1
    · simpa using neg _ m2
    · simpa using neg _ m3
  intro d
  rw [← eq, Finset.mem_image]
  simp only [mI, Set.mem_insert_iff, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
  constructor
  · rintro ⟨z, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro ((rfl | rfl | rfl) | rfl | rfl | rfl)
    exacts [⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩, ⟨-a, by simp⟩, ⟨-b, by simp⟩, ⟨-c, by simp⟩]

/-! ### Every group with few elements -/

/-- With fewer than six elements that are not their own opposite, there is nothing to show. -/
theorem settlesLayer_of_few {T : Type*} [AddCommGroup T] [Fintype T] [DecidableEq T]
    (h : (Finset.univ.filter fun t : T => t + t ≠ 0).card < 6) : SettlesLayer T := by
  intro s L x six _ own
  have : L.card ≤ (Finset.univ.filter fun t : T => t + t ≠ 0).card :=
    Finset.card_le_card fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ t, own t ht⟩
  omega

/-- Six steps that generate a note clock are three numbers below its half, without a common divisor
with it. -/
theorem exists_three_steps_of_closure {N : ℕ} [NeZero N] {L : Finset (ZMod N)} (six : L.card = 6)
    (neg : ∀ t ∈ L, -t ∈ L) (own : ∀ t ∈ L, t + t ≠ 0)
    (gen : AddSubgroup.closure (L : Set (ZMod N)) = ⊤) : 7 ≤ N ∧ ∃ p q r : ℕ, 0 < p ∧ p < q ∧
      q < r ∧ 2 * r < N ∧ Nat.gcd (Nat.gcd (Nat.gcd p q) r) N = 1 ∧
      circulantGraph (L : Set (ZMod N)) =
        circulantGraph {(p : ZMod N), (q : ZMod N), (r : ZMod N)} ∧
      ∀ d, d ∈ L ↔ d ∈ ({(p : ZMod N), (q : ZMod N), (r : ZMod N)} : Set (ZMod N)) ∨
        -d ∈ ({(p : ZMod N), (q : ZMod N), (r : ZMod N)} : Set (ZMod N)) := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have zero : 0 ∉ L := fun h => own 0 h (add_zero 0)
  have seven : 7 ≤ N := by
    have := Finset.card_lt_univ_of_notMem zero
    rw [ZMod.card] at this
    omega
  obtain ⟨p, q, r, hp, hpq, hqr, hr, steps⟩ := exists_three_steps hN six zero neg
  have graph : circulantGraph (L : Set (ZMod N)) =
      circulantGraph {(p : ZMod N), (q : ZMod N), (r : ZMod N)} := by
    ext v w
    simp only [circulantGraph, fromRel_adj, Finset.mem_coe, steps, neg_sub]
    tauto
  have clo : ∀ K : AddSubgroup (ZMod N), (p : ZMod N) ∈ K → (q : ZMod N) ∈ K → (r : ZMod N) ∈ K →
      K = ⊤ := by
    intro K k1 k2 k3
    rw [eq_top_iff, ← gen, AddSubgroup.closure_le]
    intro t ht
    have : ∀ u ∈ ({(p : ZMod N), (q : ZMod N), (r : ZMod N)} : Set (ZMod N)), u ∈ K := by
      rintro u (rfl | rfl | rfl) <;> assumption
    exact ((steps t).1 ht).elim (this t) fun h => neg_mem_iff.1 (this _ h)
  refine ⟨seven, p, q, r, hp, hpq, hqr, hr, ?_, graph, steps⟩
  -- the three steps generate the note clock
  obtain ⟨g, hge⟩ : ∃ g, g = Nat.gcd (Nat.gcd (Nat.gcd p q) r) N := ⟨_, rfl⟩
  rw [← hge]
  have d1 : g ∣ Nat.gcd (Nat.gcd p q) r := hge ▸ Nat.gcd_dvd_left _ _
  have d2 : g ∣ Nat.gcd p q := d1.trans (Nat.gcd_dvd_left _ _)
  have mem : ∀ {x : ℕ}, g ∣ x → (x : ZMod N) ∈ AddSubgroup.zmultiples (g : ZMod N) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by push_cast; simp [mul_comm]⟩
  have := clo (AddSubgroup.zmultiples (g : ZMod N)) (mem (d2.trans (Nat.gcd_dvd_left _ _)))
    (mem (d2.trans (Nat.gcd_dvd_right _ _))) (mem (d1.trans (Nat.gcd_dvd_right _ _)))
  have h1 := index_zmultiples_natCast (a := g) hN
  rw [this, AddSubgroup.index_top, Nat.gcd_eq_left (hge ▸ Nat.gcd_dvd_right _ _)] at h1
  exact h1.symm

/-- On a note clock, it is enough to look at three steps below its half. -/
theorem settlesShift_zmod {N : ℕ} (hN : 0 < N) {s : ZMod N}
    (h : 7 ≤ N → ∀ a b c x : ℕ, 2 ≤ x → 0 < a → a < b → b < c → 2 * c < N →
      Nat.gcd (Nat.gcd (Nat.gcd a b) c) N = 1 → Nat.gcd s.val N ≤ 3 * x - 2 →
      ¬ (Even N ∧ Odd a ∧ Odd b ∧ Odd c ∧ Even s.val ∧ Odd x) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (circulantGraph {(a : ZMod N), (b : ZMod N), (c : ZMod N)}) x ⊔
          steep (Equiv.addRight (s.val : ZMod N)) x) 4) : SettlesShift s := by
  have : NeZero N := ⟨hN.ne'⟩
  intro L x six neg own gen hx few par
  obtain ⟨seven, p, q, r, hp, hpq, hqr, hr, cop, graph, steps⟩ :=
    exists_three_steps_of_closure six neg own gen
  rw [graph, ← ZMod.natCast_zmod_val s]
  refine h seven p q r x hx hp hpq hqr hr cop
    (by rwa [← index_zmultiples_natCast hN, ZMod.natCast_zmod_val]) ?_
  -- the even notes are the subgroup of index 2
  rintro ⟨eN, op, oq, or, es, ox⟩
  have even : ∀ k : ℕ, (k : ZMod N) ∈ AddSubgroup.zmultiples ((2 : ℕ) : ZMod N) ↔ Even k := by
    intro k
    constructor
    · rintro ⟨i, hi⟩
      have h2 : ((i * 2 - k : ℤ) : ZMod N) = 0 := by
        push_cast
        rw [← hi]
        simp
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      obtain ⟨w, hw⟩ := h2
      obtain ⟨u, rfl⟩ := eN
      have : (k : ℤ) = 2 * (i - u * w) := by push_cast at hw; linarith
      rw [Nat.even_iff]
      omega
    · rintro ⟨i, rfl⟩
      exact ⟨i, by simp [mul_two]⟩
  obtain ⟨t, tL, tK⟩ := par ox (AddSubgroup.zmultiples ((2 : ℕ) : ZMod N))
    (by rw [index_zmultiples_natCast hN]; exact Nat.gcd_eq_left eN.two_dvd)
    (by rw [← ZMod.natCast_zmod_val s]; exact (even _).2 es)
  have out : ∀ u ∈ ({(p : ZMod N), (q : ZMod N), (r : ZMod N)} : Set (ZMod N)),
      u ∉ AddSubgroup.zmultiples ((2 : ℕ) : ZMod N) := by
    rintro u (rfl | rfl | rfl) <;> rw [even, Nat.not_even_iff_odd] <;> assumption
  exact ((steps t).1 tL).elim (fun h => out t h tK) fun h => out _ h (neg_mem tK)

/-- A note clock with 18 notes or fewer. -/
theorem settlesLayer_zmod {N : ℕ} (hN : 0 < N) (h : N ≤ 18) : SettlesLayer (ZMod N) := fun s =>
  settlesShift_zmod hN fun h7 a b c => settlesThree_le h7 h a b c s.val

/-- Two note clocks whose sizes have no common divisor are one. -/
theorem settlesLayer_coprime {a b : ℕ} (h : Nat.Coprime a b) (pos : 0 < a * b)
    (le : a * b ≤ 18) : SettlesLayer (ZMod a × ZMod b) :=
  (settlesLayer_zmod pos le).of_addEquiv (ZMod.chineseRemainder h).symm.toAddEquiv

theorem settlesLayer_two {a b : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (le : a * b ≤ 18) :
    SettlesLayer (ZMod a × ZMod b) := by
  have h4 : a ≤ 4 := by
    by_contra h
    have := Nat.mul_le_mul (show 5 ≤ a by omega) (show 5 ≤ b by omega)
    omega
  have h9 : b ≤ 9 := by
    have := Nat.mul_le_mul_right b h2
    omega
  interval_cases a <;> interval_cases b <;> first
    | exact absurd le (by decide)
    | exact settlesLayer_coprime (by decide) (by decide) (by decide)
    | exact settlesLayer_of_few (by decide)
    | exact settlesLayer_3_3
    | exact settlesLayer_2_6
    | exact settlesLayer_4_4
    | exact settlesLayer_2_8
    | exact settlesLayer_3_6

theorem settlesLayer_three {a b c : ℕ} (h2 : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (le : a * (b * c) ≤ 18) : SettlesLayer (ZMod a × ZMod b × ZMod c) := by
  have h1 := Nat.mul_le_mul_right (b * c) h2
  have h3 := Nat.mul_le_mul hab (Nat.mul_le_mul_left b (hab.trans hbc))
  have hb : b ≤ 3 := by
    by_contra h
    have := Nat.mul_le_mul (show 4 ≤ b by omega) (show 4 ≤ c by omega)
    omega
  have hc : c ≤ 4 := by
    have := Nat.mul_le_mul_right c (h2.trans hab)
    omega
  have ha : a ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | exact absurd le (by decide)
    | exact settlesLayer_2_2_4
    | exact settlesLayer_of_few (by decide)
    | exact settlesLayer_2_6.of_addEquiv (AddEquiv.prodCongr (AddEquiv.refl _)
        (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).symm.toAddEquiv)
    | exact settlesLayer_3_6.of_addEquiv ((AddEquiv.prodAssoc (M := ZMod 2) (N := ZMod 3)
        (P := ZMod 3)).symm.trans (AddEquiv.prodComm.trans (AddEquiv.prodCongr (AddEquiv.refl _)
          (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).symm.toAddEquiv)))

/-- **The certificates settle every finite commutative group with 18 elements or fewer.** -/
theorem settlesLayer_of_card_le {T : Type*} [AddCommGroup T] [Finite T] (h : Nat.card T ≤ 18) :
    SettlesLayer T := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' T
  -- a product of note clocks, in the order of their sizes
  obtain ⟨k, hk⟩ : ∃ k, k = Fintype.card ι := ⟨_, rfl⟩
  let σ₀ : ι ≃ Fin k := Fintype.equivFinOfCardEq hk.symm
  let σ : ι ≃ Fin k := σ₀.trans (Tuple.sort (n ∘ σ₀.symm)).symm
  let m : Fin k → ℕ := fun j => n (σ.symm j)
  have mono : Monotone m := Tuple.monotone_sort (n ∘ σ₀.symm)
  let e₂ : ((i : ι) → ZMod (n i)) ≃+ ((j : Fin k) → ZMod (m j)) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => ZMod (n i)) σ
      map_add' := fun _ _ => rfl }
  let f : T ≃+ ((j : Fin k) → ZMod (m j)) :=
    (e.trans (DirectSum.linearEquivFunOnFintype ℕ ι fun i => ZMod (n i)).toAddEquiv).trans e₂
  have two : ∀ j, 2 ≤ m j := fun j => hn _
  have card : ∏ j, m j ≤ 18 := by
    rw [Nat.card_congr f.toEquiv, Nat.card_pi] at h
    simpa only [Nat.card_zmod] using h
  refine SettlesLayer.of_addEquiv f ?_
  clear f e₂
  clear_value m
  have k4 : k ≤ 4 := by
    have h1 : 2 ^ k ≤ ∏ j, m j := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin k => 2) (g := m)
        fun j _ => two j
    by_contra lt
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 5 ≤ k by omega)
    omega
  -- a map to a product of the same size that loses nothing is one to one and onto
  have iso : ∀ {U : Type} [AddCommGroup U] [Finite U] (g : ((j : Fin k) → ZMod (m j)) →+ U),
      Function.Injective g → Nat.card U = ∏ j, m j → SettlesLayer U →
        SettlesLayer ((j : Fin k) → ZMod (m j)) := by
    intro U _ _ g inj hU done
    exact done.of_addEquiv (AddEquiv.ofBijective g
      (inj.bijective_of_nat_card_le (by rw [hU, Nat.card_pi]; simp only [Nat.card_zmod, le_refl])))
  have pos : ∀ j, NeZero (m j) := fun j => ⟨by have := two j; omega⟩
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · exact settlesLayer_of_few (by simp [Subsingleton.elim _ (0 : (j : Fin 0) → ZMod (m j))])
  · refine iso (Pi.evalAddMonoidHom _ 0) (fun u v h => ?_) (by simp)
      (settlesLayer_zmod (by have := two 0; omega) (by simpa using card))
    funext j
    rw [Subsingleton.elim j 0]
    exact h
  · rw [Fin.prod_univ_two] at card
    refine iso ((Pi.evalAddMonoidHom _ 0).prod (Pi.evalAddMonoidHom _ 1)) (fun u v h => ?_)
      (by simp [Fin.prod_univ_two])
      (settlesLayer_two (two 0) (mono (by decide)) card)
    funext j
    have h := Prod.ext_iff.1 h
    fin_cases j
    exacts [h.1, h.2]
  · rw [Fin.prod_univ_three, mul_assoc] at card
    refine iso ((Pi.evalAddMonoidHom _ 0).prod
      ((Pi.evalAddMonoidHom _ 1).prod (Pi.evalAddMonoidHom _ 2))) (fun u v h => ?_)
      (by simp [Fin.prod_univ_three, mul_assoc])
      (settlesLayer_three (two 0) (mono (by decide)) (mono (by decide)) card)
    funext j
    have h := Prod.ext_iff.1 h
    have h' := Prod.ext_iff.1 h.2
    fin_cases j
    exacts [h.1, h'.1, h'.2]
  · -- four of them: each has two elements
    rw [Fin.prod_univ_four] at card
    have m2 : ∀ j, m j = 2 := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (two 0) (two 1)) (two 2)
      have h2 := Nat.mul_le_mul_right (m 3) h1
      have h3 : m 3 = 2 := by have := two 3; omega
      have h4 : ∀ j, m j ≤ m 3 := fun j => mono (Fin.le_last j)
      intro j
      have := h4 j
      have := two j
      omega
    intro s L x six _ own
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
    refine absurd ?_ (own t ht)
    funext j
    change t j + t j = 0
    have : ((m j : ℕ) : ZMod (m j)) = ((2 : ℕ) : ZMod (m j)) := congrArg _ (m2 j)
    rw [ZMod.natCast_self, Nat.cast_ofNat] at this
    rw [← two_mul, ← this, zero_mul]

/-! ### Small layers -/

/-- **Eight neighbours, six of them in a subgroup** `H`, in any finite commutative group: `done` is
for the layers, one for each class of `H`, with the shift `s = m a`, where `m` is the index of `H`.
It makes as many tours as `a`. -/
theorem isHamiltonDecomposableInto_of_six_in_layers {A : Type*} [AddCommGroup A] [Finite A]
    {a : A} {L : Finset A} (six : L.card = 6) (own : ∀ x ∈ L, x + x ≠ 0) (neg : ∀ x ∈ L, -x ∈ L)
    {H : AddSubgroup A} (hH : AddSubgroup.closure (L : Set A) = H)
    (hg : AddSubgroup.closure (insert a (L : Set A)) = ⊤) (top : H.index ≠ 1)
    (done : ∀ (s : H) (L' : Finset H), (s : A) = H.index • a → (∀ t : H, t ∈ L' ↔ (t : A) ∈ L) →
      (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index → L'.card = 6 →
      (∀ t ∈ L', -t ∈ L') → (∀ t ∈ L', t + t ≠ 0) → AddSubgroup.closure (L' : Set H) = ⊤ →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto
        (flat (circulantGraph (L' : Set H)) H.index ⊔ steep (Equiv.addRight s) H.index) 4) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (L : Set A))) 4 := by
  classical
  have h0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have zero : 0 ∉ L := fun h => own 0 h (add_zero 0)
  have memH : ∀ x ∈ L, x ∈ H := fun x hx => hH ▸ AddSubgroup.subset_closure hx
  have join : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (memH t ht)⟩
  let s : H := ⟨H.index • a, H.nsmul_index_mem a⟩
  obtain ⟨ψ⟩ := exists_iso_of_subgroup_set (fun h => zero (Finset.mem_coe.1 h)) hH hg
    (by omega) s rfl
  refine (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff ψ).1 ?_
  have coe : {t : H | (t : A) ∈ (L : Set A)} = ((L.subtype (· ∈ H) : Finset H) : Set H) := by
    ext t; simp
  rw [coe]
  refine done s _ rfl (fun t => Finset.mem_subtype) (index_zmultiples_index_nsmul join s rfl)
    (by rw [Finset.card_subtype, Finset.filter_true_of_mem memH, six])
    (fun t ht => by simpa using neg _ (Finset.mem_subtype.1 ht))
    (fun t ht e => own _ (Finset.mem_subtype.1 ht) (congrArg Subtype.val e))
    (by rw [← coe]; exact closure_preimage hH)

/-- **Eight neighbours, layers that are settled**, in any finite commutative group: `done` is for
the shifts of `H` that make as many tours as `a`. -/
theorem isHamiltonDecomposableInto_of_settlesShift {A : Type*} [AddCommGroup A] [Finite A]
    {a : A} {L : Finset A} (six : L.card = 6) (own : ∀ x ∈ L, x + x ≠ 0) (neg : ∀ x ∈ L, -x ∈ L)
    {H : AddSubgroup A} (hH : AddSubgroup.closure (L : Set A) = H)
    (hg : AddSubgroup.closure (insert a (L : Set A)) = ⊤)
    (done : ∀ s : H, (AddSubgroup.zmultiples s).index = (AddSubgroup.zmultiples a).index →
      SettlesShift s)
    (top : H.index ≠ 1) (few : (AddSubgroup.zmultiples a).index ≤ 3 * H.index - 2)
    (par : Odd H.index → ∀ K : AddSubgroup A, K.index = 2 → a ∈ K → ∃ t ∈ L, t ∈ K) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (L : Set A))) 4 := by
  have memH : ∀ x ∈ L, x ∈ H := fun x hx => hH ▸ AddSubgroup.subset_closure hx
  have join : AddSubgroup.zmultiples a ⊔ H = ⊤ := by
    rw [eq_top_iff, ← hg, AddSubgroup.closure_le, Set.insert_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a), fun t ht =>
      AddSubgroup.mem_sup_right (memH t ht)⟩
  have h0 : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  refine isHamiltonDecomposableInto_of_six_in_layers six own neg hH hg top
    fun s L' hs hL' index six' neg' own' gen' => done s index L' H.index six' neg' own' gen'
      (by omega) (by rwa [index]) ?_
  -- a subgroup of index 2 of the layer, and the multiples of `a`
  intro ox K K2 sK
  let G : AddSubgroup A := K.map H.subtype ⊔ AddSubgroup.zmultiples a
  have aG : a ∈ G := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a)
  have meet : ∀ t : H, (t : A) ∈ G ↔ t ∈ K := by
    intro t
    refine ⟨fun ht => ?_, fun ht => AddSubgroup.mem_sup_left ⟨t, ht, rfl⟩⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨j, rfl⟩, h⟩ := AddSubgroup.mem_sup.1 ht
    have jH : j • a ∈ H := by
      have : j • a = (t : A) - (u : A) := eq_sub_of_add_eq' h
      rw [this]
      exact H.sub_mem t.2 u.2
    obtain ⟨l, rfl⟩ : (H.index : ℤ) ∣ j := by
      have h1 := addOrderOf_eq_card_of_zmultiples_eq_top (zmultiples_mk_eq_top join)
      change _ = H.index at h1
      rw [← h1, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul]
      exact (QuotientAddGroup.eq_zero_iff _).2 jH
    have h2 : u + l • s = t := Subtype.ext (by
      rw [← h]
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, hs]
      rw [mul_zsmul' a (H.index : ℤ) l, natCast_zsmul]
      rfl)
    exact h2 ▸ K.add_mem hu (K.zsmul_mem sK l)
  have G2 : G.index = 2 := by
    have h1 : G ⊔ H = ⊤ := by
      rw [eq_top_iff, ← join]
      exact sup_le_sup_right le_sup_right _
    have h2 : G.addSubgroupOf H = K := by
      ext t
      rw [AddSubgroup.mem_addSubgroupOf, meet]
    rw [← AddSubgroup.relIndex_top_right, ← h1, sup_comm, AddSubgroup.relIndex_sup_right]
    change (G.addSubgroupOf H).index = 2
    rw [h2, K2]
  obtain ⟨t, tL, tG⟩ := par ox G G2 aG
  exact ⟨⟨t, memH t tL⟩, (hL' _).2 tL, (meet _).1 tG⟩

/-- **Eight neighbours, small layers**, in any finite commutative group. -/
theorem isHamiltonDecomposableInto_of_small_layers_three {A : Type*} [AddCommGroup A] [Finite A]
    {a : A} {L : Finset A} (six : L.card = 6) (own : ∀ x ∈ L, x + x ≠ 0) (neg : ∀ x ∈ L, -x ∈ L)
    {H : AddSubgroup A} (hH : AddSubgroup.closure (L : Set A) = H)
    (hg : AddSubgroup.closure (insert a (L : Set A)) = ⊤) (hN : Nat.card H ≤ 18)
    (top : H.index ≠ 1) (few : (AddSubgroup.zmultiples a).index ≤ 3 * H.index - 2)
    (par : Odd H.index → ∀ K : AddSubgroup A, K.index = 2 → a ∈ K → ∃ t ∈ L, t ∈ K) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert a (L : Set A))) 4 :=
  isHamiltonDecomposableInto_of_settlesShift six own neg hH hg
    (fun s _ => settlesLayer_of_card_le hN s) top few par

/-- In a cyclic group, six steps without 0 that hold their opposites have none that is its own: at
most one element is, and it would leave five. -/
theorem add_self_ne_zero_of_cyclic {A : Type*} [AddCommGroup A] [Finite A] {L : Finset A}
    (six : L.card = 6) (zero : 0 ∉ L) (neg : ∀ x ∈ L, -x ∈ L) {H : AddSubgroup A}
    (memH : ∀ x ∈ L, x ∈ H) [IsAddCyclic H] : ∀ x ∈ L, x + x ≠ 0 := by
  classical
  intro x hx h
  -- the opposite moves every element of `L` but `x`
  have one : ∀ y ∈ L, y + y = 0 → y = x := by
    intro y hy hy2
    have : Fintype H := Fintype.ofFinite H
    have h2 := IsAddCyclic.card_nsmul_eq_zero_le (α := H) (n := 2) two_pos
    by_contra ne
    have x0 : x ≠ 0 := fun e => zero (e ▸ hx)
    have y0 : y ≠ 0 := fun e => zero (e ▸ hy)
    have h3 : ({0, ⟨x, memH x hx⟩, ⟨y, memH y hy⟩} : Finset H).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, fun e => x0 (congrArg Subtype.val e).symm,
        fun e => y0 (congrArg Subtype.val e).symm, fun e => ne (congrArg Subtype.val e).symm, rfl⟩
    have h4 : ({0, ⟨x, memH x hx⟩, ⟨y, memH y hy⟩} : Finset H) ⊆
        Finset.univ.filter fun a : H => 2 • a = 0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_filter.2 ⟨Finset.mem_univ z, Subtype.ext ?_⟩
      rcases hz with rfl | rfl | rfl <;> simp [two_nsmul, h, hy2]
    have := Finset.card_le_card h4
    have h5 : (Finset.univ.filter fun a : H => 2 • a = 0).card ≤ 2 := by
      convert h2
    omega
  have xx : -x = x := (eq_neg_of_add_eq_zero_left h).symm
  have h1 : ∑ _y ∈ L.erase x, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun y _ => -y) (fun _ _ => by decide) (fun y hy _ e => ?_)
      (fun y hy => ?_) fun y _ => neg_neg y
    · have hy := Finset.mem_erase.1 hy
      exact hy.1 (one y hy.2 (by nth_rw 1 [← e]; exact neg_add_cancel y))
    · have hy := Finset.mem_erase.1 hy
      exact Finset.mem_erase.2 ⟨fun e => hy.1 (by rw [← neg_neg y, e, xx]), neg y hy.2⟩
  rw [Finset.sum_const, Finset.card_erase_of_mem hx, six] at h1
  exact absurd h1 (by decide)

end LayerStages
