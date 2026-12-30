module

public import MusicConjectures.Paths.BundleParents

/-!
# Heights for the squares of a bundle, one after the other

A square is put at a place of a given class. The tour it is on has a label in `ZMod g`, and the
squares of one bundle are to have different labels. Some places are taken.

* `blocked`: the labels for which all places of the class are taken. If a class has three places or
  more with each label, five places taken block one label at most (`card_blocked_le_one`).
* `Pick.extend`: the squares are placed one after the other, as long as labels are left.
* `Pick.two`: the last two, when three labels are left and two are blocked for each, but not the
  same two.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m g : ℕ} [NeZero g] {L : A → ZMod g}
  {ν : Equiv.Perm A}

/-- The labels for which all places of the class `q` are in `F`. -/
noncomputable def blocked (L : A → ZMod g) (q : A ⧸ AddSubgroup.zmultiples s) (F : Finset A) :
    Finset (ZMod g) := by
  classical exact Finset.univ.filter fun l => ∀ a, cls s a = q → L a = l → a ∈ F

theorem mem_blocked {q : A ⧸ AddSubgroup.zmultiples s} {F : Finset A} {l : ZMod g} :
    l ∈ blocked L q F ↔ ∀ a, cls s a = q → L a = l → a ∈ F := by simp [blocked]

theorem exists_lift (H : Bundle s ν g L) (q : A ⧸ AddSubgroup.zmultiples s) (l : ZMod g) :
    ∃ a, cls s a = q ∧ L a = l := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨a + (l - L a).val • s, (cls_eq.2 ⟨((l - L a).val : ℤ),
    by rw [natCast_zsmul]⟩).symm, ?_⟩
  rw [H.add_nsmul]; simp

theorem blocked_subset [DecidableEq A] (H : Bundle s ν g L) (q : A ⧸ AddSubgroup.zmultiples s)
    (F : Finset A) : blocked L q F ⊆ F.image L := by
  intro l hl
  obtain ⟨a, h1, h2⟩ := exists_lift H q l
  exact Finset.mem_image.2 ⟨a, mem_blocked.1 hl a h1 h2, h2⟩

theorem card_blocked_le (H : Bundle s ν g L) (q : A ⧸ AddSubgroup.zmultiples s)
    (F : Finset A) : (blocked L q F).card ≤ F.card := by
  classical
  exact (Finset.card_le_card (blocked_subset H q F)).trans Finset.card_image_le

/-- Each label has three places or more: five places block one label at most. -/
theorem card_blocked_le_one (H : Bundle s ν g L) (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y)
    (h3 : 3 * g ≤ m) (q : A ⧸ AddSubgroup.zmultiples s) {F : Finset A} (hF : F.card ≤ 5) :
    (blocked L q F).card ≤ 1 := by
  classical
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  let I : A → Finset A := fun a => (Finset.range 3).image fun j => a + (j * g) • s
  have cI : ∀ a, (I a).card = 3 := fun a => by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj j' hj' h
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    have h1 : ((j * g : ℕ) - (j' * g : ℕ) : ℤ) • s = 0 := by
      rw [sub_smul, natCast_zsmul, natCast_zsmul, sub_eq_zero]
      exact add_left_cancel h
    rw [order] at h1
    have h2 : |((j * g : ℕ) - (j' * g : ℕ) : ℤ)| < m := by
      have a1 : j * g ≤ 2 * g := Nat.mul_le_mul_right g (by omega)
      have a2 : j' * g ≤ 2 * g := Nat.mul_le_mul_right g (by omega)
      rw [abs_lt]; omega
    have h4 := Int.eq_zero_of_abs_lt_dvd h1 h2
    exact Nat.eq_of_mul_eq_mul_right g0 (by omega)
  have lab : ∀ {a b}, b ∈ I a → L b = L a ∧ cls s b = cls s a := by
    intro a b hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨by rw [H.add_nsmul]; simp, (cls_eq.2 ⟨(j * g : ℕ), by rw [natCast_zsmul]⟩).symm⟩
  rw [Finset.card_le_one]
  intro l hl l' hl'
  by_contra ne
  obtain ⟨a, h1, h2⟩ := exists_lift H q l
  obtain ⟨a', h1', h2'⟩ := exists_lift H q l'
  have sub : I a ∪ I a' ⊆ F := Finset.union_subset
    (fun b hb => mem_blocked.1 hl b ((lab hb).2.trans h1) ((lab hb).1.trans h2))
    (fun b hb => mem_blocked.1 hl' b ((lab hb).2.trans h1') ((lab hb).1.trans h2'))
  have dis : Disjoint (I a) (I a') := Finset.disjoint_left.2 fun b hb hb' =>
    ne (by rw [← h2, ← h2', ← (lab hb).1, (lab hb').1])
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, cI, cI] at this
  omega

/-- The squares of the classes `E` are placed, on free places, with different labels. -/
structure Pick (L : A → ZMod g) (F : A ⧸ AddSubgroup.zmultiples s → Finset A)
    (E : Finset (A ⧸ AddSubgroup.zmultiples s)) (x : A ⧸ AddSubgroup.zmultiples s → A) : Prop where
  cls : ∀ q ∈ E, cls s (x q) = q
  free : ∀ q ∈ E, x q ∉ F q
  inj : Set.InjOn (fun q => L (x q)) E

variable {F F' : A ⧸ AddSubgroup.zmultiples s → Finset A}
  {E E' : Finset (A ⧸ AddSubgroup.zmultiples s)} {x : A ⧸ AddSubgroup.zmultiples s → A}

omit [NeZero g] in
theorem Pick.empty : Pick L F ∅ x := ⟨by simp, by simp, by simp⟩

omit [NeZero g] in
theorem Pick.change (h : Pick L F E x) (e : ∀ q ∈ E, F' q = F q) : Pick L F' E x :=
  ⟨h.cls, fun q hq => by rw [e q hq]; exact h.free q hq, h.inj⟩

variable [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]

omit [NeZero g] in
theorem Pick.add (h : Pick L F E x) {q : A ⧸ AddSubgroup.zmultiples s} (hq : q ∉ E) {a : A}
    (h1 : LiftedTours.cls s a = q) (h2 : a ∉ F q) (h3 : ∀ q' ∈ E, L (x q') ≠ L a) :
    Pick L F (insert q E) (Function.update x q a) := by
  have e : ∀ q' ∈ E, Function.update x q a q' = x q' := fun q' h' =>
    Function.update_of_ne (by rintro rfl; exact hq h') _ _
  refine ⟨fun q' h' => ?_, fun q' h' => ?_, fun q' h' q'' h'' hh => ?_⟩
  · rcases Finset.mem_insert.1 h' with rfl | h'
    · simpa using h1
    · rw [e q' h']; exact h.cls q' h'
  · rcases Finset.mem_insert.1 h' with rfl | h'
    · simpa using h2
    · rw [e q' h']; exact h.free q' h'
  · simp only at hh
    rw [Finset.mem_coe] at h' h''
    rcases Finset.mem_insert.1 h' with k | k <;> rcases Finset.mem_insert.1 h'' with k' | k'
    · rw [k, k']
    · rw [e q'' k', k, Function.update_self] at hh; exact absurd hh.symm (h3 _ k')
    · rw [e q' k, k', Function.update_self] at hh; exact absurd hh (h3 _ k)
    · rw [e q' k, e q'' k'] at hh; exact h.inj k k' hh

/-- **One after the other.** The classes `E'` get squares too, if the labels blocked for each are at
most `g` less the number of all squares. -/
theorem Pick.extend (h : Pick L F E x) (dis : Disjoint E E')
    (hb : ∀ q ∈ E', (blocked L q (F q)).card + E.card + E'.card ≤ g) :
    ∃ x', Pick L F (E ∪ E') x' ∧ ∀ q, q ∉ E' → x' q = x q := by
  classical
  induction E' using Finset.induction_on with
  | empty => exact ⟨x, by simpa using h, fun _ _ => rfl⟩
  | insert q E' hq ih =>
    rw [Finset.card_insert_of_notMem hq] at hb
    rw [Finset.disjoint_insert_right] at dis
    obtain ⟨x', h1, h2⟩ := ih dis.2 fun q' h' => by
      have := hb q' (Finset.mem_insert_of_mem h'); omega
    obtain ⟨l, hl⟩ : ∃ l, l ∉ blocked L q (F q) ∪ (E ∪ E').image fun q => L (x' q) := by
      by_contra hh
      push Not at hh
      have h3 := Finset.eq_univ_iff_forall.2 hh
      have h4 := Finset.card_union_le (blocked L q (F q)) ((E ∪ E').image fun q => L (x' q))
      have h5 : ((E ∪ E').image fun q => L (x' q)).card ≤ (E ∪ E').card := Finset.card_image_le
      have h6 := Finset.card_union_le E E'
      rw [h3, Finset.card_univ, ZMod.card] at h4
      have := hb q (Finset.mem_insert_self q E')
      omega
    rw [Finset.mem_union, not_or, mem_blocked] at hl
    obtain ⟨h3, h4⟩ := hl
    push Not at h3
    obtain ⟨a, a1, a2, a3⟩ := h3
    refine ⟨Function.update x' q a, ?_, fun q' h' => ?_⟩
    · rw [Finset.union_insert]
      refine h1.add (by simp [dis.1, hq]) a1 a3 fun q' h' e => h4 ?_
      exact Finset.mem_image.2 ⟨q', h', e.trans a2⟩
    · rw [Finset.mem_insert, not_or] at h'
      rw [Function.update_of_ne h'.1, h2 q' h'.2]

/-- **The last two.** Three labels are left. Two at most are blocked for each class, and not the
same two for both. -/
theorem Pick.two (h : Pick L F E x) {q q' : A ⧸ AddSubgroup.zmultiples s} (hq : q ∉ E)
    (hq' : q' ∉ E) (ne : q ≠ q') (card : E.card + 3 ≤ g) (b : (blocked L q (F q)).card ≤ 2)
    (b' : (blocked L q' (F q')).card ≤ 2)
    (hb : blocked L q (F q) = blocked L q' (F q') → (blocked L q (F q)).card ≤ 1) :
    ∃ x', Pick L F (insert q (insert q' E)) x' ∧ ∀ q'', q'' ≠ q → q'' ≠ q' → x' q'' = x q'' := by
  classical
  let R := Finset.univ \ E.image fun q => L (x q)
  have hR : 3 ≤ R.card := by
    have h1 : (E.image fun q => L (x q)).card ≤ E.card := Finset.card_image_le
    have h2 := Finset.le_card_sdiff (E.image fun q => L (x q)) (Finset.univ : Finset (ZMod g))
    rw [Finset.card_univ, ZMod.card] at h2
    exact le_trans (by omega) h2
  obtain ⟨l, hl, l', hl', ll⟩ : ∃ l ∈ R \ blocked L q (F q), ∃ l' ∈ R \ blocked L q' (F q'),
      l ≠ l' := by
    by_contra hh
    push Not at hh
    have k1 := Finset.le_card_sdiff (blocked L q (F q)) R
    have k2 := Finset.le_card_sdiff (blocked L q' (F q')) R
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < (R \ blocked L q (F q)).card by omega)
    obtain ⟨u', hu'⟩ := Finset.card_pos.1 (show 0 < (R \ blocked L q' (F q')).card by omega)
    have uR := (Finset.mem_sdiff.1 hu).1
    have c : 2 ≤ (R.erase u).card := by rw [Finset.card_erase_of_mem uR]; omega
    have e1 : R.erase u = blocked L q (F q) := Finset.eq_of_subset_of_card_le (fun v hv => by
      by_contra h1
      rw [Finset.mem_erase] at hv
      exact hv.1 ((hh v (Finset.mem_sdiff.2 ⟨hv.2, h1⟩) u' hu').trans (hh u hu u' hu').symm))
      (b.trans c)
    have e2 : R.erase u = blocked L q' (F q') := Finset.eq_of_subset_of_card_le (fun v hv => by
      by_contra h1
      rw [Finset.mem_erase] at hv
      exact hv.1 (hh u hu v (Finset.mem_sdiff.2 ⟨hv.2, h1⟩)).symm) (b'.trans c)
    have := hb (e1.symm.trans e2)
    rw [← e1] at this
    omega
  simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_blocked, Finset.mem_image,
    not_exists, not_and] at hl hl'
  obtain ⟨h1, h2⟩ := hl
  obtain ⟨h1', h2'⟩ := hl'
  push Not at h2 h2'
  obtain ⟨a, a1, a2, a3⟩ := h2
  obtain ⟨a', a1', a2', a3'⟩ := h2'
  have p1 := h.add hq' a1' a3' fun u hu e => h1' u hu (e.trans a2')
  refine ⟨_, p1.add (a := a) (by simp [ne, hq]) a1 a3 fun u hu e => ?_, fun u h3 h4 => ?_⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [Function.update_self, a2, a2'] at e; exact ll e.symm
    · rw [Function.update_of_ne (fun e => hq' (by rw [← e]; exact hu))] at e
      exact h1 u hu (e.trans a2)
  · rw [Function.update_of_ne h3, Function.update_of_ne h4]

/-! ### Three ways to fill a bundle -/

/-- Five places taken at most, and three places or more with each label. -/
theorem exists_pick_of_small (H : Bundle s ν g L) (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y)
    (h3 : 3 * g ≤ m) (card : E.card + 1 = g) (hF : ∀ q ∈ E, (F q).card ≤ 5) :
    ∃ x', Pick L F E x' ∧ ∀ q, q ∉ E → x' q = x q := by
  have := (Pick.empty (L := L) (F := F) (x := x)).extend (Finset.disjoint_empty_left E)
    fun q hq => by
      have := card_blocked_le_one H order h3 q (hF q hq)
      rw [Finset.card_empty]; omega
  rwa [Finset.empty_union] at this

/-- Two places taken at most, but for two classes with three, and only one for the class `z`. -/
theorem exists_pick_of_tight (H : Bundle s ν g L) (h5 : 5 ≤ g) (card : E.card + 1 = g)
    {Y : Finset (A ⧸ AddSubgroup.zmultiples s)} {z : A ⧸ AddSubgroup.zmultiples s} (hY : Y ⊆ E)
    (cY : Y.card ≤ 2) (hz : z ∈ E) (zY : z ∉ Y) (h1 : (F z).card ≤ 1)
    (h3 : ∀ q ∈ Y, (F q).card ≤ 3) (h2 : ∀ q ∈ E, q ∉ Y → (F q).card ≤ 2) :
    ∃ x', Pick L F E x' ∧ ∀ q, q ∉ E → x' q = x q := by
  have b := fun q => card_blocked_le H q (F q)
  obtain ⟨x₁, a1, b1⟩ := (Pick.empty (L := L) (F := F) (x := x)).extend
    (Finset.disjoint_empty_left Y) fun q hq => by
      have := b q; have := h3 q hq; rw [Finset.card_empty]; omega
  rw [Finset.empty_union] at a1
  let E₂ := (E \ Y).erase z
  have cE : (E \ Y).card + Y.card = E.card := Finset.card_sdiff_add_card_eq_card hY
  have zE : z ∈ E \ Y := Finset.mem_sdiff.2 ⟨hz, zY⟩
  have cE₂ : E₂.card + 1 = (E \ Y).card := Finset.card_erase_add_one zE
  obtain ⟨x₂, a2, b2⟩ := a1.extend (E' := E₂) (Finset.disjoint_left.2 fun q h h' =>
      (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase h')).2 h) fun q hq => by
    have h := Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hq)
    have := b q; have := h2 q h.1 h.2; omega
  have cU : (Y ∪ E₂).card ≤ Y.card + E₂.card := Finset.card_union_le _ _
  obtain ⟨x₃, a3, b3⟩ := a2.extend (E' := {z}) (by simp [E₂, zY]) fun q hq => by
    rw [Finset.mem_singleton] at hq
    subst hq
    have := b q; rw [Finset.card_singleton]; omega
  have e : Y ∪ E₂ ∪ {z} = E := by
    ext q
    simp only [E₂, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases h : q = z
    · subst h; simp [hz]
    · by_cases h' : q ∈ Y
      · simp [h', hY h']
      · simp [h, h']
  rw [e] at a3
  refine ⟨x₃, a3, fun q hq => ?_⟩
  rw [b3 q (by rintro h; exact hq (by rw [Finset.mem_singleton.1 h]; exact hz)),
    b2 q fun h => hq (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase h)).1, b1 q fun h => hq (hY h)]

/-- Four places taken at most, three for the class `v`, and two labels blocked for two classes, not
the same two. -/
theorem exists_pick_of_pair (H : Bundle s ν g L) (card : E.card + 1 = g)
    {v q q' : A ⧸ AddSubgroup.zmultiples s} (hv : v ∈ E) (hq : q ∈ E) (hq' : q' ∈ E)
    (n1 : v ≠ q) (n2 : v ≠ q') (n3 : q ≠ q') (h4 : ∀ q ∈ E, (F q).card ≤ 4)
    (h3 : (F v).card ≤ 3) (b : (blocked L q (F q)).card ≤ 2) (b' : (blocked L q' (F q')).card ≤ 2)
    (hb : blocked L q (F q) = blocked L q' (F q') → (blocked L q (F q)).card ≤ 1) :
    ∃ x', Pick L F E x' ∧ ∀ q, q ∉ E → x' q = x q := by
  have bl := fun q => card_blocked_le H q (F q)
  let E₁ := ((E.erase q).erase q').erase v
  have c1 : (E.erase q).card + 1 = E.card := Finset.card_erase_add_one hq
  have m2 : q' ∈ E.erase q := Finset.mem_erase.2 ⟨n3.symm, hq'⟩
  have c2 : ((E.erase q).erase q').card + 1 = (E.erase q).card := Finset.card_erase_add_one m2
  have m3 : v ∈ (E.erase q).erase q' := Finset.mem_erase.2 ⟨n2, Finset.mem_erase.2 ⟨n1, hv⟩⟩
  have c3 : E₁.card + 1 = ((E.erase q).erase q').card := Finset.card_erase_add_one m3
  have sub : ∀ {u}, u ∈ E₁ ↔ u ≠ v ∧ u ≠ q' ∧ u ≠ q ∧ u ∈ E := by simp [E₁]
  obtain ⟨x₁, a1, b1⟩ := (Pick.empty (L := L) (F := F) (x := x)).extend
    (Finset.disjoint_empty_left E₁) fun u hu => by
      have := bl u; have := h4 u (sub.1 hu).2.2.2; rw [Finset.card_empty]; omega
  rw [Finset.empty_union] at a1
  obtain ⟨x₂, a2, b2⟩ := a1.extend (E' := {v}) (by simp [E₁]) fun u hu => by
    rw [Finset.mem_singleton] at hu
    subst hu
    have := bl u; rw [Finset.card_singleton]; omega
  have cU : (E₁ ∪ {v}).card ≤ E₁.card + 1 := by simpa using Finset.card_union_le E₁ {v}
  obtain ⟨x₃, a3, b3⟩ := a2.two (q := q) (q' := q') (by simp [E₁, n1.symm]) (by simp [E₁, n2.symm])
    n3 (by omega) b b' hb
  have e : insert q (insert q' (E₁ ∪ {v})) = E := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, sub]
    by_cases k1 : u = q
    · simp [k1, hq]
    by_cases k2 : u = q'
    · simp [k2, hq']
    by_cases k3 : u = v
    · simp [k3, hv]
    · simp [k1, k2, k3]
  rw [e] at a3
  refine ⟨x₃, a3, fun u hu => ?_⟩
  have k : ∀ {w}, w ∈ E → u ≠ w := fun hw h => hu (h ▸ hw)
  rw [b3 u (k hq) (k hq'), b2 u (by simpa using k hv), b1 u fun h => hu (sub.1 h).2.2.2]

end LiftedTours
