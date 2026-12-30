module

public import MusicConjectures.Paths.BundleGrow

/-!
# Heights for three bundles, for a step of any order

`BundleHeights.lean` puts squares along a tree in three bundles, if the step `s` has odd order `m`.
Here `m` can be even. The bundle 0 is filled two squares at a time (`BundleGrow.lean`), so the
number of its squares must have the right parity: one less than its number of tours, or as many if
this is odd. The bundle 2 can have one square more, if its number of tours is odd.

* `card_blocked_mul`: `j` places or more with each label: a label is blocked only by `j` places.
* `Loose`: enough free places in one of the bundles 1 and 2, whatever the squares before.
* `Frame.exists_marks_two`: the first squares of the bundle 0 can be such that no label of the
  bundle 2 is blocked for a given class.
* **`Frame.exists_heights_any`**: heights for all squares.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m : ℕ}

section pick

variable {g : ℕ} [NeZero g] {L : A → ZMod g} {ν : Equiv.Perm A}

/-- Each label has `j` places or more. -/
theorem card_blocked_mul (H : Bundle s ν g L) (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) {j : ℕ}
    (hj : j * g ≤ m) (q : A ⧸ AddSubgroup.zmultiples s) (F : Finset A) :
    (blocked L q F).card * j ≤ F.card := by
  classical
  have g0 : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  choose a h1 h2 using exists_lift H q
  let I : ZMod g → Finset A := fun l => (Finset.range j).image fun i => a l + (i * g) • s
  have lab : ∀ {l b}, b ∈ I l → L b = l ∧ cls s b = q := by
    intro l b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨by rw [H.add_nsmul, h2]; simp,
      (cls_eq.2 ⟨(i * g : ℕ), by rw [natCast_zsmul]⟩).symm.trans (h1 l)⟩
  have cI : ∀ l, (I l).card = j := fun l => by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi i' hi' h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    have h3 : ((i * g : ℕ) - (i' * g : ℕ) : ℤ) • s = 0 := by
      rw [sub_smul, natCast_zsmul, natCast_zsmul, sub_eq_zero]
      exact add_left_cancel h
    rw [order] at h3
    have a1 : (i + 1) * g ≤ j * g := Nat.mul_le_mul_right g hi
    have a2 : (i' + 1) * g ≤ j * g := Nat.mul_le_mul_right g hi'
    rw [Nat.succ_mul] at a1 a2
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega)
    exact Nat.eq_of_mul_eq_mul_right g0 (by omega)
  have sub : (blocked L q F).biUnion I ⊆ F := fun b hb => by
    obtain ⟨l, hl, h⟩ := Finset.mem_biUnion.1 hb
    exact mem_blocked.1 hl b (lab h).2 (lab h).1
  have c := Finset.card_biUnion (s := blocked L q F) (t := I) fun l _ l' _ ne =>
    Finset.disjoint_left.2 fun b hb hb' => ne ((lab hb).1.symm.trans (lab hb').1)
  rw [Finset.sum_congr rfl fun l _ => cI l, Finset.sum_const, smul_eq_mul] at c
  rw [← c]
  exact Finset.card_le_card sub

/-- **Enough places.** Each label has `j` places. At most `c` places are taken in each class, and
at most `c'` in the class `w`. The number of classes is small enough for this. -/
def Loose (m g : ℕ) {Q : Type*} (E : Finset Q) (f : Q → ℕ) : Prop :=
  ∃ j c c' : ℕ, 0 < j ∧ j * g ≤ m ∧ (∀ q ∈ E, f q ≤ c) ∧ c / j + E.card ≤ g + 1 ∧
    c' / j + E.card ≤ g ∧ (E = ∅ ∨ ∃ w ∈ E, f w ≤ c')

variable [DecidableEq (A ⧸ AddSubgroup.zmultiples s)] {F : A ⧸ AddSubgroup.zmultiples s → Finset A}
  {E : Finset (A ⧸ AddSubgroup.zmultiples s)} {x : A ⧸ AddSubgroup.zmultiples s → A}

theorem exists_pick_of_loose (H : Bundle s ν g L) (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y)
    {f : A ⧸ AddSubgroup.zmultiples s → ℕ} (h : Loose m g E f) (hF : ∀ q, (F q).card ≤ f q) :
    ∃ x', Pick L F E x' ∧ ∀ q, q ∉ E → x' q = x q := by
  obtain ⟨j, c, c', j0, hj, h1, n1, n2, rfl | ⟨w, hw, h2⟩⟩ := h
  · exact ⟨x, .empty, fun _ _ => rfl⟩
  have b : ∀ q (k : ℕ), f q ≤ k → (blocked L q (F q)).card ≤ k / j := fun q k hk =>
    (Nat.le_div_iff_mul_le j0).2 ((card_blocked_mul H order hj q (F q)).trans ((hF q).trans hk))
  have cE := Finset.card_erase_add_one hw
  obtain ⟨x₁, a1, b1⟩ := (Pick.empty (L := L) (F := F) (x := x)).extend
    (Finset.disjoint_empty_left (E.erase w)) fun q hq => by
      have := b q c (h1 q (Finset.mem_of_mem_erase hq)); rw [Finset.card_empty]; omega
  rw [Finset.empty_union] at a1
  obtain ⟨x₂, a2, b2⟩ := a1.extend (E' := {w}) (by simp) fun q hq => by
    obtain rfl := Finset.mem_singleton.1 hq
    have := b q c' h2; rw [Finset.card_singleton]; omega
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hw] at a2
  exact ⟨x₂, a2, fun q hq => by
    rw [b2 q fun h => hq (Finset.mem_singleton.1 h ▸ hw),
      b1 q fun h => hq (Finset.mem_of_mem_erase h)]⟩

/-- Two labels blocked at most, one for the class `u` and none for `w`. -/
theorem exists_pick_of_two {w u : A ⧸ AddSubgroup.zmultiples s} (hw : w ∈ E) (hu : u ∈ E)
    (ne : w ≠ u) (card : E.card ≤ g) (b : ∀ q ∈ E, (blocked L q (F q)).card ≤ 2)
    (bu : (blocked L u (F u)).card ≤ 1) (bw : (blocked L w (F w)).card = 0) :
    ∃ x', Pick L F E x' ∧ ∀ q, q ∉ E → x' q = x q := by
  have hu' : u ∈ E.erase w := Finset.mem_erase.2 ⟨ne.symm, hu⟩
  have c1 := Finset.card_erase_add_one hw
  have c2 := Finset.card_erase_add_one hu'
  obtain ⟨x₁, a1, b1⟩ := (Pick.empty (L := L) (F := F) (x := x)).extend
    (Finset.disjoint_empty_left ((E.erase w).erase u)) fun q hq => by
      have := b q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
      rw [Finset.card_empty]; omega
  rw [Finset.empty_union] at a1
  obtain ⟨x₂, a2, b2⟩ := a1.extend (E' := {u}) (by simp) fun q hq => by
    obtain rfl := Finset.mem_singleton.1 hq
    rw [Finset.card_singleton]; omega
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hu'] at a2
  obtain ⟨x₃, a3, b3⟩ := a2.extend (E' := {w}) (by simp) fun q hq => by
    obtain rfl := Finset.mem_singleton.1 hq
    rw [Finset.card_singleton]; omega
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hw] at a3
  exact ⟨x₃, a3, fun q hq => by
    rw [b3 q fun h => hq (Finset.mem_singleton.1 h ▸ hw),
      b2 q fun h => hq (Finset.mem_singleton.1 h ▸ hu),
      b1 q fun h => hq (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))]⟩

end pick

section frame

variable {ν : Fin 3 → Equiv.Perm A} {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
  {o : A ⧸ AddSubgroup.zmultiples s} {col : A ⧸ AddSubgroup.zmultiples s → Fin 3}
  {up : A ⧸ AddSubgroup.zmultiples s → Bool} {ρ : A ⧸ AddSubgroup.zmultiples s → ℕ}

namespace Frame

variable (R : Frame s ν μ o col up ρ) [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
include R

/-- **The first squares of the bundle 0**, when each label of the bundle 2 has two places. The
squares that lead to `w` and to `v` have different labels for the bundle 2. -/
theorem exists_marks_two [Finite A] {g g' : ℕ} [NeZero g] [NeZero g'] {L : A → ZMod g}
    {L' : A → ZMod g'} (H : Bundle s (ν 0) g L) (H' : Bundle s (ν 2) g' L')
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (e : g = m) (e' : 2 * g' = m) (h4 : 4 ≤ m)
    {E : Finset (A ⧸ AddSubgroup.zmultiples s)} (card : E.card + 1 = g)
    {w v : A ⧸ AddSubgroup.zmultiples s} (n1 : w ≠ v)
    (one : ∀ p, p = w ∨ p = v → (E.filter fun q => par μ col up q = p).card ≤ 1) :
    ∃ x, Pick L (fun _ => ∅) E x ∧
      Disjoint (labels L' ν μ col up E x w) (labels L' ν μ col up E x v) := by
  classical
  let K := fun p => E.filter fun q => par μ col up q = p
  have mK : ∀ {p q}, q ∈ K p ↔ q ∈ E ∧ par μ col up q = p := by simp [K]
  have cw : (K w).card ≤ 1 := one w (by simp)
  have cv : (K v).card ≤ 1 := one v (by simp)
  have dK : Disjoint (K w) (K v) := Finset.disjoint_left.2 fun q h h' =>
    n1 ((mK.1 h).2.symm.trans (mK.1 h').2)
  have b0 : ∀ q, (blocked L q ∅).card = 0 := fun q => by
    have := card_blocked_le H q ∅
    simpa using this
  obtain ⟨x₁, a1, -⟩ := (Pick.empty (L := L) (F := fun _ => ∅)
    (x := fun _ : A ⧸ AddSubgroup.zmultiples s => (0 : A))).extend
    (Finset.disjoint_empty_left (K w)) fun q _ => by rw [b0, Finset.card_empty]; omega
  rw [Finset.empty_union] at a1
  let W := labels L' ν μ col up E x₁ w
  have cW : W.card ≤ 1 := Finset.card_image_le.trans cw
  let F : A ⧸ AddSubgroup.zmultiples s → Finset A := fun q => if par μ col up q = v then
    (Set.toFinite {a : A | LiftedTours.cls s a = q ∧ L' (step ν col up q a) ∈ W}).toFinset else ∅
  have mF : ∀ {q a}, par μ col up q = v → (a ∈ F q ↔ LiftedTours.cls s a = q ∧
      L' (step ν col up q a) ∈ W) := fun {q a} h => by simp [F, h]
  have bF : ∀ q ∈ K v, (blocked L q (F q)).card ≤ 2 := fun q hq => by
    have hq := (mK.1 hq).2
    refine (card_blocked_le H q (F q)).trans ?_
    rcases (F q).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · rw [h0]; simp
    refine (Finset.card_le_card (t := {a, a + (g' : ℤ) • s}) fun b hb => ?_).trans
      Finset.card_le_two
    obtain ⟨a1, a2⟩ := (mF hq).1 ha
    obtain ⟨b1, b2⟩ := (mF hq).1 hb
    obtain ⟨z, rfl⟩ := cls_eq.1 (a1.trans b1.symm)
    have k := Finset.card_le_one.1 cW _ a2 _ b2
    rw [R.step_zsmul, H'.add_zsmul] at k
    have k1 := left_eq_add.1 k
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at k1
    obtain ⟨y, rfl⟩ := k1
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Int.even_or_odd' y with ⟨i, rfl | rfl⟩
    · left
      rw [(order _).2 ⟨i, by rw [← e']; push_cast; ring⟩, add_zero]
    · right
      rw [show (g' : ℤ) * (2 * i + 1) = (m : ℤ) * i + g' by rw [← e']; push_cast; ring, add_smul,
        (order _).2 ⟨i, rfl⟩, zero_add]
  have a1' : Pick L F (K w) x₁ := a1.change fun q hq => by
    have : par μ col up q ≠ v := fun h => Finset.disjoint_left.1 dK hq (mK.2 ⟨(mK.1 hq).1, h⟩)
    simp [F, this]
  obtain ⟨x₂, a2, b2⟩ := a1'.extend dK fun q hq => by have := bF q hq; omega
  have sub : K w ∪ K v ⊆ E :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cD := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨x₃, a3, b3⟩ := a2.extend (E' := E \ (K w ∪ K v)) Finset.disjoint_sdiff fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
    have : par μ col up q ≠ v := fun h => h2 (Finset.mem_union_right _ (mK.2 ⟨h1, h⟩))
    rw [show F q = ∅ by simp [F, this], b0]; omega
  rw [Finset.union_sdiff_of_subset sub] at a3
  have o1 : ∀ q ∈ K w, x₃ q = x₁ q := fun q hq =>
    (b3 q fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_union_left _ hq)).trans
      (b2 q (Finset.disjoint_left.1 dK hq))
  refine ⟨x₃, ⟨a3.cls, by simp, a3.inj⟩, Finset.disjoint_left.2 fun l hl hl' => ?_⟩
  have ew : labels L' ν μ col up E x₃ w = W := Finset.image_congr fun q hq => by rw [o1 q hq]
  rw [ew] at hl
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hl'
  have hq' : q ∈ K v := hq
  have hE := (mK.1 hq').1
  exact a3.free q hE ((mF (mK.1 hq').2).2 ⟨a3.cls q hE, hl⟩)

omit R in
/-- The first squares of the bundle 0, among them those of `M`. -/
theorem exists_first [Finite A] (round : Round (μ 0)) {E M : Finset (A ⧸ AddSubgroup.zmultiples s)}
    (hM : M ⊆ E) (inj : Set.InjOn (base μ col up id) (E : Set (A ⧸ AddSubgroup.zmultiples s)))
    {t : ℕ} (t1 : 1 ≤ t) (ht : t ≤ E.card) (ev : Even (E.card + t)) (cM : 2 * M.card ≤ t + 1) :
    ∃ E', M ⊆ E' ∧ E' ⊆ E ∧ E'.card = t ∧
      GrownAlong (μ 0) (E'.image (base μ col up id)) (E.image (base μ col up id)) := by
  have cE : (E.image (base μ col up id)).card = E.card := Finset.card_image_of_injOn inj
  obtain ⟨S, s1, s2, s3⟩ := round.exists_grown
    (Finset.image_subset_image (f := base μ col up id) hM) t1 (by rwa [cE]) (by rwa [cE])
    ((Nat.mul_le_mul_left 2 Finset.card_image_le).trans cM)
  have im : (E.filter fun q => base μ col up id q ∈ S).image (base μ col up id) = S := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨q, h, e⟩ => e ▸ h.2, fun hk => ?_⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (s3.sub hk)
    exact ⟨q, ⟨hq, hk⟩, rfl⟩
  refine ⟨E.filter fun q => base μ col up id q ∈ S, fun q hq => ?_, Finset.filter_subset _ _, ?_,
    by rwa [im]⟩
  · exact Finset.mem_filter.2 ⟨hM hq, s1 (Finset.mem_image_of_mem _ hq)⟩
  · rw [← s2, ← im, Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.2
      (Finset.filter_subset _ _))), im]

/-- **No label is blocked** for the class `w` of the bundle 2, if the two squares of the bundle 0
that lead to `w` and to its parent have different labels. -/
theorem blocked_of_disjoint [Finite A] [DecidableEq A] {g : ℕ} [NeZero g] {L : A → ZMod g}
    (H : Bundle s (ν 2) g L) (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hg : 2 * g = m)
    {E E' : Finset (A ⧸ AddSubgroup.zmultiples s)} {x : A ⧸ AddSubgroup.zmultiples s → A}
    (h : ∀ q ∈ E ∪ E', LiftedTours.cls s (x q) = q) {w : A ⧸ AddSubgroup.zmultiples s}
    (hw : col w = 2)
    (h1 : ∀ p, p = w ∨ p = par μ col up w → (∀ q ∈ E ∪ E', q ≠ p) ∧
      (∀ q ∈ E', par μ col up q ≠ p) ∧ (E.filter fun q => par μ col up q = p).card ≤ 1)
    (dis : Disjoint (labels L ν μ col up E x w) (labels L ν μ col up E x (par μ col up w))) :
    (blocked L w (nearby ν μ col up (taken ν col up x (E ∪ E')) w)).card = 0 := by
  have g0 := NeZero.pos g
  set T := taken ν col up x (E ∪ E') with hT
  have small : ∀ p, p = w ∨ p = par μ col up w →
      (T.filter fun a => LiftedTours.cls s a = p).card ≤ 1 := fun p hp => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    refine (Finset.card_le_card (taken_filter R h p)).trans ?_
    rw [Finset.filter_eq_empty_iff.2 fun {q} hq => a1 q hq, Finset.image_empty,
      Finset.empty_union]
    refine Finset.card_image_le.trans ((Finset.card_le_card fun q hq => ?_).trans a3)
    obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2 ⟨(Finset.mem_union.1 q1).resolve_right fun h => a2 q h q2, q2⟩
  have lab : ∀ p, p = w ∨ p = par μ col up w → ∀ a ∈ T.filter fun a => LiftedTours.cls s a = p,
      L a ∈ labels L ν μ col up E x p := fun p hp a ha =>
    label_mem R h (h1 p hp).1 (h1 p hp).2.1 ha
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨a, a1, a2⟩ := exists_lift H w l
  have b1 := mem_blocked.1 hl a a1 a2
  have b2 := mem_blocked.1 hl (a + g • s)
    ((cls_eq.2 ⟨g, by rw [natCast_zsmul]⟩).symm.trans a1) (by rw [H.add_nsmul, a2]; simp)
  have ne : a ≠ a + g • s := fun e => by
    have h2 : ((g : ℤ)) • s = 0 := by rw [natCast_zsmul]; exact left_eq_add.1 e
    have := Int.le_of_dvd (by omega) ((order _).1 h2)
    omega
  rw [nearby, Finset.mem_union] at b1 b2
  have second : ∀ {b}, b ∈ (T.filter fun a => LiftedTours.cls s a = par μ col up w).image
      (step ν col (fun q => !up q) w) → L b ∈ labels L ν μ col up E x (par μ col up w) := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    rw [label_back H hw]
    exact lab _ (Or.inr rfl) c hc
  have eL : L (a + g • s) = L a := by rw [H.add_nsmul]; simp
  rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
  · exact ne (Finset.card_le_one.1 (small w (Or.inl rfl)) _ b1 _ b2)
  · exact Finset.disjoint_left.1 dis (lab w (Or.inl rfl) a b1) (eL ▸ second b2)
  · exact Finset.disjoint_left.1 dis (eL ▸ lab w (Or.inl rfl) _ b2) (second b1)
  · exact ne (Finset.card_le_one.1 (Finset.card_image_le.trans (small _ (Or.inr rfl))) _ b1 _ b2)

/-- **Heights for all squares**, for a step of any order `m ≥ 3`. The number of squares of the
bundle 0 has the right parity. For the bundle 2 there are three cases: enough free places; as many
tours as heights, as for the bundle 0; half as many, with a square on each tour. -/
theorem exists_heights_any [Finite A] [DecidableEq A] {g : Fin 3 → ℕ} [∀ r, NeZero (g r)]
    {L : ∀ r, A → ZMod (g r)} (H : ∀ r, Bundle s (ν r) (g r) (L r))
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (hm : 3 ≤ m) (round : Round (μ 0))
    (move : ∀ k, μ 0 k ≠ k) {E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)}
    (hE : ∀ r q, q ∈ E r ↔ q ≠ o ∧ col q = r)
    (c0 : (2 ≤ g 0 ∧ g 0 ≤ (E 0).card + 1 ∧ Odd ((E 0).card + g 0)) ∨
      (Odd (g 0) ∧ g 0 ≤ (E 0).card ∧ Even ((E 0).card + g 0)))
    (c1 : (E 1).card + 1 = g 1) (c2 : (E 2).card + 1 = g 2 ∨ (E 2).card = g 2 ∧ Odd (g 2))
    (h1 : Loose m (g 1) (E 1) (load μ col up (E 0)) ∨
      5 ≤ g 1 ∧ ∃ Y z, Y ⊆ E 1 ∧ Y.card ≤ 2 ∧ z ∈ E 1 ∧ z ∉ Y ∧ load μ col up (E 0) z ≤ 1 ∧
        (∀ q ∈ Y, load μ col up (E 0) q ≤ 3) ∧ ∀ q ∈ E 1, q ∉ Y → load μ col up (E 0) q ≤ 2)
    (h2 : Loose m (g 2) (E 2) (load μ col up (E 0 ∪ E 1)) ∨
      (8 ≤ m ∧ g 0 = m ∧ Odd ((E 0).card + g 0)) ∧
        ((g 2 = m ∧ (E 2).card + 1 = g 2 ∧ (∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 4) ∧
          ∃ v w u, v ∈ E 2 ∧ w ∈ E 2 ∧ u ∈ E 2 ∧ v ≠ w ∧ v ≠ u ∧ w ≠ u ∧ u ≠ par μ col up w ∧
            load μ col up (E 0 ∪ E 1) v ≤ 3 ∧
            ∀ p, p = w ∨ p = par μ col up w ∨ p = u ∨ p = par μ col up u → p ∈ E 2 ∧
              (∀ q ∈ E 1, par μ col up q ≠ p) ∧
              ((E 0).filter fun q => par μ col up q = p).card ≤ 1) ∨
        (2 * g 2 = m ∧ (∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 5) ∧
          ∃ w u, w ∈ E 2 ∧ u ∈ E 2 ∧ w ≠ u ∧ load μ col up (E 0 ∪ E 1) u ≤ 3 ∧
            ∀ p, p = w ∨ p = par μ col up w → p ∈ E 2 ∧ (∀ q ∈ E 1, par μ col up q ≠ p) ∧
              ((E 0).filter fun q => par μ col up q = p).card ≤ 1))) :
    ∃ x : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, LiftedTours.cls s (x q) = q) ∧
      (∀ q q', q ≠ o → q' ≠ o → q ≠ q' → x q ≠ step ν col up q' (x q') ∧
        step ν col up q (x q) ≠ step ν col up q' (x q')) ∧
      ∀ r, One (ν r) (sw s ((E r).image (base ν col up x))) := by
  have s0 : s ≠ 0 := by
    rintro rfl
    have := Int.le_of_dvd one_pos ((order 1).1 (by simp))
    omega
  have s2 : s + s ≠ 0 := fun h => by
    have := Int.le_of_dvd (by omega) ((order 2).1 (by rw [two_smul, h]))
    omega
  have dE : ∀ {r r'}, r ≠ r' → Disjoint (E r) (E r') := fun {r r'} h =>
    Finset.disjoint_left.2 fun q h1 h2 => h (((hE _ _).1 h1).2.symm.trans ((hE _ _).1 h2).2)
  have inj : Set.InjOn (base μ col up id) (E 0 : Set (A ⧸ AddSubgroup.zmultiples s)) :=
    fun q hq q' hq' e => R.single ((hE 0 q).1 hq).1 ((hE 0 q').1 hq').1
      (((hE 0 q).1 hq).2.trans ((hE 0 q').1 hq').2.symm) e
  -- the bundle 1, when the bundle 0 is done
  have first : ∀ x₀, Good s ν col up 0 (E 0) x₀ →
      ∃ x₁, Pick (L 1) (nearby ν μ col up (taken ν col up x₀ (E 0))) (E 1) x₁ ∧
        ∀ q, q ∉ E 1 → x₁ q = x₀ q := by
    intro x₀ G0
    have cn : ∀ q, (nearby ν μ col up (taken ν col up x₀ (E 0)) q).card ≤ load μ col up (E 0) q :=
      card_nearby_le R G0.cls
    rcases h1 with k | ⟨k0, Y, z, k1, k2, k3, k4, k5, k6, k7⟩
    · exact exists_pick_of_loose (H 1) order k cn
    · exact exists_pick_of_tight (H 1) k0 c1 k1 k2 k3 k4 ((cn z).trans k5)
        (fun q hq => (cn q).trans (k6 q hq)) fun q hq hq' => (cn q).trans (k7 q hq hq')
  -- the bundle 0, from its first squares
  have fill : ∀ {E' x}, E' ⊆ E 0 → Pick (L 0) (fun _ => ∅) E' x →
      (E'.card + 1 = g 0 ∨ E'.card = g 0 ∧ Odd (g 0)) →
      GrownAlong (μ 0) (E'.image (base μ col up id)) ((E 0).image (base μ col up id)) →
      ∃ x₀, Good s ν col up 0 (E 0) x₀ ∧ ∀ q ∈ E', x₀ q = x q := fun sub a c gr =>
    R.good_of_grown move s0 s2 sub (fun q hq => (hE 0 q).1 hq)
      (R.good_of_pick s0 (H 0) (fun q hq => (hE 0 q).1 (sub hq)) c a) gr
  rcases h2 with k | ⟨⟨m8, g0, od⟩, k⟩
  · obtain ⟨t, t1, ht, ev, ct⟩ : ∃ t, 1 ≤ t ∧ t ≤ (E 0).card ∧ Even ((E 0).card + t) ∧
        (t + 1 = g 0 ∨ t = g 0 ∧ Odd (g 0)) := by
      rcases c0 with ⟨a1, a2, i, a3⟩ | ⟨a1, a2, a3⟩
      · exact ⟨g 0 - 1, by omega, by omega, ⟨i, by omega⟩, Or.inl (by omega)⟩
      · exact ⟨g 0, a1.pos, a2, a3, Or.inr ⟨rfl, a1⟩⟩
    obtain ⟨E', -, s1, c', gr⟩ := exists_first round (Finset.empty_subset (E 0)) inj t1 ht ev
      (by simp)
    obtain ⟨x, a, -⟩ := (Pick.empty (L := L 0) (F := fun _ => ∅)
      (x := fun _ : A ⧸ AddSubgroup.zmultiples s => (0 : A))).extend
      (Finset.disjoint_empty_left E') fun q _ => by
        have := card_blocked_le (H 0) q ∅
        rw [Finset.card_empty] at this ⊢; omega
    rw [Finset.empty_union] at a
    obtain ⟨x₀, G0, -⟩ := fill s1 a (by rwa [c']) gr
    exact R.exists_of_good H s0 hE (Or.inl c1) c2 G0 (first x₀ G0) fun x₁ _ cl =>
      exists_pick_of_loose (H 2) order k (card_nearby_le R cl)
  have e0 : m ≤ (E 0).card + 1 := by
    rcases c0 with c0 | c0
    · omega
    · exact absurd c0.2.2 (Nat.not_even_iff_odd.2 od)
  have ev : Even ((E 0).card + (m - 1)) := by
    obtain ⟨i, hi⟩ := od
    exact ⟨i, by omega⟩
  -- the squares that lead to a few given classes come first
  have marks : ∀ Z : Finset (A ⧸ AddSubgroup.zmultiples s), Z.card ≤ 4 →
      (∀ p ∈ Z, ((E 0).filter fun q => par μ col up q = p).card ≤ 1) →
      ∃ E', E' ⊆ E 0 ∧ E'.card + 1 = g 0 ∧ (∀ q ∈ E 0, par μ col up q ∈ Z → q ∈ E') ∧
        GrownAlong (μ 0) (E'.image (base μ col up id)) ((E 0).image (base μ col up id)) := by
    intro Z cZ hZ
    let M := (E 0).filter fun q => par μ col up q ∈ Z
    have cM : M.card ≤ 4 := by
      have sub : M ⊆ Z.biUnion fun p => (E 0).filter fun q => par μ col up q = p := fun q hq => by
        obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
        exact Finset.mem_biUnion.2 ⟨_, q2, Finset.mem_filter.2 ⟨q1, rfl⟩⟩
      have := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul Z _ 1 hZ)
      omega
    obtain ⟨E', s1, s2, c', gr⟩ := exists_first (M := M) round (Finset.filter_subset _ _) inj
      (show 1 ≤ m - 1 by omega) (by omega) ev (by omega)
    exact ⟨E', s2, by omega, fun q hq h => s1 (Finset.mem_filter.2 ⟨hq, h⟩), gr⟩
  -- so the labels of the first squares are those of all
  have lab : ∀ {E' p x}, E' ⊆ E 0 → (∀ q ∈ E 0, par μ col up q = p → q ∈ E') →
      labels (L 2) ν μ col up E' x p = labels (L 2) ν μ col up (E 0) x p := by
    intro E' p x sub h
    have : (E'.filter fun q => par μ col up q = p) = (E 0).filter fun q => par μ col up q = p := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun h' => ⟨sub h'.1, h'.2⟩, fun h' => ⟨h q h'.1 h'.2, h'.2⟩⟩
    rw [labels, labels, this]
  rcases k with ⟨g2, c2', k4, v, w, u, hv, hw, hu, n1, n2, n3, n4, k3, hp⟩ |
    ⟨g2, k5, w, u, hw, hu, ne, k3, hp⟩
  · have nu : u ≠ par μ col up u := fun h => by
      have := R.dec u ((hE _ _).1 hu).1
      rw [← h] at this; omega
    obtain ⟨E', s1, c', mE, gr⟩ := marks {w, par μ col up w, u, par μ col up u}
      Finset.card_le_four fun p h => (hp p (by simpa using h)).2.2
    have mE' : ∀ q ∈ E 0, (par μ col up q = w ∨ par μ col up q = par μ col up w ∨
        par μ col up q = u ∨ par μ col up q = par μ col up u) → q ∈ E' := fun q hq h =>
      mE q hq (by simpa using h)
    obtain ⟨x, E'', s2, c'', a, -, pr⟩ := R.exists_marks (H 0) (H 2) order g0 g2 (by omega)
      (E := E') (by omega) (v := w) (w := par μ col up w) (u := u) (t := par μ col up u)
      n3.symm n4 nu fun p h => (Finset.card_le_card (Finset.filter_subset_filter _ s1)).trans
        (hp p h).2.2
    obtain rfl := Finset.eq_of_subset_of_card_le s2 (by omega)
    obtain ⟨x₀, G0, b0⟩ := fill s1 a (Or.inl c') gr
    refine R.exists_of_good H s0 hE (Or.inl c1) c2 G0 (first x₀ G0) fun x₁ e01 cl => ?_
    refine R.exists_pick_marked (H 2) hE c2' hv hw hu n1 n2 n3 k4 k3 hp cl
      (x := x) (fun q hq h => by rw [e01 q hq, b0 q (mE' q hq h)]) ?_
    rwa [lab s1 fun q hq h => mE' q hq (by simp [h]), lab s1 fun q hq h => mE' q hq (by simp [h]),
      lab s1 fun q hq h => mE' q hq (by simp [h]), lab s1 fun q hq h => mE' q hq (by simp [h])]
      at pr
  · have nw : w ≠ par μ col up w := fun h => by
      have := R.dec w ((hE _ _).1 hw).1
      rw [← h] at this; omega
    obtain ⟨E', s1, c', mE, gr⟩ := marks {w, par μ col up w}
      (Finset.card_le_two.trans (by omega)) fun p h => (hp p (by simpa using h)).2.2
    have mE' : ∀ q ∈ E 0, (par μ col up q = w ∨ par μ col up q = par μ col up w) → q ∈ E' :=
      fun q hq h => mE q hq (by simpa using h)
    obtain ⟨x, a, pr⟩ := R.exists_marks_two (H 0) (H 2) order g0 g2 (by omega) c' nw
      fun p h => (Finset.card_le_card (Finset.filter_subset_filter _ s1)).trans (hp p h).2.2
    obtain ⟨x₀, G0, b0⟩ := fill s1 a (Or.inl c') gr
    refine R.exists_of_good H s0 hE (Or.inl c1) c2 G0 (first x₀ G0) fun x₁ e01 cl => ?_
    have no : ∀ p, p ∈ E 2 → ∀ q' ∈ E 0 ∪ E 1, q' ≠ p := by
      rintro p hp' q' hq' rfl
      rcases Finset.mem_union.1 hq' with k | k
      · exact Finset.disjoint_left.1 (dE (by decide)) k hp'
      · exact Finset.disjoint_left.1 (dE (by decide)) k hp'
    have el : ∀ p, p = w ∨ p = par μ col up w →
        labels (L 2) ν μ col up (E 0) x₁ p = labels (L 2) ν μ col up E' x p := fun p h => by
      rw [lab s1 fun q hq h' => mE' q hq (by rw [h']; exact h)]
      refine Finset.image_congr fun q hq => ?_
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
      rw [e01 q q1, b0 q (mE' q q1 (by rw [q2]; exact h))]
    have two : ∀ q (k : ℕ), load μ col up (E 0 ∪ E 1) q ≤ k →
        (blocked (L 2) q (nearby ν μ col up (taken ν col up x₁ (E 0 ∪ E 1)) q)).card * 2 ≤ k :=
      fun q k hk => (card_blocked_mul (H 2) order (by omega) q _).trans
        ((card_nearby_le R cl q).trans hk)
    refine exists_pick_of_two hw hu ne (by omega) (fun q hq => ?_) ?_
      (R.blocked_of_disjoint (H 2) order g2 cl ((hE _ _).1 hw).2
        (fun p h => ⟨no p (hp p h).1, (hp p h).2⟩) ?_)
    · have := two q 5 (k5 q hq); omega
    · have := two u 3 k3; omega
    · rw [el _ (Or.inl rfl), el _ (Or.inr rfl)]; exact pr

end Frame

end frame

end LiftedTours
