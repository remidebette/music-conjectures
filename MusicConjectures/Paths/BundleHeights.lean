module

public import MusicConjectures.Paths.BundleChain
public import MusicConjectures.Paths.BundlePick

/-!
# Heights for three bundles joined along a tree

Every class modulo a step `s` but the root has a parent, the next or the last class in one of three
bundles (`BundleParents.lean`). Here the squares get their heights, first for the bundle 0, then for
1 and 2.

* `Frame`: the classes, their parents, and a rank that goes down from a class to its parent.
* `Good`: the squares of some classes of one bundle make it one tour and share no edge of `s`.
* `Frame.good_of_pick`: squares on different tours, one less than there are tours, are good. So
  are squares on all tours, if the number of tours is odd.
* `Frame.fill`: one more square can always be put in the bundle, if the order of `s` is odd.
* `Frame.exists_marks`: the first squares of the bundle 0 can be such that two pairs of labels, for
  the bundle 2, are not the same pair.
* `Frame.exists_of_good`: the squares of the bundle 0 are there, and those of the bundles 1 and 2
  are added on free places.
* **`Frame.exists_heights`**: heights for all squares, under conditions on the number of squares
  that meet in a class.
-/

@[expose] public section

namespace LiftedTours

open Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m : ℕ}
  {ν : Fin 3 → Equiv.Perm A} {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
  {o : A ⧸ AddSubgroup.zmultiples s} {col : A ⧸ AddSubgroup.zmultiples s → Fin 3}
  {up : A ⧸ AddSubgroup.zmultiples s → Bool} {ρ : A ⧸ AddSubgroup.zmultiples s → ℕ}

/-- The parent of the class `q`. -/
abbrev par (μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s))
    (col : A ⧸ AddSubgroup.zmultiples s → Fin 3) (up : A ⧸ AddSubgroup.zmultiples s → Bool)
    (q : A ⧸ AddSubgroup.zmultiples s) : A ⧸ AddSubgroup.zmultiples s := step μ col up q q

/-- Three bundles `ν`, which are `μ` on the classes modulo `s`, and a parent for every class but the
root `o`. -/
structure Frame (s : A) (ν : Fin 3 → Equiv.Perm A)
    (μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)) (o : A ⧸ AddSubgroup.zmultiples s)
    (col : A ⧸ AddSubgroup.zmultiples s → Fin 3) (up : A ⧸ AddSubgroup.zmultiples s → Bool)
    (ρ : A ⧸ AddSubgroup.zmultiples s → ℕ) : Prop where
  comm : ∀ r a, ν r (a + s) = ν r a + s
  cls : ∀ r a, cls s (ν r a) = μ r (cls s a)
  dec : ∀ q, q ≠ o → ρ (par μ col up q) < ρ q

/-- The squares of the classes `E` make the bundle one tour, and no two share an edge of `s`. -/
structure Good [DecidableEq A] (s : A) (ν : Fin 3 → Equiv.Perm A)
    (col : A ⧸ AddSubgroup.zmultiples s → Fin 3) (up : A ⧸ AddSubgroup.zmultiples s → Bool)
    (r : Fin 3) (E : Finset (A ⧸ AddSubgroup.zmultiples s))
    (x : A ⧸ AddSubgroup.zmultiples s → A) : Prop where
  cls : ∀ q ∈ E, cls s (x q) = q
  one : One (ν r) (sw s (E.image (base ν col up x)))
  apart : ∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → x q ≠ step ν col up q' (x q') ∧
    step ν col up q (x q) ≠ step ν col up q' (x q')

section

variable {x x' : A ⧸ AddSubgroup.zmultiples s → A} {E E' : Finset (A ⧸ AddSubgroup.zmultiples s)}

theorem Good.congr [DecidableEq A] {r : Fin 3} (h : Good s ν col up r E x)
    (e : ∀ q ∈ E, x' q = x q) : Good s ν col up r E x' where
  cls q hq := by rw [e q hq]; exact h.cls q hq
  one := by
    have : E.image (base ν col up x') = E.image (base ν col up x) :=
      Finset.image_congr fun q hq => by simp only [base]; rw [e q hq]
    rw [this]; exact h.one
  apart q hq q' hq' n := by rw [e q hq, e q' hq']; exact h.apart q hq q' hq' n

theorem step_not (q : A ⧸ AddSubgroup.zmultiples s) (a : A) :
    step ν col up q (step ν col (fun q => !up q) q a) = a ∧
      step ν col (fun q => !up q) q (step ν col up q a) = a := by
  cases h : up q <;> simp [step, h]

namespace Frame

variable (R : Frame s ν μ o col up ρ)
include R

theorem cls_symm (r : Fin 3) (a : A) :
    LiftedTours.cls s ((ν r).symm a) = (μ r).symm (LiftedTours.cls s a) := by
  rw [Equiv.eq_symm_apply, ← R.cls, Equiv.apply_symm_apply]

theorem cls_step (q : A ⧸ AddSubgroup.zmultiples s) (a : A) :
    LiftedTours.cls s (step ν col up q a) = step μ col up q (LiftedTours.cls s a) := by
  cases h : up q <;> simp [step, h, R.cls, R.cls_symm]

theorem step_zsmul (q : A ⧸ AddSubgroup.zmultiples s) (a : A) (z : ℤ) :
    step ν col up q (a + z • s) = step ν col up q a + z • s := by
  have one : ∀ a, step ν col up q (a + s) = step ν col up q a + s := fun a => by
    cases h : up q <;> simp only [step, h, ite_true, Bool.false_eq_true, ite_false]
    · rw [Equiv.symm_apply_eq, R.comm, Equiv.apply_symm_apply]
    · exact R.comm _ a
  induction z with
  | zero => simp
  | succ z ih => rw [add_smul, one_smul, ← add_assoc, one, ih, add_assoc]
  | pred z ih =>
    have := one (a + (-(z : ℤ) - 1) • s)
    rw [show a + (-(z : ℤ) - 1) • s + s = a + (-(z : ℤ)) • s by module, ih] at this
    rw [← add_right_cancel_iff (a := s), ← this]; module

theorem cls_base {q : A ⧸ AddSubgroup.zmultiples s} (h : LiftedTours.cls s (x q) = q) :
    LiftedTours.cls s (base ν col up x q) = base μ col up id q := by
  cases h' : up q <;> simp [base, h', h, R.cls_symm]

/-- In one bundle two classes do not have the same square. -/
theorem single {q q' : A ⧸ AddSubgroup.zmultiples s} (h1 : q ≠ o) (h2 : q' ≠ o)
    (h3 : col q = col q') (h4 : base μ col up id q = base μ col up id q') : q = q' := by
  have d1 := R.dec q h1
  have d2 := R.dec q' h2
  have h5 := congrArg (μ (col q)) h4
  rcases base_or μ col up id q with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases base_or μ col up id q' with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [← h3] at e4 <;> rw [e1, e3] at h4 <;> rw [e2, e4] at h5 <;>
    simp only [id, par] at h4 h5 d1 d2
  · exact h4
  · rw [← h4] at d2; rw [h5] at d1; omega
  · rw [← h5] at d2; rw [h4] at d1; omega
  · exact h5

omit R in
/-- Two squares of one bundle in different columns, that do not touch, share no edge of `s`. -/
theorem apart_of_base {q q' : A ⧸ AddSubgroup.zmultiples s} (hc : col q = col q')
    (h1 : base ν col up x q ≠ base ν col up x q')
    (h2 : ν (col q) (base ν col up x q) ≠ base ν col up x q')
    (h3 : ν (col q) (base ν col up x q') ≠ base ν col up x q) :
    x q ≠ step ν col up q' (x q') ∧ step ν col up q (x q) ≠ step ν col up q' (x q') := by
  have h4 : ν (col q) (base ν col up x q) ≠ ν (col q) (base ν col up x q') := fun h =>
    h1 ((ν (col q)).injective h)
  have h5 : ν (col q) (base ν col up x q') ≠ ν (col q) (base ν col up x q) := h4.symm
  rcases base_or ν col up x q with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases base_or ν col up x q' with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [← hc] at e4 <;> rw [e1, e3] at h1 <;> rw [e2, e3] at h2 <;> rw [e4, e1] at h3 <;>
    rw [e2, e4] at h4 <;>
    first
      | exact ⟨h3.symm, h4⟩
      | exact ⟨h1, h2⟩
      | exact ⟨h4, h3.symm⟩
      | exact ⟨h2, h1⟩

variable {r : Fin 3}

/-- **Squares on different tours.** -/
theorem good_of_pick [Finite A] [DecidableEq A] {g : ℕ} [NeZero g] {L : A → ZMod g} (s0 : s ≠ 0)
    (H : Bundle s (ν r) g L) (hE : ∀ q ∈ E, q ≠ o ∧ col q = r)
    (card : E.card + 1 = g ∨ E.card = g ∧ Odd g)
    {F : A ⧸ AddSubgroup.zmultiples s → Finset A} (h : Pick L F E x) : Good s ν col up r E x := by
  have lab : ∀ q ∈ E, L (base ν col up x q) = L (x q) := fun q hq => by
    obtain ⟨-, rfl⟩ := hE q hq
    rcases base_or ν col up x q with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1]
    · rw [← H.next (base ν col up x q), e2]
  have inj : ∀ q ∈ E, ∀ q' ∈ E, L (base ν col up x q) = L (base ν col up x q') → q = q' :=
    fun q hq q' hq' e => h.inj hq hq' (by simpa only [lab q hq, lab q' hq'] using e)
  have free : Free s (E.image (base ν col up x)) := by
    intro a ha hb
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q', hq', e⟩ := Finset.mem_image.1 hb
    have k := congrArg (LiftedTours.cls s) e
    rw [show LiftedTours.cls s (base ν col up x q + s) = LiftedTours.cls s (base ν col up x q) from
      (cls_eq.2 ⟨1, by simp⟩).symm, R.cls_base (h.cls q hq), R.cls_base (h.cls q' hq')] at k
    obtain rfl := R.single (hE q' hq').1 (hE q hq).1 ((hE q' hq').2.trans (hE q hq).2.symm) k
    exact s0 (by simpa using e.symm)
  have inj' : Set.InjOn L (E.image (base ν col up x)) := by
    intro a ha b hb e
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hb
    rw [inj q hq q' hq' e]
  have cc : (E.image (base ν col up x)).card = E.card :=
    Finset.card_image_of_injOn fun q hq q' hq' e => inj q hq q' hq' (congrArg L e)
  refine ⟨h.cls, ?_, fun q hq q' hq' n => ?_⟩
  · rcases card with card | ⟨card, odd⟩
    · exact H.one_of_injOn s0 free inj' (by rw [cc, card])
    · exact H.one_of_full s0 free inj' (by rw [cc, card]) odd
  · have hc := (hE q hq).2
    refine apart_of_base (hc.trans (hE q' hq').2.symm) (fun e => n (inj q hq q' hq' (by rw [e])))
      (fun e => n (inj q hq q' hq' ?_)) fun e => n (inj q hq q' hq' ?_)
    · rw [← e, hc, H.next]
    · rw [← e, hc, H.next]

/-- **More squares in one bundle**, if the order of `s` is odd. -/
theorem fill [Finite A] [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
    (s0 : s ≠ 0) (odd : Odd m) (order : m • s = 0) (h : Good s ν col up r E x)
    (dis : Disjoint E E') (hE : ∀ q ∈ E ∪ E', q ≠ o ∧ col q = r) :
    ∃ x', Good s ν col up r (E ∪ E') x' ∧ ∀ q, q ∉ E' → x' q = x q := by
  induction E' using Finset.induction_on with
  | empty => exact ⟨x, by simpa using h, fun _ _ => rfl⟩
  | insert q E' hq ih =>
    rw [Finset.disjoint_insert_right] at dis
    rw [Finset.union_insert] at hE ⊢
    obtain ⟨x₁, h1, h2⟩ := ih dis.2 fun q' h' => hE q' (Finset.mem_insert_of_mem h')
    have nq : q ∉ E ∪ E' := by simp [dis.1, hq]
    obtain ⟨q0, qr⟩ := hE q (Finset.mem_insert_self _ _)
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (base μ col up id q)
    set B := (E ∪ E').image (base ν col up x₁) with hB
    have other : ∀ b ∈ B, LiftedTours.cls s b ≠ base μ col up id q := by
      intro b hb e
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hb
      rw [R.cls_base (h1.cls q' hq')] at e
      have k := hE q' (Finset.mem_insert_of_mem hq')
      obtain rfl := R.single k.1 q0 (k.2.trans qr.symm) e
      exact nq hq'
    have cn : ∀ n : ℕ, LiftedTours.cls s (a + n • s) = base μ col up id q := fun n =>
      (cls_eq.2 ⟨n, by rw [natCast_zsmul]⟩).symm.trans ha
    have free : Free s B := by
      intro b hb hb'
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨q₂, hq₂, e⟩ := Finset.mem_image.1 hb'
      have k := congrArg (LiftedTours.cls s) e
      rw [show LiftedTours.cls s (base ν col up x₁ q₁ + s) =
        LiftedTours.cls s (base ν col up x₁ q₁) from (cls_eq.2 ⟨1, by simp⟩).symm,
        R.cls_base (h1.cls q₁ hq₁), R.cls_base (h1.cls q₂ hq₂)] at k
      have k1 := hE q₁ (Finset.mem_insert_of_mem hq₁)
      have k2 := hE q₂ (Finset.mem_insert_of_mem hq₂)
      obtain rfl := R.single k2.1 k1.1 (k2.2.trans k1.2.symm) k
      exact s0 (by simpa using e.symm)
    obtain ⟨n, o1, -, o3, o4⟩ := h1.one.exists_insert (R.comm r) s0 free odd order a
      fun n hn => other _ hn (cn n)
    set b := a + n • s with hb
    let y : A := if up q then b else ν r b
    have e1 : ∀ q' ∈ E ∪ E', Function.update x₁ q y q' = x₁ q' := fun q' h' =>
      Function.update_of_ne (by rintro rfl; exact nq h') _ _
    have e2 : base ν col up (Function.update x₁ q y) q = b := by
      cases h' : up q <;> simp [base, h', y, qr]
    have e3 : ∀ q' ∈ E ∪ E', base ν col up (Function.update x₁ q y) q' = base ν col up x₁ q' :=
      fun q' h' => by simp only [base]; rw [e1 q' h']
    have key : ∀ q' ∈ E ∪ E', b ≠ base ν col up x₁ q' ∧ ν r b ≠ base ν col up x₁ q' ∧
        ν r (base ν col up x₁ q') ≠ b := fun q' h' => by
      have m1 : base ν col up x₁ q' ∈ B := Finset.mem_image_of_mem _ h'
      refine ⟨fun e => other _ m1 (e ▸ cn n), fun e => o3 (e ▸ m1), fun e => o4 ?_⟩
      rwa [← e, Equiv.symm_apply_apply]
    refine ⟨Function.update x₁ q y, ⟨fun q' h' => ?_, ?_, fun q₁ m₁ q₂ m₂ ne => ?_⟩,
      fun q' h' => ?_⟩
    · rcases Finset.mem_insert.1 h' with rfl | h'
      · rw [Function.update_self]
        have k := cn n
        rw [← hb] at k
        cases h'' : up q' <;> simp only [y, h'', base, id, ite_true, Bool.false_eq_true,
          ite_false] at k ⊢
        · rw [R.cls, k, qr, Equiv.apply_symm_apply]
        · exact k
      · rw [e1 q' h']; exact h1.cls q' h'
    · rw [Finset.image_insert, e2, Finset.image_congr (g := base ν col up x₁) fun q' h' => e3 q' h']
      exact o1
    · rcases Finset.mem_insert.1 m₁ with k₁ | k₁ <;> rcases Finset.mem_insert.1 m₂ with k₂ | k₂
      · exact absurd (k₁.trans k₂.symm) ne
      · have k := key q₂ k₂
        have c := (hE q₂ (Finset.mem_insert_of_mem k₂)).2
        rw [k₁]
        refine apart_of_base (qr.trans c.symm) ?_ ?_ ?_ <;> rw [e2, e3 q₂ k₂]
        exacts [k.1, by rw [qr]; exact k.2.1, by rw [qr]; exact k.2.2]
      · have k := key q₁ k₁
        have c := (hE q₁ (Finset.mem_insert_of_mem k₁)).2
        rw [k₂]
        refine apart_of_base (c.trans qr.symm) ?_ ?_ ?_ <;> rw [e2, e3 q₁ k₁]
        exacts [k.1.symm, by rw [c]; exact k.2.2, by rw [c]; exact k.2.1]
      · rw [e1 q₁ k₁, e1 q₂ k₂]
        exact h1.apart q₁ k₁ q₂ k₂ ne
    · rw [Finset.mem_insert, not_or] at h'
      rw [Function.update_of_ne h'.1, h2 q' h'.2]

end Frame

/-! ### Places already taken -/

section taken

variable [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]

/-- The places where the squares of the classes `E` take an edge of `s`. -/
def taken (ν : Fin 3 → Equiv.Perm A) (col : A ⧸ AddSubgroup.zmultiples s → Fin 3)
    (up : A ⧸ AddSubgroup.zmultiples s → Bool) (x : A ⧸ AddSubgroup.zmultiples s → A)
    (E : Finset (A ⧸ AddSubgroup.zmultiples s)) : Finset A :=
  E.image x ∪ E.image fun q => step ν col up q (x q)

/-- The places of the class `q` where a square towards the parent would meet a place of `W`. -/
def nearby (ν : Fin 3 → Equiv.Perm A) (μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s))
    (col : A ⧸ AddSubgroup.zmultiples s → Fin 3) (up : A ⧸ AddSubgroup.zmultiples s → Bool)
    (W : Finset A) (q : A ⧸ AddSubgroup.zmultiples s) : Finset A :=
  (W.filter fun a => cls s a = q) ∪
    (W.filter fun a => cls s a = par μ col up q).image (step ν col (fun q => !up q) q)

/-- How many squares of the classes `E` meet in the class `p`. -/
def meet (μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s))
    (col : A ⧸ AddSubgroup.zmultiples s → Fin 3) (up : A ⧸ AddSubgroup.zmultiples s → Bool)
    (E : Finset (A ⧸ AddSubgroup.zmultiples s)) (p : A ⧸ AddSubgroup.zmultiples s) : ℕ :=
  (E.filter fun q => q = p).card + (E.filter fun q => par μ col up q = p).card

/-- How many squares of the classes `E` meet at the two ends of the square of `q`. -/
def load (μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s))
    (col : A ⧸ AddSubgroup.zmultiples s → Fin 3) (up : A ⧸ AddSubgroup.zmultiples s → Bool)
    (E : Finset (A ⧸ AddSubgroup.zmultiples s)) (q : A ⧸ AddSubgroup.zmultiples s) : ℕ :=
  meet μ col up E q + meet μ col up E (par μ col up q)

theorem not_nearby {W : Finset A} {q : A ⧸ AddSubgroup.zmultiples s} {a : A}
    (R : Frame s ν μ o col up ρ) (h : a ∉ nearby ν μ col up W q) (ha : cls s a = q) :
    a ∉ W ∧ step ν col up q a ∉ W := by
  simp only [nearby, Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_image, not_and,
    not_exists] at h
  refine ⟨fun h' => h.1 h' ha, fun h' => h.2 _ ⟨h', ?_⟩ (step_not q a).2⟩
  rw [R.cls_step, ha]

variable {x : A ⧸ AddSubgroup.zmultiples s → A} {E : Finset (A ⧸ AddSubgroup.zmultiples s)}

theorem taken_filter (R : Frame s ν μ o col up ρ) (h : ∀ q ∈ E, cls s (x q) = q)
    (p : A ⧸ AddSubgroup.zmultiples s) : (taken ν col up x E).filter (fun a => cls s a = p) ⊆
      (E.filter fun q => q = p).image x ∪
        (E.filter fun q => par μ col up q = p).image fun q => step ν col up q (x q) := by
  intro a ha
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
  rcases Finset.mem_union.1 h1 with h1 | h1 <;> obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h1
  · rw [h q hq] at h2
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, h2⟩))
  · rw [R.cls_step, h q hq] at h2
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, h2⟩, rfl⟩)

theorem card_nearby_le (R : Frame s ν μ o col up ρ) (h : ∀ q ∈ E, cls s (x q) = q)
    (q : A ⧸ AddSubgroup.zmultiples s) :
    (nearby ν μ col up (taken ν col up x E) q).card ≤ load μ col up E q := by
  have one : ∀ p, ((taken ν col up x E).filter fun a => cls s a = p).card ≤ meet μ col up E p :=
    fun p => (Finset.card_le_card (taken_filter R h p)).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
  exact (Finset.card_union_le _ _).trans (add_le_add (one q) (Finset.card_image_le.trans (one _)))

omit [DecidableEq (A ⧸ AddSubgroup.zmultiples s)] in
theorem taken_congr {x' : A ⧸ AddSubgroup.zmultiples s → A} (h : ∀ q ∈ E, x' q = x q) :
    taken ν col up x' E = taken ν col up x E := by
  rw [taken, taken, Finset.image_congr (g := x) fun q hq => h q hq,
    Finset.image_congr (f := fun q => step ν col up q (x' q))
      (g := fun q => step ν col up q (x q)) fun q hq => by simp only; rw [h q hq]]

/-- The labels, for the bundle 2, of the squares of `E` that lead to the class `p`. -/
def labels {g : ℕ} (L : A → ZMod g) (ν : Fin 3 → Equiv.Perm A)
    (μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s))
    (col : A ⧸ AddSubgroup.zmultiples s → Fin 3) (up : A ⧸ AddSubgroup.zmultiples s → Bool)
    (E : Finset (A ⧸ AddSubgroup.zmultiples s)) (x : A ⧸ AddSubgroup.zmultiples s → A)
    (p : A ⧸ AddSubgroup.zmultiples s) : Finset (ZMod g) :=
  (E.filter fun q => par μ col up q = p).image fun q => L (step ν col up q (x q))

/-- The places of a class `p` that the squares of `E ∪ E'` take, where only squares of `E` lead to
`p`: their labels are those of `E`. -/
theorem label_mem [Finite A] {g : ℕ} {L : A → ZMod g} (R : Frame s ν μ o col up ρ)
    {E' : Finset (A ⧸ AddSubgroup.zmultiples s)} (h : ∀ q ∈ E ∪ E', cls s (x q) = q)
    {p : A ⧸ AddSubgroup.zmultiples s} (h2 : ∀ q' ∈ E ∪ E', q' ≠ p)
    (h3 : ∀ q' ∈ E', par μ col up q' ≠ p) {a : A}
    (ha : a ∈ (taken ν col up x (E ∪ E')).filter (fun a => cls s a = p)) :
    L a ∈ labels L ν μ col up E x p := by
  rcases Finset.mem_union.1 (taken_filter R h p ha) with k | k <;>
    obtain ⟨q', k1, rfl⟩ := Finset.mem_image.1 k <;> obtain ⟨k1, k2⟩ := Finset.mem_filter.1 k1
  · exact absurd k2 (h2 q' k1)
  · refine Finset.mem_image.2 ⟨q', Finset.mem_filter.2 ⟨?_, k2⟩, rfl⟩
    exact (Finset.mem_union.1 k1).resolve_right fun k3 => h3 q' k3 k2

omit [DecidableEq A] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)] in
/-- A step back along the bundle 2 does not change the label. -/
theorem label_back {g : ℕ} {L : A → ZMod g} (H : Bundle s (ν 2) g L)
    {q : A ⧸ AddSubgroup.zmultiples s} (hq : col q = 2) (a : A) :
    L (step ν col (fun q => !up q) q a) = L a := by
  cases h' : up q <;> simp only [step, h', hq, Bool.not_true, Bool.not_false, ite_true,
    Bool.false_eq_true, ite_false]
  · exact H.next a
  · rw [← H.next ((ν 2).symm a), Equiv.apply_symm_apply]

/-- The labels blocked for a class `q` of the bundle 2, where nothing but squares of the bundle 0
lead to `q` and to its parent. -/
theorem blocked_labels [Finite A] {g : ℕ} [NeZero g] {L : A → ZMod g} (R : Frame s ν μ o col up ρ)
    (H : Bundle s (ν 2) g L) {E' : Finset (A ⧸ AddSubgroup.zmultiples s)}
    (h : ∀ q ∈ E ∪ E', cls s (x q) = q) {q : A ⧸ AddSubgroup.zmultiples s} (hq : col q = 2)
    (h0 : ∀ q' ∈ E ∪ E', q' ≠ q ∧ q' ≠ par μ col up q)
    (h1 : ∀ q' ∈ E', par μ col up q' ≠ q ∧ par μ col up q' ≠ par μ col up q) :
    blocked L q (nearby ν μ col up (taken ν col up x (E ∪ E')) q) ⊆
      labels L ν μ col up E x q ∪ labels L ν μ col up E x (par μ col up q) := by
  intro l hl
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (blocked_subset H q _ hl)
  rcases Finset.mem_union.1 ha with ha | ha
  · exact Finset.mem_union_left _ (label_mem R h (fun q' h' => (h0 q' h').1)
      (fun q' h' => (h1 q' h').1) ha)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rw [label_back H hq]
    exact Finset.mem_union_right _ (label_mem R h (fun q' h' => (h0 q' h').2)
      (fun q' h' => (h1 q' h').2) hb)

end taken

namespace Frame

variable (R : Frame s ν μ o col up ρ) [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
include R

/-- **The first squares of the bundle 0.** They are on different tours, and the labels that they
block at `v` and its neighbour `w` are not the same two as those at `u` and `t`: the last of them,
which leads to `u`, avoids one label. -/
theorem exists_marks [Finite A] {g g' : ℕ} [NeZero g] [NeZero g'] {L : A → ZMod g}
    {L' : A → ZMod g'} (H : Bundle s (ν 0) g L) (H' : Bundle s (ν 2) g' L')
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (e : g = m) (e' : g' = m) (h5 : 5 ≤ m)
    {E : Finset (A ⧸ AddSubgroup.zmultiples s)} (card : m ≤ E.card + 1)
    {v w u t : A ⧸ AddSubgroup.zmultiples s} (n1 : u ≠ v) (n2 : u ≠ w) (n3 : u ≠ t)
    (one : ∀ p, p = v ∨ p = w ∨ p = u ∨ p = t →
      (E.filter fun q => par μ col up q = p).card ≤ 1) :
    ∃ x E', E' ⊆ E ∧ E'.card + 1 = g ∧ Pick L (fun _ => ∅) E' x ∧
      (∀ q ∈ E, (par μ col up q = v ∨ par μ col up q = w ∨ par μ col up q = u ∨
        par μ col up q = t) → q ∈ E') ∧
      (labels L' ν μ col up E x v ∪ labels L' ν μ col up E x w =
        labels L' ν μ col up E x u ∪ labels L' ν μ col up E x t →
          (labels L' ν μ col up E x v ∪ labels L' ν μ col up E x w).card ≤ 1) := by
  classical
  let K := fun p => E.filter fun q => par μ col up q = p
  have mK : ∀ {p q}, q ∈ K p ↔ q ∈ E ∧ par μ col up q = p := by simp [K]
  have cK : ∀ {p}, p = v ∨ p = w ∨ p = u ∨ p = t → (K p).card ≤ 1 := fun h => one _ h
  let M := K v ∪ K w ∪ K t
  have cM : M.card ≤ 3 := by
    have h1 := Finset.card_union_le (K v ∪ K w) (K t)
    have h2 := Finset.card_union_le (K v) (K w)
    have := cK (p := v) (by simp)
    have := cK (p := w) (by simp)
    have := cK (p := t) (by simp)
    exact h1.trans (by omega)
  have cu := cK (p := u) (by simp)
  have dM : Disjoint M (K u) := by
    rw [Finset.disjoint_left]
    intro q h h'
    simp only [M, Finset.mem_union, mK] at h h'
    rcases h with (h | h) | h
    exacts [n1 (h'.2.symm.trans h.2), n2 (h'.2.symm.trans h.2), n3 (h'.2.symm.trans h.2)]
  have b0 : ∀ q, (blocked L q ∅).card = 0 := fun q => by
    have := card_blocked_le H q ∅
    simpa using this
  obtain ⟨x₁, a1, -⟩ := (Pick.empty (L := L) (F := fun _ => ∅)
    (x := fun _ : A ⧸ AddSubgroup.zmultiples s => (0 : A))).extend
    (Finset.disjoint_empty_left M) fun q _ => by rw [b0, Finset.card_empty]; omega
  rw [Finset.empty_union] at a1
  let P := fun x p => labels L' ν μ col up E x p
  have cP : ∀ x {p}, p = v ∨ p = w ∨ p = u ∨ p = t → (P x p).card ≤ 1 := fun x p h =>
    Finset.card_image_le.trans (cK h)
  let Z := (P x₁ v ∪ P x₁ w) \ P x₁ t
  let W := if Z.card ≤ 1 then Z else ∅
  have cW : W.card ≤ 1 := by
    simp only [W]; split_ifs with h
    · exact h
    · simp
  let F : A ⧸ AddSubgroup.zmultiples s → Finset A := fun q => if par μ col up q = u then
    (Set.toFinite {a : A | LiftedTours.cls s a = q ∧ L' (step ν col up q a) ∈ W}).toFinset else ∅
  have mF : ∀ {q a}, par μ col up q = u → (a ∈ F q ↔ LiftedTours.cls s a = q ∧
      L' (step ν col up q a) ∈ W) := fun {q a} h => by simp [F, h]
  have bF : ∀ q ∈ K u, (blocked L q (F q)).card ≤ 1 := fun q hq => by
    have hq := (mK.1 hq).2
    refine (card_blocked_le H q (F q)).trans ((Finset.card_le_card_of_injOn
      (fun a => L' (step ν col up q a)) (fun a ha => ((mF hq).1 ha).2) ?_).trans cW)
    intro a ha b hb k
    obtain ⟨z, rfl⟩ := cls_eq.1 (((mF hq).1 ha).1.trans ((mF hq).1 hb).1.symm)
    simp only [R.step_zsmul, H'.add_zsmul] at k
    have k1 := left_eq_add.1 k
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, e', ← order] at k1
    rw [k1, add_zero]
  have a1' : Pick L F M x₁ := a1.change fun q hq => by
    have : par μ col up q ≠ u := fun h => Finset.disjoint_left.1 dM hq
      (mK.2 ⟨by simp only [M, Finset.mem_union, mK] at hq; tauto, h⟩)
    simp [F, this]
  obtain ⟨x₂, a2, b2⟩ := a1'.extend dM fun q hq => by have := bF q hq; omega
  have sub : M ∪ K u ⊆ E := fun q hq => by
    simp only [M, Finset.mem_union, mK] at hq; tauto
  have cMu : (M ∪ K u).card ≤ m - 1 := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨E', s1, s2, c'⟩ := Finset.exists_subsuperset_card_eq sub cMu (by omega)
  let D := E' \ (M ∪ K u)
  have cD : D.card + (M ∪ K u).card = E'.card := Finset.card_sdiff_add_card_eq_card s1
  obtain ⟨x₃, a3, b3⟩ := a2.extend (E' := D) Finset.disjoint_sdiff fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
    have : par μ col up q ≠ u := fun h =>
      h2 (Finset.mem_union_right _ (mK.2 ⟨s2 h1, h⟩))
    rw [show F q = ∅ by simp [F, this], b0]; omega
  rw [show M ∪ K u ∪ D = E' from Finset.union_sdiff_of_subset s1] at a3
  have o1 : ∀ q ∈ M ∪ K u, x₃ q = x₂ q := fun q hq => b3 q fun h => (Finset.mem_sdiff.1 h).2 hq
  have o2 : ∀ q ∈ M, x₃ q = x₁ q := fun q hq =>
    (o1 q (Finset.mem_union_left _ hq)).trans (b2 q (Finset.disjoint_left.1 dM hq))
  have oP : ∀ p, K p ⊆ M → P x₃ p = P x₁ p := fun p hp =>
    Finset.image_congr fun q hq => by rw [o2 q (hp hq)]
  refine ⟨x₃, E', s2, by omega, ⟨a3.cls, by simp, a3.inj⟩, fun q hq h => s1 ?_, fun h => ?_⟩
  · simp only [M, Finset.mem_union, mK]; tauto
  change P x₃ v ∪ P x₃ w = P x₃ u ∪ P x₃ t at h
  change (P x₃ v ∪ P x₃ w).card ≤ 1
  have ev : P x₃ v = P x₁ v := oP v fun q hq => by simp only [M, Finset.mem_union]; tauto
  have ew : P x₃ w = P x₁ w := oP w fun q hq => by simp only [M, Finset.mem_union]; tauto
  have et : P x₃ t = P x₁ t := oP t fun q hq => by simp only [M, Finset.mem_union]; tauto
  by_contra hc
  have sZ : Z ⊆ P x₃ u := fun l hl => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hl
    rw [← ev, ← ew, h, et] at h1
    exact (Finset.mem_union.1 h1).resolve_right h2
  have hZ : Z.card ≤ 1 := (Finset.card_le_card sZ).trans (cP x₃ (by simp))
  have ct := cP x₁ (p := t) (by simp)
  have k1 := Finset.le_card_sdiff (P x₁ t) (P x₁ v ∪ P x₁ w)
  rw [ev, ew] at hc
  obtain ⟨l, hl⟩ := Finset.card_pos.1 (show 0 < Z.card by simp only [Z]; omega)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (sZ hl)
  have hq' : q ∈ K u := hq
  have hu := (mK.1 hq').2
  refine a3.free q (s1 (Finset.mem_union_right _ hq')) ((mF hu).2
    ⟨a3.cls q (s1 (Finset.mem_union_right _ hq')), ?_⟩)
  simp only [W, hZ, ite_true]
  exact hl

/-- **From the bundle 0 to all squares.** The squares `x₀` of the bundle 0 are good. Those of the
bundle 1 are put on free places, on different tours, and then those of the bundle 2. -/
theorem exists_of_good [Finite A] [DecidableEq A] {g : Fin 3 → ℕ} [∀ r, NeZero (g r)]
    {L : ∀ r, A → ZMod (g r)} (H : ∀ r, Bundle s (ν r) (g r) (L r)) (s0 : s ≠ 0)
    {E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)}
    (hE : ∀ r q, q ∈ E r ↔ q ≠ o ∧ col q = r)
    (c1 : (E 1).card + 1 = g 1 ∨ (E 1).card = g 1 ∧ Odd (g 1))
    (c2 : (E 2).card + 1 = g 2 ∨ (E 2).card = g 2 ∧ Odd (g 2))
    {x₀ : A ⧸ AddSubgroup.zmultiples s → A} (G0 : Good s ν col up 0 (E 0) x₀)
    (first : ∃ x₁, Pick (L 1) (nearby ν μ col up (taken ν col up x₀ (E 0))) (E 1) x₁ ∧
      ∀ q, q ∉ E 1 → x₁ q = x₀ q)
    (last : ∀ x₁, (∀ q ∈ E 0, x₁ q = x₀ q) →
      (∀ q ∈ E 0 ∪ E 1, LiftedTours.cls s (x₁ q) = q) →
      ∃ x₂, Pick (L 2) (nearby ν μ col up (taken ν col up x₁ (E 0 ∪ E 1))) (E 2) x₂ ∧
        ∀ q, q ∉ E 2 → x₂ q = x₁ q) :
    ∃ x : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, LiftedTours.cls s (x q) = q) ∧
      (∀ q q', q ≠ o → q' ≠ o → q ≠ q' → x q ≠ step ν col up q' (x q') ∧
        step ν col up q (x q) ≠ step ν col up q' (x q')) ∧
      ∀ r, One (ν r) (sw s ((E r).image (base ν col up x))) := by
  have dE : ∀ {r r'}, r ≠ r' → Disjoint (E r) (E r') := fun {r r'} h =>
    Finset.disjoint_left.2 fun q h1 h2 => h (((hE _ _).1 h1).2.symm.trans ((hE _ _).1 h2).2)
  obtain ⟨x₁, a1, b1⟩ := first
  have e01 : ∀ q ∈ E 0, x₁ q = x₀ q := fun q hq =>
    b1 q (Finset.disjoint_left.1 (dE (by decide)) hq)
  have G0' := G0.congr e01
  have G1 := R.good_of_pick s0 (H 1) (fun q hq => (hE 1 q).1 hq) c1 a1
  have cl : ∀ q ∈ E 0 ∪ E 1, LiftedTours.cls s (x₁ q) = q := fun q hq =>
    (Finset.mem_union.1 hq).elim (G0'.cls q) (G1.cls q)
  obtain ⟨x₂, a2, b2⟩ := last x₁ e01 cl
  have G2 := R.good_of_pick s0 (H 2) (fun q hq => (hE 2 q).1 hq) c2 a2
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective o
  let x := Function.update x₂ o a
  have ex : ∀ r, ∀ q ∈ E r, x q = x₂ q := fun r q hq =>
    Function.update_of_ne ((hE r q).1 hq).1 _ _
  have e0 : ∀ q ∈ E 0, x q = x₁ q := fun q hq => (ex 0 q hq).trans
    (b2 q (Finset.disjoint_left.1 (dE (by decide)) hq))
  have e1 : ∀ q ∈ E 1, x q = x₁ q := fun q hq => (ex 1 q hq).trans
    (b2 q (Finset.disjoint_left.1 (dE (by decide)) hq))
  have K0 := G0'.congr e0
  have K1 := G1.congr e1
  have K2 := G2.congr (ex 2)
  have tk : ∀ {E' : Finset (A ⧸ AddSubgroup.zmultiples s)} {q}, q ∈ E' →
      x q ∈ taken ν col up x E' ∧ step ν col up q (x q) ∈ taken ν col up x E' := fun h =>
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ h),
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, rfl⟩)⟩
  -- a square is apart from those before
  have late : ∀ {q q' : A ⧸ AddSubgroup.zmultiples s} {E' : Finset _}, q' ∈ E' →
      (x q ∉ taken ν col up x E' ∧ step ν col up q (x q) ∉ taken ν col up x E') →
      (x q ≠ step ν col up q' (x q') ∧ step ν col up q (x q) ≠ step ν col up q' (x q')) ∧
      (x q' ≠ step ν col up q (x q) ∧ step ν col up q' (x q') ≠ step ν col up q (x q)) := by
    intro q q' E' h h'
    obtain ⟨t1, t2⟩ := tk h
    exact ⟨⟨fun e => h'.1 (e ▸ t2), fun e => h'.2 (e ▸ t2)⟩,
      ⟨fun e => h'.2 (e ▸ t1), fun e => h'.2 (e ▸ t2)⟩⟩
  have l1 : ∀ q ∈ E 1, x q ∉ taken ν col up x (E 0) ∧
      step ν col up q (x q) ∉ taken ν col up x (E 0) := fun q hq => by
    rw [taken_congr (x := x₀) fun q hq => (e0 q hq).trans (e01 q hq), e1 q hq]
    exact not_nearby R (a1.free q hq) (a1.cls q hq)
  have l2 : ∀ q ∈ E 2, x q ∉ taken ν col up x (E 0 ∪ E 1) ∧
      step ν col up q (x q) ∉ taken ν col up x (E 0 ∪ E 1) := fun q hq => by
    rw [taken_congr (x := x₁) fun q hq => (Finset.mem_union.1 hq).elim (e0 q) (e1 q), ex 2 q hq]
    exact not_nearby R (a2.free q hq) (a2.cls q hq)
  have cases : ∀ q, q ≠ o → q ∈ E 0 ∨ q ∈ E 1 ∨ q ∈ E 2 := fun q hq => by
    rcases (by omega : col q = 0 ∨ col q = 1 ∨ col q = 2) with h | h | h
    exacts [Or.inl ((hE _ _).2 ⟨hq, h⟩), Or.inr (Or.inl ((hE _ _).2 ⟨hq, h⟩)),
      Or.inr (Or.inr ((hE _ _).2 ⟨hq, h⟩))]
  refine ⟨x, fun q => ?_, fun q q' hq hq' ne => ?_, fun r => ?_⟩
  · by_cases h : q = o
    · rw [h]; simpa [x] using ha
    · rcases cases q h with h | h | h
      exacts [K0.cls q h, K1.cls q h, K2.cls q h]
  · rcases cases q hq with h | h | h <;> rcases cases q' hq' with h' | h' | h'
    · exact K0.apart q h q' h' ne
    · exact (late h (l1 q' h')).2
    · exact (late (Finset.mem_union_left _ h) (l2 q' h')).2
    · exact (late h' (l1 q h)).1
    · exact K1.apart q h q' h' ne
    · exact (late (Finset.mem_union_right _ h) (l2 q' h')).2
    · exact (late (Finset.mem_union_left _ h') (l2 q h)).1
    · exact (late (Finset.mem_union_right _ h') (l2 q h)).1
    · exact K2.apart q h q' h' ne
  · fin_cases r
    exacts [K0.one, K1.one, K2.one]

/-- The squares of the bundle 2, when `exists_marks` has placed those of the bundle 0. -/
theorem exists_pick_marked [Finite A] [DecidableEq A] {g : ℕ} [NeZero g] {L : A → ZMod g}
    (H : Bundle s (ν 2) g L) {E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)}
    (hE : ∀ r q, q ∈ E r ↔ q ≠ o ∧ col q = r) (c2 : (E 2).card + 1 = g)
    {v w u : A ⧸ AddSubgroup.zmultiples s} (hv : v ∈ E 2) (hw : w ∈ E 2) (hu : u ∈ E 2)
    (n1 : v ≠ w) (n2 : v ≠ u) (n3 : w ≠ u) (k4 : ∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 4)
    (k3 : load μ col up (E 0 ∪ E 1) v ≤ 3)
    (hp : ∀ p, p = w ∨ p = par μ col up w ∨ p = u ∨ p = par μ col up u → p ∈ E 2 ∧
      (∀ q ∈ E 1, par μ col up q ≠ p) ∧ ((E 0).filter fun q => par μ col up q = p).card ≤ 1)
    {x x₁ : A ⧸ AddSubgroup.zmultiples s → A}
    (cl : ∀ q ∈ E 0 ∪ E 1, LiftedTours.cls s (x₁ q) = q)
    (agree : ∀ q ∈ E 0, (par μ col up q = w ∨ par μ col up q = par μ col up w ∨
      par μ col up q = u ∨ par μ col up q = par μ col up u) → x₁ q = x q)
    (pr : labels L ν μ col up (E 0) x w ∪ labels L ν μ col up (E 0) x (par μ col up w) =
      labels L ν μ col up (E 0) x u ∪ labels L ν μ col up (E 0) x (par μ col up u) →
        (labels L ν μ col up (E 0) x w ∪
          labels L ν μ col up (E 0) x (par μ col up w)).card ≤ 1) :
    ∃ x₂, Pick L (nearby ν μ col up (taken ν col up x₁ (E 0 ∪ E 1))) (E 2) x₂ ∧
      ∀ q, q ∉ E 2 → x₂ q = x₁ q := by
  have dE : ∀ {r r'}, r ≠ r' → Disjoint (E r) (E r') := fun {r r'} h =>
    Finset.disjoint_left.2 fun q h1 h2 => h (((hE _ _).1 h1).2.symm.trans ((hE _ _).1 h2).2)
  have el : ∀ p, p = w ∨ p = par μ col up w ∨ p = u ∨ p = par μ col up u →
      labels L ν μ col up (E 0) x₁ p = labels L ν μ col up (E 0) x p := fun p h =>
    Finset.image_congr fun q hq => by
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
      rw [agree q q1 (by rw [q2]; exact h)]
  have cp : ∀ p, p = w ∨ p = par μ col up w ∨ p = u ∨ p = par μ col up u →
      (labels L ν μ col up (E 0) x p).card ≤ 1 := fun p h =>
    Finset.card_image_le.trans (hp p h).2.2
  have two : ∀ {q}, q ∈ E 2 → (∀ p, p = q ∨ p = par μ col up q →
      p = w ∨ p = par μ col up w ∨ p = u ∨ p = par μ col up u) →
      blocked L q (nearby ν μ col up (taken ν col up x₁ (E 0 ∪ E 1)) q) ⊆
        labels L ν μ col up (E 0) x q ∪ labels L ν μ col up (E 0) x (par μ col up q) ∧
      (labels L ν μ col up (E 0) x q ∪
        labels L ν μ col up (E 0) x (par μ col up q)).card ≤ 2 := by
    intro q hq h
    have i1 := h q (Or.inl rfl)
    have i2 := h _ (Or.inr rfl)
    have no : ∀ p, p ∈ E 2 → ∀ q' ∈ E 0 ∪ E 1, q' ≠ p := by
      rintro p hp' q' hq' rfl
      rcases Finset.mem_union.1 hq' with k | k
      · exact Finset.disjoint_left.1 (dE (by decide)) k hp'
      · exact Finset.disjoint_left.1 (dE (by decide)) k hp'
    have := blocked_labels R H cl ((hE _ _).1 hq).2
      (fun q' h' => ⟨no _ (hp _ i1).1 q' h', no _ (hp _ i2).1 q' h'⟩)
      fun q' h' => ⟨(hp _ i1).2.1 q' h', (hp _ i2).2.1 q' h'⟩
    rw [el _ i1, el _ i2] at this
    exact ⟨this, (Finset.card_union_le _ _).trans (add_le_add (cp _ i1) (cp _ i2))⟩
  obtain ⟨w1, w2⟩ := two hw fun p h => by tauto
  obtain ⟨u1, u2⟩ := two hu fun p h => by tauto
  refine exists_pick_of_pair H c2 hv hw hu n1 n2 n3
    (fun q hq => (card_nearby_le R cl q).trans (k4 q hq)) ((card_nearby_le R cl v).trans k3)
    ((Finset.card_le_card w1).trans w2) ((Finset.card_le_card u1).trans u2) fun h => ?_
  by_contra hc
  have z1 := Finset.eq_of_subset_of_card_le w1 (by omega)
  rw [h] at hc
  have z2 := Finset.eq_of_subset_of_card_le u1 (by omega)
  have := pr (by rw [← z1, ← z2, h])
  rw [← z1, h] at this
  exact hc this

/-- **Heights for all squares.** The bundles 1 and 2 have one square less than they have tours, and
the bundle 0 at least as many. The conditions on the squares that meet leave a free height each
time. -/
theorem exists_heights [Finite A] [DecidableEq A] {g : Fin 3 → ℕ} [∀ r, NeZero (g r)]
    {L : ∀ r, A → ZMod (g r)} (H : ∀ r, Bundle s (ν r) (g r) (L r))
    (order : ∀ y : ℤ, y • s = 0 ↔ (m : ℤ) ∣ y) (odd : Odd m) (h5 : 5 ≤ m)
    {E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)}
    (hE : ∀ r q, q ∈ E r ↔ q ≠ o ∧ col q = r) (c0 : g 0 ≤ (E 0).card + 1)
    (c1 : (E 1).card + 1 = g 1) (c2 : (E 2).card + 1 = g 2)
    (h1 : (3 * g 1 ≤ m ∧ ∀ q ∈ E 1, load μ col up (E 0) q ≤ 5) ∨
      5 ≤ g 1 ∧ ∃ Y z, Y ⊆ E 1 ∧ Y.card ≤ 2 ∧ z ∈ E 1 ∧ z ∉ Y ∧ load μ col up (E 0) z ≤ 1 ∧
        (∀ q ∈ Y, load μ col up (E 0) q ≤ 3) ∧ ∀ q ∈ E 1, q ∉ Y → load μ col up (E 0) q ≤ 2)
    (h2 : (3 * g 2 ≤ m ∧ ∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 5) ∨
      g 0 = m ∧ g 2 = m ∧ (∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 4) ∧
        ∃ v w u, v ∈ E 2 ∧ w ∈ E 2 ∧ u ∈ E 2 ∧ v ≠ w ∧ v ≠ u ∧ w ≠ u ∧ u ≠ par μ col up w ∧
          load μ col up (E 0 ∪ E 1) v ≤ 3 ∧
          ∀ p, p = w ∨ p = par μ col up w ∨ p = u ∨ p = par μ col up u → p ∈ E 2 ∧
            (∀ q ∈ E 1, par μ col up q ≠ p) ∧
            ((E 0).filter fun q => par μ col up q = p).card ≤ 1) :
    ∃ x : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, LiftedTours.cls s (x q) = q) ∧
      (∀ q q', q ≠ o → q' ≠ o → q ≠ q' → x q ≠ step ν col up q' (x q') ∧
        step ν col up q (x q) ≠ step ν col up q' (x q')) ∧
      ∀ r, One (ν r) (sw s ((E r).image (base ν col up x))) := by
  have s0 : s ≠ 0 := by
    rintro rfl
    have := Int.le_of_dvd one_pos ((order 1).1 (by simp))
    omega
  have ord : m • s = 0 := by rw [← natCast_zsmul]; exact (order _).2 (dvd_refl _)
  have dE : ∀ {r r'}, r ≠ r' → Disjoint (E r) (E r') := fun {r r'} h =>
    Finset.disjoint_left.2 fun q h1 h2 => h (((hE _ _).1 h1).2.symm.trans ((hE _ _).1 h2).2)
  -- the bundles 1 and 2, when the bundle 0 is done
  have tail : ∀ x₀, Good s ν col up 0 (E 0) x₀ → (∀ x₁, (∀ q ∈ E 0, x₁ q = x₀ q) →
      (∀ q ∈ E 0 ∪ E 1, LiftedTours.cls s (x₁ q) = q) →
      ∃ x₂, Pick (L 2) (nearby ν μ col up (taken ν col up x₁ (E 0 ∪ E 1))) (E 2) x₂ ∧
        ∀ q, q ∉ E 2 → x₂ q = x₁ q) →
      ∃ x : A ⧸ AddSubgroup.zmultiples s → A, (∀ q, LiftedTours.cls s (x q) = q) ∧
      (∀ q q', q ≠ o → q' ≠ o → q ≠ q' → x q ≠ step ν col up q' (x q') ∧
        step ν col up q (x q) ≠ step ν col up q' (x q')) ∧
      ∀ r, One (ν r) (sw s ((E r).image (base ν col up x))) := by
    intro x₀ G0 last
    have cn : ∀ q, (nearby ν μ col up (taken ν col up x₀ (E 0)) q).card ≤ load μ col up (E 0) q :=
      card_nearby_le R G0.cls
    refine R.exists_of_good H s0 hE (Or.inl c1) (Or.inl c2) G0 ?_ last
    rcases h1 with ⟨k1, k2⟩ | ⟨k0, Y, z, k1, k2, k3, k4, k5, k6, k7⟩
    · exact exists_pick_of_small (H 1) order k1 c1 fun q hq => (cn q).trans (k2 q hq)
    · exact exists_pick_of_tight (H 1) k0 c1 k1 k2 k3 k4 ((cn z).trans k5)
        (fun q hq => (cn q).trans (k6 q hq)) fun q hq hq' => (cn q).trans (k7 q hq hq')
  rcases h2 with ⟨k1, k2⟩ | ⟨g0, g2, k4, v, w, u, hv, hw, hu, n1, n2, n3, n4, k3, hp⟩
  · obtain ⟨E', s1, c'⟩ := Finset.exists_subset_card_eq (show g 0 - 1 ≤ (E 0).card by omega)
    have g0 := NeZero.pos (g 0)
    obtain ⟨x, a, -⟩ := (Pick.empty (L := L 0) (F := fun _ => ∅)
      (x := fun _ : A ⧸ AddSubgroup.zmultiples s => (0 : A))).extend
      (Finset.disjoint_empty_left E') fun q _ => by
        have := card_blocked_le (H 0) q ∅
        rw [Finset.card_empty] at this ⊢; omega
    rw [Finset.empty_union] at a
    have G := R.good_of_pick s0 (H 0) (fun q hq => (hE 0 q).1 (s1 hq))
      (Or.inl (by omega)) a
    obtain ⟨x₀, G0, -⟩ := R.fill s0 odd ord G (E' := E 0 \ E') Finset.disjoint_sdiff
      fun q hq => by rw [Finset.union_sdiff_of_subset s1] at hq; exact (hE 0 q).1 hq
    rw [Finset.union_sdiff_of_subset s1] at G0
    exact tail x₀ G0 fun x₁ _ cl => exists_pick_of_small (H 2) order k1 c2 fun q hq =>
      (card_nearby_le R cl q).trans (k2 q hq)
  · have nu : u ≠ par μ col up u := fun h => by
      have := R.dec u ((hE _ _).1 hu).1
      rw [← h] at this; omega
    obtain ⟨x, E', s1, c', a, mE, pr⟩ := R.exists_marks (H 0) (H 2) order g0 g2 h5
      (E := E 0) (by omega) (v := w) (w := par μ col up w) (u := u) (t := par μ col up u)
      n3.symm n4 nu fun p h => (hp p h).2.2
    have G := R.good_of_pick s0 (H 0) (fun q hq => (hE 0 q).1 (s1 hq)) (Or.inl c') a
    obtain ⟨x₀, G0, b0⟩ := R.fill s0 odd ord G (E' := E 0 \ E') Finset.disjoint_sdiff
      fun q hq => by rw [Finset.union_sdiff_of_subset s1] at hq; exact (hE 0 q).1 hq
    rw [Finset.union_sdiff_of_subset s1] at G0
    refine tail x₀ G0 fun x₁ e01 cl => ?_
    exact R.exists_pick_marked (H 2) hE c2 hv hw hu n1 n2 n3 k4 k3 hp cl (fun q hq h => by
      have : q ∈ E' := mE q hq h
      rw [e01 q hq, b0 q fun h => (Finset.mem_sdiff.1 h).2 this]) pr

end Frame

end

end LiftedTours
