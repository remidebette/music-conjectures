module

public import MusicConjectures.Chords.BCIPrimitive
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Chords whose web keeps the classes modulo `M`, with a part group that is 2-transitive

`A` is a chord on `n` notes, `π : ZMod n →+* ZMod M` the reduction modulo a divisor `M` of `n`, and
`G` a group of symmetries `(a, b)` of the web of `A` (`a` on the notes, `b` on the blocks) that
carries the classes modulo `M` to such classes. The class of 0 has `q + 1` notes, `q > M` a prime,
and `G` carries each pair of different notes of this class to each other pair.

* *Pieces* (`piece_cases`). In each class modulo `M`, the chord has no note, all the notes, exactly
  one note, or all the notes but one. In the last two cases this one note is *marked* (`Marked`).
* *Marked notes* (`keeps_nsmul_of_marked`, `not_dvd_of_marked`). If `M` is prime and there are two
  marked notes, `M` does not divide `q + 1` and `G` keeps the relation `M (x - y) = 0`: it has a
  second system of parts, with `M` notes each. The proof uses an element of `G` whose order is a
  power of `q` (`exists_pow_prime_pow_eq_one`).

`marked_sub_iff` is for an isomorphism between the webs of two chords. This is used for 60 and 140
notes (`BCIFourPQ.lean`); the proof on paper is in `notes/problems/bci-cyclic-step.md`, section 8,
lemmas 5 and 6.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Finset

/-! ### Two lemmas on powers -/

/-- A point whose period is a power of `q`, and whose iterates lie in a set of fewer than `q`
points, is fixed. -/
theorem apply_eq_of_iterate_mem {α : Type*} {f : α → α} {q k : ℕ} (hq : q.Prime) {x : α}
    (hx : f^[q ^ k] x = x) (T : Finset α) (hT : #T < q) (h : ∀ i, f^[i] x ∈ T) : f x = x := by
  have h1 : Function.minimalPeriod f x ∣ q ^ k := Function.IsPeriodicPt.minimalPeriod_dvd hx
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).1 h1
  have h2 : Function.minimalPeriod f x ≤ #T := by
    rw [← card_range (Function.minimalPeriod f x)]
    exact card_le_card_of_injOn (fun i => f^[i] x) (fun i _ => h i)
      ((Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x)).mono (by
        intro i hi; simpa using hi))
  rcases i with _ | i
  · rw [pow_zero] at hi
    exact Function.minimalPeriod_eq_one_iff_isFixedPt.1 hi
  · have := Nat.le_of_dvd (hi ▸ pow_pos hq.pos _) (hi ▸ dvd_pow_self q i.succ_ne_zero)
    omega

/-- A permutation of `q + 1` points whose order is a power of `q`, with two fixed points, is the
identity. -/
theorem apply_eq_of_two_fixed {α : Type*} [Fintype α] [DecidableEq α] {f : Equiv.Perm α} {q k : ℕ}
    (hq : q.Prime) (hα : Fintype.card α = q + 1) (hf : f ^ q ^ k = 1) {x y : α} (hxy : x ≠ y)
    (hx : f x = x) (hy : f y = y) (z : α) : f z = z := by
  have : Fact q.Prime := ⟨hq⟩
  have h2 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := q) (n := k)
    (by rw [← Equiv.Perm.coe_pow, hf]; rfl)
  have h3 : Fintype.card (Function.fixedPoints f) ≤ q + 1 := hα ▸ set_fintype_card_le_univ _
  have h4 : 1 < Fintype.card (Function.fixedPoints f) :=
    Fintype.one_lt_card_iff.2 ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩
  rw [hα] at h2
  have h5 := Nat.le_of_dvd (by omega)
    ((Nat.modEq_iff_dvd' h4.le).1 ((Nat.add_modEq_left (n := q) (a := 1)).symm.trans h2))
  have h6 : Function.fixedPoints f = Set.univ :=
    (set_fintype_card_eq_univ_iff _).1 (by omega)
  exact (h6 ▸ Set.mem_univ z : z ∈ Function.fixedPoints f)

/-! ### Marked notes -/

section Marked

variable {n M : ℕ} [NeZero n] (π : ZMod n →+* ZMod M)

/-- The note `v` is *marked*: in its class, it is the only note of `A`, or the only one that is not
in `A`. -/
def Marked (A : Finset (ZMod n)) (v : ZMod n) : Prop :=
  (∀ u, π u = π v → (u ∈ A ↔ u = v)) ∨ ∀ u, π u = π v → (u ∈ A ↔ u ≠ v)

/-- The class of 0. -/
def cls0 : Finset (ZMod n) := univ.filter fun x => π x = 0

variable {π}

/-- The classes modulo `M` have the same number of notes. -/
theorem card_class [NeZero M] {w : ℕ} (hn : n = M * w) (i : ZMod M) :
    #(univ.filter fun x => π x = i) = w := by
  have h1 : ∀ j, #(univ.filter fun x => π x = j) = #(univ.filter fun x => π x = i) := fun j =>
    AddMonoidHom.card_fiber_eq_of_mem_range π.toAddMonoidHom (ZMod.ringHom_surjective π j)
      (ZMod.ringHom_surjective π i)
  have h2 := card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ) fun _ _ => mem_univ _
  rw [sum_congr rfl fun j _ => h1 j, sum_const, card_univ, card_univ, ZMod.card, ZMod.card,
    smul_eq_mul] at h2
  exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos M) (hn.symm.trans h2)).symm

/-- The number of notes of `A` in the class `r`. -/
def pieceCard (π : ZMod n →+* ZMod M) (A : Finset (ZMod n)) (r : ZMod M) : ℕ :=
  #{x | π x = r ∧ x ∈ A}

theorem pieceCard_eq_zero_iff {A : Finset (ZMod n)} {r : ZMod M} :
    pieceCard π A r = 0 ↔ ∀ x ∈ A, π x ≠ r := by
  rw [pieceCard, card_eq_zero, filter_eq_empty_iff]
  exact ⟨fun h x hx hr => h (mem_univ x) ⟨hr, hx⟩, fun h x _ hx => h x hx.2 hx.1⟩

theorem pieceCard_le_card [NeZero M] {w : ℕ} (hn : n = M * w) (A : Finset (ZMod n)) (r : ZMod M) :
    pieceCard π A r ≤ w := by
  rw [← card_class (π := π) hn r, pieceCard, ← filter_filter]
  exact card_filter_le _ _

theorem card_eq_sum_pieceCard [NeZero M] (A : Finset (ZMod n)) :
    #A = ∑ r, pieceCard π A r := by
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) fun x _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun r _ => congrArg card ?_
  ext x
  simp [and_comm]

/-- A full class. -/
theorem mem_of_pieceCard_eq [NeZero M] {w : ℕ} (hn : n = M * w) {A : Finset (ZMod n)} {r : ZMod M}
    (h : pieceCard π A r = w) {x : ZMod n} (hx : π x = r) : x ∈ A := by
  have h4 : (univ.filter fun x => π x = r ∧ x ∈ A) = univ.filter fun x => π x = r :=
    eq_of_subset_of_card_le (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.1)
      (by rw [card_class hn]; exact h.ge)
  have h5 : x ∈ univ.filter fun x => π x = r := by simpa using hx
  rw [← h4] at h5
  exact (mem_filter.1 h5).2.2

theorem mem_cls0 {x : ZMod n} : x ∈ cls0 π ↔ π x = 0 := by simp [cls0]

omit [NeZero n] in
theorem marked_sub_of {A B : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
    (hw : ∀ y z, z - y ∈ A ↔ b z - a y ∈ B) (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    {x z : ZMod n} (h : Marked π A (z - x)) : Marked π B (b z - a x) := by
  have key : ∀ u, π u = π (b z - a x) → ∃ y, π (z - y) = π (z - x) ∧ (u ∈ B ↔ z - y ∈ A) ∧
      (u = b z - a x ↔ z - y = z - x) := fun u hu => by
    refine ⟨a.symm (b z - u), ?_, ?_, ?_⟩
    · have h1 : π (a.symm (b z - u)) = π x := by
        rw [ha, Equiv.apply_symm_apply, map_sub, hu, map_sub, sub_sub_cancel]
      rw [π.map_sub, π.map_sub, h1]
    · rw [hw, Equiv.apply_symm_apply, sub_sub_cancel]
    · rw [sub_right_inj, Equiv.symm_apply_eq]
      constructor
      · rintro rfl; rw [sub_sub_cancel]
      · intro h; rw [← h, sub_sub_cancel]
  rcases h with h | h
  · refine .inl fun u hu => ?_
    obtain ⟨y, h1, h2, h3⟩ := key u hu
    rw [h2, h3, h _ h1]
  · refine .inr fun u hu => ?_
    obtain ⟨y, h1, h2, h3⟩ := key u hu
    rw [h2, h _ h1, ne_eq, ne_eq, h3]

omit [NeZero n] in
/-- An isomorphism of webs that carries classes to classes carries marked notes to marked notes. -/
theorem marked_sub_iff {A B : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
    (hw : ∀ y z, z - y ∈ A ↔ b z - a y ∈ B) (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    {x z : ZMod n} : Marked π A (z - x) ↔ Marked π B (b z - a x) := by
  refine ⟨marked_sub_of hw ha, fun h => ?_⟩
  have := marked_sub_of (A := B) (B := A) (a := a.symm) (b := b.symm)
    (fun y z => by rw [hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    (fun x y => by rw [ha (a.symm x), Equiv.apply_symm_apply, Equiv.apply_symm_apply]) h
  simpa using this

/-- A class with more than two notes has at most one marked note. -/
theorem Marked.eq {A : Finset (ZMod n)} {v v' : ZMod n} (h3 : 2 < #(cls0 π)) (h : Marked π A v)
    (h' : Marked π A v') (hv : π v = π v') : v = v' := by
  by_contra hne
  obtain ⟨w, hw, hw1⟩ : ∃ w ∈ cls0 π, w ∉ ({0, v' - v} : Finset (ZMod n)) := by
    by_contra! hc
    exact absurd ((card_le_card hc).trans card_le_two) (by omega)
  simp only [mem_insert, mem_singleton, not_or] at hw1
  have h1 : π (v + w) = π v := by rw [map_add, mem_cls0.1 hw, add_zero]
  have h2 : v + w ≠ v := by simpa using hw1.1
  have h4 : v + w ≠ v' := fun h => hw1.2 (by rw [← h]; ring)
  rcases h with h | h <;> rcases h' with h' | h'
  · exact hne ((h' v hv).1 ((h v rfl).2 rfl))
  · exact h2 ((h _ h1).1 ((h' _ (h1.trans hv)).2 h4))
  · exact h4 ((h' _ (h1.trans hv)).1 ((h _ h1).2 h2))
  · exact ((h v rfl).1 ((h' v hv).2 hne)) rfl

open Classical in
/-- There are at most `M` marked notes. -/
theorem card_marked_le [NeZero M] {A : Finset (ZMod n)} (h3 : 2 < #(cls0 π)) :
    #(univ.filter fun v => Marked π A v) ≤ M := by
  conv_rhs => rw [← ZMod.card M, ← card_univ]
  refine card_le_card_of_injOn π (fun _ _ => by simp) fun v hv v' hv' h => ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hv'
  exact hv.eq h3 hv' h

/-- **The difference of two marked notes**, given a symmetry of the web whose order is a power of
`q`, that fixes the note 0 and not all its class. -/
theorem nsmul_sub_eq_zero_of_marked [NeZero M] {q k : ℕ} (hq : q.Prime) (hMq : M < q)
    (hcard : #(cls0 π) = q + 1) {A : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
    (hw : ∀ y z, z - y ∈ A ↔ b z - a y ∈ A) (ha : ∀ x y, π x = π y ↔ π (a x) = π (a y))
    (hak : a ^ q ^ k = 1) (hbk : b ^ q ^ k = 1) (h0 : a 0 = 0)
    (hne : ∃ x, π x = 0 ∧ a x ≠ x) {v v' : ZMod n} (hv : Marked π A v) (hv' : Marked π A v') :
    M • (v - v') = 0 := by
  classical
  have h3 : 2 < #(cls0 π) := by have := hq.two_le; omega
  have hsurj : Function.Surjective π := ZMod.ringHom_surjective π
  -- `a` keeps each class
  have hcl : ∀ y, π (a y) = π y := by
    intro y
    set f : ZMod M → ZMod M := fun r => π (a (Function.surjInv hsurj r)) with hf
    have hfy : ∀ y, f (π y) = π (a y) := fun y =>
      (ha _ _).1 (Function.surjInv_eq hsurj (π y))
    have hit : ∀ i y, f^[i] (π y) = π ((a ^ i) y) := fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih => intro y; rw [Function.iterate_succ_apply', ih, hfy, pow_succ']; rfl
    rw [← hfy]
    refine apply_eq_of_iterate_mem hq (k := k) (by rw [hit, hak]; rfl) univ ?_ fun _ => mem_univ _
    rwa [card_univ, ZMod.card]
  -- a line with a fixed marked note is fixed
  have hline : ∀ x w, a x = x → Marked π A w → b (x + w) = x + w := by
    intro x w hx hm
    have hit : ∀ i, Marked π A (b^[i] (x + w) - x) := fun i => by
      induction i with
      | zero => simpa using hm
      | succ i ih =>
        have := marked_sub_of hw ha ih
        rwa [hx, ← Function.iterate_succ_apply' b] at this
    refine apply_eq_of_iterate_mem hq (k := k)
      (by rw [← Equiv.Perm.coe_pow, hbk]; rfl)
      ((univ.filter fun v => Marked π A v).image (x + ·))
      ((card_image_le.trans (card_marked_le h3)).trans_lt hMq) fun i => ?_
    exact mem_image.2 ⟨_, by simpa using hit i, by simp⟩
  -- the fixed notes are kept by the translation by `v - v'`
  have hfix : ∀ x, a x = x → a (x + (v - v')) = x + (v - v') := by
    intro x hx
    have h1 := hline x v hx hv
    have h2 : Marked π A (x + v - (x + (v - v'))) := by convert hv' using 1; ring
    have h4 := marked_sub_of hw ha h2
    rw [h1] at h4
    have h5 := h4.eq h3 h2 (by rw [map_sub, hcl, ← map_sub])
    exact sub_right_injective h5
  have hfixn : ∀ i : ℕ, a (i • (v - v')) = i • (v - v') := fun i => by
    induction i with
    | zero => simpa using h0
    | succ i ih => rw [succ_nsmul]; exact hfix _ ih
  -- in the class of 0, only 0 is fixed
  by_contra hM
  obtain ⟨x, hx, hax⟩ := hne
  have hS : ∀ x, (π (a x) = 0) ↔ (π x = 0) := fun x => by rw [hcl]
  have hz : π (M • (v - v')) = 0 := by rw [map_nsmul]; simp
  refine hax (congrArg Subtype.val (apply_eq_of_two_fixed (α := {x // π x = 0})
    (f := a.subtypePerm hS) (q := q) (k := k) hq ?_ ?_ (x := ⟨0, map_zero π⟩)
    (y := ⟨M • (v - v'), hz⟩) ?_ (Subtype.ext h0) (Subtype.ext (hfixn M)) ⟨x, hx⟩))
  · rw [Fintype.card_subtype, ← hcard]; rfl
  · rw [Equiv.Perm.subtypePerm_pow]
    exact Equiv.ext fun x => Subtype.ext (by simp [hak])
  · exact fun h => hM (congrArg Subtype.val h).symm

end Marked

/-! ### The group -/

section Group

variable {n M : ℕ} [NeZero n] {π : ZMod n →+* ZMod M}
  {G : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n))}

/-- **An element whose order is a power of `q`** in a group that carries 0 to 0 and each other note
of the class of 0 to each other one, `q` in number: it moves a note of this class. -/
theorem exists_pow_prime_pow_eq_one {q : ℕ} (hq : q.Prime) (hcard : #(cls0 π) = q + 1)
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p') :
    ∃ g ∈ G, ∃ k : ℕ, g ^ q ^ k = 1 ∧ g.1 0 = 0 ∧ ∃ x, π x = 0 ∧ g.1 x ≠ x := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let S : Subgroup (Equiv.Perm (ZMod n) × Equiv.Perm (ZMod n)) :=
    { carrier := {g | g ∈ G ∧ g.1 0 = 0}
      one_mem' := ⟨one_mem _, rfl⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        change a.1 (b.1 0) = 0; rw [hb.2, ha.2]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        change a.1⁻¹ 0 = 0; rw [Equiv.Perm.inv_eq_iff_eq, ha.2]⟩ }
  have hS : ∀ g ∈ S, ∀ x, (π (g.1 x) = 0 ∧ g.1 x ≠ 0) ↔ (π x = 0 ∧ x ≠ 0) := fun g hg x => by
    have h1 := hG g hg.1 x 0
    rw [hg.2, map_zero] at h1
    have h3 : g.1 x = 0 ↔ x = 0 := by
      conv_lhs => rw [← hg.2]
      exact g.1.injective.eq_iff
    rw [ne_eq, ne_eq, h1, h3]
  let ψ : S →* Equiv.Perm {x // π x = 0 ∧ x ≠ 0} :=
    { toFun := fun g => g.1.1.subtypePerm (hS g.1 g.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hΩ : Nat.card {x // π x = 0 ∧ x ≠ 0} = q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (univ.filter fun x => π x = 0 ∧ x ≠ 0) = (cls0 π).erase 0 := by
      ext x; simp [cls0, and_comm]
    rw [this, card_erase_of_mem (mem_cls0.2 (map_zero π)), hcard, Nat.add_sub_cancel]
  have : Nonempty {x // π x = 0 ∧ x ≠ 0} := (Nat.card_pos_iff.1 (hΩ ▸ hq.pos)).1
  have htr : MulAction.IsPretransitive ψ.range {x // π x = 0 ∧ x ≠ 0} := ⟨fun x y => by
    obtain ⟨g, hg, h0, hxy⟩ := h2 x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2
    exact ⟨⟨ψ ⟨g, hg, h0⟩, ⟨_, rfl⟩⟩, Subtype.ext hxy⟩⟩
  have hdvd : q ∣ Nat.card ψ.range := by
    rw [← hΩ]
    rw [← MulAction.index_stabilizer_of_transitive ψ.range (Classical.arbitrary _)]
    exact Subgroup.index_dvd_card _
  obtain ⟨⟨_, s, rfl⟩, hr⟩ := exists_prime_orderOf_dvd_card' q hdvd
  have hr' : orderOf (ψ s) = q := by rwa [← Subgroup.orderOf_coe] at hr
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos s).ne' q hq.ne_one
  refine ⟨(s ^ m).1, (s ^ m).2.1, k, ?_, (s ^ m).2.2, ?_⟩
  · have : (s ^ m) ^ q ^ k = 1 := by rw [← pow_mul, mul_comm, ← hkm, pow_orderOf_eq_one]
    simpa using congrArg Subtype.val this
  · by_contra! hc
    have h3 : ψ s ^ m = 1 := by
      rw [← map_pow]
      exact Equiv.ext fun x => Subtype.ext (hc x.1 x.2.1)
    exact hm (hr' ▸ orderOf_dvd_of_pow_eq_one h3)

variable [NeZero M] {A : Finset (ZMod n)} {q : ℕ}

/-- The differences of the marked notes, for a group. -/
theorem nsmul_sub_eq_zero (hq : q.Prime) (hMq : M < q) (hcard : #(cls0 π) = q + 1)
    (hA : G ≤ webGroup (A : Set (ZMod n)))
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    {v v' : ZMod n} (hv : Marked π A v) (hv' : Marked π A v') : M • (v - v') = 0 := by
  obtain ⟨g, hg, k, hgk, h0, hx⟩ := exists_pow_prime_pow_eq_one hq hcard hG h2
  exact nsmul_sub_eq_zero_of_marked hq hMq hcard (fun y z => hA hg y z) (hG g hg)
    (congrArg Prod.fst hgk) (congrArg Prod.snd hgk) h0 hx hv hv'

omit [NeZero M] in
/-- `M x = 0` when `x` is a multiple of `j`, `n = M j`. -/
theorem exists_eq_mul_of_nsmul {j : ℕ} (hn : n = M * j) (hM : M ≠ 0) {x : ZMod n}
    (hx : M • x = 0) : ∃ t : ℕ, x = (j * t : ℕ) := by
  have h1 : n ∣ M * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx]
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hM)
    ((dvd_of_eq hn.symm).trans h1)
  exact ⟨t, by rw [← ht, ZMod.natCast_zmod_val]⟩

/-- **Two marked notes: `M` does not divide the number of notes of a class.** -/
theorem not_dvd_of_marked (hn : n = M * (q + 1)) (hq : q.Prime) (hMq : M < q)
    (hcard : #(cls0 π) = q + 1) (hA : G ≤ webGroup (A : Set (ZMod n)))
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    {v v' : ZMod n} (hv : Marked π A v) (hv' : Marked π A v') (hne : v ≠ v') : ¬ M ∣ q + 1 := by
  intro hd
  obtain ⟨t, ht⟩ := exists_eq_mul_of_nsmul hn (NeZero.ne M)
    (nsmul_sub_eq_zero hq hMq hcard hA hG h2 hv hv')
  refine hne (hv.eq (by have := hq.two_le; omega) hv' ?_)
  rw [← sub_eq_zero, ← map_sub, ht, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd.mul_right t

/-- **Two marked notes: a second system of parts.** -/
theorem keeps_nsmul_of_marked (hM : M.Prime) (hn : n = M * (q + 1)) (hq : q.Prime) (hMq : M < q)
    (hcard : #(cls0 π) = q + 1) (hA : G ≤ webGroup (A : Set (ZMod n)))
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    {v v' : ZMod n} (hv : Marked π A v) (hv' : Marked π A v') (hne : v ≠ v') :
    ∀ g ∈ G, ∀ x y, M • (x - y) = 0 ↔ M • (g.1 x - g.1 y) = 0 := by
  have hmk := fun {v v'} => nsmul_sub_eq_zero (v := v) (v' := v') hq hMq hcard hA hG h2
  have : Fact M.Prime := ⟨hM⟩
  set δ := v - v' with hδ
  -- the multiples of `δ`
  have hmul : ∀ x : ZMod n, M • x = 0 → ∃ i : ℕ, x = i • δ := by
    intro x hx
    obtain ⟨s, rfl⟩ := exists_eq_mul_of_nsmul hn hM.ne_zero hx
    obtain ⟨t, ht⟩ := exists_eq_mul_of_nsmul hn hM.ne_zero (hmk hv hv')
    have ht0 : (t : ZMod M) ≠ 0 := fun h0 => by
      obtain ⟨r, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
      refine hne (sub_eq_zero.1 (ht.trans ?_))
      rw [ZMod.natCast_eq_zero_iff, hn]
      exact ⟨r, by ring⟩
    refine ⟨((s : ZMod M) * (t : ZMod M)⁻¹).val, ?_⟩
    rw [hδ, ht, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, hn]
    have h1 : s ≡ ((s : ZMod M) * (t : ZMod M)⁻¹).val * t [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
        inv_mul_cancel_right₀ ht0]
    have h3 := h1.mul_left' (q + 1)
    rw [mul_comm (q + 1) M] at h3
    convert h3 using 1
    ring
  have fwd : ∀ g ∈ G, ∀ x y, M • (x - y) = 0 → M • (g.1 x - g.1 y) = 0 := by
    intro g hg x y hxy
    have hstep : ∀ x, M • (g.1 (x + δ) - g.1 x) = 0 := fun x => by
      have hw : ∀ y z, z - y ∈ A ↔ g.2 z - g.1 y ∈ A := fun y z => hA hg y z
      have h3 := marked_sub_of (x := x) (z := x + v) hw (hG g hg) (by simpa using hv)
      have h4 := marked_sub_of (x := x + δ) (z := x + v) hw (hG g hg)
        (by convert hv' using 1; rw [hδ]; ring)
      have := hmk h3 h4
      rwa [sub_sub_sub_cancel_left] at this
    obtain ⟨i, hi⟩ := hmul _ hxy
    obtain rfl : x = y + i • δ := by rw [← hi]; ring
    clear hxy hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h3 := hstep (y + i • δ)
      rw [add_assoc, ← succ_nsmul] at h3
      have := congrArg₂ (· + ·) h3 ih
      rw [← smul_add, sub_add_sub_cancel, add_zero] at this
      exact this
  refine fun g hg x y => ⟨fwd g hg x y, fun h => ?_⟩
  simpa using fwd g⁻¹ (inv_mem hg) _ _ h

/-! ### The pieces -/

/-- **The pieces of the chord.** -/
theorem piece_cases (hq : q.Prime) (hMq : M < q) (hcard : #(cls0 π) = q + 1)
    (hA : G ≤ webGroup (A : Set (ZMod n)))
    (hG : ∀ g ∈ G, ∀ x y, π x = π y ↔ π (g.1 x) = π (g.1 y))
    (h2 : ∀ p p', π p = 0 → π p' = 0 → p ≠ 0 → p' ≠ 0 → ∃ g ∈ G, g.1 0 = 0 ∧ g.1 p = p')
    (r : ZMod n) : (∀ u, π u = π r → u ∈ A) ∨ (∀ u, π u = π r → u ∉ A) ∨
      ∃ v, π v = π r ∧ Marked π A v := by
  classical
  -- the number of notes of the pieces
  let N : ZMod M → ℕ := fun s => #(A.filter fun u => π u = s)
  have hN : ∀ z, N (π z) = #((cls0 π).filter fun y => z - y ∈ A) := fun z => by
    refine card_bij (fun u _ => z - u) (fun u hu => ?_) (fun u _ u' _ h => sub_right_injective h)
      fun y hy => ⟨z - y, ?_, sub_sub_cancel _ _⟩
    · rw [mem_filter] at hu
      rw [mem_filter, mem_cls0, map_sub, hu.2, sub_self, sub_sub_cancel]
      exact ⟨rfl, hu.1⟩
    · rw [mem_filter, mem_cls0] at hy
      rw [mem_filter, map_sub, hy.1, sub_zero]
      exact ⟨hy.2, rfl⟩
  have hNg : ∀ g ∈ G, g.1 0 = 0 → ∀ z, N (π (g.2 z)) = N (π z) := fun g hg h0 z => by
    rw [hN, hN]
    symm
    have h1 : ∀ y, π (g.1 y) = 0 ↔ π y = 0 := fun y => by
      have := hG g hg y 0
      rw [h0, map_zero] at this
      exact this.symm
    refine card_bij (fun y _ => g.1 y) (fun y hy => ?_) (fun y _ y' _ h => g.1.injective h)
      fun y hy => ⟨g.1.symm y, ?_, by simp⟩
    · rw [mem_filter, mem_cls0] at hy ⊢
      exact ⟨(h1 y).2 hy.1, (hA hg y z).1 hy.2⟩
    · rw [mem_filter, mem_cls0] at hy ⊢
      refine ⟨by rw [← h1]; simpa using hy.1, (hA hg _ z).2 ?_⟩
      simpa using hy.2
  set s := N (π r) with hs
  let T : Finset (ZMod n) := A.filter fun z => N (π z) = s
  -- the lines through 0 and `p` that meet the class of 0 in `s` notes
  obtain ⟨l, hl⟩ : ∃ l, ∀ p ∈ (cls0 π).erase 0, #(T.filter fun z => z - p ∈ A) = l := by
    have h3 : ((cls0 π).erase 0).Nonempty := card_pos.1 (by
      rw [card_erase_of_mem (mem_cls0.2 (map_zero π)), hcard]; exact hq.pos)
    obtain ⟨p0, hp0⟩ := h3
    refine ⟨#(T.filter fun z => z - p0 ∈ A), fun p hp => ?_⟩
    rw [mem_erase, mem_cls0] at hp hp0
    obtain ⟨g, hg, h0, hgp⟩ := h2 p p0 hp.2 hp0.2 hp.1 hp0.1
    have h4 : ∀ z, z ∈ A ↔ g.2 z ∈ A := fun z => by simpa [h0] using hA hg 0 z
    have h5 : ∀ z, z - p ∈ A ↔ g.2 z - p0 ∈ A := fun z => by simpa [hgp] using hA hg p z
    refine card_bij (fun z _ => g.2 z) (fun z hz => ?_) (fun y _ y' _ h => g.2.injective h)
      fun z hz => ⟨g.2.symm z, ?_, by simp⟩
    · simp only [T, mem_filter] at hz ⊢
      exact ⟨⟨(h4 z).1 hz.1.1, by rw [hNg g hg h0]; exact hz.1.2⟩, (h5 z).1 hz.2⟩
    · simp only [T, mem_filter] at hz ⊢
      refine ⟨⟨(h4 _).2 (by simpa using hz.1.1), ?_⟩, (h5 _).2 (by simpa using hz.2)⟩
      rw [← hNg g hg h0]
      simpa using hz.1.2
  -- double counting
  have hcount : q * l = #T * (s - 1) := by
    have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (cls0 π).erase 0) (t := T) fun p z => z - p ∈ A
    simp only [bipartiteAbove, bipartiteBelow] at h3
    rw [sum_congr rfl hl, sum_const, card_erase_of_mem (mem_cls0.2 (map_zero π)), hcard,
      Nat.add_sub_cancel, smul_eq_mul] at h3
    rw [h3, sum_const_nat (m := s - 1)]
    intro z hz
    simp only [T, mem_filter] at hz
    have h4 : ((cls0 π).erase 0).filter (fun p => z - p ∈ A) =
        ((cls0 π).filter fun p => z - p ∈ A).erase 0 := by
      ext p; simp only [mem_filter, mem_erase]; tauto
    rw [h4, card_erase_of_mem (by simp [mem_cls0, hz.1]), ← hN, hz.2]
  have hT : #T = #(univ.filter fun r => N r = s) * s := by
    rw [card_eq_sum_card_fiberwise (f := π) (t := univ.filter fun r => N r = s)
      (fun z hz => by simpa [T] using (mem_filter.1 hz).2), sum_const_nat]
    intro r' hr'
    rw [mem_filter] at hr'
    rw [← hr'.2]
    congr 1
    ext z
    simp only [T, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, by rw [h.2]; exact hr'.2⟩, h.2⟩
  set e := #(univ.filter fun r => N r = s) with he
  have he0 : 0 < e := card_pos.2 ⟨π r, by simp [hs]⟩
  have heq : e < q := ((card_le_univ _).trans_eq (ZMod.card M)).trans_lt hMq
  have hsle : s ≤ q + 1 := by
    rw [hs, hN, ← hcard]
    exact card_filter_le _ _
  have hdvd : q ∣ s ∨ q ∣ s - 1 := by
    have h3 : q ∣ e * (s * (s - 1)) := ⟨l, by rw [hcount, hT]; ring⟩
    rcases (Nat.Prime.dvd_mul hq).1 h3 with h4 | h4
    · exact absurd (Nat.le_of_dvd he0 h4) (by omega)
    · exact (Nat.Prime.dvd_mul hq).1 h4
  have hq2 := hq.two_le
  have h4 : s = 0 ∨ s = 1 ∨ s = q ∨ s = q + 1 := by
    rcases hdvd with ⟨t, ht⟩ | ⟨t, ht⟩
    · rcases t with _ | _ | t
      · omega
      · omega
      · have : q * (t + 1 + 1) = q * t + 2 * q := by ring
        omega
    · rcases t with _ | _ | t
      · omega
      · omega
      · have : q * (t + 1 + 1) = q * t + 2 * q := by ring
        omega
  -- the class of `r`
  let C : Finset (ZMod n) := univ.filter fun u => π u = π r
  have hC : #C = q + 1 := by
    rw [← hcard]
    refine card_bij (fun u _ => u - r) (fun u hu => ?_) (fun u _ u' _ h => sub_left_injective h)
      fun y hy => ⟨y + r, ?_, by simp⟩
    · rw [mem_cls0, map_sub, (mem_filter.1 hu).2, sub_self]
    · rw [mem_cls0] at hy
      simp [C, hy]
  have hsC : #(C.filter (· ∈ A)) = s := by
    rw [hs]
    congr 1
    ext u
    simp [C, and_comm]
  have hsC' : #(C.filter (· ∉ A)) = q + 1 - s := by
    have := card_filter_add_card_filter_not (s := C) (· ∈ A)
    omega
  rcases h4 with h4 | h4 | h4 | h4
  · refine .inr (.inl fun u hu hu' => ?_)
    rw [h4, card_eq_zero] at hsC
    exact notMem_empty u (hsC ▸ by simp [C, hu, hu'])
  · obtain ⟨v, hv⟩ := card_eq_one.1 (hsC.trans h4)
    have hv' : ∀ u, (π u = π r ∧ u ∈ A) ↔ u = v := fun u => by
      have := Finset.ext_iff.1 hv u
      simpa [C] using this
    have hvr := ((hv' v).2 rfl).1
    exact .inr (.inr ⟨v, hvr, .inl fun u hu => by rw [← hv']; simp [hu, hvr]⟩)
  · obtain ⟨v, hv⟩ := card_eq_one.1 (hsC'.trans (by omega))
    have hv' : ∀ u, (π u = π r ∧ u ∉ A) ↔ u = v := fun u => by
      have := Finset.ext_iff.1 hv u
      simpa [C] using this
    have hvr := ((hv' v).2 rfl).1
    exact .inr (.inr ⟨v, hvr, .inr fun u hu => by rw [ne_eq, ← hv']; simp [hu, hvr]⟩)
  · refine .inl fun u hu => by_contra fun hu' => ?_
    rw [show q + 1 - s = 0 by omega, card_eq_zero] at hsC'
    exact notMem_empty u (hsC' ▸ by simp [C, hu, hu'])

end Group

end OrbitCover.Squarefree
