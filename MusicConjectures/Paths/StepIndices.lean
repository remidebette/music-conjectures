module

public import MusicConjectures.Paths.EachGenerates
public import MusicConjectures.Paths.EightNeighboursHost
public import MusicConjectures.Paths.EightNeighboursShared

/-!
# Eight neighbours on a note clock, by numbers of classes

In a finite cyclic group a subgroup is known by its index, and one subgroup is in another if the
index of the second divides that of the first (`EightSteps.le_iff_index_dvd`). So the conditions of
the theorems on eight neighbours can be written with divisors only.

* `EightSteps.ix x` is the number of classes modulo the step `x`, which is also the number of tours
  that `x` makes. `mem_iff_ix`, `add_self_mem_iff_ix`, `index_pair` and `index_three` say with these
  numbers when `x` or `2 x` is a multiple of `y`, and how many classes two or three steps leave.
* `EightSteps.SameClass y a b`: `a - b` or `a + b` is a multiple of `y`.
* `EightSteps.Four S a b c d`: the eight steps of `S` are `a`, `b`, `c`, `d` and their opposites,
and they generate the group.
* The theorems `EightSteps.Four.of_...` are earlier theorems in these words. For example
  `Four.of_side`: if `b`, `c` and `d` leave `M ≥ 25` classes and `a` has at most `3 M - 39`, the
  graph splits into four Hamilton cycles, up to a condition of parity.

`LargeNoteClocks.lean` uses them for every note clock of more than 18 400 notes.
-/

@[expose] public section

namespace EightSteps
open SimpleGraph PaperLib.SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A]

/-- The number of classes modulo a step, which is its number of tours. -/
noncomputable abbrev ix (x : A) : ℕ := (AddSubgroup.zmultiples x).index

section Cyclic
variable [Finite A]

omit [Finite A] in
theorem ix_mul_order (x : A) : ix x * addOrderOf x = Nat.card A := by
  rw [← Nat.card_zmultiples, mul_comm]; exact AddSubgroup.card_mul_index _

omit [Finite A] in
theorem ix_dvd (x : A) : ix x ∣ Nat.card A := ⟨_, (ix_mul_order x).symm⟩

theorem ix_pos (x : A) : 0 < ix x := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite

theorem eq_zero_of_card_dvd_ix {x : A} (h : Nat.card A ∣ ix x) : x = 0 := by
  have h1 := ix_mul_order x
  have h2 := Nat.le_of_dvd (ix_pos x) h
  have h3 := ix_pos x
  have h4 := addOrderOf_pos x
  have : addOrderOf x = 1 := by nlinarith
  exact AddMonoid.addOrderOf_eq_one_iff.1 this

variable [IsAddCyclic A]

/-- In a finite cyclic group, inclusion of subgroups is divisibility of their indices. -/
theorem le_iff_index_dvd {H K : AddSubgroup A} : H ≤ K ↔ K.index ∣ H.index := by
  refine ⟨AddSubgroup.index_dvd_of_le, fun h => ?_⟩
  have h1 := index_sup_eq_gcd H K
  rw [Nat.gcd_eq_right h] at h1
  have h2 : K = H ⊔ K := AddSubgroup.eq_of_le_of_card_ge le_sup_right (by
    have a := K.card_mul_index
    have b := (H ⊔ K).card_mul_index
    rw [h1, ← a] at b
    exact (Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite) b).le)
  exact h2 ▸ le_sup_left

theorem mem_iff_ix {x y : A} : x ∈ AddSubgroup.zmultiples y ↔ ix y ∣ ix x := by
  rw [← AddSubgroup.zmultiples_le, le_iff_index_dvd]

theorem mem_iff_index_dvd_ix {x : A} {K : AddSubgroup A} : x ∈ K ↔ K.index ∣ ix x := by
  rw [← AddSubgroup.zmultiples_le, le_iff_index_dvd]

theorem add_self_mem_iff {x : A} {K : AddSubgroup A} : x + x ∈ K ↔ K.index ∣ 2 * ix x := by
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.1 ‹IsAddCyclic A›
  obtain ⟨i, rfl⟩ : x ∈ AddSubgroup.zmultiples g := hg ▸ AddSubgroup.mem_top x
  have hK : K.index ∣ addOrderOf g := by
    rw [addOrderOf_eq_card_of_zmultiples_eq_top hg]; exact AddSubgroup.index_dvd_card _
  simp only
  rw [show i • g + i • g = (2 * i) • g by module, mem_iff_index_dvd_ix, ix, ix,
    AddSubgroup.index_zmultiples_zsmul hg, AddSubgroup.index_zmultiples_zsmul hg,
    show (2 * i).gcd (addOrderOf g) = (2 * i).natAbs.gcd (addOrderOf g) from rfl,
    show i.gcd (addOrderOf g) = i.natAbs.gcd (addOrderOf g) from rfl, Int.natAbs_mul,
    show (2 : ℤ).natAbs = 2 from rfl, ← Nat.gcd_mul_left, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
  exact and_congr_right fun _ => ⟨fun _ => hK.mul_left 2, fun _ => hK⟩

theorem add_self_mem_iff_ix {x y : A} :
    x + x ∈ AddSubgroup.zmultiples y ↔ ix y ∣ 2 * ix x := add_self_mem_iff

omit [Finite A] in
theorem index_pair (x y : A) : (AddSubgroup.closure {x, y}).index = (ix x).gcd (ix y) := by
  rw [← index_sup_eq_gcd, AddSubgroup.zmultiples_eq_closure, AddSubgroup.zmultiples_eq_closure,
    ← AddSubgroup.closure_union, Set.singleton_union]

omit [Finite A] in
theorem index_three (x y z : A) :
    (AddSubgroup.closure {x, y, z}).index = (ix x).gcd ((ix y).gcd (ix z)) := by
  rw [← index_pair, ← index_sup_eq_gcd, AddSubgroup.zmultiples_eq_closure,
    ← AddSubgroup.closure_union, Set.singleton_union]

/-- Two steps in one class modulo `y`, or in opposite ones. -/
def SameClass (y a b : A) : Prop :=
  a - b ∈ AddSubgroup.zmultiples y ∨ a + b ∈ AddSubgroup.zmultiples y

omit [Finite A] in
theorem SameClass.gcd {y a b : A} (h : SameClass y a b) :
    (ix a).gcd (ix y) = (ix b).gcd (ix y) := by
  rw [← index_sup_eq_gcd, ← index_sup_eq_gcd]
  have ha := AddSubgroup.mem_sup_left (T := AddSubgroup.zmultiples y) (AddSubgroup.mem_zmultiples a)
  have hb := AddSubgroup.mem_sup_left (T := AddSubgroup.zmultiples y) (AddSubgroup.mem_zmultiples b)
  congr 1
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [AddSubgroup.zmultiples_le] <;> rcases h with h | h
  · simpa using add_mem (AddSubgroup.mem_sup_right h) hb
  · simpa using sub_mem (AddSubgroup.mem_sup_right h) hb
  · simpa using sub_mem ha (AddSubgroup.mem_sup_right h)
  · simpa using sub_mem (AddSubgroup.mem_sup_right h) ha

omit [Finite A] [IsAddCyclic A] in
theorem SameClass.symm {y a b : A} (h : SameClass y a b) : SameClass y b a :=
  h.imp (fun h => by rw [← neg_sub]; exact neg_mem h) fun h => by rwa [add_comm]

omit [Finite A] in
/-- A step with an even number of classes is twice a note. -/
theorem exists_add_self {x : A} (h : Even (ix x)) : ∃ z, z + z = x := by
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.1 ‹IsAddCyclic A›
  obtain ⟨i, rfl⟩ : x ∈ AddSubgroup.zmultiples g := hg ▸ AddSubgroup.mem_top x
  simp only at h ⊢
  rw [ix, AddSubgroup.index_zmultiples_zsmul hg, even_iff_two_dvd] at h
  obtain ⟨j, rfl⟩ : (2 : ℤ) ∣ i :=
    (by exact_mod_cast h : (2 : ℤ) ∣ (i.gcd (addOrderOf g) : ℤ)).trans (Int.gcd_dvd_left _ _)
  exact ⟨j • g, by module⟩

end Cyclic

/-- Eight steps that generate the group are `a`, `b`, `c`, `d` and their opposites. -/
structure Four (S : Finset A) (a b c d : A) : Prop where
  eight : S.card = 8
  neg : ∀ x ∈ S, -x ∈ S
  gen : AddSubgroup.closure (S : Set A) = ⊤
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  hd : d ∈ S
  ab : Steps a b
  ac : Steps a c
  ad : Steps a d
  bc : Steps b c
  bd : Steps b d
  cd : Steps c d

namespace Four
variable {S : Finset A} {a b c d : A}

theorem swap (h : Four S a b c d) : Four S b a c d :=
  ⟨h.eight, h.neg, h.gen, h.hb, h.ha, h.hc, h.hd, h.ab.symm, h.bc, h.bd, h.ac, h.ad, h.cd⟩

theorem swap' (h : Four S a b c d) : Four S a c b d :=
  ⟨h.eight, h.neg, h.gen, h.ha, h.hc, h.hb, h.hd, h.ac, h.ab, h.ad, h.bc.symm, h.cd, h.bd⟩

theorem swap'' (h : Four S a b c d) : Four S a b d c :=
  ⟨h.eight, h.neg, h.gen, h.ha, h.hb, h.hd, h.hc, h.ab, h.ad, h.ac, h.bd, h.bc, h.cd.symm⟩

/-- The last step first. -/
theorem last (h : Four S a b c d) : Four S d a b c := h.swap''.swap'.swap

theorem mem_iff [DecidableEq A] (h : Four S a b c d) (x : A) :
    x ∈ S ↔ (x = a ∨ x = b ∨ x = c ∨ x = d) ∨ (-x = a ∨ -x = b ∨ -x = c ∨ -x = d) :=
  EdgeColours.mem_iff_of_eight h.eight h.neg h.ha h.hb h.hc h.hd h.ab h.cd h.ac h.ad h.bc h.bd x

theorem own (h : Four S a b c d) : ∀ x ∈ S, x + x ≠ 0 := by
  classical
  intro x hx e
  have e' : ∀ {y : A}, y + y ≠ 0 → x ≠ y ∧ -x ≠ y := fun {y} hy =>
    ⟨fun h => hy (h ▸ e), fun h => hy (by rw [← h, ← neg_add, e, neg_zero])⟩
  have h1 := e' h.ab.left
  have h2 := e' h.ab.right
  have h3 := e' h.cd.left
  have h4 := e' h.cd.right
  have := (h.mem_iff x).1 hx
  tauto

theorem zero (h : Four S a b c d) : 0 ∉ S := fun h0 => h.own 0 h0 (add_zero 0)

theorem closure_rest [DecidableEq A] (h : Four S a b c d) :
    AddSubgroup.closure ((S \ {a, -a} : Finset A) : Set A) = AddSubgroup.closure {b, c, d} := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 fun x hx => ?_)
    (AddSubgroup.closure_mono ?_)
  · have hx := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have sub : ∀ {y : A}, y ∈ ({b, c, d} : Set A) → y ∈ AddSubgroup.closure {b, c, d} :=
      fun h => AddSubgroup.subset_closure h
    have sub' : ∀ {y : A}, -x = y → y ∈ ({b, c, d} : Set A) →
        x ∈ AddSubgroup.closure {b, c, d} := fun e h => neg_mem_iff.1 (e ▸ sub h)
    rcases (h.mem_iff x).1 hx.1 with (e | e | e | e) | (e | e | e | e)
    · exact absurd e hx.2.1
    · exact sub (by simp [e])
    · exact sub (by simp [e])
    · exact sub (by simp [e])
    · exact absurd (neg_eq_iff_eq_neg.1 e) hx.2.2
    · exact sub' e (by simp)
    · exact sub' e (by simp)
    · exact sub' e (by simp)
  · have out : ∀ {y : A}, y ∈ S → Steps a y → y ∈ ((S \ {a, -a} : Finset A) : Set A) := by
      intro y hy st
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hy, st.ne.symm, fun e => st.ne_neg (by rw [e, add_neg_cancel])⟩
    rintro x (rfl | rfl | rfl)
    exacts [out h.hb h.ab, out h.hc h.ac, out h.hd h.ad]

theorem closure_rest_two [DecidableEq A] (h : Four S a b c d) :
    AddSubgroup.closure (((S \ {a, -a}) \ {b, -b} : Finset A) : Set A) =
      AddSubgroup.closure {c, d} := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 fun x hx => ?_)
    (AddSubgroup.closure_mono ?_)
  · have hx := Finset.mem_coe.1 hx
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have sub : ∀ {y : A}, y ∈ ({c, d} : Set A) → y ∈ AddSubgroup.closure {c, d} :=
      fun h => AddSubgroup.subset_closure h
    have sub' : ∀ {y : A}, -x = y → y ∈ ({c, d} : Set A) →
        x ∈ AddSubgroup.closure {c, d} := fun e h => neg_mem_iff.1 (e ▸ sub h)
    rcases (h.mem_iff x).1 hx.1.1 with (e | e | e | e) | (e | e | e | e)
    · exact absurd e hx.1.2.1
    · exact absurd e hx.2.1
    · exact sub (by simp [e])
    · exact sub (by simp [e])
    · exact absurd (neg_eq_iff_eq_neg.1 e) hx.1.2.2
    · exact absurd (neg_eq_iff_eq_neg.1 e) hx.2.2
    · exact sub' e (by simp)
    · exact sub' e (by simp)
  · have out : ∀ {y : A}, y ∈ S → Steps a y → Steps b y →
        y ∈ (((S \ {a, -a}) \ {b, -b} : Finset A) : Set A) := by
      intro y hy st st'
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨⟨hy, st.ne.symm, fun e => st.ne_neg (by rw [e, add_neg_cancel])⟩, st'.ne.symm,
        fun e => st'.ne_neg (by rw [e, add_neg_cancel])⟩
    rintro x (rfl | rfl)
    exacts [out h.hc h.ac h.bc, out h.hd h.ad h.bd]

theorem closure_all (h : Four S a b c d) : AddSubgroup.closure {a, b, c, d} = ⊤ := by
  classical
  rw [eq_top_iff, ← h.gen, AddSubgroup.closure_le]
  intro x hx
  have sub : ∀ {y : A}, y ∈ ({a, b, c, d} : Set A) → y ∈ AddSubgroup.closure {a, b, c, d} :=
    fun h => AddSubgroup.subset_closure h
  rcases (h.mem_iff x).1 hx with e | e
  · exact sub e
  · exact neg_mem_iff.1 (sub e)

variable [Finite A] [IsAddCyclic A]

omit [Finite A] in
/-- The four numbers of classes have no common divisor. -/
theorem gcd_eq (h : Four S a b c d) : (ix a).gcd ((ix b).gcd ((ix c).gcd (ix d))) = 1 := by
  rw [← index_three, ← index_sup_eq_gcd, AddSubgroup.zmultiples_eq_closure,
    ← AddSubgroup.closure_union, Set.singleton_union, h.closure_all, AddSubgroup.index_top]

omit [IsAddCyclic A] in
/-- A step is not its own opposite: it has order 3 or more. -/
theorem three_le (h : Four S a b c d) : 3 * ix a ≤ Nat.card A := by
  have h1 := ix_mul_order a
  have h2 := addOrderOf_pos a
  have h3 : 3 ≤ addOrderOf a := by
    by_contra h4
    refine h.ab.left ?_
    rcases (by omega : addOrderOf a = 1 ∨ addOrderOf a = 2) with e | e
    · rw [AddMonoid.addOrderOf_eq_one_iff.1 e, add_zero]
    · rw [← two_nsmul, ← e, addOrderOf_nsmul_eq_zero]
  rw [← h1, mul_comm]; exact Nat.mul_le_mul_left _ h3

/-- The conclusion: four Hamilton cycles. -/
abbrev Goal (S : Finset A) : Prop := IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4

omit [IsAddCyclic A] in
theorem order_le_iff (x : A) (k : ℕ) : k ≤ addOrderOf x ↔ k * ix x ≤ Nat.card A := by
  rw [← ix_mul_order x, mul_comm (ix x)]
  exact (Nat.mul_le_mul_right_iff (ix_pos x)).symm

omit [IsAddCyclic A] in
theorem of_one (h : Four S a b c d) (one : ix a = 1) : Goal S := by
  classical
  exact isHamiltonDecomposableInto_of_generator h.eight h.zero h.neg h.ha
    (AddSubgroup.index_eq_one.1 one)

omit [Finite A] in
/-- The numbers of classes and of elements of the subgroup of three of the steps. -/
theorem card_rest (x y z : A) : Nat.card (AddSubgroup.closure {x, y, z}) *
    (ix x).gcd ((ix y).gcd (ix z)) = Nat.card A := by
  rw [← index_three]; exact AddSubgroup.card_mul_index _

theorem le_card_rest {x y z : A} {k : ℕ}
    (h : k * (ix x).gcd ((ix y).gcd (ix z)) ≤ Nat.card A) :
    k ≤ Nat.card (AddSubgroup.closure {x, y, z}) := by
  rw [← card_rest x y z] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.gcd_pos_of_pos_left _ (ix_pos x))

theorem of_index_three (h : Four S a b c d) (three : ix a = 3)
    (ne : (ix b).gcd ((ix c).gcd (ix d)) ≠ 1)
    (size : 19 * (ix b).gcd ((ix c).gcd (ix d)) ≤ Nat.card A) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_index_three h.eight h.zero h.neg h.gen h.ha three ?_ ?_
  · rw [h.closure_rest, ne_eq, ← AddSubgroup.index_eq_one, index_three]; exact ne
  · rw [h.closure_rest]; exact le_card_rest size

/-- Room, or small layers: `M` is the number of classes of the three other steps. -/
theorem of_side (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (one : ix a ≠ 1) (h25 : 25 ≤ M) (le : ix a + 39 ≤ 3 * M)
    (parity : Odd (ix a) ∨ Even (ix b)) : Goal S := by
  classical
  have card := card_rest b c d
  rw [hM] at card
  rcases Nat.lt_or_ge (Nat.card (AddSubgroup.closure {b, c, d})) 29 with small | large
  · refine isHamiltonDecomposableInto_of_smallLayers h.eight h.zero h.neg h.gen h.ha ⟨?_, ?_, ?_⟩
    · rw [h.closure_rest]; omega
    · rw [h.closure_rest, ne_eq, ← AddSubgroup.index_eq_one, index_three]; omega
    · rw [h.closure_rest, index_three, hM]; change ix a ≤ _; omega
  · refine isHamiltonDecomposableInto_of_hasRoom h.eight h.zero h.neg h.gen h.ha
      ⟨one, ?_, ?_, parity.imp_right fun even => ?_⟩
    · rw [h.closure_rest, index_three, hM]; change ix a + 3 ≤ _ ∨ _ ∨ 22 ≤ ix a ∧ ix a + 39 ≤ _
      omega
    · rw [h.closure_rest]; exact large
    · obtain ⟨z, hz⟩ := exists_add_self even
      refine ⟨z, ?_⟩
      rw [hz, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h.hb, h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel])⟩

/-- Room, or long layers. `M` is the number of classes of the three other steps: 18 or more, or odd
and 7 or more. -/
theorem of_layers (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (one : ix a ≠ 1) (h7 : 7 ≤ M) (h18 : 18 ≤ M ∨ Odd M)
    (size : (6 * ix a + 17) * M ≤ Nat.card A) (parity : Odd (ix a) ∨ Even (ix b)) : Goal S := by
  classical
  have card := le_card_rest (x := b) (y := c) (z := d) (hM.symm ▸ size)
  have half : Even (ix b) → ∃ x, x + x ∈ S \ {a, -a} := fun even => by
    obtain ⟨z, hz⟩ := exists_add_self even
    refine ⟨z, ?_⟩
    rw [hz, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h.hb, h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel])⟩
  have a0 := ix_pos a
  rcases Nat.lt_or_ge M (ix a + 3) with far | near
  · refine isHamiltonDecomposableInto_of_longLayers h.eight h.zero h.neg h.gen h.ha ?_
    rw [LongLayers, h.closure_rest, index_three, hM]
    change Odd (ix a) ∧ _ ∧ _ ∧ 3 ≤ ix a ∧ 6 * ix a + 11 ≤ _ ∧ 2 * ix a + 27 ≤ _ ∨
      Odd (ix a) ∧ _ ∧ _ ∧ 17 ≤ ix a ∧ 6 * ix a ≤ _ ∨
      Even (ix a) ∧ _ ∧ _ ∧ 4 ≤ ix a ∧ _ ∧ 6 * ix a + 5 ≤ _ ∧ 2 * ix a + 25 ≤ _
    rcases Nat.even_or_odd (ix a) with even | odd
    · have oM : Odd M := by
        by_contra e
        have all := h.gcd_eq
        rw [hM] at all
        have := Nat.dvd_gcd even.two_dvd (Nat.not_odd_iff_even.1 e).two_dvd
        omega
      exact Or.inr (Or.inr ⟨even, oM, by omega, by omega,
        half (parity.resolve_left (Nat.not_odd_iff_even.2 even)), by omega, by omega⟩)
    · rcases Nat.even_or_odd M with eM | oM
      · have := h18.resolve_right (Nat.not_odd_iff_even.2 eM)
        have : ix a ≠ 16 := by rintro e; rw [e] at odd; exact absurd odd (by decide)
        exact Or.inr (Or.inl ⟨odd, eM, by omega, by omega, by omega⟩)
      · exact Or.inl ⟨odd, oM, by omega, by omega, by omega, by omega⟩
  · refine isHamiltonDecomposableInto_of_hasRoom h.eight h.zero h.neg h.gen h.ha
      ⟨one, Or.inl ?_, ?_, parity.imp_right half⟩
    · rw [h.closure_rest, index_three, hM]; exact near
    · rw [h.closure_rest]; omega

/-- Three layers or more, their number `M` odd, and long. If `a` has an even number of classes,
either `M` is 5 or more, or none of the others is a multiple of `a`. -/
theorem of_odd_layers (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (h3 : 3 ≤ ix a) (odd : Odd M) (m3 : 3 ≤ M) (size : (6 * ix a + 29) * M ≤ Nat.card A)
    (parity : Odd (ix a) ∨ Even (ix b) ∧ (5 ≤ M ∨ min (ix a) 11 * ix a * M ≤ Nat.card A ∧
      ¬ ix a ∣ ix b ∧ ¬ ix a ∣ ix c ∧ ¬ ix a ∣ ix d)) : Goal S := by
  classical
  have card := le_card_rest (x := b) (y := c) (z := d) (hM.symm ▸ size)
  have iM : (AddSubgroup.closure ((S \ {a, -a} : Finset A) : Set A)).index = M := by
    rw [h.closure_rest, index_three, hM]
  have half : Even (ix b) → ∃ x, x + x ∈ S \ {a, -a} := fun even => by
    obtain ⟨z, hz⟩ := exists_add_self even
    refine ⟨z, ?_⟩
    rw [hz, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h.hb, h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel])⟩
  have ia : (AddSubgroup.zmultiples a).index = ix a := rfl
  rcases Nat.even_or_odd (ix a) with even | odda
  · obtain ⟨evenb, par⟩ := parity.resolve_left (Nat.not_odd_iff_even.2 even)
    have a4 : 4 ≤ ix a := by
      obtain ⟨j, hj⟩ := even
      omega
    rcases par with m5 | ⟨size', nb, nc, nd⟩
    · refine isHamiltonDecomposableInto_of_longLayers h.eight h.zero h.neg h.gen h.ha ?_
      rw [LongLayers, iM, h.closure_rest]
      exact Or.inr (Or.inr ⟨even, odd, m5, a4, half evenb, by omega, by omega⟩)
    · have card' := le_card_rest (x := b) (y := c) (z := d) (hM.symm ▸ size')
      refine isHamiltonDecomposableInto_of_leafTour h.eight h.zero h.neg h.gen h.ha even a4
        (iM ▸ odd) (iM ▸ m3) (half evenb) (by rwa [h.closure_rest])
        (by rw [h.closure_rest]; omega) fun x hx m => ?_
      have hx := Finset.mem_sdiff.1 hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have key : ∀ {y : A}, x = y ∨ -x = y → ¬ ix a ∣ ix y → False := by
        rintro y (rfl | rfl) n
        exacts [n (mem_iff_ix.1 m), n (mem_iff_ix.1 (neg_mem m))]
      rcases (h.mem_iff x).1 hx.1 with (e | e | e | e) | (e | e | e | e)
      exacts [hx.2.1 e, key (Or.inl e) nb, key (Or.inl e) nc, key (Or.inl e) nd,
        hx.2.2 (neg_eq_iff_eq_neg.1 e), key (Or.inr e) nb, key (Or.inr e) nc, key (Or.inr e) nd]
  · refine isHamiltonDecomposableInto_of_longLayers h.eight h.zero h.neg h.gen h.ha ?_
    rw [LongLayers, iM, h.closure_rest]
    exact Or.inl ⟨odda, odd, m3, h3, by omega, by omega⟩

/-- More tours than three cycles can join, in `M` layers of 125 elements or more, and of
`6 n - 18 M + 71` or more, if `a` has `n` classes. -/
theorem of_rounds (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (m4 : 4 ≤ M) (n21 : 21 ≤ ix a) (size : (6 * ix a + 71) * M ≤ Nat.card A + 18 * M * M)
    (size' : 125 * M ≤ Nat.card A) (parity : Odd (ix a) ∨ Even (ix b)) : Goal S := by
  classical
  have card := card_rest b c d
  rw [hM] at card
  have iM : (AddSubgroup.closure ((S \ {a, -a} : Finset A) : Set A)).index = M := by
    rw [h.closure_rest, index_three, hM]
  have ia : (AddSubgroup.zmultiples a).index = ix a := rfl
  rw [← card] at size size'
  have large := Nat.le_of_mul_le_mul_right size' (show 0 < M by omega)
  have long : 6 * ix a + 71 ≤ Nat.card (AddSubgroup.closure {b, c, d}) + 18 * M :=
    Nat.le_of_mul_le_mul_right (by linarith) (show 0 < M by omega)
  -- the number of gaps for three cycles
  obtain ⟨g, g1, g3, odd, gn, far⟩ : ∃ g, 1 ≤ g ∧ g + 3 ≤ M ∧ Odd (M - g) ∧ 3 * g + 13 ≤ ix a ∧
      (g + 3 = M ∨ ix a ≤ 3 * g + 18) := by
    rcases Nat.lt_or_ge (ix a) (3 * M + 4) with lt | ge
    · rcases Nat.even_or_odd (M - (ix a - 13) / 3) with e | o
      · refine ⟨(ix a - 13) / 3 - 1, by omega, by omega, ?_, by omega, by omega⟩
        rw [show M - ((ix a - 13) / 3 - 1) = M - (ix a - 13) / 3 + 1 by omega]
        exact e.add_one
      · have : (ix a - 13) / 3 ≠ M - 2 ∧ (ix a - 13) / 3 ≠ M - 3 + 1 := by omega
        refine ⟨(ix a - 13) / 3, by omega, by omega, o, by omega, by omega⟩
    · exact ⟨M - 3, by omega, by omega, by rw [Nat.sub_sub_self (by omega)]; decide, by omega,
        Or.inl (by omega)⟩
  refine isHamiltonDecomposableInto_of_rounds h.eight h.zero h.neg h.gen h.ha g1 (by omega)
    (by rwa [iM]) (by omega) (by rw [h.closure_rest]; omega) ?_
  rcases Nat.even_or_odd (ix a) with even | odda
  · obtain evenb := parity.resolve_left (Nat.not_odd_iff_even.2 even)
    refine Or.inr ⟨?_, ?_⟩
    · rw [iM]
      by_contra e
      have all := h.gcd_eq
      rw [hM] at all
      have := Nat.dvd_gcd even.two_dvd (Nat.not_odd_iff_even.1 e).two_dvd
      omega
    · obtain ⟨z, hz⟩ := exists_add_self evenb
      refine ⟨z, ?_⟩
      rw [hz, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h.hb, h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel])⟩
  · exact Or.inl odda

/-- `a` and `b` generate the group and have at most `s` classes, `c` and `d` have at most `t`, and
together `M`. -/
theorem of_pair (h : Four S a b c d) (gen : (ix a).gcd (ix b) = 1) {M s t : ℕ}
    (hM : (ix c).gcd (ix d) = M) (sa : ix a ≤ s) (sb : ix b ≤ s) (tc : ix c ≤ t) (td : ix d ≤ t)
    (size : (8 * s + 53) * M + 4 * t ≤ Nat.card A) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_room h.eight h.neg h.ha h.hb h.hc h.hd h.ab h.cd h.ac h.ad
    h.bc h.bd (by rw [← AddSubgroup.index_eq_one, index_pair, gen]) ?_
  have iK : (AddSubgroup.closure {c, d}).index = M := by rw [index_pair, hM]
  have card := (AddSubgroup.closure {c, d}).card_mul_index
  have M0 : 0 < M := hM ▸ Nat.gcd_pos_of_pos_left _ (ix_pos c)
  have rel : ∀ u ∈ ({c, d} : Set A), ix u ≤ t →
      (AddSubgroup.zmultiples u).relIndex (AddSubgroup.closure {c, d}) * M ≤ t := fun u hu l => by
    rw [← iK, AddSubgroup.relIndex_mul_index
      ((AddSubgroup.zmultiples_le).2 (AddSubgroup.subset_closure hu))]
    exact l
  have rc := rel c (by simp) tc
  have rd := rel d (by simp) td
  rw [iK] at card
  rw [HostLayers.Room]
  have le : max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index ≤ s :=
    max_le sa sb
  refine HostLayers.Room.mono (s' := s) (t' := t / M) ?_ le
    (max_le ((Nat.le_div_iff_mul_le M0).2 rc) ((Nat.le_div_iff_mul_le M0).2 rd))
  have m1 : 0 < addOrderOf (a : A ⧸ AddSubgroup.closure {c, d}) := addOrderOf_pos _
  rw [HostLayers.Room, HostLayers.RoomOf]
  generalize addOrderOf (a : A ⧸ AddSubgroup.closure {c, d}) = m₁ at m1
  generalize addOrderOf (b : A ⧸ (AddSubgroup.closure {c, d} ⊔ AddSubgroup.zmultiples a)) = m₂
  generalize Nat.card (AddSubgroup.closure {c, d}) = N at card
  have large : 8 * s + 53 + 4 * (t / M) ≤ N := by
    refine Nat.le_of_mul_le_mul_right ?_ M0
    have := Nat.div_mul_le_self t M
    rw [card]
    linarith
  generalize t / M = r at large
  have h1 := Nat.mul_le_mul_right m₁ large
  have h2 := Nat.le_mul_of_pos_right s m1
  have e : (8 * s + 53 + 4 * r) * m₁ = 8 * (s * m₁) + 53 * m₁ + 4 * (r * m₁) := by ring
  have e' : 2 * r * m₁ = 2 * (r * m₁) := by ring
  rw [e] at h1
  refine ⟨⟨Or.inr ?_, Or.inr (Or.inr ?_)⟩, Or.inr ?_, Or.inr (Or.inr ?_)⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · omega
  · rw [e']; omega

/-- `a` and `b` generate the group. No step has more than `t` classes, and the subgroup of `c` and
`d` has more than `12 t + 52` elements. -/
theorem of_coprime (h : Four S a b c d) (gen : (ix a).gcd (ix b) = 1) {t : ℕ} (ta : ix a ≤ t)
    (tb : ix b ≤ t) (tc : ix c ≤ t) (td : ix d ≤ t) (size : (12 * t + 53) * t ≤ Nat.card A) :
    Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_size h.eight h.neg h.ha h.hb h.hc h.hd h.ab h.cd h.ac h.ad
    h.bc h.bd (by rw [← AddSubgroup.index_eq_one, index_pair, gen]) (t := t) (fun u hu => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  · have card := (AddSubgroup.closure {c, d}).card_mul_index
    rw [index_pair] at card
    have M0 : 0 < (ix c).gcd (ix d) := Nat.gcd_pos_of_pos_left _ (ix_pos c)
    have le : (ix c).gcd (ix d) ≤ t := (Nat.gcd_le_left _ (ix_pos c)).trans tc
    exact Nat.le_of_mul_le_mul_right (((Nat.mul_le_mul_left _ le).trans size).trans_eq card.symm) M0

theorem of_small (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (h2 : 2 ≤ M) (size : Nat.card A ≤ 28 * M) (le : ix a + 2 ≤ 3 * M) : Goal S := by
  classical
  have card := card_rest b c d
  rw [hM] at card
  refine isHamiltonDecomposableInto_of_smallLayers h.eight h.zero h.neg h.gen h.ha ⟨?_, ?_, ?_⟩
  · rw [h.closure_rest]
    exact Nat.le_of_mul_le_mul_right (card.trans_le size) (by omega)
  · rw [h.closure_rest, ne_eq, ← AddSubgroup.index_eq_one, index_three]; omega
  · rw [h.closure_rest, index_three, hM]; change ix a ≤ _; omega

theorem of_fills (h : Four S a b c d) (even : Even (ix a)) (hc : ix c = ix b)
    (hd : ix b ∣ ix d) (lt : ix a < ix b) (size : 29 * ix b ≤ Nat.card A) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_oneFills h.eight h.zero h.neg h.gen h.ha h.hb
    ⟨h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel]), even, ?_, ?_, lt⟩
  · rw [h.closure_rest_two]
    refine le_antisymm (le_iff_index_dvd.2 ?_) (le_iff_index_dvd.2 ?_) <;> rw [index_pair, hc]
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_gcd dvd_rfl hd
  · rw [Nat.card_zmultiples]; exact (order_le_iff _ _).2 size

theorem of_closed (h : Four S a b c d) {t m : ℕ} (ta : ix a ≤ t) (tb : ix b ≤ t) (tc : ix c ≤ t)
    (td : ix d ≤ t) (ab : (ix a).gcd (ix b) ≤ m) (ac : (ix a).gcd (ix c) ≤ m)
    (ad : (ix a).gcd (ix d) ≤ m) (bc : (ix b).gcd (ix c) ≤ m) (bd : (ix b).gcd (ix d) ≤ m)
    (cd : (ix c).gcd (ix d) ≤ m)
    (large : 2 * m * (6 * m * t + 17 * t + 16 * m ^ 2 + 68 * m) < Nat.card A) : Goal S := by
  classical
  -- each step is one of the four, up to its sign
  have key : ∀ x ∈ S, ∃ y ∈ ({a, b, c, d} : Finset A), x = y ∨ x = -y := by
    intro x hx
    rcases (h.mem_iff x).1 hx with e | e
    · exact ⟨x, by simpa using e, Or.inl rfl⟩
    · exact ⟨-x, by simpa using e, Or.inr (neg_neg x).symm⟩
  have ineg : ∀ x : A, ix (-x) = ix x := fun x => by rw [ix, AddSubgroup.zmultiples_neg]
  refine isHamiltonDecomposableInto_of_cyclic h.eight h.neg h.gen h.own (t := t) (m := m)
    (fun u hu => ?_) (fun u hu v hv ne ne' => ?_) large
  · obtain ⟨y, hy, e⟩ := key u hu
    have e' : ix u = ix y := by rcases e with rfl | rfl; exacts [rfl, ineg y]
    change ix u ≤ t
    rw [e']
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  · obtain ⟨y, hy, e⟩ := key u hu
    obtain ⟨z, hz, f⟩ := key v hv
    have e' : ix u = ix y := by rcases e with rfl | rfl; exacts [rfl, ineg y]
    have f' : ix v = ix z := by rcases f with rfl | rfl; exacts [rfl, ineg z]
    have yz : y ≠ z := by
      rintro rfl
      rcases e with rfl | rfl <;> rcases f with rfl | rfl
      exacts [ne rfl, ne' (add_neg_cancel _), ne' (neg_add_cancel _), ne rfl]
    rw [index_pair, e', f']
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl yz | assumption | rwa [Nat.gcd_comm]

theorem of_twins (h : Four S a b c d) (e : ix a = ix b) (h3 : 3 ≤ ix a)
    (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_same_multiples h.eight h.neg h.gen h.ha h.hb h.hc h.hd
    (le_antisymm (le_iff_index_dvd.2 e.dvd) (le_iff_index_dvd.2 e.symm.dvd))
    ((order_le_iff b 3).2 h.swap.three_le) h.ab.ne.symm
    (fun e => h.ab.ne_neg (by rw [e, add_neg_cancel])) h3 ?_ ?_ h.cd.ne h.cd.ne_neg
  · rwa [add_self_mem_iff_ix]
  · rwa [add_self_mem_iff_ix]

theorem of_half (h : Four S a b c d) (e : ix b = 2 * ix a) (h9 : 9 ≤ ix a)
    (size : 10 * ix a ≤ Nat.card A)
    (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_half h.eight h.neg h.gen h.ha h.hb h.hc h.hd
    (mem_iff_ix.2 (by rw [e]; exact dvd_mul_left _ _)) ?_ ((order_le_iff b 5).2 (by omega)) h9
    ?_ ?_ h.cd.ne h.cd.ne_neg
  · have h1 := ix_mul_order a
    rw [← ix_mul_order b, e, mul_comm 2, mul_assoc] at h1
    exact Nat.eq_of_mul_eq_mul_left (ix_pos a) h1
  · rwa [add_self_mem_iff_ix]
  · rwa [add_self_mem_iff_ix]

theorem of_multiple (h : Four S a b c d) (e : ix a ∣ ix b) (size : 3 * Nat.card A ≤ ix a * ix a)
    (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_hasMultiple h.eight h.neg h.gen h.own h.ha h.hb
    ⟨mem_iff_ix.2 e, h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel]), ?_,
      c, h.hc, d, h.hd, h.cd.ne, h.cd.ne_neg, ?_, ?_⟩
  · rw [← ix_mul_order a] at size
    change _ ≤ ix a
    exact Nat.le_of_mul_le_mul_left (show ix a * (3 * addOrderOf a) ≤ ix a * ix a by linarith)
      (ix_pos a)
  · rwa [add_self_mem_iff_ix]
  · rwa [add_self_mem_iff_ix]

omit [Finite A] [IsAddCyclic A] in
/-- A step may be replaced by its opposite. -/
theorem neg_two (h : Four S a b c d) : Four S a (-b) c d :=
  ⟨h.eight, h.neg, h.gen, h.ha, h.neg b h.hb, h.hc, h.hd, h.ab.neg, h.ac, h.ad, h.bc.symm.neg.symm,
    h.bd.symm.neg.symm, h.cd⟩

omit [Finite A] [IsAddCyclic A] in
theorem ix_neg (x : A) : ix (-x) = ix x := by rw [ix, AddSubgroup.zmultiples_neg]

theorem of_up (h : Four S a b c d) (same : SameClass c a b)
    (a1 : ix a ≠ 1) (b1 : ix b ≠ 1) (room : ix a + ix b + 38 ≤ 2 * (ix c).gcd (ix d))
    (size : 29 * (ix c).gcd (ix d) ≤ Nat.card A)
    (parity : Odd (ix a) ∧ Odd (ix b) ∨ Even (ix c)) : Goal S := by
  classical
  wlog same' : a - b ∈ AddSubgroup.zmultiples c generalizing b with H
  · refine H h.neg_two (Or.inl ?_) (by rwa [ix_neg]) (by rwa [ix_neg]) (by rwa [ix_neg]) ?_
    all_goals rw [sub_neg_eq_add]; exact same.resolve_left same'
  have card : Nat.card (AddSubgroup.closure {c, d}) * (ix c).gcd (ix d) = Nat.card A := by
    rw [← index_pair]; exact AddSubgroup.card_mul_index _
  refine isHamiltonDecomposableInto_of_goUpTogether h.eight h.zero h.neg h.gen h.ha h.hb
    ⟨h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel]), ?_, a1, b1, Or.inr ?_, ?_,
      parity.imp_right fun even => ?_⟩
  · rw [h.closure_rest_two, ← neg_sub]
    exact neg_mem ((AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp))) same')
  · rw [h.closure_rest_two, index_pair]; exact room
  · rw [h.closure_rest_two]
    rw [← card] at size
    exact Nat.le_of_mul_le_mul_right size (Nat.gcd_pos_of_pos_left _ (ix_pos c))
  · obtain ⟨z, hz⟩ := exists_add_self even
    refine ⟨z, ?_⟩
    simp only [hz, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨h.hc, h.ac.ne.symm, fun e => h.ac.ne_neg (by rw [e, add_neg_cancel])⟩, h.bc.ne.symm,
      fun e => h.bc.ne_neg (by rw [e, add_neg_cancel])⟩

/-- No other step shares a class with `a`. -/
theorem of_many (h : Four S a b c d) (index : 54 ≤ ix a) (b2 : ¬ ix a ∣ 2 * ix b)
    (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d) (bc : ¬ SameClass a b c)
    (bd : ¬ SameClass a b d) (cd : ¬ SameClass a c d) : Goal S := by
  classical
  refine (isHamiltonDecomposableInto_or_sharesClass h.eight h.neg h.gen h.own h.ha
    index).resolve_right ?_
  have key : ∀ x ∈ S, x ≠ a → x ≠ -a → ∃ y, (y = b ∨ y = c ∨ y = d) ∧ (x = y ∨ x = -y) := by
    intro x hx n1 n2
    rcases (h.mem_iff x).1 hx with e | e
    · exact ⟨x, by tauto, Or.inl rfl⟩
    · exact ⟨-x, by rcases e with e | e; exacts [absurd (neg_eq_iff_eq_neg.1 e) n2, e],
        Or.inr (neg_neg x).symm⟩
  have two : ∀ y, (y = b ∨ y = c ∨ y = d) → y + y ∉ AddSubgroup.zmultiples a := by
    rintro y (rfl | rfl | rfl) <;> rwa [add_self_mem_iff_ix]
  rintro ⟨x, hx, n1, n2, m⟩
  obtain ⟨y, hy, e⟩ := key x hx n1 n2
  have twice : x + x ∉ AddSubgroup.zmultiples a := by
    rcases e with rfl | rfl
    · exact two _ hy
    · rw [← neg_add, neg_mem_iff]; exact two _ hy
  rcases m with m | m | ⟨x', hx', n1', n2', n3, n4, m⟩
  · exact twice (add_mem m m)
  · exact twice m
  obtain ⟨z, hz, f⟩ := key x' hx' n1' n2'
  have same : SameClass a y z := by
    rcases e with rfl | rfl <;> rcases f with rfl | rfl
    · exact Or.inl m
    · exact Or.inr (by rwa [sub_neg_eq_add] at m)
    · exact Or.inr (by rw [← neg_mem_iff, neg_add']; exact m)
    · exact Or.inl (by rw [← neg_mem_iff, neg_sub]; rwa [neg_sub_neg] at m)
  have yz : y ≠ z := by
    rintro rfl
    rcases e with rfl | rfl <;> rcases f with rfl | rfl <;> simp_all
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first | exact yz rfl | exact bc same | exact bd same | exact cd same | exact bc same.symm |
      exact bd same.symm | exact cd same.symm

theorem of_each (h : Four S a b c d) (index : 54 ≤ ix a) (four : 4 * ix a ≤ Nat.card A)
    (b1 : (ix b).gcd (ix a) = 1) (c1 : (ix c).gcd (ix a) = 1) (d1 : (ix d).gcd (ix a) = 1) :
    Goal S := by
  classical
  have g : ∀ {x : A}, (ix x).gcd (ix a) = 1 → AddSubgroup.closure {a, x} = ⊤ := fun h => by
    rw [← AddSubgroup.index_eq_one, index_pair, Nat.gcd_comm, h]
  have n : ∀ {x y : A}, Steps x y → x ≠ -y := fun st e =>
    st.ne_neg (by rw [e, neg_add_cancel])
  exact isHamiltonDecomposableInto_of_each_generates h.eight h.neg h.ha h.hb h.hc h.hd
    ((order_le_iff a 4).2 four) index (g b1) (g c1) (g d1) h.bc.ne (n h.bc) h.bd.ne (n h.bd)
    h.cd.ne (n h.cd)

/-- `c` and `d` are in one class modulo `a`, or in opposite ones, and `b` is not. -/
theorem of_two (h : Four S a b c d) (index : 54 ≤ ix a) (four : 4 * ix a ≤ Nat.card A)
    (b2 : ¬ ix a ∣ 2 * ix b) (c2 : ¬ ix a ∣ 2 * ix c) (bc : ¬ SameClass a b c)
    (cd : SameClass a c d) (ne : ix a ≠ 4 * (ix c).gcd (ix a)) : Goal S := by
  classical
  wlog cd' : c - d ∈ AddSubgroup.zmultiples a generalizing d with H
  · refine H h.swap''.swap'.neg_two.swap'.swap'' (Or.inl ?_) ?_
    all_goals rw [sub_neg_eq_add]; exact cd.resolve_left cd'
  have top : AddSubgroup.closure {a, b, c} = ⊤ := by
    rw [← AddSubgroup.index_eq_one, index_three]
    have e := h.gcd_eq
    have k1 := Nat.gcd_dvd_left (ix a) ((ix b).gcd (ix c))
    have k2 := (Nat.gcd_dvd_right (ix a) ((ix b).gcd (ix c)))
    have k3 := (Nat.dvd_gcd (k2.trans (Nat.gcd_dvd_right _ _)) k1).trans cd.gcd.dvd
    exact Nat.dvd_one.1 (e ▸ Nat.dvd_gcd k1 (Nat.dvd_gcd (k2.trans (Nat.gcd_dvd_left _ _))
      (Nat.dvd_gcd (k2.trans (Nat.gcd_dvd_right _ _)) (k3.trans (Nat.gcd_dvd_left _ _)))))
  refine isHamiltonDecomposableInto_of_hasTwoInClass h.eight h.neg h.ha
    ⟨(order_le_iff a 4).2 four, index, b, h.hb, c, h.hc, d, h.hd, top, h.cd.ne, cd', ?_, ?_,
      fun m => bc (Or.inl m), fun m => bc (Or.inr m), Or.inl ?_⟩
  · rwa [add_self_mem_iff_ix]
  · rwa [add_self_mem_iff_ix]
  · intro e
    have e' := LiftedTours.index_eq_mul (s := a) (b := c)
    rw [e, index_pair, Nat.gcd_comm] at e'
    exact ne (e'.trans (mul_comm _ _))

/-- `a` and `b` generate the group, and are long for the classes of the subgroup of `c` and `d`. -/
theorem of_host (h : Four S a b c d) (gen : (ix a).gcd (ix b) = 1) {M t : ℕ}
    (hM : (ix c).gcd (ix d) = M) (aM : (ix a).gcd M = 1) (ta : ix a ≤ t) (tb : ix b ≤ t)
    (size : (6 * t + 29) * M ≤ Nat.card A)
    (parity : Odd M ∨ (20 * t + 1) * M ≤ Nat.card A ∧ ∀ u ∈ ({0, c, -c, d, -d} : Set A),
      ∀ v ∈ ({0, c, -c, d, -d} : Set A), M • a + u ≠ v) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_room h.eight h.neg h.ha h.hb h.hc h.hd h.ab h.cd h.ac h.ad
    h.bc h.bd (by rw [← AddSubgroup.index_eq_one, index_pair, gen]) ?_
  have iK : (AddSubgroup.closure {c, d}).index = M := by rw [index_pair, hM]
  have card := (AddSubgroup.closure {c, d}).card_mul_index
  rw [iK] at card
  have M0 : 0 < M := hM ▸ Nat.gcd_pos_of_pos_left _ (ix_pos c)
  have large : 6 * t + 29 ≤ Nat.card (AddSubgroup.closure {c, d}) :=
    Nat.le_of_mul_le_mul_right (card ▸ size) M0
  have large' : (20 * t + 1) * M ≤ Nat.card A →
      20 * t + 1 ≤ Nat.card (AddSubgroup.closure {c, d}) := fun size =>
    Nat.le_of_mul_le_mul_right (card ▸ size) M0
  have top : AddSubgroup.closure {c, d} ⊔ AddSubgroup.zmultiples a = ⊤ := by
    rw [← AddSubgroup.index_eq_one, index_sup_eq_gcd, iK, Nat.gcd_comm]; exact aM
  rw [HostLayers.Room, HostLayers.RoomOf]
  generalize AddSubgroup.closure {c, d} = K at *
  have o1 : addOrderOf (a : A ⧸ K) = M := by
    rw [← iK, ← Nat.card_zmultiples]
    have : AddSubgroup.zmultiples (a : A ⧸ K) = ⊤ := by
      have := congrArg (AddSubgroup.map (QuotientAddGroup.mk' K)) top
      rw [AddSubgroup.map_sup, QuotientAddGroup.map_mk'_self, bot_sup_eq,
        AddMonoidHom.map_zmultiples, AddSubgroup.map_top_of_surjective _
          (QuotientAddGroup.mk'_surjective _)] at this
      exact this
    rw [this, AddSubgroup.card_top]; rfl
  have o2 : addOrderOf (b : A ⧸ (K ⊔ AddSubgroup.zmultiples a)) = 1 := by
    rw [AddMonoid.addOrderOf_eq_one_iff, QuotientAddGroup.eq_zero_iff, top]
    exact AddSubgroup.mem_top b
  rw [o1, o2, ite_eq_left rfl]
  have le : max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index ≤ t :=
    max_le ta tb
  refine ⟨⟨Or.inr (by omega), ?_⟩, Or.inl (by omega), Or.inl rfl⟩
  rcases parity with odd | ⟨size, off⟩
  · exact Or.inl (Nat.odd_iff.1 odd)
  · have := large' size
    exact Or.inr (Or.inl ⟨by omega, off⟩)

end Four
end EightSteps
