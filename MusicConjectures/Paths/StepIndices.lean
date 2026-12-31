module

public import MusicConjectures.Paths.EachGenerates
public import MusicConjectures.Paths.EightNeighboursHost
public import MusicConjectures.Paths.EightNeighboursShared
public import MusicConjectures.Paths.KeptTwoTours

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
  `Four.of_side`: if `b`, `c` and `d` leave `M ≥ 25` classes and `a` has at most `3 M - 27`, the
  graph splits into four Hamilton cycles, up to a condition of parity. `Four.of_half_layers` and
  `Four.of_two_tours` are `KeptLayer.lean` and `KeptTwoTours.lean` in these words.

`TourTable.lean` and `LargeNoteClocks.lean` use them for every note clock of more than 1 440 notes.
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

/-- If the order of `a` is even, `ix a` times a note `x` is `k` times `a`, where `k` is odd exactly
when `x` has an odd number of classes. -/
theorem exists_zsmul_of_even {a : A} (even : Even (addOrderOf a)) (x : A) :
    ∃ k : ℤ, ix a • x = k • a ∧ (Odd k ↔ Odd (ix x)) := by
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.1 ‹IsAddCyclic A›
  obtain ⟨i, rfl⟩ : a ∈ AddSubgroup.zmultiples g := hg ▸ AddSubgroup.mem_top a
  obtain ⟨j, rfl⟩ : x ∈ AddSubgroup.zmultiples g := hg ▸ AddSubgroup.mem_top x
  simp only at even ⊢
  have card := addOrderOf_eq_card_of_zmultiples_eq_top hg
  have hN := ix_mul_order (i • g)
  have pos := ix_pos (i • g)
  have ea : ix (i • g) = i.gcd (addOrderOf g) := AddSubgroup.index_zmultiples_zsmul hg i
  have ex : ix (j • g) = j.gcd (addOrderOf g) := AddSubgroup.index_zmultiples_zsmul hg j
  rw [← card] at hN
  have bez := Int.gcd_eq_gcd_ab i (addOrderOf g)
  rw [← ea] at bez
  obtain ⟨i', hi'⟩ : (ix (i • g) : ℤ) ∣ i := ea ▸ Int.gcd_dvd_left _ _
  generalize i.gcdA (addOrderOf g) = u at bez
  generalize i.gcdB (addOrderOf g) = v at bez
  generalize ix (i • g) = D at *
  obtain ⟨m, hm⟩ := even
  have hN' : (addOrderOf g : ℤ) = D * (m + m) := by rw [← hN, hm]; push_cast; ring
  have one : i' * u + (m + m) * v = 1 := by
    have : (D : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
    apply mul_left_cancel₀ this
    rw [hN'] at bez
    linear_combination (-1 : ℤ) * bez - u * hi'
  have ou : Odd u := by
    have : Odd (i' * u) := ⟨-(m * v), by linear_combination one⟩
    exact (Int.odd_mul.1 this).2
  refine ⟨j * u, ?_, ?_⟩
  · rw [← natCast_zsmul, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul,
      show (D : ℤ) * j - j * u * i = (j * v) * (addOrderOf g : ℤ) by linear_combination j * bez,
      mul_smul, natCast_zsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  · rw [Int.odd_mul, and_iff_left ou, ex, ← not_iff_not, Int.not_odd_iff_even,
      Nat.not_odd_iff_even, even_iff_two_dvd, even_iff_two_dvd]
    have two : (2 : ℤ) ∣ (addOrderOf g : ℤ) := ⟨D * m, by rw [hN']; ring⟩
    exact ⟨fun h => by exact_mod_cast Int.dvd_coe_gcd h two,
      fun h => (Int.natCast_dvd_natCast.2 h).trans (Int.gcd_dvd_left _ _)⟩

omit [IsAddCyclic A] in
/-- If `b` has `u` times as many classes as `a`, the order of `a` is `u` times that of `b`. -/
theorem order_of_part {a b : A} {u : ℕ} (e : ix b = u * ix a) :
    addOrderOf a = u * addOrderOf b := by
  have h1 := ix_mul_order a
  rw [← ix_mul_order b, e, mul_comm u, mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_left (ix_pos a) h1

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
    (one : ix a ≠ 1) (h25 : 25 ≤ M) (le : ix a + 27 ≤ 3 * M)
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
    · rw [h.closure_rest, index_three, hM]; change ix a + 3 ≤ _ ∨ _ ∨ 14 ≤ ix a ∧ ix a + 27 ≤ _
      omega
    · rw [h.closure_rest]; exact large
    · obtain ⟨z, hz⟩ := exists_add_self even
      refine ⟨z, ?_⟩
      rw [hz, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h.hb, h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel])⟩

/-- More tours than three cycles can join, in `M` layers: `g` is a number of gaps. -/
theorem of_rounds (h : Four S a b c d) {M g : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (g1 : 1 ≤ g) (g3 : g + 3 ≤ M) (odd : Odd (M - g)) (many : 3 * g + 8 ≤ ix a)
    (size : (6 * ix a + 17) * M ≤ Nat.card A + 18 * g * M ∨
      Odd (ix a - 3 * g) ∧ (6 * ix a + 11) * M ≤ Nat.card A + 18 * g * M)
    (parity : Odd (ix a) ∨ Even (ix b)) : Goal S := by
  classical
  have card := card_rest b c d
  rw [hM] at card
  have iM : (AddSubgroup.closure ((S \ {a, -a} : Finset A) : Set A)).index = M := by
    rw [h.closure_rest, index_three, hM]
  rw [← card, ← Nat.add_mul] at size
  have M0 : 0 < M := by omega
  refine isHamiltonDecomposableInto_of_rounds h.eight h.zero h.neg h.gen h.ha g1 (by omega)
    (by rwa [iM]) many (by
      rw [h.closure_rest]
      exact size.imp (Nat.le_of_mul_le_mul_right · M0)
        (And.imp_right (Nat.le_of_mul_le_mul_right · M0))) ?_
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

omit [Finite A] in
/-- The order of a step in the quotient by a subgroup. -/
theorem order_mul_gcd (K : AddSubgroup A) (x : A) :
    addOrderOf (x : A ⧸ K) * K.index.gcd (ix x) = K.index := by
  have h : (AddSubgroup.zmultiples (x : A ⧸ K)).index = K.index.gcd (ix x) := by
    have e : AddSubgroup.zmultiples (x : A ⧸ K) =
        (AddSubgroup.zmultiples x).map (QuotientAddGroup.mk' K) := by
      rw [AddMonoidHom.map_zmultiples]; rfl
    rw [e, AddSubgroup.index_map, QuotientAddGroup.ker_mk', QuotientAddGroup.range_mk',
      AddSubgroup.index_top, mul_one, sup_comm, index_sup_eq_gcd]
  rw [← h, ← Nat.card_zmultiples, AddSubgroup.card_mul_index]; rfl

/-- `a` and `b` generate the group. `c` and `d` leave `M` classes, in `m` rows of `r`. The
conditions are those of `HostLayers.Room`, for all the notes together. -/
theorem of_pair (h : Four S a b c d) (gen : (ix a).gcd (ix b) = 1) {M m r s t : ℕ}
    (hM : (ix c).gcd (ix d) = M) (hm : M.gcd (ix a) = m) (hr : r * m = M)
    (sa : ix a ≤ s) (sb : ix b ≤ s) (tc : ix c ≤ t) (td : ix d ≤ t)
    (r2 : r ≤ 2 ∨ (3 * (if m = 1 then 2 * s else s) + 29) * M ≤ Nat.card A)
    (re : r % 2 = 1 ∨ (4 * (if m = 1 then 2 * s else s) + 9) * M + 4 * t ≤ Nat.card A)
    (m2 : m ≤ 2 ∨ (6 * s + 24 * r + 29) * m ≤ Nat.card A)
    (me : m % 2 = 1 ∨ (8 * s + 24 * r + 9) * m + 4 * t ≤ Nat.card A) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_room h.eight h.neg h.ha h.hb h.hc h.hd h.ab h.cd h.ac h.ad
    h.bc h.bd (by rw [← AddSubgroup.index_eq_one, index_pair, gen]) ?_
  have iK : (AddSubgroup.closure {c, d}).index = M := by rw [index_pair, hM]
  have card := (AddSubgroup.closure {c, d}).card_mul_index
  have M0 : 0 < M := hM ▸ Nat.gcd_pos_of_pos_left _ (ix_pos c)
  have m0 : 0 < m := hm ▸ Nat.gcd_pos_of_pos_left _ M0
  have o1 : addOrderOf (a : A ⧸ AddSubgroup.closure {c, d}) = r := by
    have := order_mul_gcd (AddSubgroup.closure {c, d}) a
    rw [iK, hm, ← hr] at this
    exact Nat.eq_of_mul_eq_mul_right m0 this
  have o2 : addOrderOf (b : A ⧸ (AddSubgroup.closure {c, d} ⊔ AddSubgroup.zmultiples a)) = m := by
    have := order_mul_gcd (AddSubgroup.closure {c, d} ⊔ AddSubgroup.zmultiples a) b
    rw [index_sup_eq_gcd, iK, show (AddSubgroup.zmultiples a).index = ix a from rfl, hm] at this
    have cop : m.gcd (ix b) = 1 := Nat.dvd_one.1 (gen ▸ Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (hm ▸ Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
    rwa [cop, mul_one] at this
  have rel : ∀ u ∈ ({c, d} : Set A), ix u ≤ t →
      (AddSubgroup.zmultiples u).relIndex (AddSubgroup.closure {c, d}) ≤ t / M := fun u hu l => by
    rw [Nat.le_div_iff_mul_le M0, ← iK, AddSubgroup.relIndex_mul_index
      ((AddSubgroup.zmultiples_le).2 (AddSubgroup.subset_closure hu))]
    exact l
  rw [iK] at card
  refine HostLayers.Room.mono (s' := s) (t' := t / M) ?_ (max_le sa sb)
    (max_le (rel c (by simp) tc) (rel d (by simp) td))
  rw [HostLayers.Room, HostLayers.RoomOf, o1, o2]
  generalize Nat.card (AddSubgroup.closure {c, d}) = N at card
  have tM := Nat.div_mul_le_self t M
  generalize t / M = v at tM
  rw [← card] at r2 re m2 me
  generalize (if m = 1 then 2 * s else s) = w at r2 re
  have hN : N * M = N * r * m := by rw [← hr, mul_assoc]
  have hv : v * M = v * r * m := by rw [← hr, mul_assoc]
  refine ⟨⟨r2.imp_right fun h => ?_, re.imp_right fun h => Or.inr ?_⟩, m2.imp_right fun h => ?_,
    me.imp_right fun h => Or.inr ?_⟩
  · have := Nat.le_of_mul_le_mul_right h M0; omega
  · have : (4 * w + 9 + 4 * v) * M ≤ N * M := by linarith
    have := Nat.le_of_mul_le_mul_right this M0; omega
  · rw [hN] at h
    have := Nat.le_of_mul_le_mul_right h m0; omega
  · have : (8 * s + 24 * r + 9 + 4 * (v * r)) * m ≤ N * r * m := by linarith
    have := Nat.le_of_mul_le_mul_right this m0
    have e : 2 * v * r = 2 * (v * r) := by ring
    rw [e]; omega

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
    (mem_iff_ix.2 (by rw [e]; exact dvd_mul_left _ _)) (order_of_part e)
    ((order_le_iff b 5).2 (by omega)) h9 ?_ ?_ h.cd.ne h.cd.ne_neg
  · rwa [add_self_mem_iff_ix]
  · rwa [add_self_mem_iff_ix]

theorem of_multiple (h : Four S a b c d) {u : ℕ} (e : ix b = u * ix a)
    (size : 4 * u * ix a + Nat.card A ≤ (ix a + 2) * ix a)
    (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_hasMultiple h.eight h.neg h.gen h.own h.ha h.hb
    ⟨mem_iff_ix.2 (e ▸ dvd_mul_left _ _), h.ab.ne.symm,
      fun e => h.ab.ne_neg (by rw [e, add_neg_cancel]), ⟨u, order_of_part e, ?_⟩,
      c, h.hc, d, h.hd, h.cd.ne, h.cd.ne_neg, ?_, ?_⟩
  · rw [← ix_mul_order a] at size
    change _ ≤ ix a + 2
    exact Nat.le_of_mul_le_mul_left
      (show ix a * (4 * u + addOrderOf a) ≤ ix a * (ix a + 2) by linarith) (ix_pos a)
  · rwa [add_self_mem_iff_ix]
  · rwa [add_self_mem_iff_ix]

/-- The multiples of `b` are one part in a power of 2 of those of `a`. Nothing is asked about the
size, but the numbers of classes of `c` and `d` must have an odd sum, or those of `a`, `c` and `d`
be odd. -/
theorem of_pow_two (h : Four S a b c d) {k : ℕ} (k1 : 1 ≤ k) (e : ix b = 2 ^ k * ix a)
    (h3 : 3 ≤ ix a) (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d)
    (odd : Odd (ix c + ix d) ∨ Odd (ix a) ∧ Odd (ix c) ∧ Odd (ix d)) : Goal S := by
  classical
  have part := order_of_part e
  have even : Even (addOrderOf a) := by
    rw [part]; exact ((even_two.pow_of_ne_zero (by omega)).mul_right _)
  obtain ⟨i, hi, oi⟩ := exists_zsmul_of_even even c
  obtain ⟨j, hj, oj⟩ := exists_zsmul_of_even even d
  refine isHamiltonDecomposableInto_of_pow_two_multiples h.eight h.neg h.gen h.ha h.hb h.hc h.hd
    (mem_iff_ix.2 (by rw [e]; exact dvd_mul_left _ _)) k1 part
    ((order_le_iff b 3).2 h.swap.three_le) h3 ?_ ?_ h.cd.ne h.cd.ne_neg hi hj ?_
  · rwa [add_self_mem_iff_ix]
  · rwa [add_self_mem_iff_ix]
  · rcases odd with o | ⟨oa, oc, od⟩
    · left
      rw [Int.odd_add, oi, ← Int.not_odd_iff_even, oj, Nat.not_odd_iff_even]
      exact Nat.odd_add.1 o
    · exact Or.inr ⟨oa, oi.2 oc, oj.2 od⟩

omit [Finite A] [IsAddCyclic A] in
/-- A step may be replaced by its opposite. -/
theorem neg_two (h : Four S a b c d) : Four S a (-b) c d :=
  ⟨h.eight, h.neg, h.gen, h.ha, h.neg b h.hb, h.hc, h.hd, h.ab.neg, h.ac, h.ad, h.bc.symm.neg.symm,
    h.bd.symm.neg.symm, h.cd⟩

omit [Finite A] [IsAddCyclic A] in
theorem ix_neg (x : A) : ix (-x) = ix x := by rw [ix, AddSubgroup.zmultiples_neg]

theorem of_up (h : Four S a b c d) (same : SameClass c a b)
    (a1 : ix a ≠ 1) (b1 : ix b ≠ 1) (room : ix a + ix b + 27 ≤ 2 * (ix c).gcd (ix d))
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

omit [Finite A] [IsAddCyclic A] in
/-- The steps other than `a` and `-a` are `b`, `c`, `d` and their opposites. -/
theorem exists_step (h : Four S a b c d) {x : A} (hx : x ∈ S) (n1 : x ≠ a) (n2 : x ≠ -a) :
    ∃ y, (y = b ∨ y = c ∨ y = d) ∧ (x = y ∨ x = -y) := by
  classical
  rcases (h.mem_iff x).1 hx with e | e
  · exact ⟨x, by tauto, Or.inl rfl⟩
  · exact ⟨-x, by rcases e with e | e; exacts [absurd (neg_eq_iff_eq_neg.1 e) n2, e],
      Or.inr (neg_neg x).symm⟩

/-- No other step is a multiple of `a`. -/
theorem notMem (h : Four S a b c d) (nb : ¬ ix a ∣ ix b) (nc : ¬ ix a ∣ ix c)
    (nd : ¬ ix a ∣ ix d) : ∀ x ∈ S, x ≠ a → x ≠ -a → x ∉ AddSubgroup.zmultiples a :=
  fun x hx n1 n2 m => by
    obtain ⟨y, hy, e⟩ := h.exists_step hx n1 n2
    have m : ix a ∣ ix y := by
      rcases e with rfl | rfl
      exacts [mem_iff_ix.1 m, mem_iff_ix.1 (neg_mem_iff.1 m)]
    rcases hy with rfl | rfl | rfl <;> contradiction

/-- Twice another step is no multiple of `a`. -/
theorem add_self_notMem (h : Four S a b c d) (b2 : ¬ ix a ∣ 2 * ix b) (c2 : ¬ ix a ∣ 2 * ix c)
    (d2 : ¬ ix a ∣ 2 * ix d) :
    ∀ x ∈ S, x ≠ a → x ≠ -a → x + x ∉ AddSubgroup.zmultiples a := fun x hx n1 n2 => by
  obtain ⟨y, hy, e⟩ := h.exists_step hx n1 n2
  have m : y + y ∉ AddSubgroup.zmultiples a := by
    rcases hy with rfl | rfl | rfl <;> rwa [add_self_mem_iff_ix]
  rcases e with rfl | rfl
  · exact m
  · rwa [← neg_add, neg_mem_iff]

/-- No other step shares a class with `a`. -/
theorem not_sharesClass (h : Four S a b c d) (b2 : ¬ ix a ∣ 2 * ix b)
    (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d) (bc : ¬ SameClass a b c)
    (bd : ¬ SameClass a b d) (cd : ¬ SameClass a c d) : ¬ SharesClass S a := by
  rintro ⟨x, hx, n1, n2, m⟩
  obtain ⟨y, hy, e⟩ := h.exists_step hx n1 n2
  have twice := h.add_self_notMem b2 c2 d2 x hx n1 n2
  rcases m with m | m | ⟨x', hx', n1', n2', n3, n4, m⟩
  · exact twice (add_mem m m)
  · exact twice m
  obtain ⟨z, hz, f⟩ := h.exists_step hx' n1' n2'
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

theorem of_many (h : Four S a b c d)
    (index : LiftedTours.EnoughClasses (addOrderOf a) (ix a)) (b2 : ¬ ix a ∣ 2 * ix b)
    (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d) (bc : ¬ SameClass a b c)
    (bd : ¬ SameClass a b d) (cd : ¬ SameClass a c d) : Goal S := by
  classical
  exact (isHamiltonDecomposableInto_or_sharesClass h.eight h.neg h.gen h.own h.ha
    index).resolve_right (h.not_sharesClass b2 c2 d2 bc bd cd)

theorem of_each (h : Four S a b c d)
    (index : LiftedTours.EnoughClasses (addOrderOf a) (ix a)) (four : 4 * ix a ≤ Nat.card A)
    (b1 : (ix b).gcd (ix a) = 1) (c1 : (ix c).gcd (ix a) = 1) (d1 : (ix d).gcd (ix a) = 1) :
    Goal S := by
  classical
  have g : ∀ {x : A}, (ix x).gcd (ix a) = 1 → AddSubgroup.closure {a, x} = ⊤ := fun h => by
    rw [← AddSubgroup.index_eq_one, index_pair, Nat.gcd_comm, h]
  have n : ∀ {x y : A}, Steps x y → x ≠ -y := fun st e =>
    st.ne_neg (by rw [e, neg_add_cancel])
  exact isHamiltonDecomposableInto_of_each_generates h.eight h.neg h.ha h.hb h.hc h.hd
    ((order_le_iff a 4).2 four) index (g b1) (g c1) (g d1) h.bc.ne (n h.bc) h.bd.ne
    (n h.bd) h.cd.ne (n h.cd)

private theorem ix_small {n : ℕ} (h : 26 ≤ n) : n ∉ [14, 15, 25] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- `c` and `d` are in one class modulo `a`, or in opposite ones, and `b` is not. -/
theorem of_two (h : Four S a b c d) (index : LiftedTours.EnoughClasses (addOrderOf a) (ix a))
    (large : 26 ≤ ix a) (three : 3 * ix a ≤ Nat.card A)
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
    ⟨(order_le_iff a 3).2 three, index, by unfold ix at large; omega, ix_small large, b, h.hb,
      c, h.hc, d, h.hd, top, h.cd.ne, cd', ?_, ?_,
      fun m => bc (Or.inl m), fun m => bc (Or.inr m), Or.inl ?_⟩
  · rwa [add_self_mem_iff_ix]
  · rwa [add_self_mem_iff_ix]
  · intro e
    have e' := LiftedTours.index_eq_mul (s := a) (b := c)
    rw [e, index_pair, Nat.gcd_comm] at e'
    exact ne (e'.trans (mul_comm _ _))

omit [Finite A] in
/-- One of the steps other than `a` is twice a note, if it has an even number of classes. -/
theorem exists_half [DecidableEq A] (h : Four S a b c d)
    (even : Even (ix b) ∨ Even (ix c) ∨ Even (ix d)) : ∃ x, x + x ∈ S \ {a, -a} := by
  have key : ∀ {y : A}, y ∈ S → Steps a y → Even (ix y) → ∃ x, x + x ∈ S \ {a, -a} :=
    fun {y} hy st e => by
      obtain ⟨z, hz⟩ := exists_add_self e
      refine ⟨z, ?_⟩
      rw [hz, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hy, st.ne.symm, fun e => st.ne_neg (by rw [e, add_neg_cancel])⟩
  rcases even with e | e | e
  exacts [key h.hb h.ab e, key h.hc h.ac e, key h.hd h.ad e]

/-- `a` has fewer tours than the others have layers, or a few more (`HasRoom`). -/
theorem of_hasRoom (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (one : ix a ≠ 1) (size : 29 * M ≤ Nat.card A)
    (le : ix a + 3 ≤ M ∨ Odd M ∧ ix a < M ∨ 14 ≤ ix a ∧ ix a + 27 ≤ 3 * M)
    (parity : Odd (ix a) ∨ Even (ix b) ∨ Even (ix c) ∨ Even (ix d)) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_hasRoom h.eight h.zero h.neg h.gen h.ha
    ⟨one, ?_, ?_, parity.imp_right h.exists_half⟩
  · rwa [h.closure_rest, index_three, hM]
  · rw [h.closure_rest]; exact le_card_rest (hM.symm ▸ size)

/-- `a` has long layers (`LongLayers`). -/
theorem of_longLayers (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (long : Odd (ix a) ∧ Odd M ∧ 3 ≤ M ∧ 3 ≤ ix a ∧ (6 * ix a + 11) * M ≤ Nat.card A ∧
        (2 * ix a + 27) * M ≤ Nat.card A ∨
      Odd (ix a) ∧ Even M ∧ 4 ≤ M ∧ 11 ≤ ix a ∧ 6 * ix a * M ≤ Nat.card A ∨
      Even (ix a) ∧ Odd M ∧ 5 ≤ M ∧ 4 ≤ ix a ∧ (Even (ix b) ∨ Even (ix c) ∨ Even (ix d)) ∧
        (6 * ix a + 5) * M ≤ Nat.card A ∧ (2 * ix a + 25) * M ≤ Nat.card A) : Goal S := by
  classical
  have le : ∀ {k}, k * M ≤ Nat.card A → k ≤ Nat.card (AddSubgroup.closure {b, c, d}) :=
    fun h => le_card_rest (hM.symm ▸ h)
  refine isHamiltonDecomposableInto_of_longLayers h.eight h.zero h.neg h.gen h.ha ?_
  rw [LongLayers, h.closure_rest, index_three, hM]
  rcases long with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨h1, h2, h3, h4, le h5, le h6⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, (le h5).trans (Nat.le_succ _)⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h.exists_half h5, le h6, le h7⟩)

/-- `a` has 5 classes or more, an odd number, over an even number of layers, and at most one of the
others is a multiple of `a` (`FewToursEvenLayers`). -/
theorem of_fewToursEvenLayers (h : Four S a b c d) {M : ℕ}
    (hM : (ix b).gcd ((ix c).gcd (ix d)) = M) (odd : Odd (ix a)) (n5 : 5 ≤ ix a) (even : Even M)
    (M4 : 4 ≤ M) (size : 6 * ix a * M ≤ Nat.card A) (size' : 41 * M ≤ Nat.card A)
    (one : ¬ ix a ∣ ix b ∧ ¬ ix a ∣ ix c ∨ ¬ ix a ∣ ix b ∧ ¬ ix a ∣ ix d ∨
      ¬ ix a ∣ ix c ∧ ¬ ix a ∣ ix d) : Goal S := by
  classical
  refine isHamiltonDecomposableInto_of_fewToursEvenLayers h.eight h.zero h.neg h.gen h.ha ?_
  rw [FewToursEvenLayers, h.closure_rest, index_three, hM]
  refine ⟨odd, n5, even, M4, (le_card_rest (hM.symm ▸ size)).trans (Nat.le_succ _),
    le_card_rest (hM.symm ▸ size'), fun x hx z hz mx mz => ?_⟩
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hz
  obtain ⟨u, hu, e⟩ := h.exists_step hx.1 hx.2.1 hx.2.2
  obtain ⟨v, hv, f⟩ := h.exists_step hz.1 hz.2.1 hz.2.2
  have mu : ix a ∣ ix u := by
    rcases e with rfl | rfl
    exacts [mem_iff_ix.1 mx, mem_iff_ix.1 (neg_mem_iff.1 mx)]
  have mv : ix a ∣ ix v := by
    rcases f with rfl | rfl
    exacts [mem_iff_ix.1 mz, mem_iff_ix.1 (neg_mem_iff.1 mz)]
  have uv : u = v := by
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first | rfl | tauto
  subst uv
  rcases e with rfl | rfl <;> rcases f with rfl | rfl <;> simp

/-- `a` has an even number of classes, over long layers, an odd number of them, and none of the
others is a multiple of `a`. -/
theorem of_leaf (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (even : Even (ix a)) (n4 : 4 ≤ ix a) (odd : Odd M) (m3 : 3 ≤ M)
    (half : Even (ix b) ∨ Even (ix c) ∨ Even (ix d))
    (size : min (ix a) 11 * ix a * M ≤ Nat.card A) (size' : (6 * ix a + 17) * M ≤ Nat.card A)
    (nb : ¬ ix a ∣ ix b) (nc : ¬ ix a ∣ ix c) (nd : ¬ ix a ∣ ix d) : Goal S := by
  classical
  have iM : (AddSubgroup.closure ((S \ {a, -a} : Finset A) : Set A)).index = M := by
    rw [h.closure_rest, index_three, hM]
  refine isHamiltonDecomposableInto_of_leafTour h.eight h.zero h.neg h.gen h.ha even n4
    (iM ▸ odd) (iM ▸ m3) (h.exists_half half)
    (by rw [h.closure_rest]; exact le_card_rest (hM.symm ▸ size))
    (by rw [h.closure_rest]; exact le_card_rest (hM.symm ▸ size')) fun x hx => ?_
  have hx := Finset.mem_sdiff.1 hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact h.notMem nb nc nd x hx.1 hx.2.1 hx.2.2

omit [Finite A] [IsAddCyclic A] in
theorem manyForShared {easy : Prop} (k : ℕ) (hk : k = 5 ∨ k = 4 ∧
    ∀ x ∈ S, x ≠ a → x ≠ -a → x + x ∉ AddSubgroup.zmultiples a) (h3 : 3 * k ≤ ix a)
    (h5 : easy ∨ 5 * k ≤ ix a) : ManyForShared S a easy := ⟨k, hk, h3, h5⟩

/-- `a` has short layers (`ShortLayers`), and none of the others is a multiple of `a`. They may
share classes modulo `a` in any way. -/
theorem of_short (h : Four S a b c d) {M : ℕ} (hM : (ix b).gcd ((ix c).gcd (ix d)) = M)
    (size : 29 * M ≤ Nat.card A)
    (gaps : Odd (ix a) ∧ Odd M ∧ 15 ≤ ix a ∧ 5 ≤ M ∧ (11 ≤ M ∨ 65 * M ≤ Nat.card A) ∨
      Odd (ix a) ∧ Even M ∧ 17 ≤ ix a ∧ 6 ≤ M ∧ (12 ≤ M ∨ 65 * M ≤ Nat.card A) ∨
      Even (ix a) ∧ Odd M ∧ 14 ≤ ix a ∧ 5 ≤ M ∧ (20 ≤ ix a ∧ 13 ≤ M ∨ 65 * M ≤ Nat.card A) ∧
        (Even (ix b) ∨ Even (ix c) ∨ Even (ix d)))
    (many : 25 ≤ ix a ∨ Odd (ix a) ∧ Odd M ∨ 15 ≤ ix a ∧ Even (ix a) ∧ 65 * M ≤ Nat.card A ∨
      (¬ ix a ∣ 2 * ix b ∧ ¬ ix a ∣ 2 * ix c ∧ ¬ ix a ∣ 2 * ix d) ∧ (20 ≤ ix a ∨ Odd M ∨
        ¬ SameClass a b c ∧ ¬ SameClass a b d ∧ ¬ SameClass a c d))
    (nb : ¬ ix a ∣ ix b) (nc : ¬ ix a ∣ ix c) (nd : ¬ ix a ∣ ix d) : Goal S := by
  classical
  have le : ∀ {k}, k * M ≤ Nat.card A → k ≤ Nat.card (AddSubgroup.closure {b, c, d}) :=
    fun h => le_card_rest (hM.symm ▸ h)
  refine isHamiltonDecomposableInto_of_shortLayers h.eight h.zero h.neg h.gen h.ha ?_
    (h.notMem nb nc nd) fun shares => ?_
  · rw [ShortLayers, h.closure_rest, index_three, hM]
    refine ⟨le size, ?_⟩
    rcases gaps with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨h1, h2, h3, h4, h5.imp_right le⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5.imp_right le⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5.imp (fun h => ⟨le_trans (by decide) h.1, h.2⟩) le,
        h.exists_half h6⟩)
  · rw [h.closure_rest, index_three, hM]
    rcases many with n25 | odd | ⟨n15, even, long⟩ | ⟨⟨b2, c2, d2⟩, enough⟩
    · exact manyForShared 5 (Or.inl rfl) (by omega) (Or.inr n25)
    · refine manyForShared 5 (Or.inl rfl) ?_ (Or.inl (Or.inl odd))
      rcases gaps with ⟨-, -, h3, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩
      exacts [h3, absurd odd.2 (Nat.not_odd_iff_even.2 h2),
        absurd odd.1 (Nat.not_odd_iff_even.2 h1)]
    · exact manyForShared 5 (Or.inl rfl) n15 (Or.inl (Or.inr ⟨even, le long⟩))
    · refine manyForShared 4 (Or.inr ⟨rfl, h.add_self_notMem b2 c2 d2⟩) (by omega) ?_
      rcases enough with n20 | odd | ⟨n1, n2, n3⟩
      · exact Or.inr n20
      · rcases gaps with ⟨h1, h2, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -, -, -, h5 | h5, -⟩
        exacts [Or.inl (Or.inl ⟨h1, h2⟩), absurd odd (Nat.not_odd_iff_even.2 h2),
          Or.inr (by omega), Or.inl (Or.inr ⟨h1, le h5⟩)]
      · exact absurd shares (h.not_sharesClass b2 c2 d2 n1 n2 n3)

/-- `b` fills alone the long layers of `a` (`FillsLongLayers`). -/
theorem of_fillsLong (h : Four S a b c d) (h3 : 3 ≤ ix a) (hb : (ix c).gcd (ix d) = ix b)
    (b2 : 2 ≤ ix b) (size : 5 * ix a * ix b ≤ Nat.card A)
    (size' : ix b = 2 ∨ (3 * ix a + 26) * ix b ≤ Nat.card A) : Goal S := by
  classical
  have le : ∀ {k}, k * ix b ≤ Nat.card A → k ≤ Nat.card (AddSubgroup.zmultiples b) := fun h => by
    rw [Nat.card_zmultiples]; exact (order_le_iff _ _).2 h
  refine isHamiltonDecomposableInto_of_fillsLongLayers h.eight h.zero h.neg h.gen h.ha h.hb
    ⟨h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel]), h3, ?_, b2, le size,
      size'.imp_right le⟩
  rw [h.closure_rest_two]
  refine le_antisymm (le_iff_index_dvd.2 ?_) (le_iff_index_dvd.2 ?_) <;> rw [index_pair, hb]

omit [Finite A] [IsAddCyclic A] in
/-- The graph of the eight steps, from one step of each pair. -/
theorem graph (h : Four S a b c d) :
    circulantGraph (S : Set A) = circulantGraph (insert a {b, c, d}) := by
  classical
  ext v w
  have key : ∀ x : A, x ∈ S ↔ x ∈ (insert a {b, c, d} : Set A) ∨
      -x ∈ (insert a {b, c, d} : Set A) := h.mem_iff
  rw [circulantGraph_adj, circulantGraph_adj]
  simp only [Finset.mem_coe, key, neg_sub]
  tauto

/-- `a` has an odd number of classes, `b` generates `c` and `d`, and these two generate half of
what `b` does (`KeptLayer.lean`). Two layers are enough. -/
theorem of_half_layers (h : Four S a b c d) (h3 : 3 ≤ ix a) (odd : Odd (ix a)) (b2 : 2 ≤ ix b)
    (hb : (ix c).gcd (ix d) = 2 * ix b) (nc : ¬ ix a ∣ ix c) (nd : ¬ ix a ∣ ix d)
    (size : 6 * ix a * ix b ≤ Nat.card A)
    (size' : ix b = 2 ∨ (3 * ix a + 26) * ix b ≤ Nat.card A) : Goal S := by
  classical
  have le : ∀ {k}, k * ix b ≤ Nat.card A → k ≤ Nat.card (AddSubgroup.zmultiples b) := fun h => by
    rw [Nat.card_zmultiples]; exact (order_le_iff _ _).2 h
  have div : ix b ∣ (ix c).gcd (ix d) := hb ▸ dvd_mul_left _ _
  have hH : AddSubgroup.closure {b, c, d} = AddSubgroup.zmultiples b := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le.2 (AddSubgroup.subset_closure (by simp)))
    rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [AddSubgroup.mem_zmultiples _, mem_iff_ix.2 (div.trans (Nat.gcd_dvd_left _ _)),
      mem_iff_ix.2 (div.trans (Nat.gcd_dvd_right _ _))]
  rw [Goal, h.graph]
  exact LayerStages.isHamiltonDecomposableInto_of_half_layers_group rfl hH
    (by rw [index_pair, hb]) h.cd h.closure_all b2 h3 odd (by rwa [mem_iff_ix])
    (by rwa [mem_iff_ix]) (le size) (size'.imp_right le)

/-- `a` has an odd number of classes, `c` and `d` generate a subgroup that neither of them generates
alone, and `b` generates half of it (`KeptTwoTours.lean`). Two layers are enough. -/
theorem of_two_tours (h : Four S a b c d) (h3 : 3 ≤ ix a) (odd : Odd (ix a))
    (two : 2 ≤ (ix c).gcd (ix d)) (hb : ix b = 2 * (ix c).gcd (ix d))
    (hc : ix c ≠ (ix c).gcd (ix d)) (hd : ix d ≠ (ix c).gcd (ix d))
    (nc : ¬ ix a ∣ ix c) (nd : ¬ ix a ∣ ix d)
    (size : 6 * ix a * (ix c).gcd (ix d) ≤ Nat.card A)
    (size' : (ix c).gcd (ix d) = 2 ∨ (3 * ix a + 26) * (ix c).gcd (ix d) ≤ Nat.card A) :
    Goal S := by
  have i := index_pair c d
  have le : ∀ {k}, k * (ix c).gcd (ix d) ≤ Nat.card A →
      k ≤ Nat.card (AddSubgroup.closure {c, d}) := fun h => by
    rw [← AddSubgroup.card_mul_index (AddSubgroup.closure {c, d}), i] at h
    exact Nat.le_of_mul_le_mul_right h (by omega)
  rw [Goal, h.graph]
  refine LayerStages.isHamiltonDecomposableInto_of_two_tours_group (H := AddSubgroup.closure {c, d})
    (by rw [i]; exact hb) ?_ rfl ⟨h.bc.left, h.bc.right, h.cd.right, h.bc.ne, h.bd.ne, h.cd.ne,
      h.bc.ne_neg, h.bd.ne_neg, h.cd.ne_neg⟩ h.closure_all (by rwa [i]) h3 odd (by rwa [mem_iff_ix])
    (by rwa [mem_iff_ix]) (by rwa [i]) (by rwa [i]) (fun e => ?_) (le size)
    (by rw [i]; exact size'.imp_right le)
  · rw [← AddSubgroup.zmultiples_le, le_iff_index_dvd, i]
    exact Dvd.intro_left 2 hb.symm
  · rw [i] at e
    have e1 : ix c = 2 * (ix c).gcd (ix d) := e.1
    have e2 : ix d = 2 * (ix c).gcd (ix d) := e.2
    have e3 : (ix c).gcd (ix d) = ix c := by rw [e2.trans e1.symm, Nat.gcd_self]
    omega

/-- The step `b` fills the short layers of `a` alone (`FilledShortLayers`). Either twice `c` and
twice `d` are no multiples of `a`, and `c` and `d` are in different classes modulo `a` or fill the
layers alone too; or no step is a multiple of `a`, and `a` has classes enough. -/
theorem of_filled (h : Four S a b c d) (many : 17 ≤ ix a ∨ 15 ≤ ix a ∧ Odd (ix b))
    (hb : (ix c).gcd (ix d) = ix b)
    (size : 65 * ix b ≤ Nat.card A ∧ 5 ≤ ix b ∨ 29 * ix b ≤ Nat.card A ∧ 11 ≤ ix b)
    (b2 : ¬ ix a ∣ 2 * ix b)
    (kind : (¬ ix a ∣ 2 * ix c ∧ ¬ ix a ∣ 2 * ix d) ∧
        (ix c = ix b ∧ ix d = ix b ∨ (ix c).gcd (ix a) ≠ (ix d).gcd (ix a)) ∨
      (¬ ix a ∣ ix c ∧ ¬ ix a ∣ ix d) ∧ (25 ≤ ix a ∨ Odd (ix a) ∧ Odd (ix b) ∨
        20 ≤ ix a ∧ ¬ ix a ∣ 2 * ix c ∧ ¬ ix a ∣ 2 * ix d)) : Goal S := by
  classical
  have le : ∀ {k}, k * ix b ≤ Nat.card A → k ≤ Nat.card (AddSubgroup.zmultiples b) := fun h => by
    rw [Nat.card_zmultiples]; exact (order_le_iff _ _).2 h
  have size : 65 ≤ Nat.card (AddSubgroup.zmultiples b) ∧ 5 ≤ ix b ∨
      29 ≤ Nat.card (AddSubgroup.zmultiples b) ∧ 11 ≤ ix b :=
    size.imp (And.imp_left le) (And.imp_left le)
  have short : FilledShortLayers S a b := by
    refine ⟨h.ab.ne.symm, fun e => h.ab.ne_neg (by rw [e, add_neg_cancel]), many, ?_, size⟩
    rw [h.closure_rest_two]
    refine le_antisymm (le_iff_index_dvd.2 ?_) (le_iff_index_dvd.2 ?_) <;> rw [index_pair, hb]
  have twice_b : b + b ∉ AddSubgroup.zmultiples a := by rwa [add_self_mem_iff_ix]
  rcases kind with ⟨⟨c2, d2⟩, ⟨hc, hd⟩ | apart⟩ | ⟨⟨nc, nd⟩, enough⟩
  · have eq : ∀ {x : A}, ix x = ix b → AddSubgroup.zmultiples x = AddSubgroup.zmultiples b :=
      fun e => le_antisymm (le_iff_index_dvd.2 e.symm.dvd) (le_iff_index_dvd.2 e.dvd)
    exact isHamiltonDecomposableInto_of_three_fill h.eight h.neg h.ha h.hb h.hc h.hd h.ab h.cd
      h.ac h.ad h.bc h.bd h.closure_all (eq hc) (eq hd) many size twice_b
      (by rwa [add_self_mem_iff_ix]) (by rwa [add_self_mem_iff_ix])
  swap
  · refine isHamiltonDecomposableInto_of_filledShortLayers h.eight h.zero h.neg h.gen h.ha h.hb
      short twice_b (Or.inr ⟨h.notMem (fun k => b2 (k.mul_left 2)) nc nd, ?_⟩)
    rcases enough with n25 | odd | ⟨n20, c2, d2⟩
    · exact manyForShared 5 (Or.inl rfl) (by omega) (Or.inr n25)
    · exact manyForShared 5 (Or.inl rfl) (by omega) (Or.inl odd)
    · exact manyForShared 4 (Or.inr ⟨rfl, h.add_self_notMem b2 c2 d2⟩) (by omega) (Or.inr n20)
  have no : ¬ SameClass a c d := fun h => apart h.gcd
  rw [SameClass, not_or] at no
  refine isHamiltonDecomposableInto_of_filledShortLayers h.eight h.zero h.neg h.gen h.ha h.hb
    short twice_b (Or.inl ⟨h.add_self_notMem b2 c2 d2, fun x hx x' hx' n1 n2 => ?_⟩)
  have two : ∀ x ∈ (S \ {a, -a}) \ {b, -b}, x = c ∨ x = d ∨ x = -c ∨ x = -d := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨⟨hS, m1, m2⟩, m3, m4⟩ := hx
    rcases (h.mem_iff x).1 hS with (e | e | e | e) | (e | e | e | e)
    exacts [absurd e m1, absurd e m3, Or.inl e, Or.inr (Or.inl e),
      absurd (neg_eq_iff_eq_neg.1 e) m2, absurd (neg_eq_iff_eq_neg.1 e) m4,
      Or.inr (Or.inr (Or.inl (neg_eq_iff_eq_neg.1 e))),
      Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.1 e)))]
  have m1 : c - d ∉ AddSubgroup.zmultiples a := no.1
  have m2 : c + d ∉ AddSubgroup.zmultiples a := no.2
  have m3 : -(c - d) ∉ AddSubgroup.zmultiples a := by rwa [neg_mem_iff]
  have m4 : -(c + d) ∉ AddSubgroup.zmultiples a := by rwa [neg_mem_iff]
  rcases two x hx with e | e | e | e <;> rcases two x' hx' with e' | e' | e' | e' <;>
    rw [e, e'] at n1 n2 <;> rw [e, e'] <;> first
      | exact absurd rfl n1
      | exact absurd rfl n2
      | exact absurd (neg_neg _).symm n2
      | exact m1
      | exact fun h => m1 (by convert h using 1; abel1)
      | exact fun h => m2 (by convert h using 1; abel1)
      | exact fun h => m3 (by convert h using 1; abel1)
      | exact fun h => m4 (by convert h using 1; abel1)

/-- A divisor of `3 a` is its common divisor with `a`, or three times that. -/
theorem eq_or_eq_three_mul {x a : ℕ} (a0 : 0 < a) (h : x ∣ 3 * a) :
    x = x.gcd a ∨ x = 3 * x.gcd a := by
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left x a
  obtain ⟨w, hw⟩ := Nat.gcd_dvd_right x a
  have g0 : 0 < x.gcd a := Nat.gcd_pos_of_pos_right _ a0
  have cop : u.Coprime w := by
    refine Nat.eq_of_mul_eq_mul_left g0 ?_
    rw [← Nat.gcd_mul_left, ← hu, ← hw, mul_one]
  have h3 : u ∣ 3 := by
    refine cop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left g0 ?_)
    rw [← hu, mul_left_comm, ← hw]; exact h
  rcases (Nat.dvd_prime Nat.prime_three).1 h3 with rfl | rfl
  · left; rwa [mul_one] at hu
  · right; rwa [mul_comm] at hu

/-- `a` has order 3 and `c` and `d` each generate the group with it. They are not in one class
modulo `a`, nor in opposite ones, or one of them generates the group. -/
theorem not_sameClass (h : Four S a b c d) (order : Nat.card A = 3 * ix a) (c1 : ix c ≠ 1)
    (d1 : ix d ≠ 1) (hc : (ix c).gcd (ix a) = 1) (hd : (ix d).gcd (ix a) = 1) :
    ¬ SameClass a c d := by
  have three : ∀ x : A, (ix x).gcd (ix a) = 1 → ix x ≠ 1 → ix x = 3 := fun x h1 h2 => by
    have := eq_or_eq_three_mul (ix_pos a) (order ▸ ix_dvd x)
    omega
  have e := three c hc c1
  have f := three d hd d1
  have zero : ∀ x : A, x ∈ AddSubgroup.zmultiples a → x ∈ AddSubgroup.zmultiples c → x = 0 := by
    intro x m1 m2
    refine eq_zero_of_card_dvd_ix ?_
    rw [order, ← e]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc (mem_iff_ix.1 m2) (mem_iff_ix.1 m1)
  have dc : d ∈ AddSubgroup.zmultiples c := mem_iff_ix.2 (by rw [e, f])
  have cc := AddSubgroup.mem_zmultiples c
  rintro (m | m)
  · exact h.cd.ne (sub_eq_zero.1 (zero _ m (sub_mem cc dc)))
  · exact h.cd.ne_neg (zero _ m (add_mem cc dc))

/-- `a` has enough classes for its order, 26 or more, no other step is a multiple of `a` or half of
one, neither `b` nor `c` generates the group, and two steps in one class do not have order 4 modulo
`a`. -/
theorem of_far (h : Four S a b c d) (index : LiftedTours.EnoughClasses (addOrderOf a) (ix a))
    (large : 26 ≤ ix a) (b1 : ix b ≠ 1) (c1 : ix c ≠ 1)
    (b2 : ¬ ix a ∣ 2 * ix b) (c2 : ¬ ix a ∣ 2 * ix c) (d2 : ¬ ix a ∣ 2 * ix d)
    (bc : SameClass a b c → ix a ≠ 4 * (ix b).gcd (ix a))
    (bd : SameClass a b d → ix a ≠ 4 * (ix b).gcd (ix a))
    (cd : SameClass a c d → ix a ≠ 4 * (ix c).gcd (ix a)) : Goal S := by
  have h3 := h.three_le
  have each : (ix b).gcd (ix a) = (ix c).gcd (ix a) → (ix c).gcd (ix a) = (ix d).gcd (ix a) →
      SameClass a b c → Goal S := by
    intro e f same
    have g1 : (ix b).gcd (ix a) = 1 := by
      refine Nat.dvd_one.1 (h.gcd_eq ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd
        (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd ?_ ?_)))
      · rw [e]; exact Nat.gcd_dvd_left _ _
      · rw [e, f]; exact Nat.gcd_dvd_left _ _
    rcases Nat.lt_or_ge (Nat.card A) (4 * ix a) with lt | four
    · have order : Nat.card A = 3 * ix a := by
        obtain ⟨m, hm⟩ := ix_dvd a
        have m3 : m = 3 := by
          rw [hm, mul_comm 3] at h3
          rw [hm, mul_comm 4] at lt
          have := Nat.le_of_mul_le_mul_left h3 (ix_pos a)
          have := Nat.lt_of_mul_lt_mul_left lt
          omega
        rw [hm, m3, mul_comm]
      exact absurd same (h.swap''.swap'.not_sameClass order b1 c1 g1 (e ▸ g1))
    · exact h.of_each index four g1 (e ▸ g1) (f ▸ e ▸ g1)
  by_cases k : SameClass a c d
  · by_cases l : SameClass a b c
    · exact each l.gcd k.gcd l
    · exact h.of_two index large h3 b2 c2 l k (cd k)
  by_cases l : SameClass a b c
  · by_cases l' : SameClass a b d
    · exact each l.gcd (l.gcd.symm.trans l'.gcd) l
    · exact h.swap''.swap'.of_two index large h3 d2 b2 (fun k => l' k.symm) l
        (bc l)
  · by_cases l' : SameClass a b d
    · exact h.swap'.of_two index large h3 c2 b2 (fun k => l k.symm) l' (bd l')
    · exact h.of_many index b2 c2 d2 l l' k

end Four
end EightSteps
