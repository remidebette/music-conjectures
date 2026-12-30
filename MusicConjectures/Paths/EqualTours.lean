module

public import MusicConjectures.Paths.PairedSteps
public import MusicConjectures.Paths.TwoEdges
public import MusicConjectures.Paths.TwoParts
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.LinearCombination

/-!
# Two steps that generate the group, with the same number of tours

`a`, `b`, `c`, `d` are four steps of a finite commutative group. The steps `a` and `b` generate the
group, and each makes `m` tours by itself, with `m ≥ 4`. The steps `c` and `d` generate a subgroup
`L` with two classes, and `b` is not in it.

The points are read by two numbers modulo `m`: `q`, the class of the multiples of `a`, and `p`, the
class of the multiples of `b`. At the start, one colour has all the edges of step `a` and another
all those of step `b`: `m` tours each.

* *First exchanges* (`exists_switches`): `m - 2` switches between these two colours, no two in the
  same gap between classes, for `p` or for `q`. Each one joins two tours of both colours. Two parts
  are left in each colour (`TwoParts.lean`).
* *Last two exchanges*: the steps `c` and `d` give two cycles in each class of `L`. One exchange of
  each long colour with one of them, along the step `b`, joins the two parts and the two classes of
  `L` at the same time. The first uses edges `b` that the switches gave to the colour of `a`: two of
  the switches are chosen for that (`exists_gap`). The second uses edges `b` at a point that no
  switch touches (`exists_free`).
* The two cycles of `L` have to take one chosen edge each: that is `TwoEdges.lean`.

**`isHamiltonDecomposableInto`**: the graph of the four steps splits into four Hamilton cycles.
Nothing is asked of the size of the group, but for `4 b ≠ 0`.

The smallest example that the theorems named in `EightNeighbours.lean` leave has 32 elements: pairs
`(i, j)` with `i` modulo 8 and `j` modulo 4, and the steps (1, 1), (1, 0) for `a` and `b`, (0, 1),
(2, 0) for `c` and `d`. On a note clock, two steps that generate it with the same number of tours
make one tour each, so there are no such steps.

These theorems are parts of the case of eight neighbours of a question of B. Alspach (Research
problem 59, *Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4).
-/

@[expose] public section

namespace EqualTours

open SimpleGraph EdgeColours ColourSwitch TwoParts PairedSteps

variable {A : Type*} [AddCommGroup A] {a b c d x y : A} {m : ℕ}

/-- The classes of the multiples of `a`, numbered by the step `b`. -/
theorem exists_number [Finite A] (gen : AddSubgroup.closure {a, b} = ⊤)
    (h : (AddSubgroup.zmultiples a).index = m) :
    ∃ q : A →+ ZMod m, q a = 0 ∧ q b = 1 ∧ ∀ x, q x = 0 → x ∈ AddSubgroup.zmultiples a := by
  set Z := AddSubgroup.zmultiples a
  have hg : ∀ x : A ⧸ Z, x ∈ AddSubgroup.zmultiples (b : A ⧸ Z) := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i, j, rfl⟩ := AddSubgroup.mem_closure_pair.1 (gen ▸ AddSubgroup.mem_top x)
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨j, ?_⟩
    have : ((i • a : A) : A ⧸ Z) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨i, rfl⟩
    rw [QuotientAddGroup.mk_add, this, zero_add, QuotientAddGroup.mk_zsmul]
  let e := (zmodAddEquivOfGenerator hg h).symm
  refine ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' Z), ?_, ?_, fun x hx => ?_⟩
  · have : (a : A ⧸ Z) = 0 := (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples a)
    simp [this]
  · exact zmodAddEquivOfGenerator_symm_apply_generator hg h
  · refine (QuotientAddGroup.eq_zero_iff _).1 (e.injective ?_)
    rw [map_zero]; exact hx

/-- A permutation with some prescribed values. -/
theorem exists_perm {ι T : Type*} [Finite T] {f g : ι → T} (hf : f.Injective) (hg : g.Injective) :
    ∃ π : Equiv.Perm T, ∀ i, π (f i) = g i := by
  classical
  have := Fintype.ofFinite T
  let e : {x // x ∈ Set.range f} ≃ {x // x ∈ Set.range g} :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem (f i) ⟨i, rfl⟩]
  simp [e]

/-- **The first exchanges.** One switch in each gap between classes, for `a` but for the gaps `-1`
and `1`, and for `b` but for the gaps `k - 1` and `k`, with two of them chosen. -/
theorem exists_switches [NeZero m] (hm : 4 ≤ m) {p q : A →+ ZMod m} (pa : p a = 1) (pb : p b = 0)
    (qa : q a = 0) (qb : q b = 1) (st : Steps a b) {k : ZMod m} (hx : q x = 0)
    (hy : q y ≠ 0 ∧ q y ≠ 1 ∧ q y ≠ -1) (hxy : p x ≠ p y) (kx : p x ≠ k - 1 ∧ p x ≠ k)
    (ky : p y ≠ k - 1 ∧ p y ≠ k) :
    ∃ S : Set A, x ∈ S ∧ y ∈ S ∧ Valid a b S ∧ (∀ s ∈ S, ∀ s' ∈ S, q s = q s' → s = s') ∧
      (∀ s ∈ S, ∀ s' ∈ S, p s = p s' → s = s') ∧
      (∀ i, i ≠ -1 → i ≠ 1 → ∃ s ∈ S, q s = i) ∧ (∀ s ∈ S, q s ≠ -1 ∧ q s ≠ 1) ∧
      (∀ i, i ≠ k - 1 → i ≠ k → ∃ s ∈ S, p s = i) ∧ ∀ s ∈ S, p s ≠ k - 1 ∧ p s ≠ k := by
  have small : ∀ n : ℕ, 0 < n → n < 4 → (n : ZMod m) ≠ 0 := fun n h0 h4 h => by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n m).1 h)
    omega
  have n1 : (1 : ZMod m) ≠ 0 := by simpa using small 1 (by omega) (by omega)
  have n2 : (1 : ZMod m) ≠ -1 := fun h => small 2 (by omega) (by omega) (by
    push_cast; linear_combination h)
  have k1 : k - 1 ≠ k := fun h => n1 (by linear_combination -h)
  obtain ⟨π, hπ⟩ := exists_perm (f := ![0, q y, -1, 1]) (g := ![p x, p y, k - 1, k])
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  have h0 : π 0 = p x := hπ 0
  have h1 : π (q y) = p y := hπ 1
  have h2 : π (-1) = k - 1 := hπ 2
  have h3 : π 1 = k := hπ 3
  -- a point for each class
  have all : ∀ i, ∃ s, q s = i ∧ p s = π i ∧ (i = 0 → s = x) ∧ (i = q y → s = y) := by
    intro i
    by_cases i0 : i = 0
    · exact ⟨x, by rw [hx, i0], by rw [i0, h0], fun _ => rfl, fun h => absurd (h ▸ i0) hy.1⟩
    by_cases i1 : i = q y
    · exact ⟨y, i1.symm, by rw [i1, h1], fun h => absurd h i0, fun _ => rfl⟩
    · refine ⟨(π i).val • a + i.val • b, ?_, ?_, fun h => absurd h i0, fun h => absurd h i1⟩ <;>
        simp [pa, pb, qa, qb]
  choose X X1 X2 X3 X4 using all
  have a0 := st.left_ne
  have b0 := st.symm.left_ne
  have inj : ∀ s ∈ X '' {i | i ≠ -1 ∧ i ≠ 1}, ∀ s' ∈ X '' {i | i ≠ -1 ∧ i ≠ 1},
      q s = q s' → s = s' := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
    rw [X1, X1] at h; rw [h]
  have inj' : ∀ s ∈ X '' {i | i ≠ -1 ∧ i ≠ 1}, ∀ s' ∈ X '' {i | i ≠ -1 ∧ i ≠ 1},
      p s = p s' → s = s' := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
    rw [X2, X2] at h; rw [π.injective h]
  refine ⟨X '' {i | i ≠ -1 ∧ i ≠ 1}, ⟨0, ⟨?_, n1.symm⟩, X3 0 rfl⟩,
    ⟨q y, ⟨hy.2.2, hy.2.1⟩, X4 _ rfl⟩, fun s hs => ⟨fun h => ?_, fun h => ?_⟩, inj, inj',
    fun i h h' => ⟨X i, ⟨i, ⟨h, h'⟩, rfl⟩, X1 i⟩, ?_, fun i h h' => ?_, ?_⟩
  · intro h; exact n1 (by linear_combination h)
  · exact a0 (by simpa using inj _ h _ hs (by rw [map_add, qa, add_zero]))
  · exact b0 (by simpa using inj' _ h _ hs (by rw [map_add, pb, add_zero]))
  · rintro _ ⟨i, hi, rfl⟩
    rw [X1]; exact hi
  · refine ⟨X (π.symm i), ⟨_, ⟨fun e => h ?_, fun e => h' ?_⟩, rfl⟩, by rw [X2, π.apply_symm_apply]⟩
    · rw [← h2, ← e, π.apply_symm_apply]
    · rw [← h3, ← e, π.apply_symm_apply]
  · rintro _ ⟨i, hi, rfl⟩
    rw [X2, ← h2, ← h3]
    exact ⟨fun h => hi.1 (π.injective h), fun h => hi.2 (π.injective h)⟩

/-- Two places next to `0` and `s`, and two gaps in a row away from them. -/
theorem exists_gap [NeZero m] (hm : 4 ≤ m) (s : ZMod m) : ∃ i j k : ZMod m, (i = 0 ∨ i = -1) ∧
    (j = s ∨ j = s - 1) ∧ i ≠ j ∧ (i ≠ k - 1 ∧ i ≠ k) ∧ j ≠ k - 1 ∧ j ≠ k := by
  rcases hm.eq_or_lt with rfl | hm
  · revert s; decide
  · obtain ⟨j, hj, h0⟩ : ∃ j, (j = s ∨ j = s - 1) ∧ (0 : ZMod m) ≠ j := by
      by_cases h : (0 : ZMod m) = s
      · refine ⟨s - 1, Or.inr rfl, fun h' => ?_⟩
        have : ((1 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination h' - h
        have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 m).1 this)
        omega
      · exact ⟨s, Or.inl rfl, h⟩
    obtain ⟨k, hk⟩ : ∃ k, k ∉ ({0, 1, j, j + 1} : Finset (ZMod m)) := by
      by_contra! h
      have h1 := Finset.card_le_card (fun x _ => h x : Finset.univ ⊆ _)
      have h2 := Finset.card_le_four (a := (0 : ZMod m)) (b := 1) (c := j) (d := j + 1)
      rw [Finset.card_univ, ZMod.card] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    refine ⟨0, j, k, Or.inl rfl, hj, h0, ⟨fun h => hk.2.1 ?_, Ne.symm hk.1⟩, fun h => hk.2.2.2 ?_,
      Ne.symm hk.2.2.1⟩ <;> linear_combination -h

/-- A step `u` from a class without switches of `b` leads, for one of three points, to a place that
no switch touches. -/
theorem exists_free {p : A →+ ZMod m} (pb : p b = 0) {S : Set A}
    (inj : ∀ s ∈ S, ∀ s' ∈ S, p s = p s' → s = s') (b2 : 2 • b ≠ 0) (b4 : 4 • b ≠ 0) (x : A) :
    ∃ n : ℕ, x + (2 * n) • b ∉ S ∧ x + (2 * n) • b - a ∉ S := by
  by_contra! h
  have two : ∀ {y : A} {n n' : ℕ}, y + (2 * n) • b ∈ S → y + (2 * n') • b ∈ S →
      (2 * n) • b = (2 * n') • b := fun h1 h2 =>
    add_left_cancel (inj _ h1 _ h2 (by simp [pb]))
  have move : ∀ n : ℕ, x + (2 * n) • b - a = x - a + (2 * n) • b := fun n => by abel
  have k : ∀ n : ℕ, x + (2 * n) • b ∈ S ∨ x - a + (2 * n) • b ∈ S := fun n => by
    rw [← move]; exact or_iff_not_imp_left.2 (h n)
  have e01 : (2 * 0) • b ≠ (2 * 1) • b := by simpa using b2.symm
  have e02 : (2 * 0) • b ≠ (2 * 2) • b := by simpa using b4.symm
  have e12 : (2 * 1) • b ≠ (2 * 2) • b := fun h => b2 (by
    have : (2 * 1) • b + 2 • b = (2 * 1) • b + 0 := by rw [add_zero, ← add_smul]; exact h.symm
    exact add_left_cancel this)
  rcases k 0 with h0 | h0 <;> rcases k 1 with h1 | h1 <;> rcases k 2 with h2 | h2
  exacts [e01 (two h0 h1), e01 (two h0 h1), e02 (two h0 h2), e12 (two h1 h2), e12 (two h1 h2),
    e02 (two h0 h2), e01 (two h0 h1), e01 (two h0 h1)]

/-- The theorem, when the step `c` crosses the classes of `a` far enough. -/
theorem isHamiltonDecomposableInto_aux [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (gen : AddSubgroup.closure {a, b} = ⊤) (hm : 4 ≤ m)
    (h1 : (AddSubgroup.zmultiples a).index = m) (h2 : (AddSubgroup.zmultiples b).index = m)
    (h3 : (AddSubgroup.closure {c, d}).index = 2) (hb : b ∉ AddSubgroup.closure {c, d})
    (b4 : 4 • b ≠ 0) (far : c ∉ AddSubgroup.zmultiples a ∧ c - b ∉ AddSubgroup.zmultiples a ∧
      c + b ∉ AddSubgroup.zmultiples a) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  have : NeZero m := ⟨by omega⟩
  set L := AddSubgroup.closure {c, d} with hL
  have cL : c ∈ L := AddSubgroup.subset_closure (by simp)
  have dL : d ∈ L := AddSubgroup.subset_closure (by simp)
  have twoL : ∀ {x y}, x + y ∈ L ↔ (x ∈ L ↔ y ∈ L) := AddSubgroup.add_mem_iff_of_index_two h3
  obtain ⟨q, qa, qb, qk⟩ := exists_number gen h1
  obtain ⟨p, pb, pa, pk⟩ := exists_number (by rwa [Set.pair_comm] at gen) h2
  have qc : q c ≠ 0 ∧ q c ≠ 1 ∧ q c ≠ -1 :=
    ⟨fun h => far.1 (qk _ h), fun h => far.2.1 (qk _ (by rw [map_sub, h, qb, sub_self])),
      fun h => far.2.2 (qk _ (by rw [map_add, h, qb, neg_add_cancel]))⟩
  -- the switches
  obtain ⟨i, j, k, hi, hj, ij, ki, kj⟩ := exists_gap hm (p c)
  obtain ⟨x, hx, x0, px⟩ : ∃ x, q x = 0 ∧ (0 = x ∨ 0 - a = x) ∧ p x = i := by
    rcases hi with rfl | rfl
    · exact ⟨0, map_zero q, Or.inl rfl, map_zero p⟩
    · exact ⟨0 - a, by simp [qa], Or.inr rfl, by simp [pa]⟩
  obtain ⟨y, hy, y0, py⟩ : ∃ y, q y = q c ∧ (c = y ∨ c - a = y) ∧ p y = j := by
    rcases hj with rfl | rfl
    · exact ⟨c, rfl, Or.inl rfl, rfl⟩
    · exact ⟨c - a, by simp [qa], Or.inr rfl, by simp [pa]⟩
  obtain ⟨S, xS, yS, vS, qi, pi, qu, qn, pu, pn⟩ := exists_switches hm pa pb qa qb ab hx
    (hy ▸ qc) (by rwa [px, py]) (px ▸ ki) (py ▸ kj)
  -- a step of `L` that leaves the classes of `b`
  have off : p c ≠ 0 ∨ p d ≠ 0 := by
    by_contra! h
    have : L ≤ p.ker := by
      rw [hL, AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h.1, h.2]
    have a2 : p (a + a) = 0 := this (twoL.2 Iff.rfl)
    rw [map_add, pa, one_add_one_eq_two] at a2
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 m).1 (by exact_mod_cast a2))
    omega
  -- the second exchange, and the two cycles of `L`
  have b2 : 2 • b ≠ 0 := by rw [two_nsmul]; exact ab.right
  obtain ⟨z₀, z0L, z0⟩ : ∃ z ∈ L, p z = k := by
    by_cases h : k.val • a ∈ L
    · exact ⟨_, h, by simp [pa]⟩
    · exact ⟨k.val • a + b, twoL.2 (by simp [h, hb]), by simp [pa, pb]⟩
  have even : ∀ n : ℕ, (2 * n) • b ∈ L := fun n => by
    rw [mul_smul, two_nsmul]; exact twoL.2 Iff.rfl
  have cut0 : (0 : A) ∈ S ∨ 0 - a ∈ S := x0.imp (fun h => by rwa [h]) fun h => by rwa [h]
  have cutc : c ∈ S ∨ c - a ∈ S := y0.imp (fun h => by rwa [h]) fun h => by rwa [h]
  obtain ⟨u, z, uL, zL, pu0, pz, free, C, D, ⟨disj, sup⟩, ⟨C2, D2⟩, ⟨C1, D1⟩, eC, eD⟩ :
      ∃ u z, ∃ uL : u ∈ L, ∃ zL : z ∈ L, p u ≠ 0 ∧ p z = k ∧ (z + u ∉ S ∧ z + u - a ∉ S) ∧
        Splits (⟨c, cL⟩ : L) ⟨d, dL⟩ 0 ⟨c, cL⟩ ⟨z, zL⟩ ⟨u, uL⟩ := by
    have pick : ∀ u ∈ L, ∃ z ∈ L, p z = k ∧ z + u ∉ S ∧ z + u - a ∉ S := fun u _ => by
      obtain ⟨n, h⟩ := exists_free pb pi b2 b4 (z₀ + u)
      rw [add_right_comm] at h
      exact ⟨_, L.add_mem z0L (even n), by simp [pb, z0], h⟩
    have st := cd.restrict cL dL
    have top := closure_pair_eq_top c d
    by_cases pd : p d = 0
    · have pc := off.resolve_right (not_not.2 pd)
      obtain ⟨z, zL, pz, free⟩ := pick c cL
      refine ⟨c, z, cL, zL, pc, pz, free, (splits_of_not_plain st top fun h => pc ?_).2.1 _ _ ?_⟩
      · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
          (h.2 ▸ AddSubgroup.mem_top (⟨c, cL⟩ : L))
        have : n • d = c := congrArg Subtype.val hn
        rw [← this, map_zsmul, pd, smul_zero]
      · intro h
        have h : (0 : A) = z := congrArg Subtype.val h
        rw [← h, zero_add] at free
        exact cutc.elim free.1 free.2
    · obtain ⟨z, zL, pz, free⟩ := pick d dL
      exact ⟨d, z, dL, zL, pd, pz, free, splits_cross st top _ _⟩
  -- the colours at the start
  obtain ⟨κ, k0, k1, k2, k3⟩ := exists_colour_of_pairs ac ad bc bd (disjoint_switched ab (S := S))
    (sup_switched ab) (disjoint_doubled h3 hb disj) (sup_doubled h3 hb cL dL sup)
  have fair : Fair (circulantGraph {a, b, c, d}) κ := by
    intro i
    fin_cases i
    · exact k0 ▸ encard_neighborSet ab vS
    · exact k1 ▸ encard_neighborSet ab.symm vS.symm
    · exact k2 ▸ encard_doubled h3 hb C2
    · exact k3 ▸ encard_doubled h3 hb D2
  -- the two exchanges
  have square : ∀ {P Q : Fin 4} {E : SimpleGraph L} {z t : A} (zL : z ∈ L) (tL : t ∈ L),
      (part (circulantGraph {a, b, c, d}) κ P).Adj z (z + b) →
      (part (circulantGraph {a, b, c, d}) κ P).Adj (z + t) (z + t + b) →
      part (circulantGraph {a, b, c, d}) κ Q = doubled E b →
      E.Adj ⟨z, zL⟩ (⟨z, zL⟩ + ⟨t, tL⟩) →
      Square (circulantGraph {a, b, c, d}) κ P Q z (z + b) (z + t) (z + t + b) ∧
        side L z ≠ side L (z + b) := by
    intro P Q E z t zL tL l1 l2 e l3
    refine ⟨⟨l1, l2, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [e]; exact adj_of_adj l3
    · rw [e]; exact adj_of_adj_add l3
    · intro h
      rw [add_assoc, left_eq_add] at h
      exact hb (by rw [eq_neg_of_add_eq_zero_right h]; exact L.neg_mem tL)
    · intro h
      exact hb (add_left_cancel h ▸ tL)
    · rw [Ne, side_eq, L.add_mem_cancel_left zL]
      simp [zL, hb]
  have s1 := square (P := 0) (Q := 2) L.zero_mem cL (by rw [k0]; exact adj_right ab cut0)
    (by rw [k0, zero_add]; exact adj_right ab cutc) k2 eC
  have s2 := square (P := 1) (Q := 3) zL uL
    (by rw [k1]; exact adj_left ab.symm (fun h => (pn _ h).2 pz)
          fun h => (pn _ h).1 (by rw [map_sub, pz, pa]))
    (by rw [k1]; exact adj_left ab.symm free.1 free.2) k3 eD
  have l1 : arc (-1) 1 (q 0) ≠ arc (-1) 1 (q (0 + c)) := by
    have v1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
    have h0 := (ZMod.val_eq_zero (q c)).not.2 qc.1
    have h1 : (q c).val ≠ 1 := fun h => qc.2.1 (ZMod.val_injective m (h.trans v1.symm))
    rw [map_zero, zero_add, arc, arc, show (0 : ZMod m) - -1 - 1 = 0 by ring,
      show q c - -1 - 1 = q c by ring, show (1 : ZMod m) - -1 - 1 = 1 by ring, v1, ZMod.val_zero,
      ite_eq_left (by omega), ite_eq_right (by omega)]
    omega
  have l2 : arc (k - 1) k (p z) ≠ arc (k - 1) k (p (z + u)) := by
    have h0 := (ZMod.val_eq_zero (p u)).not.2 pu0
    rw [map_add, pz, arc, arc, show k - (k - 1) - 1 = 0 by ring,
      show k + p u - (k - 1) - 1 = p u by ring, ZMod.val_zero, ite_eq_left le_rfl,
      ite_eq_right (by omega)]
    omega
  obtain ⟨κ', f, o⟩ := exists_one_of_squares (p := 0) (p' := 1) (q := 2) (q' := 3) fair (by decide)
    (upto_arc ab qa qb qk qi qu qn k0) (upto_arc ab.symm pb pa pk pi pu pn k1)
    (upto_doubled h3 hb C1 k2) (upto_doubled h3 hb D1 k3)
    (fun v => ⟨⟨arc_le _ _ _, arc_le _ _ _⟩, side_le L v, side_le L v⟩)
    ⟨_, _, _, _, s1.1, l1, s1.2⟩ ⟨_, _, _, _, s2.1, l2, s2.2⟩
  refine isHamiltonDecomposableInto f fun i => ?_
  fin_cases i
  exacts [o.1, o.2.1, o.2.2.1, o.2.2.2]

/-- The step `t` goes from a class of the multiples of `a` to one that is not itself nor a
neighbour, where `b` goes from each class to the next. -/
def Far (a b t : A) : Prop := t ∉ AddSubgroup.zmultiples a ∧ t - b ∉ AddSubgroup.zmultiples a ∧
  t + b ∉ AddSubgroup.zmultiples a

/-- If `c` and `d` generate a subgroup with `a` and without `b`, one of them goes far. -/
theorem exists_far (ha : a ∈ AddSubgroup.closure {c, d}) (hb : b ∉ AddSubgroup.closure {c, d})
    (h : ¬ (AddSubgroup.zmultiples a).index ∣ (AddSubgroup.closure {c, d}).index) :
    Far a b c ∨ Far a b d := by
  have le : AddSubgroup.zmultiples a ≤ AddSubgroup.closure {c, d} := by simpa using ha
  have key : ∀ t ∈ AddSubgroup.closure {c, d}, t ∉ AddSubgroup.zmultiples a → Far a b t :=
    fun t ht h => ⟨h, fun h' => hb (by simpa using sub_mem ht (le h')),
      fun h' => hb (by simpa using sub_mem (le h') ht)⟩
  by_contra! no
  refine h (AddSubgroup.index_dvd_of_le ?_)
  rw [AddSubgroup.closure_le]
  rintro x (rfl | rfl)
  · by_contra h'
    exact no.1 (key _ (AddSubgroup.subset_closure (by simp)) h')
  · by_contra h'
    exact no.2 (key _ (AddSubgroup.subset_closure (by simp)) h')

/-- **Two generating steps with as many tours each.** The steps `a` and `b` generate the group, and
their multiples have the same number `m` of classes, four or more. The steps `c` and `d` generate a
subgroup with two classes, `b` is not in it, and one of the two goes far across the classes of the
multiples of `a`. -/
theorem isHamiltonDecomposableInto [Finite A] (ab : Steps a b) (cd : Steps c d) (ac : Steps a c)
    (ad : Steps a d) (bc : Steps b c) (bd : Steps b d) (gen : AddSubgroup.closure {a, b} = ⊤)
    (h1 : 4 ≤ (AddSubgroup.zmultiples a).index)
    (h2 : (AddSubgroup.zmultiples b).index = (AddSubgroup.zmultiples a).index)
    (h3 : (AddSubgroup.closure {c, d}).index = 2) (hb : b ∉ AddSubgroup.closure {c, d})
    (b4 : 4 • b ≠ 0) (far : Far a b c ∨ Far a b d) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  rcases far with far | far
  · exact isHamiltonDecomposableInto_aux ab cd ac ad bc bd gen h1 rfl h2 h3 hb b4 far
  · rw [Set.pair_comm c d] at h3 hb ⊢
    exact isHamiltonDecomposableInto_aux ab cd.symm ad ac bd bc gen h1 rfl h2 h3 hb b4 far

end EqualTours

namespace EightSteps

open SimpleGraph PaperLib.SimpleGraph ColourSwitch

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- **Eight neighbours, two generating steps with as many tours each**, four or more, and two steps
that generate a subgroup with two classes. -/
theorem isHamiltonDecomposableInto_of_equal_tours [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (neg : ∀ x ∈ S, -x ∈ S) {a b c d : A} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (ab : Steps a b) (cd : Steps c d) (ac : Steps a c) (ad : Steps a d)
    (bc : Steps b c) (bd : Steps b d) (gen : AddSubgroup.closure {a, b} = ⊤)
    (h1 : 4 ≤ (AddSubgroup.zmultiples a).index)
    (h2 : (AddSubgroup.zmultiples b).index = (AddSubgroup.zmultiples a).index)
    (h3 : (AddSubgroup.closure {c, d}).index = 2) (ob : b ∉ AddSubgroup.closure {c, d})
    (b4 : 4 • b ≠ 0)
    (far : a ∈ AddSubgroup.closure {c, d} ∨ EqualTours.Far a b c ∨ EqualTours.Far a b d) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rw [EdgeColours.circulantGraph_eq eight neg ha hb hc hd ab cd ac ad bc bd]
  refine EqualTours.isHamiltonDecomposableInto ab cd ac ad bc bd gen h1 h2 h3 ob b4
    (far.elim (fun h => EqualTours.exists_far h ob fun h' => ?_) id)
  have := Nat.le_of_dvd two_pos (h3 ▸ h')
  omega

end EightSteps
