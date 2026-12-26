module

public import KnownResultsPaperLib.Combinatorics.Graph.CirculantSix

/-!
# Dean's theorem: six neighbours, one step all round

**`isHamiltonDecomposableInto_of_generator`**: six different steps `±a`, `±b`, `±c` in a finite
commutative group, where `c` alone generates the group. The graph that joins every element to its
six neighbours splits into three Hamilton cycles. Nothing is asked of `a` and `b` together.

This is the Main Theorem of M. Dean, *On Hamilton cycle decomposition of 6-regular circulant
graphs*, Graphs Combin. 22 (2006) 331–340, p. 331; the proof is on p. 340. As there, the multiples
of `a` and `b` cut the group into layers, `c` leads from each to the next (`exists_iso`), and the
layers are joined (`layered_all`). Layers of 6 notes with steps 1 and 2 are his Lemma 3.2
(`layered_six`, with other cycles than his). Layers of 9 and 12 notes with a step of order 3 are
given here by explicit tours, because the switches of `FourNeighbours.lean` do not always leave a
W-path there.
-/

@[expose] public section

namespace ColourSwitch

open SimpleGraph SwitchedTorus Layers

/-! ### The small note clocks -/

theorem splitW_nine_one_three : SplitW (1 : ZMod 9) 3 :=
  splitW_of_tours ⟨by decide, by decide, by decide, by decide⟩ {0, 2, 4}
    [0, 8, 5, 2, 1, 4, 7, 6, 3] [0, 1, 7, 8, 2, 3, 4, 5, 6] 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem splitW_nine_two_three : SplitW (2 : ZMod 9) 3 :=
  splitW_of_tours ⟨by decide, by decide, by decide, by decide⟩ {0, 1}
    [0, 3, 6, 8, 1, 4, 2, 5, 7] [0, 2, 8, 5, 3, 1, 7, 4, 6] 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem splitW_nine_three_four : SplitW (3 : ZMod 9) 4 :=
  splitW_of_tours ⟨by decide, by decide, by decide, by decide⟩ {0, 1, 2}
    [0, 4, 8, 2, 6, 3, 7, 1, 5] [0, 3, 8, 5, 2, 7, 4, 1, 6] 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem splitW_twelve_one_four : SplitW (1 : ZMod 12) 4 :=
  splitW_of_tours ⟨by decide, by decide, by decide, by decide⟩ {0, 2, 5}
    [0, 11, 10, 6, 2, 1, 5, 9, 8, 7, 3, 4] [0, 8, 4, 5, 6, 7, 11, 3, 2, 10, 9, 1] 6 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem splitW_twelve_three_four : SplitW (3 : ZMod 12) 4 :=
  splitW_of_tours ⟨by decide, by decide, by decide, by decide⟩ {0, 1, 2}
    [0, 9, 5, 1, 10, 7, 3, 6, 2, 11, 8, 4] [0, 8, 5, 2, 10, 6, 9, 1, 4, 7, 11, 3] 4 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem splitW_twelve_four_five : SplitW (4 : ZMod 12) 5 :=
  splitW_of_tours ⟨by decide, by decide, by decide, by decide⟩ {0, 1, 3}
    [0, 5, 10, 2, 6, 1, 9, 4, 8, 3, 11, 7] [0, 8, 1, 5, 9, 2, 7, 3, 10, 6, 11, 4] 5 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Dean's Lemma 3.2**: layers of 6 notes with steps 1 and 2. -/
theorem layered_six {x : ℕ} (hx : 2 ≤ x) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(1 : ZMod 6), 2}) x ⊔ steep (Equiv.addRight (1 : ZMod 6)) x) 3 := by
  have st : Steps (1 : ZMod 6) 2 := ⟨by decide, by decide, by decide, by decide⟩
  have hS : Valid (1 : ZMod 6) 2 (({0} : Finset (ZMod 6)) : Set (ZMod 6)) := by
    have : ∀ x ∈ ({0} : Finset (ZMod 6)), x + 1 ∉ ({0} : Finset (ZMod 6)) ∧
      x + 2 ∉ ({0} : Finset (ZMod 6)) := by decide
    exact this
  have h1 : (switched (1 : ZMod 6) 2 (({0} : Finset (ZMod 6)) : Set (ZMod 6))).Connected :=
    connected_of_tour [0, 2, 1, 3, 4, 5]
      ((show List.IsChain (swAdj (1 : ZMod 6) 2 {0}) [0, 2, 1, 3, 4, 5] by decide).imp
        fun _ _ => (swAdj_iff st).1) (by decide)
  have h2 : (switched (2 : ZMod 6) 1 (({0} : Finset (ZMod 6)) : Set (ZMod 6))).Connected :=
    connected_of_tour [0, 1, 5, 3, 2, 4]
      ((show List.IsChain (swAdj (2 : ZMod 6) 1 {0}) [0, 1, 5, 3, 2, 4] by decide).imp
        fun _ _ => (swAdj_iff st.symm).1)
      (by decide)
  have e := sup_switched (S := (({0} : Finset (ZMod 6)) : Set (ZMod 6))) st
  have key : ∀ {K}, K ≤ circulantGraph {(1 : ZMod 6), 2} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected →
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {(1 : ZMod 6), 2}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, inferInstance, ⟨h1, h2⟩, h3⟩
  rw [← e]
  refine isHamiltonDecomposableInto (key (e ▸ le_sup_left) (encard_neighborSet st hS) h1)
    (key (e ▸ le_sup_right) (encard_neighborSet st.symm hS.symm) h2) (disjoint_switched st) hx
    (.inl (by decide)) (p₁ := alt 0 4) (q₁ := alt 5 3) (p₂ := alt 2 0) (q₂ := alt 3 1)
    ?_ ?_ ?_ ?_ ?_
    fun F J => ⟨_, fun i hi t => all_six hx J i hi t⟩
  · intro g
    rcases Nat.mod_two_eq_zero_or_one g with h | h <;>
      simp only [alt, h, ite_true, one_ne_zero, ite_false] <;>
      exact (swAdj_iff st).1 (by decide)
  · intro g
    rcases Nat.mod_two_eq_zero_or_one g with h | h <;>
      simp only [alt, h, ite_true, one_ne_zero, ite_false] <;>
      exact (swAdj_iff st.symm).1 (by decide)
  · intro g
    rcases Nat.mod_two_eq_zero_or_one g with h | h
    · simp only [alt, h, show (g + 1) % 2 = 1 by omega, ite_true, one_ne_zero, ite_false]; decide
    · simp only [alt, h, show (g + 1) % 2 = 0 by omega, ite_true, one_ne_zero, ite_false]; decide
  · intro g
    rcases Nat.mod_two_eq_zero_or_one g with h | h
    · simp only [alt, h, show (g + 1) % 2 = 1 by omega, ite_true, one_ne_zero, ite_false]; decide
    · simp only [alt, h, show (g + 1) % 2 = 0 by omega, ite_true, one_ne_zero, ite_false]; decide
  · intro g
    rcases Nat.mod_two_eq_zero_or_one g with h | h <;>
      simp only [alt, h, ite_true, one_ne_zero, ite_false] <;> decide

/-! ### Every note clock -/

/-- Two multiples of a step that goes all round, without a common factor, generate the group. -/
theorem closure_eq_top {A : Type*} [AddCommGroup A] {c : A} (hc : AddSubgroup.zmultiples c = ⊤)
    {M p q : ℕ} (hM : M • c = 0) (h : Nat.gcd (Nat.gcd p q) M = 1) :
    AddSubgroup.closure {p • c, q • c} = ⊤ := by
  rw [eq_top_iff, ← hc, AddSubgroup.zmultiples_le]
  have h1 := Nat.gcd_eq_gcd_ab (Nat.gcd p q) M
  have h2 := Nat.gcd_eq_gcd_ab p q
  rw [h] at h1
  refine AddSubgroup.mem_closure_pair.2
    ⟨Nat.gcdA p q * Nat.gcdA (Nat.gcd p q) M, Nat.gcdB p q * Nat.gcdA (Nat.gcd p q) M, ?_⟩
  rw [← natCast_zsmul c p, ← natCast_zsmul c q, ← mul_smul, ← mul_smul, ← add_smul]
  have h3 : Nat.gcdA p q * Nat.gcdA (Nat.gcd p q) M * p +
      Nat.gcdB p q * Nat.gcdA (Nat.gcd p q) M * q = 1 - Nat.gcdB (Nat.gcd p q) M * M := by
    have h2' := congrArg (· * Nat.gcdA (Nat.gcd p q) M) h2
    push_cast at h1
    linarith
  rw [h3, sub_smul, one_smul, mul_smul, natCast_zsmul, hM, smul_zero, sub_zero]

/-- The layers of every note clock with four neighbours, joined. -/
theorem layered_all {N p q x : ℕ} (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N)
    (hg : Nat.gcd (Nat.gcd p q) N = 1) (hx : 2 ≤ x) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
        steep (Equiv.addRight (1 : ZMod N)) x) 3 := by
  have : NeZero N := ⟨by omega⟩
  have nz : ∀ m : ℕ, 0 < m → m < N → (m : ZMod N) ≠ 0 := fun m h1 h2 h =>
    absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff m N).1 h)) (by omega)
  have st : Steps (p : ZMod N) (q : ZMod N) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)
    · rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)
    · intro h
      refine nz (q - p) (by omega) (by omega) ?_
      rw [Nat.cast_sub hpq.le, h, sub_self]
    · rw [← Nat.cast_add]; exact nz _ (by omega) (by omega)
  have three : ∀ m : ℕ, 0 < m → 2 * m < N → 3 • (m : ZMod N) = 0 → N = 3 * m := fun m h1 h2 h => by
    rw [nsmul_eq_mul, ← Nat.cast_mul] at h
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ N).1 h
    have : k = 1 := by
      have h3 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
      by_contra h4
      have : N * 2 ≤ N * k := Nat.mul_le_mul_left N (by omega)
      omega
    subst this; omega
  by_cases h3 : Nat.card (ZMod N) ≤ 12 → 3 • (p : ZMod N) ≠ 0 ∧ 3 • (q : ZMod N) ≠ 0
  · refine layered hp hpq hq hx (splitW_of_generate st ?_ h3)
    have := closure_eq_top (A := ZMod N) (c := 1) (M := N) (p := p) (q := q) ?_ (by simp) hg
    · simpa using this
    · simpa using zmultiples_natCast_eq_top (n := N) (m := 1) (Nat.coprime_one_left N)
  · rw [Nat.card_zmod] at h3
    push Not at h3
    obtain ⟨h12, h3⟩ := h3
    have h4 : N = 3 * p ∨ N = 3 * q := by
      by_cases h : 3 • (p : ZMod N) = 0
      · exact Or.inl (three p hp (by omega) h)
      · exact Or.inr (three q (by omega) hq (h3 h))
    have hq4 : q ≤ 5 := by omega
    have hp4 : p ≤ 4 := by omega
    have done : ∀ {N p q : ℕ} [NeZero N], 0 < p → p < q → 2 * q < N → SplitW (p : ZMod N) q →
        PaperLib.SimpleGraph.IsHamiltonDecomposableInto
          (flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
            steep (Equiv.addRight (1 : ZMod N)) x) 3 := fun h1 h2 h3 h => layered h1 h2 h3 hx h
    rcases h4 with rfl | rfl <;> interval_cases p <;> interval_cases q <;> first
      | omega
      | (exfalso; revert hg; decide)
      | exact_mod_cast layered_six hx
      | exact done (by omega) (by omega) (by omega) (by exact_mod_cast splitW_nine_one_three)
      | exact done (by omega) (by omega) (by omega) (by exact_mod_cast splitW_nine_two_three)
      | exact done (by omega) (by omega) (by omega) (by exact_mod_cast splitW_nine_three_four)
      | exact done (by omega) (by omega) (by omega) (by exact_mod_cast splitW_twelve_one_four)
      | exact done (by omega) (by omega) (by omega) (by exact_mod_cast splitW_twelve_three_four)
      | exact done (by omega) (by omega) (by omega) (by exact_mod_cast splitW_twelve_four_five)

/-- The layers and the steps up through them are the graph of the three steps. -/
theorem exists_iso {A : Type*} [AddCommGroup A] [Finite A] {c : A}
    (hc : AddSubgroup.zmultiples c = ⊤) {N p q x : ℕ} (hN : Nat.card A = x * N) (hp : 0 < p)
    (hpq : p < q) (hq : 2 * q < N) (hx : 2 ≤ x) :
    Nonempty ((flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
      steep (Equiv.addRight (1 : ZMod N)) x) ≃g
        circulantGraph {c, (x * p) • c, (x * q) • c}) := by
  have : NeZero N := ⟨by omega⟩
  have ho : addOrderOf c = x * N := by rw [← hN, ← Nat.card_zmultiples, hc, AddSubgroup.card_top]
  have ho0 : (x * N) • c = 0 := ho ▸ addOrderOf_nsmul_eq_zero c
  have nz : ∀ m : ℕ, 0 < m → m < x * N → m • c ≠ 0 := fun m h1 h2 =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have lt : ∀ m, m < N → x * m < x * N := fun m h => Nat.mul_lt_mul_of_pos_left h (by omega)
  have hN2 : 2 ≤ x * N := le_trans (by omega) (Nat.mul_le_mul hx (show 1 ≤ N by omega))
  let h : ZMod N →+ A := ZMod.lift N ⟨zmultiplesHom A (x • c), by
    simp only [zmultiplesHom_apply, natCast_zsmul]; rw [← mul_nsmul, ho0]⟩
  have hh : ∀ k : ℕ, h (k : ZMod N) = (x * k) • c := fun k => by
    have := ZMod.lift_coe N ⟨zmultiplesHom A (x • c), by
      simp only [zmultiplesHom_apply, natCast_zsmul]; rw [← mul_nsmul, ho0]⟩ (k : ℤ)
    simp only [Int.cast_natCast, zmultiplesHom_apply, natCast_zsmul] at this
    rw [mul_nsmul]; exact this
  let f : Fin x × ZMod N → A := fun v => v.1.val • c + h v.2
  have hf : Function.Bijective f := by
    refine (Nat.bijective_iff_surjective_and_card f).2 ⟨fun y => ?_, by simp [hN]⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hc ▸ AddSubgroup.mem_top y)
    obtain ⟨h1, h2, h3⟩ := emod_facts (L := ((x * N : ℕ) : ℤ)) (by omega) m
    obtain ⟨n, hn⟩ : ∃ n : ℕ, m • c = n • c := by
      refine ⟨(m % (x * N : ℕ)).toNat, ?_⟩
      rw [← natCast_zsmul c, Int.toNat_of_nonneg h1, ← sub_eq_zero, ← sub_smul]
      obtain ⟨k, hk⟩ := h3
      rw [hk, mul_comm, mul_smul, natCast_zsmul, ho0, smul_zero]
    refine ⟨(⟨n % x, Nat.mod_lt _ (by omega)⟩, ((n / x : ℕ) : ZMod N)), ?_⟩
    simp only [f]
    rw [hh, ← add_nsmul, Nat.mod_add_div, hn]
  have up : ∀ {v w}, Up (x := x) (Equiv.addRight (1 : ZMod N)) v w → f w = f v + c := by
    rintro ⟨i, t⟩ ⟨j, u⟩ (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · simp only at h1 h2
      simp only [f, ← h1, ← h2, add_nsmul, one_nsmul]; abel
    · simp only [Equiv.coe_addRight] at h1 h2 h3
      have := hh 1
      rw [Nat.cast_one, mul_one, ← h1, add_nsmul, one_nsmul] at this
      simp only [f, h2, h3, map_add, this, zero_nsmul]; abel
  have flat' : ∀ (v : Fin x × ZMod N) (m : ℕ), f (v.1, v.2 + m) = f v + (x * m) • c := fun v m => by
    simp only [f, map_add, hh]; abel
  have s0 : (0 : ZMod N) ∉ ({(p : ZMod N), (q : ZMod N)} : Set (ZMod N)) := by
    have : ∀ m : ℕ, 0 < m → m < N → (0 : ZMod N) ≠ m := fun m h1 h2 h =>
      absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff m N).1 h.symm)) (by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨this p hp (by omega), this q (by omega) (by omega)⟩
  have s1 : (0 : A) ∉ ({c, (x * p) • c, (x * q) • c} : Set A) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h => nz 1 one_pos (by omega) (by rw [one_nsmul, ← h]), ?_, ?_⟩
    · exact (nz _ (Nat.mul_pos (by omega) hp) (lt p (by omega))).symm
    · exact (nz _ (Nat.mul_pos (by omega) (by omega)) (lt q (by omega))).symm
  set K := flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
    steep (Equiv.addRight (1 : ZMod N)) x with hK
  -- one step forwards
  have fwd : ∀ v w, f w - f v ∈ ({c, (x * p) • c, (x * q) • c} : Set A) → K.Adj v w := by
    intro v w hm
    have fl : ∀ m : ℕ, (m : ZMod N) ∈ ({(p : ZMod N), (q : ZMod N)} : Set (ZMod N)) →
        f w - f v = (x * m) • c → K.Adj v w := fun m hm e => by
      have : w = (v.1, v.2 + (m : ZMod N)) := hf.1 (by rw [flat', ← e]; abel)
      rw [this]
      exact Or.inl ⟨rfl, (circulantGraph_adj' s0).2 (Or.inr (by simpa using hm))⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with e | e | e
    · obtain ⟨w', hw'⟩ : ∃ w', Up (x := x) (Equiv.addRight (1 : ZMod N)) v w' := by
        by_cases hi : v.1.val + 1 < x
        · exact ⟨(⟨v.1.val + 1, hi⟩, v.2), Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(⟨0, by omega⟩, v.2 + 1), Or.inr ⟨by omega, rfl, rfl⟩⟩
      have : w = w' := hf.1 (by rw [up hw', ← e]; abel)
      rw [this]
      exact Or.inr (steep_adj_of_up hx hw')
    · exact fl p (by simp) e
    · exact fl q (by simp) e
  refine ⟨⟨Equiv.ofBijective f hf, fun {v w} => ?_⟩⟩
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, circulantGraph_adj' s1]
  constructor
  · rintro (h | h)
    · exact (fwd w v h).symm
    · exact fwd v w h
  · rintro (⟨h1, h2⟩ | h2)
    · have fl : ∀ {v w : Fin x × ZMod N}, v.1 = w.1 →
          w.2 - v.2 ∈ ({(p : ZMod N), (q : ZMod N)} : Set (ZMod N)) →
          f w - f v ∈ ({c, (x * p) • c, (x * q) • c} : Set A) := fun {v w} e hm => by
        have go : ∀ m : ℕ, w.2 - v.2 = (m : ZMod N) → f w - f v = (x * m) • c := fun m hm => by
          have : w = (v.1, v.2 + (m : ZMod N)) := Prod.ext e.symm (by rw [← hm]; simp)
          rw [this, flat']; abel
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
        exact Or.inr (hm.imp (go p) (go q))
      rcases (circulantGraph_adj' s0).1 h2 with h | h
      · exact Or.inl (fl h1.symm h)
      · exact Or.inr (fl h1 h)
    · rw [steep, fromRel_adj] at h2
      rcases h2.2 with h | h
      · exact Or.inr (by rw [up h]; simp)
      · exact Or.inl (by rw [up h]; simp)

/-- The case where the two other steps are given as multiples, the shorter one first. -/
theorem isHamiltonDecomposableInto_multiples {A : Type*} [AddCommGroup A] [Finite A] {c : A}
    (hc : AddSubgroup.zmultiples c = ⊤) {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hl : 2 * l < Nat.card A) (h1 : k ≠ 1) (h1' : l ≠ 1) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {c, k • c, l • c}) 3 := by
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.card A := ⟨_, rfl⟩
  have ho : addOrderOf c = M := by rw [hM, ← Nat.card_zmultiples, hc, AddSubgroup.card_top]
  have ho0 : M • c = 0 := ho ▸ addOrderOf_nsmul_eq_zero c
  have nz : ∀ m : ℕ, 0 < m → m < M → m • c ≠ 0 := fun m h1 h2 =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  rw [← hM] at hl
  obtain ⟨x, hx⟩ : ∃ x, x = Nat.gcd (Nat.gcd k l) M := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hk)
  obtain ⟨p, hp⟩ : x ∣ k := hx ▸ (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  obtain ⟨q, hq⟩ : x ∣ l := hx ▸ (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  obtain ⟨N, hN⟩ : x ∣ M := hx ▸ Nat.gcd_dvd_right ..
  rcases Nat.lt_or_ge 1 x with h2 | h2
  · have hg : Nat.gcd (Nat.gcd p q) N = 1 := by
      have : x * Nat.gcd (Nat.gcd p q) N = x * 1 := by
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hp, ← hq, ← hN, ← hx, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hx0 this
    have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hpq : p < q := lt_of_mul_lt_mul_left (hp ▸ hq ▸ hkl) (Nat.zero_le x)
    have hqN : 2 * q < N := by
      refine lt_of_mul_lt_mul_left (a := x) ?_ (Nat.zero_le x)
      rw [← hN, Nat.mul_left_comm, ← hq]; exact hl
    obtain ⟨e⟩ := exists_iso hc (N := N) (x := x) (by rw [← hM, hN]) hp0 hpq hqN h2
    have := (PaperLib.SimpleGraph.Iso.isHamiltonDecomposableInto_iff e).1
      (layered_all hp0 hpq hqN hg h2)
    rwa [← hp, ← hq] at this
  · -- the two other steps generate the group together
    have ne : ∀ i j : ℕ, i < j → j < M → j • c ≠ i • c := fun i j h1 h2 h => by
      refine nz (j - i) (by omega) (by omega) ?_
      rw [← Nat.sub_add_cancel h1.le, add_nsmul] at h
      simpa using h
    have add : ∀ i j : ℕ, 0 < i + j → i + j < M → i • c + j • c ≠ 0 := fun i j h1 h2 => by
      rw [← add_nsmul]; exact nz _ h1 h2
    have o := one_nsmul c
    refine isHamiltonDecomposableInto_three
      ⟨add k k (by omega) (by omega), add l l (by omega) (by omega),
        (ne k l hkl (by omega)).symm, add k l (by omega) (by omega)⟩
      (closure_eq_top hc ho0 (by omega)) hc ?_ ?_ ?_ ?_ ?_
    · have := add 1 1 (by omega) (by omega); rwa [o] at this
    · have := (ne 1 k (by omega) (by omega)).symm; rwa [o] at this
    · have := (ne 1 l (by omega) (by omega)).symm; rwa [o] at this
    · have := add 1 k (by omega) (by omega); rwa [o] at this
    · have := add 1 l (by omega) (by omega); rwa [o] at this

/-- Turning one step of a set round does not change the graph. -/
theorem circulantGraph_insert_neg {A : Type*} [AddCommGroup A] (a : A) (s : Set A) :
    circulantGraph (insert (-a) s) = circulantGraph (insert a s) := by
  ext u v
  simp only [circulantGraph_adj, Set.mem_insert_iff]
  have h1 : u - v = -a ↔ v - u = a := by rw [← neg_sub v u, neg_inj]
  have h2 : v - u = -a ↔ u - v = a := by rw [← neg_sub u v, neg_inj]
  rw [h1, h2]; tauto

/-- **Dean's theorem.** Six different steps `±a`, `±b`, `±c` in a finite commutative group, where
`c` alone generates the group: the graph joining every element to its six neighbours splits into
three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_generator {A : Type*} [AddCommGroup A] [Finite A] {a b c : A}
    (hc : AddSubgroup.zmultiples c = ⊤) (st : Steps a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hca' : c + a ≠ 0) (hcb' : c + b ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {c, a, b}) 3 := by
  have ho : addOrderOf c = Nat.card A := by rw [← Nat.card_zmultiples, hc, AddSubgroup.card_top]
  have ho0 : Nat.card A • c = 0 := ho ▸ addOrderOf_nsmul_eq_zero c
  have hpos : 0 < Nat.card A := Nat.card_pos
  -- each step, up to its sign, is a multiple below half the number of elements
  have half : ∀ y : A, y + y ≠ 0 → c ≠ y → c + y ≠ 0 →
      ∃ k : ℕ, 0 < k ∧ 2 * k < Nat.card A ∧ k ≠ 1 ∧ (k • c = y ∨ k • c = -y) := by
    intro y hy h1 h2
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hc ▸ AddSubgroup.mem_top y)
    obtain ⟨g1, g2, k, hk⟩ := emod_facts (L := (Nat.card A : ℤ)) (by omega) m
    obtain ⟨n, hn, hnM⟩ : ∃ n : ℕ, n • c = y ∧ n < Nat.card A := by
      refine ⟨(m % (Nat.card A : ℤ)).toNat, ?_, by omega⟩
      rw [← natCast_zsmul c, Int.toNat_of_nonneg g1, ← hm, eq_comm, ← sub_eq_zero, ← sub_smul, hk,
        mul_comm, mul_smul, natCast_zsmul, ho0, smul_zero]
    have n0 : n ≠ 0 := by rintro rfl; exact hy (by rw [← hn]; simp)
    have n2 : 2 * n ≠ Nat.card A := fun h => hy (by rw [← hn, ← add_nsmul, ← two_mul, h, ho0])
    have opp : (Nat.card A - n) • c = -y := by
      rw [eq_neg_iff_add_eq_zero, ← hn, ← add_nsmul, Nat.sub_add_cancel hnM.le, ho0]
    rcases lt_or_gt_of_ne n2 with h | h
    · refine ⟨n, by omega, h, ?_, Or.inl hn⟩
      rintro rfl; exact h1 (by rw [← hn, one_nsmul])
    · refine ⟨Nat.card A - n, by omega, by omega, fun h' => h2 ?_, Or.inr opp⟩
      rw [h', one_nsmul] at opp; rw [opp, neg_add_cancel]
  obtain ⟨k, k0, k2, k1, hk⟩ := half a st.left hca hca'
  obtain ⟨l, l0, l2, l1, hl⟩ := half b st.right hcb hcb'
  have e : circulantGraph {c, a, b} = circulantGraph {c, k • c, l • c} := by
    have ha : ∀ s : Set A, circulantGraph (insert a s) = circulantGraph (insert (k • c) s) :=
      fun s => by rcases hk with h | h <;> rw [h]; exact (circulantGraph_insert_neg a s).symm
    have hb : ∀ s : Set A, circulantGraph (insert b s) = circulantGraph (insert (l • c) s) :=
      fun s => by rcases hl with h | h <;> rw [h]; exact (circulantGraph_insert_neg b s).symm
    rw [Set.insert_comm c a, ha, Set.insert_comm (k • c) c, Set.pair_comm (k • c) b,
      Set.insert_comm c b, hb, Set.insert_comm (l • c) c, Set.pair_comm (l • c)]
  have hne : k ≠ l := by
    rintro rfl
    rcases hk with h | h <;> rcases hl with h' | h' <;> rw [h] at h'
    · exact st.ne h'
    · exact st.ne_neg (by rw [h', neg_add_cancel])
    · exact st.ne_neg (by rw [← h', add_neg_cancel])
    · exact st.ne (neg_injective h')
  rw [e]
  rcases lt_or_gt_of_ne hne with h | h
  · exact isHamiltonDecomposableInto_multiples hc k0 h l2 k1 l1
  · rw [Set.pair_comm]
    exact isHamiltonDecomposableInto_multiples hc l0 h k2 l1 k1

/-! ### Examples: 12 and 24 notes with steps 3, 4, 7, and 36 notes with steps 1, 4, 6 -/

example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {(7 : ZMod 12), 3, 4}) 3 :=
  isHamiltonDecomposableInto_of_generator
    (by exact_mod_cast zmultiples_natCast_eq_top (n := 12) (m := 7) (by decide))
    ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)

example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {(7 : ZMod 24), 3, 4}) 3 :=
  isHamiltonDecomposableInto_of_generator
    (by exact_mod_cast zmultiples_natCast_eq_top (n := 24) (m := 7) (by decide))
    ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)

/-- Here 4 and 6 together reach only every second note, so `isHamiltonDecomposableInto_three` does
not apply. -/
example : PaperLib.SimpleGraph.IsHamiltonDecomposableInto
    (circulantGraph {(1 : ZMod 36), 4, 6}) 3 :=
  isHamiltonDecomposableInto_of_generator
    (by exact_mod_cast zmultiples_natCast_eq_top (n := 36) (m := 1) (by decide))
    ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)

end ColourSwitch
