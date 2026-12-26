module

public import KnownResults.Combinatorics.Graph.CyclicCuts
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith

/-!
# Cuts that give one cycle, counted from below by reduced fractions

* **`CyclicCut.ncard_fractions_lt`**: `cutCount m a` is more than the number of reduced fractions `x / y`
  with `y < m` strictly between `a / m` and `(a + 1) / m`.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Lemma 3.4(a), pp. 7–8, where the two numbers differ by exactly one; the inequality is enough here.
-/

@[expose] public section

namespace CyclicCut

/-- The reduced fractions `x / y`, as pairs `(y, x)`, with `y < m`, strictly between `a / m` and
`(a + 1) / m`. -/
def fractions (m a : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ p.1 < m ∧ p.1.Coprime p.2 ∧ a * p.1 < m * p.2 ∧ m * p.2 < (a + 1) * p.1}

theorem finite_fractions (m a : ℕ) : (fractions m a).Finite := by
  refine ((Set.finite_Iio m).prod (Set.finite_Iio ((a + 1) * m))).subset ?_
  rintro ⟨y, x⟩ ⟨h0, h1, -, -, h4⟩
  simp only at h0 h1 h4
  refine ⟨h1, ?_⟩
  have h5 : (a + 1) * y ≤ (a + 1) * m := Nat.mul_le_mul_left _ h1.le
  have h6 : x ≤ m * x := Nat.le_mul_of_pos_left _ (by omega)
  exact h6.trans_lt (h4.trans_le h5)

/-- Adding a whole number to the fractions changes nothing. -/
theorem ncard_fractions_le_mod (m a : ℕ) :
    (fractions m a).ncard ≤ (fractions m (a % m)).ncard := by
  have ha := Nat.div_add_mod a m
  set d := a / m
  set r := a % m
  have hx : ∀ y x : ℕ, (y, x) ∈ fractions m a → d * y ≤ x := by
    rintro y x ⟨h0, h1, -, h3, -⟩
    simp only at h0 h1 h3
    rw [← ha] at h3
    by_contra! h
    nlinarith
  refine Set.ncard_le_ncard_of_injOn (fun p => (p.1, p.2 - d * p.1)) ?_ ?_ (finite_fractions _ _)
  · rintro ⟨y, x⟩ h
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (hx y x h)
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    simp only [Nat.add_sub_cancel_left] at h0 h1 h2 h3 h4 ⊢
    refine ⟨h0, h1, ?_, ?_, ?_⟩
    · simpa [Nat.coprime_mul_right_add_right, Nat.add_comm] using h2
    · simp only; rw [← ha] at h3; nlinarith
    · simp only; rw [← ha] at h4; nlinarith
  · rintro ⟨y, x⟩ h ⟨y', x'⟩ h' e
    have h1 := hx y x h
    have h2 := hx y' x' h'
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨rfl, e⟩ := e
    exact ⟨rfl, by omega⟩

theorem fractions_zero (m : ℕ) : fractions m 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨y, x⟩ ⟨h0, h1, -, h3, h4⟩
  simp only at h0 h1 h3 h4
  have : 0 < x := Nat.pos_of_ne_zero fun h => by simp [h] at h3
  nlinarith

theorem fractions_pred {m : ℕ} (hm : 0 < m) : fractions m (m - 1) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨y, x⟩ ⟨h0, h1, -, h3, h4⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0 h1 h3 h4
  have : x < y := lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
  nlinarith

/-- The recurrence for the fractions: the map `(y, x) ↦ (y - x, x)` splits them along a line. -/
theorem ncard_fractions_le {m a : ℕ} (h1 : 1 ≤ a) (h2 : a + 2 ≤ m) :
    (fractions m a).ncard + (if (m + 1).Coprime (a + 1) then 1 else 0) ≤
      (fractions (m - a) a).ncard + (fractions (a + 1) (m - 1 - a)).ncard + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = a + n + 2 := ⟨m - a - 2, by omega⟩
  rw [show a + n + 2 - a = n + 2 by omega, show a + n + 2 - 1 - a = n + 1 by omega]
  let g : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 - p.2, p.2)
  have hlt : ∀ y x : ℕ, (y, x) ∈ fractions (a + n + 2) a → 0 < x ∧ x < y := by
    rintro y x ⟨h0, h1', -, h3, h4⟩
    simp only at h0 h1' h3 h4
    refine ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h3, ?_⟩
    by_contra! h
    nlinarith
  -- the three parts
  let P : Set (ℕ × ℕ) := {p | p ∈ fractions (a + n + 2) a ∧ (n + 2) * p.2 < (a + 1) * (p.1 - p.2)}
  let Q : Set (ℕ × ℕ) := {p | p ∈ fractions (a + n + 2) a ∧ (a + 1) * (p.1 - p.2) < (n + 2) * p.2}
  let R : Set (ℕ × ℕ) := {p | p ∈ fractions (a + n + 2) a ∧ (n + 2) * p.2 = (a + 1) * (p.1 - p.2)}
  have hcover : fractions (a + n + 2) a ⊆ P ∪ Q ∪ R := by
    intro p hp
    rcases lt_trichotomy ((n + 2) * p.2) ((a + 1) * (p.1 - p.2)) with h | h | h
    · exact .inl (.inl ⟨hp, h⟩)
    · exact .inr ⟨hp, h⟩
    · exact .inl (.inr ⟨hp, h⟩)
  have hP : P.ncard ≤ (fractions (n + 2) a).ncard := by
    refine Set.ncard_le_ncard_of_injOn g ?_ ?_ (finite_fractions _ _)
    · rintro ⟨y, x⟩ ⟨hp, h⟩
      obtain ⟨hx0, hxy⟩ := hlt y x hp
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hxy
      obtain ⟨h0, h1', hc, h3, h4⟩ := hp
      simp only [show x + u + 1 - x = u + 1 by omega] at h0 h1' hc h3 h4 h ⊢
      have h5 : a * (u + 1) < (n + 2) * x := by nlinarith
      refine ⟨by simp [g], ?_, ?_, ?_, ?_⟩
      · simp only [g, show x + u + 1 - x = u + 1 by omega]
        by_contra! h6
        have : a < x := by
          by_contra! h7
          nlinarith
        omega
      · simp only [g, show x + u + 1 - x = u + 1 by omega]
        rwa [show x + u + 1 = (u + 1) + x by omega, Nat.coprime_add_self_left] at hc
      · simpa only [g, show x + u + 1 - x = u + 1 by omega] using h5
      · simpa only [g, show x + u + 1 - x = u + 1 by omega] using h
    · rintro ⟨y, x⟩ ⟨hp, -⟩ ⟨y', x'⟩ ⟨hp', -⟩ e
      have := hlt _ _ hp
      have := hlt _ _ hp'
      simp only [g, Prod.mk.injEq] at e ⊢
      omega
  have hQ : Q.ncard ≤ (fractions (a + 1) (n + 1)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun p => (g p).swap) ?_ ?_ (finite_fractions _ _)
    · rintro ⟨y, x⟩ ⟨hp, h⟩
      obtain ⟨hx0, hxy⟩ := hlt y x hp
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hxy
      obtain ⟨h0, h1', hc, h3, h4⟩ := hp
      simp only [show x + u + 1 - x = u + 1 by omega] at h0 h1' hc h3 h4 h ⊢
      have h5 : (n + 1) * x < (a + 1) * (u + 1) := by nlinarith
      refine ⟨hx0, ?_, ?_, ?_, ?_⟩
      · simp only [g, Prod.swap]
        by_contra! h6
        have : n + 1 < u + 1 := by
          by_contra! h7
          nlinarith
        omega
      · simp only [g, Prod.swap, show x + u + 1 - x = u + 1 by omega]
        rw [show x + u + 1 = (u + 1) + x by omega, Nat.coprime_add_self_left] at hc
        exact hc.symm
      · simpa only [g, Prod.swap, show x + u + 1 - x = u + 1 by omega] using h5
      · simpa only [g, Prod.swap, show x + u + 1 - x = u + 1 by omega] using h
    · rintro ⟨y, x⟩ ⟨hp, -⟩ ⟨y', x'⟩ ⟨hp', -⟩ e
      have := hlt _ _ hp
      have := hlt _ _ hp'
      simp only [g, Prod.swap, Prod.mk.injEq] at e ⊢
      omega
  have hR : R.ncard + (if (a + n + 2 + 1).Coprime (a + 1) then 1 else 0) ≤ 1 := by
    have hR1 : ∀ y x : ℕ, (y, x) ∈ R → ∃ g, n + 2 = g * (y - x) ∧ a + 1 = g * x := by
      rintro y x ⟨hp, h⟩
      obtain ⟨hx0, hxy⟩ := hlt y x hp
      have hc : (y - x).Coprime x := by
        have := hp.2.2.1
        simp only at this
        rwa [show y = (y - x) + x by omega, Nat.coprime_add_self_left] at this
      simp only at h
      obtain ⟨c, hc'⟩ : x ∣ a + 1 :=
        hc.symm.dvd_of_dvd_mul_right ⟨n + 2, by rw [← h]; ring⟩
      refine ⟨c, ?_, by rw [hc']; ring⟩
      rw [hc'] at h
      exact Nat.eq_of_mul_eq_mul_right hx0 (by rw [h]; ring)
    split_ifs with hg
    · have : R = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 ?_
        rintro ⟨y, x⟩ h
        obtain ⟨g, e1, e2⟩ := hR1 y x h
        have hc : (n + 2).Coprime (a + 1) := by
          rwa [show a + n + 2 + 1 = (n + 2) + (a + 1) by omega, Nat.coprime_add_self_left] at hg
        have hg1 : g = 1 := Nat.eq_one_of_dvd_coprimes hc ⟨_, e1⟩ ⟨_, e2⟩
        have hy : y < a + n + 2 := h.1.2.1
        have := hlt y x h.1
        subst hg1
        omega
      simp [this]
    · rw [add_zero, Set.ncard_le_one ((finite_fractions _ _).subset fun p (h : p ∈ R) => h.1)]
      rintro ⟨y, x⟩ h ⟨y', x'⟩ h'
      have hxy := hlt y x h.1
      have hxy' := hlt y' x' h'.1
      have hc : (y - x).Coprime x := by
        have := h.1.2.2.1
        simp only at this
        rwa [show y = (y - x) + x by omega, Nat.coprime_add_self_left] at this
      have hc' : (y' - x').Coprime x' := by
        have := h'.1.2.2.1
        simp only at this
        rwa [show y' = (y' - x') + x' by omega, Nat.coprime_add_self_left] at this
      obtain ⟨g, e1, e2⟩ := hR1 y x h
      obtain ⟨g', e1', e2'⟩ := hR1 y' x' h'
      have hgg : g = g' := by
        have h1 : (n + 2).gcd (a + 1) = g := by rw [e1, e2, Nat.gcd_mul_left, hc, mul_one]
        have h2 : (n + 2).gcd (a + 1) = g' := by rw [e1', e2', Nat.gcd_mul_left, hc', mul_one]
        exact h1.symm.trans h2
      subst hgg
      have hg0 : 0 < g := Nat.pos_of_ne_zero fun h => by simp [h] at e2
      have h1 := Nat.eq_of_mul_eq_mul_left hg0 (e1.symm.trans e1')
      have h2 := Nat.eq_of_mul_eq_mul_left hg0 (e2.symm.trans e2')
      simp only [Prod.mk.injEq]
      omega
  have hfin : (P ∪ Q ∪ R).Finite := (finite_fractions (a + n + 2) a).subset (by
    rintro p ((h | h) | h) <;> exact h.1)
  have h3 := Set.ncard_le_ncard hcover hfin
  have h4 := Set.ncard_union_le (P ∪ Q) R
  have h5 := Set.ncard_union_le P Q
  omega

/-- **Lemma 3.4(a), pp. 7–8 of the preprint**, as a lower bound. -/
theorem ncard_fractions_lt : ∀ m a : ℕ, a < m → (fractions m a).ncard < cutCount m a := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a ha
    have hbase := one_le_cutCount_zero (m := m) (by omega)
    rcases Nat.eq_zero_or_pos a with rfl | h1
    · rw [fractions_zero, Set.ncard_empty]; omega
    rcases Nat.lt_or_ge (a + 1) m with h2 | h2
    · have r := ncard_fractions_le h1 (by omega : a + 2 ≤ m)
      have r' := cutCount_add_le ha
      have i1 := ih (m - a) (by omega) _ (Nat.mod_lt a (by omega))
      have i2 := ih (a + 1) (by omega) _ (Nat.mod_lt (m - 1 - a) (by omega))
      have s1 := ncard_fractions_le_mod (m - a) a
      have s2 := ncard_fractions_le_mod (a + 1) (m - 1 - a)
      omega
    · obtain rfl : a = m - 1 := by omega
      have := cutCount_reflect (m := m) (a := 0) (by omega)
      rw [Nat.sub_zero] at this
      rw [fractions_pred (by omega), Set.ncard_empty, this]
      omega

end CyclicCut
