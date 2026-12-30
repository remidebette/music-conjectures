module

public import MusicConjectures.Paths.TwoCircles
public import MusicConjectures.Paths.TwoTourTree

/-!
# A step with two tours, when the other steps generate the whole group

The multiples of a step `y` have index 2 in a finite commutative group: `E`, and the other places.
`z` is a step outside `E` whose multiples have odd index `g ≥ 3` and that has order 6 or more. Two
Hamilton cycles of `E`, for example those of four more steps in `E`, are copied to the other places
by `z`. This gives four pieces: `y` with two tours, `z` with `g` tours, and two cycles with two
tours each.

* `double`: the cycle and its copy.
* **`isHamiltonDecomposableInto_of_double`**: exchanges of squares with `z` make four Hamilton
  cycles.

The tours of `y` take `g - 2` squares, one after the other, of two kinds in turn
(`TwoCircles.lean`). The first cycle takes one square, which goes to the class modulo `z` that they
do not meet: these squares lie along a tree on the classes (`TwoTourTree.lean`). So `g - 1` squares
make one tour of `z`, with classes of two colours, passed in opposite directions. The second cycle
needs one square more. It leaves one tour of `z` when it joins two classes of the same colour. For
this it starts at another place of the class where the square of the first cycle starts, and goes to
a class of the right colour (`exists_edges`). Both squares then block only two places of the row of
squares of `y`, and one of three rows is free.

The method is our own; the squares are those of C. Fan, D. R. Lick and J. Liu, *Pseudo-cartesian
product and hamiltonian decompositions of Cayley graphs on abelian groups*, Discrete Math. 158
(1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace TwoTourStep

open SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] {y z : A}

/-- A graph on a subgroup, and its copy moved by `z`. -/
def double {E : AddSubgroup A} (z : A) (D : SimpleGraph E) : SimpleGraph A where
  Adj v w := ∃ u u' : E, D.Adj u u' ∧ (v = u ∧ w = u' ∨ v = u + z ∧ w = u' + z)
  symm := ⟨fun _ _ ⟨u, u', h, h'⟩ => ⟨u', u, h.symm, h'.imp And.symm And.symm⟩⟩
  loopless := ⟨fun v ⟨u, u', h, h'⟩ => h.ne (Subtype.ext (by
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.symm.trans h2
    · exact add_right_cancel (h1.symm.trans h2)))⟩

section double

variable {E : AddSubgroup A} (hz : z ∉ E) {D : SimpleGraph E}
include hz

theorem ne_add (u u' : E) : (u : A) ≠ u' + z := fun h =>
  hz (by rw [show z = u - u' by rw [h]; abel]; exact sub_mem u.2 u'.2)

theorem double_low {u : E} {w : A} : (double z D).Adj u w ↔ ∃ u' : E, D.Adj u u' ∧ w = u' := by
  constructor
  · rintro ⟨v, v', h, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
    · exact ⟨v', by rwa [Subtype.ext h1], h2⟩
    · exact absurd h1 (ne_add hz _ _)
  · rintro ⟨u', h, h'⟩
    exact ⟨u, u', h, Or.inl ⟨rfl, h'⟩⟩

theorem double_high {u : E} {w : A} :
    (double z D).Adj (u + z) w ↔ ∃ u' : E, D.Adj u u' ∧ w = u' + z := by
  constructor
  · rintro ⟨v, v', h, ⟨h1, -⟩ | ⟨h1, h2⟩⟩
    · exact absurd h1.symm (ne_add hz _ _)
    · exact ⟨v', by rwa [Subtype.ext (add_right_cancel h1)], h2⟩
  · rintro ⟨u', h, h'⟩
    exact ⟨u, u', h, Or.inr ⟨rfl, h'⟩⟩

theorem encard_double (cov : ∀ a, a ∈ E ∨ a - z ∈ E)
    (deg : ∀ v, (D.neighborSet v).encard = 2) (v : A) :
    ((double z D).neighborSet v).encard = 2 := by
  rcases cov v with h | h
  · obtain ⟨u, rfl⟩ : ∃ u : E, (u : A) = v := ⟨⟨v, h⟩, rfl⟩
    have : (double z D).neighborSet u = (Subtype.val : E → A) '' D.neighborSet u := by
      ext w
      rw [mem_neighborSet, double_low hz]
      simp only [Set.mem_image, mem_neighborSet, eq_comm]
    rw [this, Subtype.val_injective.encard_image, deg]
  · obtain ⟨u, rfl⟩ : ∃ u : E, (u : A) + z = v := ⟨⟨v - z, h⟩, sub_add_cancel _ _⟩
    have : (double z D).neighborSet (u + z) = (fun u : E => (u : A) + z) '' D.neighborSet u := by
      ext w
      rw [mem_neighborSet, double_high hz]
      simp only [Set.mem_image, mem_neighborSet, eq_comm]
    rw [this, Function.Injective.encard_image, deg]
    exact fun u u' h => Subtype.ext (add_right_cancel h)

/-- One square joins a Hamilton cycle and its copy. -/
theorem one_double [Finite A] (cov : ∀ a, a ∈ E ∨ a - z ∈ E)
    (deg : ∀ v, (D.neighborSet v).encard = 2) (conn : D.Connected) {a b : E} (ab : D.Adj a b)
    {β : A → Bool} (h : β a = β (a + z))
    (hβ : ∀ v w, (double z D).Adj v w → s(v, w) ≠ s((a : A), (b : A)) →
      s(v, w) ≠ s((a : A) + z, (b : A) + z) → β v = β w) (v w : A) : β v = β w := by
  have e : ∀ {u u' : E}, D.Adj u u' → s(u, u') ≠ s(a, b) →
      β u = β u' ∧ β (u + z) = β (u' + z) := by
    intro u u' h1 h2
    have h3 : s((u : A), (u' : A)) ≠ s((a : A), (b : A)) := fun h => h2 (by
      simpa only [Sym2.eq_iff, Subtype.coe_inj] using h)
    have h4 : s((u : A) + z, (u' : A) + z) ≠ s((a : A) + z, (b : A) + z) := fun h => h2 (by
      simpa only [Sym2.eq_iff, add_left_inj, Subtype.coe_inj] using h)
    refine ⟨hβ _ _ ((double_low hz).2 ⟨u', h1, rfl⟩) h3 fun h => ?_,
      hβ _ _ ((double_high hz).2 ⟨u', h1, rfl⟩) (fun h => ?_) h4⟩
    · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ne_add hz _ _ h
    · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ne_add hz _ _ h.symm
  have walk : ∀ {u u' : E}, (D.deleteEdges {s(a, b)}).Reachable u u' →
      β u = β u' ∧ β (u + z) = β (u' + z) := by
    rintro u u' ⟨p⟩
    induction p with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ ih =>
      rw [deleteEdges_adj] at h
      have := e h.1 h.2
      exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
  have cyc : D.IsCycles := fun v _ => by rw [Set.ncard_def, deg v]; rfl
  have side := walk (cyc.reachable_deleteEdges ab)
  have all : ∀ {u u' : E}, D.Reachable u u' → β u = β u' ∧ β (u + z) = β (u' + z) := by
    rintro u u' ⟨p⟩
    induction p with
    | nil => exact ⟨rfl, rfl⟩
    | @cons u₁ u₂ _ h _ ih =>
      have : β u₁ = β u₂ ∧ β (u₁ + z) = β (u₂ + z) := by
        by_cases h1 : s(u₁, u₂) = s(a, b)
        · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [side, ⟨side.1.symm, side.2.symm⟩]
        · exact e h h1
      exact ⟨this.1.trans ih.1, this.2.trans ih.2⟩
  have rep : ∀ v, β v = β a := fun v => by
    rcases cov v with h' | h'
    · exact (all (conn.preconnected ⟨v, h'⟩ a)).1
    · have := (all (conn.preconnected ⟨v - z, h'⟩ a)).2
      rw [show ((⟨v - z, h'⟩ : E) : A) + z = v by simp] at this
      rw [this, h]
  rw [rep v, rep w]

end double

/-- Edges of the step `y` are the same only if they start at the same place. -/
theorem eq_of_edge (two : y + y ≠ 0) {x x' : A} (h : s(x, x + y) = s(x', x' + y)) : x = x' := by
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · refine absurd ?_ two
    rw [h1, add_assoc] at h2
    simpa using h2

/-- **An edge of each cycle, for the two single squares.** The places of `E` are the multiples of
`y`, and `g` is the odd number of classes modulo `z`. The edge of `D 0` changes the class; the edge
of `D 1` starts at another place of the same class. The classes of their other ends are at
distances one of which is odd and the other even, or the edge of `D 1` stays in the class. -/
theorem exists_edges {E : AddSubgroup A} {D : Fin 2 → SimpleGraph E} {g M : ℕ} {L : ℤ}
    (hy' : ∀ n m : ℤ, n • y = m • y ↔ (M : ℤ) ∣ n - m) (inE : ∀ n : ℤ, n • y ∈ E)
    (hcls : ∀ n m : ℤ, cls z (n • y) = cls z (m • y) ↔ (g : ℤ) ∣ n - m) (hL : (M : ℤ) = g * L)
    (L3 : 3 ≤ L) (three : 3 ≤ g) (g2 : g % 2 = 1) (name : ∀ u : E, ∃ n : ℤ, (u : A) = n • y)
    (some : ∀ v, ((D 1).neighborSet v).encard = 2) (conn : (D 0).Connected)
    (turn : ∃ c ∉ AddSubgroup.zmultiples z, ∀ u : E,
      (∃ r u', (D r).Adj u u' ∧ (u' : A) = u + c) ∧ ∃ r u', (D r).Adj u u' ∧ (u' : A) = u - c) :
    ∃ (a a₂ p p₂ : E) (α α₂ π π₂ : ℤ), (D 0).Adj a a₂ ∧ (D 1).Adj p p₂ ∧ (a : A) = α • y ∧
      (a₂ : A) = α₂ • y ∧ (p : A) = π • y ∧ (p₂ : A) = π₂ • y ∧ ¬ (g : ℤ) ∣ α₂ - α ∧
      (g : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π - α ∧ ¬ (M : ℤ) ∣ π₂ - α ∧
      ((π₂ - π) % g = 0 ∨ ((α₂ - α) % g + (π₂ - π) % g) % 2 = 1) := by
  have cadd : ∀ (a b : A), cls z (a + b) = cls z a + cls z b := fun a b => rfl
  choose num hnum using name
  let e : ℤ → E := fun n => ⟨n • y, inE n⟩
  have nume : ∀ {n : ℤ} {u : E}, (u : A) = n • y → (g : ℤ) ∣ num u - n := fun {n u} h =>
    (Dvd.intro _ hL.symm).trans ((hy' _ _).1 ((hnum u).symm.trans h))
  let q : E → E → ℤ := fun u u' => (num u' - num u) % g
  have q0 : ∀ {u u'}, q u u' = 0 ↔ (g : ℤ) ∣ num u' - num u := Int.dvd_iff_emod_eq_zero.symm
  -- an edge of the first cycle that changes the class, and one of the second cycle
  obtain ⟨a, a₂, p, p₂, aD, aq, pD, paq, pa, p₂a, odd'⟩ : ∃ a a₂ b b₂, (D 0).Adj a a₂ ∧ q a a₂ ≠ 0 ∧
      (D 1).Adj b b₂ ∧ q b a = 0 ∧ b ≠ a ∧ b₂ ≠ a ∧
      (q b b₂ = 0 ∨ (q a a₂ + q b b₂) % 2 = 1) := by
    have both : ∀ (u : E) (i : ℤ), i = 0 ∨ i = 1 →
        ∃ r v, (D r).Adj u v ∧ q u v ≠ 0 ∧ q u v % 2 = i := by
      intro u i hi
      obtain ⟨c, hc, h⟩ := turn
      obtain ⟨⟨r₁, u₁, h1, e1⟩, r₂, u₂, h2, e2⟩ := h u
      have n1 : ¬ (g : ℤ) ∣ num u₁ - num u := fun h' => hc (by
        have := (hcls _ _).2 h'
        rw [← hnum, ← hnum, e1, cadd, add_eq_left] at this
        exact (QuotientAddGroup.eq_zero_iff c).1 this)
      have sum : (g : ℤ) ∣ (num u₁ - num u) + (num u₂ - num u) := by
        have h3 : (num u₁ + num u₂) • y = (num u + num u) • y := by
          rw [add_smul, add_smul, ← hnum, ← hnum, ← hnum, e1, e2]; abel
        have := (Dvd.intro _ hL.symm).trans ((hy' _ _).1 h3)
        convert this using 1; ring
      have h3 : 0 < (num u₁ - num u) % g := lt_of_le_of_ne (Int.emod_nonneg _ (by omega))
        fun h' => n1 (Int.dvd_of_emod_eq_zero h'.symm)
      have h4 : (num u₁ - num u) % g < g := Int.emod_lt_of_pos _ (by omega)
      have h5 : (num u₂ - num u) % g = g - (num u₁ - num u) % g := by
        have h6 := sum.sub ((Int.dvd_self_sub_emod (x := num u₁ - num u) (m := g)).add
          (Int.dvd_self_sub_emod (x := num u₂ - num u) (m := g)))
        have h7 : 0 ≤ (num u₂ - num u) % g := Int.emod_nonneg _ (by omega)
        have h8 : (num u₂ - num u) % g < g := Int.emod_lt_of_pos _ (by omega)
        obtain ⟨k, hk⟩ := h6
        have h9 : (num u₁ - num u) % g + (num u₂ - num u) % g = g * k := by rw [← hk]; ring
        have k0 : 0 < k := by
          by_contra h'
          have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ g by omega) (not_lt.1 h')
          omega
        have k1 : k < 2 := by
          by_contra h'
          have := mul_le_mul_of_nonneg_left (not_lt.1 h') (show (0 : ℤ) ≤ g by omega)
          omega
        obtain rfl : k = 1 := by omega
        omega
      by_cases h6 : (num u₁ - num u) % g % 2 = i
      · exact ⟨r₁, u₁, h1, h3.ne', h6⟩
      · exact ⟨r₂, u₂, h2, by change (num u₂ - num u) % g ≠ 0; omega,
          by change (num u₂ - num u) % g % 2 = i; omega⟩
    obtain ⟨x, x₂, xD, xq⟩ : ∃ x x₂ : E, (D 0).Adj x x₂ ∧ q x x₂ ≠ 0 := by
      by_contra no
      push Not at no
      have : ∀ {u u' : E}, (D 0).Reachable u u' → cls z (u : A) = cls z (u' : A) := by
        rintro u u' ⟨w⟩
        induction w with
        | nil => rfl
        | @cons u v _ h _ ih =>
          rw [← ih, hnum u, hnum v]
          exact ((hcls _ _).2 (q0.1 (no _ _ h))).symm
      have h1 := this (conn.preconnected (e 0) (e 1))
      have := Int.le_of_dvd (by omega) ((dvd_sub_comm).1 ((hcls 0 1).1 h1))
      omega
    have nog : ∀ k : ℤ, 0 < k → k < 3 → ¬ (M : ℤ) ∣ k * g := fun k h1 h2 h => by
      rw [hL, mul_comm (g : ℤ) L] at h
      have := Int.le_of_dvd h1 (Int.dvd_of_mul_dvd_mul_right (by omega) h)
      omega
    have nek : ∀ {i j : ℤ}, 0 < i - j → i - j < 3 → e (num x + i * g) ≠ e (num x + j * g) :=
      fun {i j} h1 h2 h => nog _ h1 h2 (by
        have := (hy' _ _).1 (congrArg Subtype.val h)
        convert this using 1; ring)
    have qk : ∀ i j : ℤ, q (e (num x + i * g)) (e (num x + j * g)) = 0 := fun i j => q0.2 (by
      have h1 := nume (u := e (num x + i * g)) rfl
      have h2 := nume (u := e (num x + j * g)) rfl
      have := (h2.sub h1).add (Dvd.intro_left (j - i) rfl)
      convert this using 1; ring)
    have ex : e (num x + 0 * g) = x := Subtype.ext (by
      change (num x + 0 * g) • y = _
      rw [zero_mul, add_zero, ← hnum])
    refine TwoCircles.exists_choice both (p := e (num x + 1 * g)) (p' := e (num x + 2 * g)) xD xq
      ?_ ?_ (nek (by omega) (by omega)) ?_ ?_ (qk 2 1) ?_
    · have := nek (i := 1) (j := 0) (by omega) (by omega); rwa [ex] at this
    · have := nek (i := 2) (j := 0) (by omega) (by omega); rwa [ex] at this
    · have := qk 1 0; rwa [ex] at this
    · have := qk 2 0; rwa [ex] at this
    · have : ((D 1).neighborSet (e (num x + 2 * g))).Nonempty := by
        refine Set.ne_empty_iff_nonempty.1 fun h => ?_
        have := some (e (num x + 2 * g))
        rw [h] at this
        simp at this
      exact this
  obtain ⟨α, hα⟩ : ∃ n, n = num a := ⟨_, rfl⟩
  obtain ⟨α₂, hα₂⟩ : ∃ n, n = num a₂ := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ n, n = num p := ⟨_, rfl⟩
  obtain ⟨π₂, hπ₂⟩ : ∃ n, n = num p₂ := ⟨_, rfl⟩
  have ane : ¬ (g : ℤ) ∣ α₂ - α := by rw [hα, hα₂]; exact fun h => aq (q0.2 h)
  have gπ : (g : ℤ) ∣ π - α := by rw [hα, hπ, dvd_sub_comm]; exact q0.1 paq
  have odd₂ : (π₂ - π) % g = 0 ∨ ((α₂ - α) % g + (π₂ - π) % g) % 2 = 1 := by
    rw [hα, hα₂, hπ, hπ₂]; exact odd'
  replace hα : (a : A) = α • y := hα ▸ hnum a
  replace hα₂ : (a₂ : A) = α₂ • y := hα₂ ▸ hnum a₂
  replace hπ : (p : A) = π • y := hπ ▸ hnum p
  replace hπ₂ : (p₂ : A) = π₂ • y := hπ₂ ▸ hnum p₂
  have πα : ¬ (M : ℤ) ∣ π - α := fun h => pa (Subtype.ext (by rw [hα, hπ]; exact (hy' _ _).2 h))
  have π₂α : ¬ (M : ℤ) ∣ π₂ - α := fun h =>
    p₂a (Subtype.ext (by rw [hα, hπ₂]; exact (hy' _ _).2 h))
  exact ⟨a, a₂, p, p₂, α, α₂, π, π₂, aD, pD, hα, hα₂, hπ, hπ₂, ane, gπ, πα, π₂α, odd₂⟩

/-- **A step with two tours, and two cycles copied by `z`**: four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_double [Finite A] {G : SimpleGraph A}
    {E : AddSubgroup A} (hE : E = AddSubgroup.zmultiples y) {D : Fin 2 → SimpleGraph E}
    (index : E.index = 2) (hz : z ∉ E)
    (odd : Odd (AddSubgroup.zmultiples z).index) (three : 3 ≤ (AddSubgroup.zmultiples z).index)
    (big : 6 ≤ addOrderOf z) (deg : ∀ r v, ((D r).neighborSet v).encard = 2)
    (conn : ∀ r, (D r).Connected) (dis : Disjoint (D 0) (D 1))
    (step : ∀ r u u', (D r).Adj u u' → (u' : A) - u ≠ y)
    (turn : ∃ c ∉ AddSubgroup.zmultiples z, ∀ u : E,
      (∃ r u', (D r).Adj u u' ∧ (u' : A) = u + c) ∧ ∃ r u', (D r).Adj u u' ∧ (u' : A) = u - c)
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (double z (D r)).Adj v w) ∨ (circulantGraph {y}).Adj v w ∨
      (circulantGraph {z}).Adj v w) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  classical
  have := Fintype.ofFinite A
  have memE : ∀ a, a ∈ E ↔ ∃ n : ℤ, n • y = a := fun a => by rw [hE]; rfl
  set g := (AddSubgroup.zmultiples z).index with hg
  set M := addOrderOf y with hM
  have g2 : g % 2 = 1 := Nat.odd_iff.1 odd
  -- the numbers
  have hy : ∀ n : ℤ, n • y = 0 ↔ (M : ℤ) ∣ n := fun n => addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have hy' : ∀ n m : ℤ, n • y = m • y ↔ (M : ℤ) ∣ n - m := fun n m => by
    rw [← sub_eq_zero, ← sub_smul, hy]
  have inE : ∀ n : ℤ, n • y ∈ E := fun n => (memE _).2 ⟨n, rfl⟩
  have cov : ∀ a, a ∈ E ∨ a - z ∈ E := fun a => by
    by_cases h : a ∈ E
    · exact Or.inl h
    · refine Or.inr ?_
      rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two index, neg_mem_iff]
      tauto
  have hzs : cls z z = 0 := (QuotientAddGroup.eq_zero_iff z).2 (AddSubgroup.mem_zmultiples z)
  have csub : ∀ (a b : A), cls z (a - b) = cls z a - cls z b := fun a b => rfl
  have cadd : ∀ (a b : A), cls z (a + b) = cls z a + cls z b := fun a b => rfl
  have all : ∀ q : A ⧸ AddSubgroup.zmultiples z, ∃ n : ℤ, cls z (n • y) = q := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
    rcases (cov a).imp (memE _).1 (memE _).1 with ⟨n, h⟩ | ⟨n, h⟩
    · exact ⟨n, congrArg _ h⟩
    · refine ⟨n, (congrArg _ h).trans ?_⟩
      change cls z (a - z) = cls z a
      rw [csub, hzs, sub_zero]
  have hcls : ∀ n m : ℤ, cls z (n • y) = cls z (m • y) ↔ (g : ℤ) ∣ n - m := by
    intro n m
    have h1 : addOrderOf (cls z y) = g := by
      have top : AddSubgroup.zmultiples (cls z y) = ⊤ := by
        rw [AddSubgroup.eq_top_iff']
        intro q
        obtain ⟨n, rfl⟩ := all q
        exact ⟨n, rfl⟩
      rw [← Nat.card_zmultiples, top, AddSubgroup.card_top]
      rfl
    rw [← h1, addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, sub_eq_zero]
    rfl
  have gM : (g : ℤ) ∣ M := by
    have := (hcls M 0).1 (by rw [(hy M).2 (dvd_refl _), zero_smul])
    rwa [sub_zero] at this
  obtain ⟨L, hL⟩ := gM
  have card1 := (AddSubgroup.zmultiples y).index_mul_card
  have card2 := (AddSubgroup.zmultiples z).index_mul_card
  rw [← hE, index, hE, Nat.card_zmultiples, ← hM] at card1
  rw [Nat.card_zmultiples, ← hg] at card2
  have L3 : 3 ≤ L := by
    have h1 : (g : ℤ) * addOrderOf z = g * (2 * L) := by
      have : (2 * M : ℤ) = g * addOrderOf z := by exact_mod_cast card1.trans card2.symm
      rw [← this, hL]; ring
    have := mul_left_cancel₀ (by omega) h1
    omega
  have M9 : 9 ≤ M := by
    have : (3 : ℤ) * 3 ≤ g * L := mul_le_mul (by omega) L3 (by omega) (by omega)
    omega
  have y2 : y + y ≠ 0 := fun h => by
    have := Int.le_of_dvd (by omega) ((hy 2).1 (by rw [two_smul, h]))
    omega
  have z2 : z + z ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := z) two_pos (by rw [two_nsmul, h])
    omega
  have z0 : z ≠ 0 := fun h => z2 (by rw [h, add_zero])
  obtain ⟨t, ht⟩ := (memE (z + z)).1 (by rw [AddSubgroup.add_mem_iff_of_index_two index])
  have gt : (g : ℤ) ∣ t := by
    have := (hcls t 0).1 (by rw [ht, zero_smul, cadd, hzs, add_zero]; rfl)
    rwa [sub_zero] at this
  have nt : ¬ (M : ℤ) ∣ t := fun h => z2 (by rw [← ht, (hy t).2 h])
  have name : ∀ u : E, ∃ n : ℤ, (u : A) = n • y := fun u => by
    obtain ⟨n, h⟩ := (memE _).1 u.2
    exact ⟨n, h.symm⟩
  -- an edge of the first cycle that changes the class, and one of the second cycle
  obtain ⟨a, a₂, p, p₂, α, α₂, π, π₂, aD, pD, hα, hα₂, hπ, hπ₂, ane, gπ, πα, π₂α, odd₂⟩ :=
    exists_edges hy' inE hcls hL L3 three g2 name (deg 1) (conn 0) turn
  -- the two colours of the classes
  let r : ℤ → ℤ := fun n => (n - α - 1) % g
  have r0 : ∀ n, 0 ≤ r n := fun n => Int.emod_nonneg _ (by omega)
  have r1 : ∀ n, r n < g := fun n => Int.emod_lt_of_pos _ (by omega)
  have rd : ∀ n, (g : ℤ) ∣ n - α - 1 - r n := fun n => Int.dvd_self_sub_emod
  have ru : ∀ {n k : ℤ}, 0 ≤ k → k < g → (g : ℤ) ∣ n - α - 1 - k → r n = k := by
    intro n k h1 h2 h3
    have h4 := h3.sub (rd n)
    rw [show n - α - 1 - k - (n - α - 1 - r n) = r n - k by ring] at h4
    have h5 := r0 n
    have h6 := r1 n
    have := Int.eq_zero_of_abs_lt_dvd h4 (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have ra : ∀ {n}, r n = g - 1 ↔ (g : ℤ) ∣ n - α := fun {n} => by
    constructor
    · intro h
      have := (rd n).add (dvd_refl (g : ℤ))
      rwa [h, show n - α - 1 - (g - 1) + g = n - α by ring] at this
    · intro h
      refine ru (by omega) (by omega) ?_
      rw [show n - α - 1 - ((g : ℤ) - 1) = n - α - g by ring]
      exact h.sub (dvd_refl _)
  let m : Bool := !decide (r α₂ % 2 = 0)
  let col : ℤ → Bool := fun n => if r n = g - 1 then m else decide (r n % 2 = 0)
  have colα : ∀ {n}, (g : ℤ) ∣ n - α → col n = m := fun h => by
    simp only [col, ra.2 h, ite_true]
  have colα₂ : col α₂ = !m := by
    have : r α₂ ≠ g - 1 := fun h => ane (ra.1 h)
    simp only [col, this, ite_false, m, Bool.not_not]
  have colr : ∀ {n k : ℤ}, 0 ≤ k → k ≤ g - 2 → (g : ℤ) ∣ n - α - 1 - k →
      col n = decide (k % 2 = 0) := fun {n k} h1 h2 h3 => by
    have := ru h1 (by omega) h3
    simp only [col, this]
    rw [ite_eq_right (by omega)]
  have colper : ∀ {n n'}, (g : ℤ) ∣ n - n' → col n = col n' := fun {n n'} h => by
    have : r n = r n' := ru (r0 _) (r1 _) (by
      have := h.add (rd n')
      rwa [show n - n' + (n' - α - 1 - r n') = n - α - 1 - r n' by ring] at this)
    simp only [col, this]
  have cπ : col π = m := colα gπ
  have cπ₂ : col π₂ = m := by
    have gπ₂ : (π₂ - π) % g = (π₂ - α) % g :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by
        rw [show π₂ - π - (π₂ - α) = -(π - α) by ring]; exact gπ.neg_right))
    rw [gπ₂] at odd₂
    have low : ∀ {n}, (n - α) % g ≠ 0 → r n = (n - α) % g - 1 := fun {n} h => by
      have h1 : 0 ≤ (n - α) % g := Int.emod_nonneg _ (by omega)
      have h2 : (n - α) % g < g := Int.emod_lt_of_pos _ (by omega)
      refine ru (by omega) (by omega) ?_
      have := Int.dvd_self_sub_emod (x := n - α) (m := g)
      convert this using 1; ring
    by_cases h : (π₂ - α) % g = 0
    · exact colα (Int.dvd_of_emod_eq_zero h)
    · have h1 := low h
      have h2 := low fun h' => ane (Int.dvd_of_emod_eq_zero h')
      have h3 : r π₂ ≠ g - 1 := by
        have : (π₂ - α) % g < g := Int.emod_lt_of_pos _ (by omega)
        omega
      simp only [col, h3, ite_false, m]
      rw [← decide_not, decide_eq_decide]
      omega
  -- the window
  obtain ⟨j, hj⟩ := TwoCircles.exists_window (M := M) (g := g) (L := L) (c := α + 1) (by omega) L3
    hL ![α₂, π₂]
  set s : ℤ := α + 1 + j * g with hs
  let v : ℕ → A := fun i => (s + i) • y - ((i % 2 : ℕ) : ℤ) • z
  have v0 : ∀ {i : ℕ}, i % 2 = 0 → v i = (s + i) • y := fun {i} h => by
    change (s + i) • y - ((i % 2 : ℕ) : ℤ) • z = _
    rw [h, Nat.cast_zero, zero_smul, sub_zero]
  have v1 : ∀ {i : ℕ}, i % 2 = 1 → v i = (s + i) • y - z := fun {i} h => by
    change (s + i) • y - ((i % 2 : ℕ) : ℤ) • z = _
    rw [h, Nat.cast_one, one_smul]
  have hv : ∀ i, cls z (v i) = cls z ((s + i) • y) := fun i => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [v0 h]
    · rw [v1 h, csub, hzs, sub_zero]
  have Ene : ∀ {a b : A}, a ∈ E → b ∈ E → a - z ≠ b := fun {a b} ha hb h => hz (by
    rw [show z = a - (a - z) by abel, h]; exact sub_mem ha hb)
  -- the squares of `y` share no place with the others
  have off : ∀ {c : ℤ}, (∀ n : ℤ, 0 ≤ n → n ≤ g - 2 → ¬ (M : ℤ) ∣ s + n - c) →
      ∀ i ∈ Finset.range (g - 2), v i ≠ c • y ∧ v i + y ≠ c • y := by
    intro c hc i hi
    have hi := Finset.mem_range.1 hi
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [v0 h]
      refine ⟨fun h' => hc i (by omega) (by omega) ((hy' _ _).1 h'), fun h' => ?_⟩
      refine hc (i + 1) (by omega) (by omega) ?_
      rw [← add_assoc]
      exact (hy' _ _).1 (by rw [← h', add_smul _ 1, one_smul])
    · rw [v1 h]
      refine ⟨Ene (inE _) (inE _), fun h' => ?_⟩
      refine Ene (inE (s + i + 1)) (inE c) ?_
      rw [← h', add_smul _ 1, one_smul]; abel
  have offc : ∀ {c : ℤ}, (g : ℤ) ∣ c - α →
      ∀ i ∈ Finset.range (g - 2), v i ≠ c • y ∧ v i + y ≠ c • y := fun {c} hc =>
    off fun n h0 h1 h => by
      have h2 : (g : ℤ) ∣ n + 1 := by
        have := (((Dvd.intro _ hL.symm).trans h).sub (Dvd.intro_left j rfl)).add hc
        convert this using 1; rw [hs]; ring
      have := Int.le_of_dvd (by omega) h2
      omega
  have offα := offc (c := α) (by simp)
  have offπ := offc gπ
  have offα₂ := off (c := α₂) (hj 0)
  have offπ₂ := off (c := π₂) (hj 1)
  have own : ∀ i ∈ Finset.range (g - 2), ∀ i' ∈ Finset.range (g - 2), v i ≠ v i' + y := by
    intro i hi i' hi' h
    have hi := Finset.mem_range.1 hi
    have hi' := Finset.mem_range.1 hi'
    have h1 := congrArg (cls z) h
    rw [cadd, hv, hv, show cls z ((s + i') • y) + cls z y = cls z ((s + i' + 1) • y) by
      rw [add_smul _ 1, one_smul]; rfl, hcls] at h1
    have := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
    obtain rfl : i = i' + 1 := by omega
    have h3 : (s + (i' + 1 : ℕ)) • y = (s + i') • y + y := by
      push_cast; rw [← add_assoc, add_smul _ 1, one_smul]
    rcases Nat.mod_two_eq_zero_or_one i' with h2 | h2
    · rw [v0 h2, v1 (by omega), ← h3] at h
      exact Ene (inE _) (inE _) h
    · rw [v1 h2, v0 (by omega), h3, sub_add_eq_add_sub, ← h3] at h
      exact Ene (inE _) (inE _) h.symm
  have aa : (a : A) ≠ a₂ := fun h => aD.ne (Subtype.ext h)
  have pp : (p : A) ≠ p₂ := fun h => pD.ne (Subtype.ext h)
  have ap : (a : A) ≠ p := fun h => πα ((hy' _ _).1 (by rw [← hπ, ← h, hα]))
  have ap₂ : (a : A) ≠ p₂ := fun h => π₂α ((hy' _ _).1 (by rw [← hπ₂, ← h, hα]))
  have cM : ∀ {n n' : ℤ}, n • y = n' • y → col n = col n' := fun h =>
    colper ((Dvd.intro _ hL.symm).trans ((hy' _ _).1 h))
  have a₂p : (a₂ : A) ≠ p := fun h => by
    have := cM (n := α₂) (n' := π) (by rw [← hα₂, ← hπ, h])
    rw [colα₂, cπ] at this
    simp at this
  have a₂p₂ : (a₂ : A) ≠ p₂ := fun h => by
    have := cM (n := α₂) (n' := π₂) (by rw [← hα₂, ← hπ₂, h])
    rw [colα₂, cπ₂] at this
    simp at this
  rw [← hα] at offα
  rw [← hα₂] at offα₂
  rw [← hπ] at offπ
  rw [← hπ₂] at offπ₂
  let ν : Fin 3 → Equiv.Perm A :=
    ![Equiv.addRight y, Equiv.addRight ((a₂ : A) - a), Equiv.addRight ((p₂ : A) - p)]
  have ν0 : ∀ x, ν 0 x = x + y := fun x => rfl
  have ν1 : ν 1 a = a₂ := add_sub_cancel _ _
  have ν2 : ν 2 p = p₂ := add_sub_cancel _ _
  let B0 : Finset A := (Finset.range (g - 2)).image v
  let B : Fin 3 → Finset A := ![B0, {(a : A)}, {(p : A)}]
  let B' : Fin 3 → Finset A := ![B0, {(a : A)}, ∅]
  have m0 : ∀ {x}, x ∈ B 0 → ∃ i ∈ Finset.range (g - 2), v i = x := fun h => Finset.mem_image.1 h
  have m1 : ∀ {x}, x ∈ B 1 → x = a := fun h => Finset.mem_singleton.1 h
  have m2 : ∀ {x}, x ∈ B 2 → x = p := fun h => Finset.mem_singleton.1 h
  have ns : NoShared ν B := by
    intro r r' x hx x' hx'
    fin_cases r <;> fin_cases r'
    · obtain ⟨i, hi, rfl⟩ := m0 hx
      obtain ⟨i', hi', rfl⟩ := m0 hx'
      exact ⟨fun _ => rfl, own i hi i' hi', fun _ => rfl⟩
    · obtain ⟨i, hi, rfl⟩ := m0 hx
      obtain rfl := m1 hx'
      exact ⟨fun h => absurd h (offα i hi).1, fun h => (offα₂ i hi).1 (h.trans ν1),
        fun h => absurd (h.trans ν1) (offα₂ i hi).2⟩
    · obtain ⟨i, hi, rfl⟩ := m0 hx
      obtain rfl := m2 hx'
      exact ⟨fun h => absurd h (offπ i hi).1, fun h => (offπ₂ i hi).1 (h.trans ν2),
        fun h => absurd (h.trans ν2) (offπ₂ i hi).2⟩
    · obtain rfl := m1 hx
      obtain ⟨i, hi, rfl⟩ := m0 hx'
      exact ⟨fun h => absurd h.symm (offα i hi).1, fun h => (offα i hi).2 h.symm,
        fun h => absurd (h.symm.trans ν1) (offα₂ i hi).2⟩
    · obtain rfl := m1 hx
      obtain rfl := m1 hx'
      exact ⟨fun _ => rfl, fun h => aa (h.trans ν1), fun _ => rfl⟩
    · obtain rfl := m1 hx
      obtain rfl := m2 hx'
      exact ⟨fun h => absurd h ap, fun h => ap₂ (h.trans ν2),
        fun h => absurd (ν1.symm.trans (h.trans ν2)) a₂p₂⟩
    · obtain rfl := m2 hx
      obtain ⟨i, hi, rfl⟩ := m0 hx'
      exact ⟨fun h => absurd h.symm (offπ i hi).1, fun h => (offπ i hi).2 h.symm,
        fun h => absurd (h.symm.trans ν2) (offπ₂ i hi).2⟩
    · obtain rfl := m2 hx
      obtain rfl := m1 hx'
      exact ⟨fun h => absurd h.symm ap, fun h => a₂p (h.trans ν1).symm,
        fun h => absurd (ν1.symm.trans (h.symm.trans ν2)) a₂p₂⟩
    · obtain rfl := m2 hx
      obtain rfl := m2 hx'
      exact ⟨fun _ => rfl, fun h => pp (h.trans ν2), fun _ => rfl⟩
  have sub : ∀ r, B' r ⊆ B r := fun r => by
    fin_cases r
    · exact subset_rfl
    · exact subset_rfl
    · exact Finset.empty_subset _
  have ns' : NoShared ν B' := fun r r' x hx x' hx' => ns r r' x (sub r hx) x' (sub r' hx')
  have cα : cls z (a : A) = cls z ((s + (g - 1 : ℤ)) • y) := by
    rw [hα, hcls, hs, show α - (α + 1 + j * g + (g - 1)) = -(j + 1) * g by ring]
    exact Dvd.intro_left _ rfl
  have tree : StepOne z ν B' := TwoTourTree.stepOne_path three hcls all hv cα
    (by rw [hα, hα₂, ne_eq, hcls]; exact ane) ns'
  -- the colours, on the classes
  choose num hnum using all
  let κ : A ⧸ AddSubgroup.zmultiples z → Bool := fun q => col (num q)
  have hκ : ∀ n : ℤ, κ (cls z (n • y)) = col n := fun n =>
    colper ((hcls _ _).1 (hnum _))
  have colv : ∀ i : ℕ, (i : ℤ) ≤ g - 2 → col (s + i) = decide ((i : ℤ) % 2 = 0) := fun i h =>
    colr (by omega) h (by rw [hs]; exact ⟨j, by ring⟩)
  have allz : StepOne z ν B := by
    refine StepOne.insert (r₀ := 2) (a₀ := (p : A)) (κ := κ) sub (fun r x hx => ?_)
      (Finset.mem_singleton_self _) (Finset.notMem_empty _) (fun r x hx => ?_) ?_ ns tree
    · fin_cases r
      exacts [Or.inl hx, Or.inl hx, Or.inr ⟨rfl, m2 hx⟩]
    · fin_cases r
      · obtain ⟨i, hi, rfl⟩ := m0 hx
        have hi := Finset.mem_range.1 hi
        change κ (cls z (v i)) ≠ κ (cls z (v i + y))
        rw [cadd, hv, show cls z ((s + i) • y) + cls z y = cls z ((s + (i + 1 : ℕ)) • y) by
          rw [show s + ((i + 1 : ℕ) : ℤ) = s + i + 1 by push_cast; ring, add_smul _ 1, one_smul]
          rfl, hκ, hκ, colv _ (by omega), colv _ (by omega)]
        intro h
        have := decide_eq_decide.1 h
        omega
      · obtain rfl := m1 hx
        change κ (cls z (a : A)) ≠ κ (cls z (ν 1 a))
        rw [ν1, hα, hα₂, hκ, hκ, colα (by simp), colα₂]
        simp
      · exact absurd hx (Finset.notMem_empty _)
    · rw [ν2, hπ, hπ₂, hκ, hκ, cπ, cπ₂]
  let C : Fin 3 → SimpleGraph A := ![circulantGraph {y}, double z (D 0), double z (D 1)]
  have y0 : y ≠ 0 := fun h => y2 (by rw [h, add_zero])
  have hyE : y ∈ E := hE ▸ AddSubgroup.mem_zmultiples y
  have yD : ∀ r, Disjoint (circulantGraph {y}) (double z (D r)) := fun r => by
    rw [disjoint_left]
    rintro v w h ⟨u, u', h1, h2⟩
    have h3 := step r _ _ h1
    have h4 := step r _ _ h1.symm
    rcases (step_adj y0).1 h with rfl | rfl <;> rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact h3 (by rw [← h6, h5]; abel)
    · exact h3 (by rw [eq_sub_of_add_eq h6.symm, h5]; abel)
    · exact h4 (by rw [← h6, h5]; abel)
    · exact h4 (by rw [eq_sub_of_add_eq h6.symm, h5]; abel)
  have dd : Disjoint (double z (D 0)) (double z (D 1)) := by
    rw [disjoint_left]
    rintro v w ⟨u, u', h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h2
    · obtain ⟨u₂, h3, h4⟩ := (double_low hz).1 h2
      exact disjoint_left.1 dis _ _ h1 (Subtype.ext h4 ▸ h3)
    · obtain ⟨u₂, h3, h4⟩ := (double_high hz).1 h2
      exact disjoint_left.1 dis _ _ h1 (Subtype.ext (add_right_cancel h4) ▸ h3)
  -- `z` leaves the circles, and the three graphs do not
  have side : ∀ r v w, (C r).Adj v w → (v ∈ E ↔ w ∈ E) := by
    have db : ∀ r v w, (double z (D r)).Adj v w → (v ∈ E ↔ w ∈ E) := by
      rintro r v w ⟨u, u', -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · simp
      · rw [AddSubgroup.add_mem_iff_of_index_two index, AddSubgroup.add_mem_iff_of_index_two index]
        simp
    intro r v w h
    fin_cases r
    · rcases (step_adj y0).1 h with rfl | rfl
      · rw [AddSubgroup.add_mem_iff_of_index_two index]; simp [hyE]
      · rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two index]; simp [hyE]
    · exact db 0 v w h
    · exact db 1 v w h
  refine FreeSquares.isHamiltonDecomposableInto (s := z) (C := C) (ν := ν) (B := B) z2
    (fun r v => ?_) (fun r r' h => ?_) (fun r => ?_) (fun v w => ?_) (fun r x hx => ?_)
    (fun r x hx x' hx' h => ?_) ns (fun r β h1 h2 => ?_) allz
  · fin_cases r
    · exact FreeSquares.encard_step y2 v
    · exact encard_double hz cov (deg 0) v
    · exact encard_double hz cov (deg 1) v
  · fin_cases r <;> fin_cases r'
    exacts [absurd rfl h, yD 0, yD 1, (yD 0).symm, absurd rfl h, dd, (yD 1).symm, dd.symm,
      absurd rfl h]
  · rw [disjoint_left]
    intro v w h h'
    have h1 := side r v w h
    rcases (step_adj z0).1 h' with rfl | rfl
    · rw [AddSubgroup.add_mem_iff_of_index_two index] at h1; tauto
    · rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two index, neg_mem_iff] at h1; tauto
  · rw [hG]
    constructor
    · rintro (⟨r, h⟩ | h | h)
      · fin_cases r
        exacts [Or.inl ⟨1, h⟩, Or.inl ⟨2, h⟩]
      · exact Or.inl ⟨0, h⟩
      · exact Or.inr h
    · rintro (⟨r, h⟩ | h)
      · fin_cases r
        exacts [Or.inr (Or.inl h), Or.inl ⟨0, h⟩, Or.inl ⟨1, h⟩]
      · exact Or.inr (Or.inr h)
  · fin_cases r
    · exact ⟨(step_adj y0).2 (Or.inl rfl), (step_adj y0).2 (Or.inl (add_right_comm x y z))⟩
    · obtain rfl := m1 hx
      change (double z (D 0)).Adj a (ν 1 a) ∧ (double z (D 0)).Adj (a + z) (ν 1 a + z)
      rw [ν1]
      exact ⟨(double_low hz).2 ⟨_, aD, rfl⟩, (double_high hz).2 ⟨_, aD, rfl⟩⟩
    · obtain rfl := m2 hx
      change (double z (D 1)).Adj p (ν 2 p) ∧ (double z (D 1)).Adj (p + z) (ν 2 p + z)
      rw [ν2]
      exact ⟨(double_low hz).2 ⟨_, pD, rfl⟩, (double_high hz).2 ⟨_, pD, rfl⟩⟩
  · fin_cases r
    · obtain ⟨i, hi, rfl⟩ := m0 hx
      obtain ⟨i', hi', rfl⟩ := m0 hx'
      have h : s(v i, v i + y) = s(v i' + z, v i' + y + z) := h
      rw [add_right_comm] at h
      have h := eq_of_edge y2 h
      have h1 := congrArg (cls z) h
      rw [cadd, hzs, add_zero, hv, hv, hcls] at h1
      have hi := Finset.mem_range.1 hi
      have hi' := Finset.mem_range.1 hi'
      have := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
      obtain rfl : i = i' := by omega
      exact z0 (by simpa using h)
    · obtain rfl := m1 hx
      obtain rfl := m1 hx'
      have h : s((a : A), ν 1 a) = s((a : A) + z, ν 1 a + z) := h
      rw [ν1] at h
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ne_add hz _ _ h
    · obtain rfl := m2 hx
      obtain rfl := m2 hx'
      have h : s((p : A), ν 2 p) = s((p : A) + z, ν 2 p + z) := h
      rw [ν2] at h
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ne_add hz _ _ h
  · fin_cases r
    · -- the two circles of `y`
      let e : ℤ → Bool := fun n => β ((s + n) • y)
      let o : ℤ → Bool := fun n => β ((s + n) • y + z)
      have es : ∀ n : ℤ, (s + (n + 1)) • y = (s + n) • y + y := fun n => by
        rw [← add_assoc, add_smul _ 1, one_smul]
      have eM : ∀ n : ℤ, (s + (n + M)) • y = (s + n) • y := fun n =>
        (hy' _ _).2 ⟨1, by ring⟩
      have so : ∀ i : ℤ, (s + i) • y - z = (s + (i - t)) • y + z := fun i => by
        rw [show s + (i - t) = s + i - t by ring, sub_smul _ t, ht]; abel
      have hB : ∀ i : ℕ, i < g - 2 → v i ∈ B 0 := fun i hi =>
        Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
      have win := TwoCircles.window (e := e) (o := o) (M := M) (g := g) (t := t) (by omega)
        (by omega) (by omega) (Dvd.intro _ hL.symm) gt nt (fun n => by simp only [e, eM])
        (fun n => by simp only [o, eM]) (fun n hn => ?_) (fun n hn hn' => ?_) (fun i i0 i1 i2 => ?_)
        (fun i i0 i1 i2 => ?_)
      · have rep : ∀ x, β x = e 0 := fun x => by
          rcases (cov x).imp (memE _).1 (memE _).1 with ⟨n, h⟩ | ⟨n, h⟩
          · rw [← h, ← (win (n - s)).1]
            simp only [e]; congr 2; ring
          · rw [← (win (n - s)).2]
            simp only [o]
            rw [show s + (n - s) = n by ring, h, sub_add_cancel]
        exact fun x x' => (rep x).trans (rep x').symm
      · simp only [e, es]
        refine (h2 _ _ ((step_adj y0).2 (Or.inl rfl)) fun x hx => ?_).symm
        obtain ⟨i, hi, rfl⟩ := m0 hx
        have hi := Finset.mem_range.1 hi
        change _ ≠ s(v i, v i + y) ∧ _ ≠ s(v i + z, v i + y + z)
        rw [add_right_comm _ y z]
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> have h := eq_of_edge y2 h <;>
          rcases Nat.mod_two_eq_zero_or_one i with h3 | h3
        · rw [v0 h3, hy'] at h
          exact hn i (by omega) (by omega) (by convert h using 1; ring)
        · rw [v1 h3] at h
          exact Ene (inE _) (inE _) h.symm
        · rw [v0 h3] at h
          exact ne_add hz ⟨_, inE _⟩ ⟨_, inE _⟩ h
        · rw [v1 h3, sub_add_cancel, hy'] at h
          exact hn i (by omega) (by omega) (by convert h using 1; ring)
      · simp only [o, es]
        rw [add_right_comm _ y z]
        refine (h2 _ _ ((step_adj y0).2 (Or.inl rfl)) fun x hx => ?_).symm
        obtain ⟨i, hi, rfl⟩ := m0 hx
        have hi := Finset.mem_range.1 hi
        change _ ≠ s(v i, v i + y) ∧ _ ≠ s(v i + z, v i + y + z)
        rw [add_right_comm (v i) y z]
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> have h := eq_of_edge y2 h <;>
          rcases Nat.mod_two_eq_zero_or_one i with h3 | h3
        · rw [v0 h3] at h
          exact ne_add hz ⟨_, inE _⟩ ⟨_, inE _⟩ h.symm
        · rw [v1 h3, so, add_left_inj, hy'] at h
          exact hn' i (by omega) (by omega) (by omega) (by convert h using 1; ring)
        · rw [v0 h3, add_left_inj, hy'] at h
          exact hn i (by omega) (by omega) (by omega) (by convert h using 1; ring)
        · rw [v1 h3, sub_add_cancel] at h
          exact ne_add hz ⟨_, inE _⟩ ⟨_, inE _⟩ h.symm
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le i0
        have h3 := h1 _ (hB i (by omega))
        change β (v i) = β (v i + z) ∧ β (v i + y) = β (v i + y + z) at h3
        rw [v0 (by omega)] at h3
        simp only [e, o, es]
        exact h3
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le i0
        have h3 := h1 _ (hB i (by omega))
        change β (v i) = β (v i + z) ∧ β (v i + y) = β (v i + y + z) at h3
        rw [add_right_comm _ y z, v1 (by omega), sub_add_cancel, so] at h3
        simp only [e, o]
        rw [es, show (i : ℤ) + 1 - t = i - t + 1 by ring, es, add_right_comm _ y z]
        exact ⟨h3.1.symm, h3.2.symm⟩
    · have h3 := h1 a (Finset.mem_singleton_self _)
      refine one_double hz cov (deg 0) (conn 0) aD h3.1 fun v w hvw n1 n2 =>
        h2 v w hvw fun x hx => ?_
      obtain rfl := m1 hx
      change _ ≠ s((a : A), ν 1 a) ∧ _ ≠ s((a : A) + z, ν 1 a + z)
      rw [ν1]
      exact ⟨n1, n2⟩
    · have h3 := h1 p (Finset.mem_singleton_self _)
      refine one_double hz cov (deg 1) (conn 1) pD h3.1 fun v w hvw n1 n2 =>
        h2 v w hvw fun x hx => ?_
      obtain rfl := m2 hx
      change _ ≠ s((p : A), ν 2 p) ∧ _ ≠ s((p : A) + z, ν 2 p + z)
      rw [ν2]
      exact ⟨n1, n2⟩

end TwoTourStep
