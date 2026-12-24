module

public import KnownResultsPaperLib.Combinatorics.Graph.FourNeighbours
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Six neighbours, when one step goes all round: three Hamilton cycles

* **`isHamiltonDecomposableInto_three`**: six different steps `±a`, `±b`, `±c` in a finite
  commutative group, where `a` and `b` generate the group together and `c` generates it alone. The
  graph splits into three Hamilton cycles.
* **`isHamiltonDecomposableInto_tonnetz`**: steps `a`, `b`, `a + b`, as on the Tonnetz (minor
  third, major third, fifth), one of which generates the group; the six steps
  `±a`, `±b`, `±(a + b)` must be different, and nothing else is asked.
* `isHamiltonDecomposableInto_thirds`: steps of 3, 4 and 7 on every note clock of at least 15
  notes whose number of notes is not a multiple of 42; `isHamiltonDecomposableInto_thirds_twelve`:
  on the 12 notes.

These are cases of the theorem of M. Dean, *On Hamilton cycle decomposition of 6-regular circulant
graphs*, Graphs Combin. 22 (2006) 331–340, Main Theorem p. 331, which asks only that one step
generates the group. It is **not** proved here in full: when `c` generates the group but `a` and
`b` together do not, his theorem holds and ours says nothing.

The proof is short once four neighbours are settled (`FourNeighbours.lean`): the steps `±c` alone
are one Hamilton cycle, and `isHamiltonDecomposableInto_insert` adds it to a decomposition of the
rest. Conventions: Mathlib's `SimpleGraph.circulantGraph` takes one step of each opposite pair;
`PaperLib.SimpleGraph.IsHamiltonDecomposableInto` is PaperLib's (AI-written, agent-reviewed).
-/

@[expose] public section

namespace ColourSwitch

open SimpleGraph

variable {A : Type*} [AddCommGroup A] {a b c : A}

theorem circulantGraph_adj' {s : Set A} (h0 : (0 : A) ∉ s) {x y : A} :
    (circulantGraph s).Adj x y ↔ x - y ∈ s ∨ y - x ∈ s := by
  rw [circulantGraph_adj, and_iff_right_iff_imp]
  rintro h rfl
  simp [h0] at h

/-- A step that goes all round, on its own, is a Hamilton cycle. -/
theorem circulantGraph_singleton_connected (hc : AddSubgroup.zmultiples c = ⊤) :
    (circulantGraph {c}).Connected := by
  refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
  have step : ∀ z, (circulantGraph {c}).Reachable z (z + c) := fun z => by
    by_cases h : c = 0
    · simp [h]
    · exact Adj.reachable ((circulantGraph_adj' (by simpa [eq_comm] using h)).2 (Or.inr (by simp)))
  have key : ∀ (n : ℕ) (z : A), (circulantGraph {c}).Reachable z (z + n • c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro z; rw [succ_nsmul, ← add_assoc]; exact (ih z).trans (step _)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hc ▸ AddSubgroup.mem_top (y - x))
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · have := key n x
    rwa [← natCast_zsmul, hm, add_sub_cancel] at this
  · have := key n y
    rw [← natCast_zsmul, ← neg_neg ((n : ℤ) • c), ← neg_zsmul, hm] at this
    simpa using this.symm

theorem circulantGraph_singleton_encard (hc : c + c ≠ 0) (x : A) :
    ((circulantGraph {c}).neighborSet x).encard = 2 := by
  have h0 : c ≠ 0 := fun h => hc (by simp [h])
  have : (circulantGraph {c}).neighborSet x = {x + c, x - c} := by
    ext y
    rw [mem_neighborSet, circulantGraph_adj' (by simpa [eq_comm] using h0)]
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (rfl | rfl)
      · right; abel
      · left; abel
    · rintro (rfl | rfl)
      · right; abel
      · left; abel
  rw [this, Set.encard_pair]
  intro h
  rw [eq_sub_iff_add_eq, add_assoc] at h
  exact hc (by simpa using h)

/-- A decomposed graph stays decomposed when a new step that goes all round is added. -/
theorem isHamiltonDecomposableInto_insert [Finite A] {s : Set A} {k : ℕ} (hs0 : (0 : A) ∉ s)
    (h : PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph s) k)
    (hc : AddSubgroup.zmultiples c = ⊤) (hc2 : c + c ≠ 0) (hcs : c ∉ s) (hcs' : -c ∉ s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (insert c s)) (k + 1) := by
  obtain ⟨H, hH⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1 h
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hH
  have hc0 : c ≠ 0 := fun h => hc2 (by simp [h])
  have hc0' : (0 : A) ∉ ({c} : Set A) := by simpa [eq_comm] using hc0
  have e : circulantGraph (insert c s) = circulantGraph {c} ⊔ circulantGraph s := by
    ext x y
    simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have d : Disjoint (circulantGraph {c}) (circulantGraph s) := by
    rw [disjoint_left]
    intro x y hx hy
    rw [circulantGraph_adj' hc0'] at hx
    rw [circulantGraph_adj' hs0] at hy
    simp only [Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [← neg_sub x y, hx] at hy; tauto
    · rw [← neg_sub y x, hx] at hy; tauto
  refine PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.2
    ⟨Fin.cons (circulantGraph {c}) H, PaperLib.SimpleGraph.isHamiltonDecomposition_iff.2
      ⟨?_, ?_, ?_⟩⟩
  · refine Fin.cases ?_ fun i => ?_
    · exact PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
        ⟨‹_›, inferInstance, ⟨by rw [e]; exact le_sup_left, circulantGraph_singleton_encard hc2⟩,
          circulantGraph_singleton_connected hc⟩
    · obtain ⟨f1, f2, f3, f4⟩ :=
        PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (h1 i)
      exact PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
        ⟨f1, f2, ⟨by rw [e]; exact f3.1.trans le_sup_right, f3.2⟩, f4⟩
  · have d' : ∀ i, Disjoint (circulantGraph {c}) (H i) := fun i => d.mono_right (h3 ▸ le_iSup H i)
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _; exact d' j
    · intro _; exact (d' i).symm
    · intro h; exact h2 (fun h' => h (congrArg Fin.succ (by simpa using h')))
  · rw [e, ← h3]
    ext x y
    simp [iSup_adj, Fin.exists_fin_succ]

/-- **Six neighbours, one step all round** (a case of Dean's theorem). The six steps `±a`, `±b`,
`±c` are different, `a` and `b` generate the group together and `c` generates it alone: the graph
splits into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_three [Finite A] (st : Steps a b)
    (hab : AddSubgroup.closure {a, b} = ⊤) (hc : AddSubgroup.zmultiples c = ⊤) (hc2 : c + c ≠ 0)
    (hca : c ≠ a) (hcb : c ≠ b) (hca' : c + a ≠ 0) (hcb' : c + b ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {c, a, b}) 3 := by
  refine isHamiltonDecomposableInto_insert ?_ (isHamiltonDecomposableInto_two st hab) hc hc2 ?_ ?_
  · simp [st.left_ne.symm, st.symm.left_ne.symm]
  · simp [hca, hcb]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, neg_eq_iff_add_eq_zero]
    exact ⟨hca', hcb'⟩

/-- **The Tonnetz type**: steps `a`, `b` and `a + b`, one of which goes all round. Any two of the
three steps give the third, so the other two generate the group and nothing more is needed. -/
theorem isHamiltonDecomposableInto_tonnetz [Finite A] (ha : a + a ≠ 0) (hb : b + b ≠ 0)
    (hab2 : (a + b) + (a + b) ≠ 0) (hne : a ≠ b) (ha' : a + (a + b) ≠ 0) (hb' : b + (a + b) ≠ 0)
    (h : AddSubgroup.zmultiples a = ⊤ ∨ AddSubgroup.zmultiples b = ⊤ ∨
      AddSubgroup.zmultiples (a + b) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, a + b}) 3 := by
  have a0 : a ≠ 0 := fun h => ha (by simp [h])
  have b0 : b ≠ 0 := fun h => hb (by simp [h])
  have ab0 : a + b ≠ 0 := fun h => hab2 (by simp [h])
  have aab : a ≠ a + b := by simpa [eq_comm] using b0
  have bab : b ≠ a + b := by simpa [eq_comm] using a0
  have gen : ∀ {u v w : A}, AddSubgroup.zmultiples w = ⊤ → w ∈ AddSubgroup.closure {u, v} →
      AddSubgroup.closure {u, v} = ⊤ := fun h1 h2 => by
    rw [eq_top_iff, ← h1, AddSubgroup.zmultiples_le]; exact h2
  rcases h with h | h | h
  · refine isHamiltonDecomposableInto_three ⟨hb, hab2, bab, hb'⟩ (gen h ?_) h ha hne aab ab0 ha'
    exact AddSubgroup.mem_closure_pair.2 ⟨-1, 1, by simp⟩
  · rw [Set.insert_comm]
    refine isHamiltonDecomposableInto_three ⟨ha, hab2, aab, ha'⟩ (gen h ?_) h hb hne.symm bab
      (by rwa [add_comm]) hb'
    exact AddSubgroup.mem_closure_pair.2 ⟨-1, 1, by simp⟩
  · rw [show ({a, b, a + b} : Set A) = {a + b, a, b} by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    refine isHamiltonDecomposableInto_three ⟨ha, hb, hne, ab0⟩ (gen h ?_) h hab2 aab.symm bab.symm
      (by rwa [add_comm]) (by rwa [add_comm])
    exact AddSubgroup.mem_closure_pair.2 ⟨1, 1, by simp⟩

theorem zmultiples_natCast_eq_top {n m : ℕ} (h : Nat.Coprime m n) :
    AddSubgroup.zmultiples (m : ZMod n) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have h1 : (m : ZMod n) * (m : ZMod n)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one m h
  obtain ⟨l, hl⟩ := ZMod.intCast_surjective (m : ZMod n)⁻¹
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k * l, ?_⟩
  rw [zsmul_eq_mul, Int.cast_mul, hl, mul_assoc, mul_comm _ (m : ZMod n), h1, mul_one]

/-- **Thirds and fifths on a note clock of `n` notes.** Steps of 3, 4 and 7, with `n ≥ 15` and
`n` not a multiple of 42 (so that one of the three steps goes all round): three tours through all
the notes that use every edge once. -/
theorem isHamiltonDecomposableInto_thirds {n : ℕ} (hn : 15 ≤ n) (h42 : ¬ 42 ∣ n) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {(3 : ZMod n), 4, 7}) 3 := by
  have : NeZero n := ⟨by omega⟩
  have nz : ∀ m : ℕ, 0 < m → m < 15 → (m : ZMod n) ≠ 0 := fun m h1 h2 h => by
    have := Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff m n).1 h); omega
  have e : (3 : ZMod n) + 4 = 7 := by norm_num
  have := isHamiltonDecomposableInto_tonnetz (a := (3 : ZMod n)) (b := 4)
    (by have := nz 6 (by omega) (by omega); norm_num at this ⊢; exact this)
    (by have := nz 8 (by omega) (by omega); norm_num at this ⊢; exact this)
    (by have := nz 14 (by omega) (by omega); norm_num at this ⊢; exact this)
    (fun h => nz 1 (by omega) (by omega) (by
      have h' : (4 : ZMod n) - 3 = 0 := by rw [← h, sub_self]
      norm_num at h' ⊢; exact h'))
    (by have := nz 10 (by omega) (by omega); norm_num at this ⊢; exact this)
    (by have := nz 11 (by omega) (by omega); norm_num at this ⊢; exact this) ?_
  · rwa [e] at this
  · rw [e]
    by_cases h3 : 3 ∣ n
    · by_cases h2 : 2 ∣ n
      · refine Or.inr (Or.inr ?_)
        exact_mod_cast zmultiples_natCast_eq_top (m := 7)
          ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 (by omega))
      · refine Or.inr (Or.inl ?_)
        exact_mod_cast zmultiples_natCast_eq_top (n := n) (m := 2 ^ 2)
          (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h2))
    · refine Or.inl ?_
      exact_mod_cast zmultiples_natCast_eq_top (m := 3)
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h3)

/-- The 12 notes with steps of 3, 4 and 7 semitones. -/
theorem isHamiltonDecomposableInto_thirds_twelve :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {(3 : ZMod 12), 4, 7}) 3 := by
  have := isHamiltonDecomposableInto_tonnetz (a := (3 : ZMod 12)) (b := 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr (zmultiples_natCast_eq_top (n := 12) (m := 7) (by decide))))
  rwa [show (3 : ZMod 12) + 4 = 7 by decide] at this

end ColourSwitch
