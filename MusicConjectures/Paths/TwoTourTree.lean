module

public import MusicConjectures.Paths.BundleSquares

/-!
# Squares along a path of classes, and one more class

`z` is a step whose multiples have index `g` in a finite commutative group, and the multiples of
another step `y` meet every class. The classes of `(s + i) • y` for `i = 0, …, g - 1` are all the
classes. A square between each class and the next one, but for the last class, and one square that
goes from the last class to any other: these squares lie along a tree.

* **`stepOne_path`**: so they make one tour of `z`.
-/

@[expose] public section

namespace TwoTourTree

open SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] [Finite A] {y z a a₂ x₂ : A} {g : ℕ} {s : ℤ} {v : ℕ → A}

/-- **Squares along a path of classes, and one more class.** -/
theorem stepOne_path [DecidableEq A] (g3 : 3 ≤ g)
    (hcls : ∀ n m : ℤ, cls z (n • y) = cls z (m • y) ↔ (g : ℤ) ∣ n - m)
    (all : ∀ q : A ⧸ AddSubgroup.zmultiples z, ∃ n : ℤ, cls z (n • y) = q)
    (hv : ∀ i, cls z (v i) = cls z ((s + i) • y))
    (ha : cls z a = cls z ((s + (g - 1 : ℤ)) • y)) (ne : cls z a₂ ≠ cls z a)
    (ns : NoShared ![Equiv.addRight y, Equiv.addRight (a₂ - a), Equiv.addRight x₂]
      ![(Finset.range (g - 2)).image v, {a}, ∅]) :
    StepOne z ![Equiv.addRight y, Equiv.addRight (a₂ - a), Equiv.addRight x₂]
      ![(Finset.range (g - 2)).image v, {a}, ∅] := by
  classical
  have := Fintype.ofFinite (A ⧸ AddSubgroup.zmultiples z)
  let Q := A ⧸ AddSubgroup.zmultiples z
  let c : ℤ → Q := fun n => cls z ((s + n) • y)
  have hc : ∀ {n m : ℤ}, c n = c m ↔ (g : ℤ) ∣ n - m := fun {n m} => by
    simp only [c]
    rw [hcls]
    congr! 1
    ring
  have near : ∀ {n m : ℤ}, 0 ≤ n → n < g → 0 ≤ m → m < g → c n = c m → n = m :=
    fun h1 h2 h3 h4 h => by
      have := Int.eq_zero_of_abs_lt_dvd (hc.1 h) (abs_lt.2 ⟨by omega, by omega⟩)
      omega
  have allc : ∀ q : Q, ∃ i : ℕ, i < g ∧ c i = q := fun q => by
    obtain ⟨n, hn⟩ := all q
    have h0 := Int.emod_nonneg (n - s) (b := g) (by omega)
    have h1 := Int.emod_lt_of_pos (n - s) (b := g) (by omega)
    refine ⟨((n - s) % g).toNat, by omega, ?_⟩
    rw [← hn]
    simp only [c]
    rw [hcls, Int.toNat_of_nonneg h0,
      show s + (n - s) % (g : ℤ) - n = -(n - s - (n - s) % g) by ring]
    exact (Int.dvd_self_sub_emod).neg_right
  have cardQ : Fintype.card Q = g := by
    rw [← Finset.card_range g, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun i _ => c i) (fun _ _ => Finset.mem_univ _) (fun i hi j hj h => ?_)
      fun q _ => ?_
    · rw [Finset.mem_range] at hi hj
      have := near (by omega) (by omega) (by omega) (by omega) h
      omega
    · obtain ⟨i, hi, h⟩ := allc q
      exact ⟨i, Finset.mem_range.2 hi, h⟩
  set ν : Fin 3 → Equiv.Perm A :=
    ![Equiv.addRight y, Equiv.addRight (a₂ - a), Equiv.addRight x₂] with hν
  let μ : Fin 3 → Equiv.Perm Q :=
    ![Equiv.addRight (cls z y), Equiv.addRight (cls z (a₂ - a)), Equiv.addRight (cls z x₂)]
  have hμ : ∀ r b, cls z (ν r b) = μ r (cls z b) := fun r b => by
    fin_cases r <;> rfl
  let E : Fin 3 → Finset Q := ![(Finset.range (g - 2)).image fun i : ℕ => c i, {cls z a}, ∅]
  have hx0 : ∀ q : Q, ∃ x : A, cls z x = q ∧ ∀ i, i < g - 2 → c i = q → x = v i := fun q => by
    by_cases h : ∃ i, i < g - 2 ∧ c i = q
    · obtain ⟨i, hi, h⟩ := h
      refine ⟨v i, (hv i).trans h, fun j hj h' => ?_⟩
      have := near (by omega) (by omega) (by omega) (by omega) (h.trans h'.symm)
      rw [show i = j by omega]
    · exact ⟨q.out, QuotientAddGroup.out_eq' q, fun i hi h' => absurd ⟨i, hi, h'⟩ h⟩
  choose x0 hx1 hx2 using hx0
  let x : Fin 3 → Q → A := ![x0, fun q => if q = cls z a then a else q.out, Quotient.out]
  have hx : ∀ r q, cls z (x r q) = q := by
    intro r q
    fin_cases r
    · exact hx1 q
    · change cls z (if q = cls z a then a else q.out) = q
      split_ifs with h
      exacts [h.symm, QuotientAddGroup.out_eq' q]
    · exact QuotientAddGroup.out_eq' q
  have hB : (![(Finset.range (g - 2)).image v, {a}, ∅] : Fin 3 → Finset A) =
      fun r => (E r).image (x r) := by
    funext r
    fin_cases r
    · change (Finset.range (g - 2)).image v =
        ((Finset.range (g - 2)).image fun i : ℕ => c i).image x0
      rw [Finset.image_image]
      exact Finset.image_congr fun i hi => (hx2 _ i (Finset.mem_range.1 hi) rfl).symm
    · change {a} = ({cls z a} : Finset Q).image fun q => if q = cls z a then a else q.out
      simp
    · rfl
  rw [hB] at ns ⊢
  have cardE : ∑ r, (E r).card + 1 = Fintype.card Q := by
    rw [cardQ, Fin.sum_univ_three]
    change ((Finset.range (g - 2)).image fun i : ℕ => c i).card + ({cls z a} : Finset Q).card +
      (∅ : Finset Q).card + 1 = g
    rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_singleton, Finset.card_empty]
    · omega
    · intro i hi j hj h
      have hi := Finset.mem_range.1 hi
      have hj := Finset.mem_range.1 hj
      have := near (by omega) (by omega) (by omega) (by omega) h
      omega
  refine stepOne_of_tree hμ hx ?_ cardE ns
  set T := ⨆ r, cols (μ r) (E r) with hT
  have next : ∀ i : ℕ, i < g - 2 → T.Adj (c i) (c (i + 1 : ℕ)) := fun i hi => by
    rw [hT, iSup_adj]
    refine ⟨0, ?_⟩
    rw [cols, fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 hi), ?_⟩⟩
    · have := near (by omega) (by omega) (by omega) (by omega) h
      omega
    · change c (i + 1 : ℕ) = c i + cls z y
      simp only [c, cls]
      rw [← QuotientAddGroup.mk_add]
      congr 1
      push_cast
      module
  have last : T.Adj (cls z a) (cls z a₂) := by
    rw [hT, iSup_adj]
    refine ⟨1, ?_⟩
    rw [cols, fromRel_adj]
    refine ⟨ne.symm, Or.inl ⟨Finset.mem_singleton_self _, ?_⟩⟩
    change cls z a₂ = cls z a + cls z (a₂ - a)
    rw [cls, cls, cls, ← QuotientAddGroup.mk_add, add_sub_cancel]
  have ca : cls z a = c (g - 1 : ℕ) := by
    rw [ha]; simp only [c]; congr 3; push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
  have reach : ∀ i : ℕ, i ≤ g - 2 → T.Reachable (c (0 : ℕ)) (c i) := by
    intro i
    induction i with
    | zero => exact fun _ => Reachable.refl _
    | succ i ih => exact fun h => (ih (by omega)).trans (next i (by omega)).reachable
  have conn : T.Connected := by
    refine connected_iff_exists_forall_reachable _ |>.2 ⟨c (0 : ℕ), fun q => ?_⟩
    obtain ⟨i, hi, rfl⟩ := allc q
    by_cases h : i ≤ g - 2
    · exact reach i h
    obtain rfl : i = g - 1 := by omega
    obtain ⟨j, hj, h'⟩ := allc (cls z a₂)
    have : j ≤ g - 2 := by
      by_contra h2
      obtain rfl : j = g - 1 := by omega
      exact ne (h'.symm.trans ca.symm)
    rw [← ca]
    exact (reach j this).trans (h' ▸ last.symm.reachable)
  refine isTree_iff_connected_and_card.2
    ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card (α := Q), ← cardE, Nat.card_eq_fintype_card, ← edgeFinset_card]
  refine Nat.succ_le_succ ?_
  let I : Finset (Σ _ : Fin 3, Q) := Finset.univ.sigma E
  have sub : T.edgeFinset ⊆ I.image fun i => s(i.2, μ i.1 i.2) := by
    intro e he
    induction e with | _ a b
    rw [mem_edgeFinset, mem_edgeSet, hT, iSup_adj] at he
    obtain ⟨r, h⟩ := he
    rw [cols, fromRel_adj] at h
    rcases h.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact Finset.mem_image.2 ⟨⟨r, a⟩, by simpa [I] using h1, rfl⟩
    · exact Finset.mem_image.2 ⟨⟨r, b⟩, by simpa [I] using h1, Sym2.eq_swap⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  simp only [I, Finset.card_sigma, le_refl]

end TwoTourTree
