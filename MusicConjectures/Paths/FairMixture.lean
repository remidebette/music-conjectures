module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The mixture of orderings for fair move traversals

Extracted from `MusicConjectures.Paths.FairMoves`: given an antitone count `c : Finset α → ℕ`
with `1 ≤ c A` and `2 |A| c(A) ≤ c(∅)` for nonempty `A`, every nonempty finite set `T` admits
positively weighted orderings (summing to `1`) in which every move `x ∈ T` has marginal drop
`(c ∅ − c T) / |T|` on average (`mixture`).

The proof is ours (no source).
-/

@[expose] public section

namespace FairMoves

section Mixture

variable {α : Type} [DecidableEq α] (c : Finset α → ℕ)

/-- How often an ordering of the moves uses move `x`: the drop of `c` when `x` joins the moves
before it. -/
def cntL (σ : List α) (x : α) : ℕ :=
  c (σ.take (σ.idxOf x)).toFinset - c (σ.take (σ.idxOf x + 1)).toFinset

variable {c}

theorem take_subset_succ (σ : List α) (i : ℕ) :
    (σ.take i).toFinset ⊆ (σ.take (i + 1)).toFinset := by
  intro y hy
  rw [List.mem_toFinset] at hy ⊢
  rw [show σ.take i = (σ.take (i + 1)).take i by rw [List.take_take]; congr 1; omega] at hy
  exact List.mem_of_mem_take hy

theorem cntL_cast (hmono : ∀ A B : Finset α, A ⊆ B → c B ≤ c A) (σ : List α) (x : α) :
    (cntL c σ x : ℚ) =
      (c (σ.take (σ.idxOf x)).toFinset : ℚ) - c (σ.take (σ.idxOf x + 1)).toFinset := by
  rw [cntL, Nat.cast_sub (hmono _ _ (take_subset_succ σ _))]

theorem cntL_append_of_mem {σ : List α} {x : α} (w : α) (hx : x ∈ σ) :
    cntL c (σ ++ [w]) x = cntL c σ x := by
  have hlt := List.idxOf_lt_length_of_mem hx
  simp only [cntL, List.idxOf_append, hx, ite_true]
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

theorem cntL_append_self {σ : List α} {w : α} (hw : w ∉ σ) :
    cntL c (σ ++ [w]) w = c σ.toFinset - c (insert w σ.toFinset) := by
  simp only [cntL, List.idxOf_append, hw, ite_false, List.idxOf_cons_self, zero_add]
  rw [List.take_left', List.take_of_length_le (by simp)]
  · simp [List.toFinset_append]
  · rfl

private theorem mixture_singleton (hmono : ∀ A B : Finset α, A ⊆ B → c B ≤ c A) (a : α) :
    ∃ (ι : Type) (_ : Fintype ι) (wt : ι → ℚ) (ord : ι → List α),
      (∀ i, 0 < wt i ∧ (ord i).Nodup ∧ (ord i).toFinset = {a} ∧
        ∑ x ∈ ({a} : Finset α), (cntL c (ord i) x : ℚ) = (c ∅ : ℚ) - c {a}) ∧
      ∑ i, wt i = 1 ∧
      ∀ x ∈ ({a} : Finset α),
        ∑ i, wt i * cntL c (ord i) x = ((c ∅ : ℚ) - c {a}) / ({a} : Finset α).card := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => [a],
    fun _ => ⟨one_pos, by simp, by simp, ?_⟩, by simp, ?_⟩
  · simp [cntL_cast hmono]
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [cntL_cast hmono]

private theorem mixture_gap_pos {T : Finset α} (hT : T.Nonempty) (h2 : 2 ≤ T.card)
    (hpos : ∀ A : Finset α, A.Nonempty → 1 ≤ c A)
    (hmono : ∀ A B : Finset α, A ⊆ B → c B ≤ c A)
    (hcard : ∀ A : Finset α, A.Nonempty → 2 * (A.card * c A) ≤ c ∅)
    (w : T) :
    0 < ((c ∅ : ℚ) - c (T.erase w)) / ((T.card : ℚ) - 1) - ((c (T.erase w) : ℚ) - c T) := by
  have hk1 : ((T.card - 1 : ℕ) : ℚ) = (T.card : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hne : (T.erase w).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem w.2]; omega
  have h1 := hcard _ hne
  rw [Finset.card_erase_of_mem w.2] at h1
  have h2p := hpos T hT
  have h3 := hmono _ _ (Finset.erase_subset w.1 T)
  have hk2 : (2 : ℚ) ≤ T.card := by exact_mod_cast h2
  have h1' : 2 * (((T.card : ℚ) - 1) * c (T.erase w)) ≤ c ∅ := by
    rw [← hk1]; exact_mod_cast h1
  have h2' : (1 : ℚ) ≤ c T := by exact_mod_cast h2p
  have h3' : (c T : ℚ) ≤ c (T.erase w) := by exact_mod_cast h3
  rw [sub_pos, lt_div_iff₀ (by linarith)]
  nlinarith

/-- **The mixture.** Suppose `c` is at least `1` on nonempty sets, antitone, and
`2 |A| c(A) ≤ c(∅)`. Then for every nonempty `T` there are orderings of `T` with positive
weights summing to `1` under which every move of `T` is used `(c ∅ − c T) / |T|` times on
average. The weights are those of `scripts/fair_moves.py` (`mixture`): orderings ending in `w`
weighted by `1 / (m_w − e_w)`. -/
theorem mixture (hpos : ∀ A : Finset α, A.Nonempty → 1 ≤ c A)
    (hmono : ∀ A B : Finset α, A ⊆ B → c B ≤ c A)
    (hcard : ∀ A : Finset α, A.Nonempty → 2 * (A.card * c A) ≤ c ∅) :
    ∀ T : Finset α, T.Nonempty →
    ∃ (ι : Type) (_ : Fintype ι) (wt : ι → ℚ) (ord : ι → List α),
      (∀ i, 0 < wt i ∧ (ord i).Nodup ∧ (ord i).toFinset = T ∧
        ∑ x ∈ T, (cntL c (ord i) x : ℚ) = (c ∅ : ℚ) - c T) ∧
      ∑ i, wt i = 1 ∧
      ∀ x ∈ T, ∑ i, wt i * cntL c (ord i) x = ((c ∅ : ℚ) - c T) / T.card := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT
  rcases Nat.lt_or_ge T.card 2 with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (Nat.le_antisymm (Nat.lt_succ_iff.1 h1) hT.card_pos)
    exact mixture_singleton hmono a
  · have key : ∀ w : T, ∃ (ι : Type) (_ : Fintype ι) (wt : ι → ℚ) (ord : ι → List α),
        (∀ i, 0 < wt i ∧ (ord i).Nodup ∧ (ord i).toFinset = T.erase w ∧
          ∑ x ∈ T.erase w, (cntL c (ord i) x : ℚ) = (c ∅ : ℚ) - c (T.erase w)) ∧
        ∑ i, wt i = 1 ∧
        ∀ x ∈ T.erase w, ∑ i, wt i * cntL c (ord i) x =
          ((c ∅ : ℚ) - c (T.erase w)) / (T.erase w).card := fun w =>
      ih _ (Finset.erase_ssubset w.2)
        (by rw [← Finset.card_pos, Finset.card_erase_of_mem w.2]; omega)
    choose ι inst wt ord hP hS hC using key
    set k := T.card with hk
    have hk1 : ((T.card - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp [hk]
    let e : T → ℚ := fun w => (c (T.erase w) : ℚ) - c T
    let m : T → ℚ := fun w => ((c ∅ : ℚ) - c (T.erase w)) / ((k : ℚ) - 1)
    have hgap : ∀ w : T, 0 < m w - e w := fun w => mixture_gap_pos hT h2 hpos hmono hcard w
    let lam : T → ℚ := fun w => 1 / (m w - e w)
    have hlam : ∀ w, 0 < lam w := fun w => one_div_pos.2 (hgap w)
    set Λ := ∑ w, lam w with hΛ
    have hΛpos : 0 < Λ := Finset.sum_pos (fun w _ => hlam w) ⟨⟨_, hT.choose_spec⟩, by simp⟩
    let wt' : (Σ w : T, ι w) → ℚ := fun p => lam p.1 / Λ * wt p.1 p.2
    let ord' : (Σ w : T, ι w) → List α := fun p => ord p.1 p.2 ++ [p.1.1]
    have hnotin : ∀ (w : T) (i : ι w), w.1 ∉ ord w i := by
      intro w i h; rw [← List.mem_toFinset, (hP w i).2.2.1] at h; simp at h
    have hmemT : ∀ (w : T) (i : ι w) (x : α), x ∈ T → x ≠ w.1 → x ∈ ord w i := by
      intro w i x hx hxw
      rw [← List.mem_toFinset, (hP w i).2.2.1]
      exact Finset.mem_erase.2 ⟨hxw, hx⟩
    have hcntw : ∀ (w : T) (i : ι w), (cntL c (ord w i ++ [w.1]) w.1 : ℚ) = e w := by
      intro w i
      rw [cntL_append_self (hnotin w i), Nat.cast_sub, (hP w i).2.2.1, Finset.insert_erase w.2]
      rw [(hP w i).2.2.1, Finset.insert_erase w.2]
      exact hmono _ _ (Finset.erase_subset _ _)
    have htot : ∀ x ∈ T, ∑ p, wt' p * cntL c (ord' p) x = (∑ w, lam w * m w - 1) / Λ := by
      intro x hx
      rw [Fintype.sum_sigma]
      have hw : ∀ w : T, ∑ i, wt' ⟨w, i⟩ * cntL c (ord' ⟨w, i⟩) x =
          lam w / Λ * (if w.1 = x then e w else m w) := by
        intro w
        simp only [wt', ord', mul_assoc, ← Finset.mul_sum]
        congr 1
        split_ifs with hwx
        · subst hwx; simp only [hcntw, ← Finset.sum_mul, hS w, one_mul]
        · simp only [cntL_append_of_mem _ (hmemT w _ x hx (Ne.symm hwx))]
          rw [hC w x (Finset.mem_erase.2 ⟨Ne.symm hwx, hx⟩), Finset.card_erase_of_mem w.2, hk1]
      rw [Finset.sum_congr rfl fun w _ => hw w]
      have hsplit : ∑ w : T, lam w / Λ * (if w.1 = x then e w else m w) =
          (∑ w, lam w * m w - lam ⟨x, hx⟩ * (m ⟨x, hx⟩ - e ⟨x, hx⟩)) / Λ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨x, hx⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨x, hx⟩),
          Finset.sum_congr rfl fun w hw => by
            rw [ite_eq_right (fun h => (Finset.mem_erase.1 hw).1 (Subtype.ext h))],
          ite_eq_left rfl, eq_div_iff hΛpos.ne', add_mul, Finset.sum_mul,
          Finset.sum_congr rfl fun w _ => (show lam w / Λ * m w * Λ = lam w * m w by field_simp),
          show lam ⟨x, hx⟩ / Λ * e ⟨x, hx⟩ * Λ = lam ⟨x, hx⟩ * e ⟨x, hx⟩ by field_simp]
        ring
      rw [hsplit, show lam ⟨x, hx⟩ * (m ⟨x, hx⟩ - e ⟨x, hx⟩) = 1 from by
        simp only [lam]; exact one_div_mul_cancel (hgap _).ne']
    have hsum' : ∑ p, wt' p = 1 := by
      rw [Fintype.sum_sigma]
      simp only [wt', ← Finset.mul_sum, hS, mul_one, ← Finset.sum_div, ← hΛ]
      exact div_self hΛpos.ne'
    have htel : ∀ p, ∑ x ∈ T, (cntL c (ord' p) x : ℚ) = (c ∅ : ℚ) - c T := by
      rintro ⟨w, i⟩
      simp only [ord']
      rw [← Finset.add_sum_erase _ _ w.2, hcntw,
        Finset.sum_congr rfl fun x hx => by
          rw [cntL_append_of_mem _ (hmemT w i x (Finset.mem_erase.1 hx).2
            (Finset.mem_erase.1 hx).1)],
        (hP w i).2.2.2]
      simp only [e]; ring
    have hC' : ((c ∅ : ℚ) - c T) = k * ((∑ w, lam w * m w - 1) / Λ) := by
      calc ((c ∅ : ℚ) - c T) = ∑ p, wt' p * ((c ∅ : ℚ) - c T) := by
            rw [← Finset.sum_mul, hsum', one_mul]
        _ = ∑ x ∈ T, ∑ p, wt' p * cntL c (ord' p) x := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum, htel]
        _ = _ := by rw [Finset.sum_congr rfl htot, Finset.sum_const, nsmul_eq_mul]
    refine ⟨Σ w : T, ι w, inferInstance, wt', ord', fun p => ⟨?_, ?_, ?_, htel p⟩, hsum', ?_⟩
    · exact mul_pos (div_pos (hlam _) hΛpos) (hP _ _).1
    · exact List.Nodup.append (hP _ _).2.1 (List.nodup_singleton _)
        (List.disjoint_singleton.2 (hnotin _ _))
    · simp only [ord', List.toFinset_append, (hP _ _).2.2.1]
      ext y; by_cases hy : y = p.1.1 <;> simp [hy, p.1.2]
    · intro x hx
      rw [htot x hx, hC', mul_div_assoc]
      have : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp

end Mixture

end FairMoves
