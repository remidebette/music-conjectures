module

public import PaperLib.Combinatorics.SimpleGraph.HamiltonDecomposition.Basic

/-!
# The direction in which a closed tour runs along its edges

Run once through a Hamilton cycle `C`. Each edge is passed in one direction (`IsRun`,
`exists_isRun`). Take two of its edges out, passed from `p` to `q` and from `p'` to `q'`: two
pieces are left, one from `q` to `p'` and one from `q'` to `p` (`IsRun.piece`). The pieces tell the
directions: `IsRun.dir_of_piece`.
-/

@[expose] public section

namespace TourDirection

open SimpleGraph

variable {T : Type*} {G C : SimpleGraph T} {f : ℕ → T} {N : ℕ}

/-- `f 0, f 1, …, f N = f 0` runs once through the cycle `C`. -/
structure IsRun (C : SimpleGraph T) (f : ℕ → T) (N : ℕ) : Prop where
  closed : f N = f 0
  inj : ∀ {i j}, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → f i = f j → i = j
  surj : ∀ t, ∃ i, 1 ≤ i ∧ i ≤ N ∧ f i = t
  edge : ∀ {i j}, i < N → j < N → s(f i, f (i + 1)) = s(f j, f (j + 1)) → i = j
  adj : ∀ {t t'}, C.Adj t t' ↔ ∃ i < N, s(t, t') = s(f i, f (i + 1))

theorem exists_isRun (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C) :
    ∃ f N, IsRun C f N := by
  classical
  obtain ⟨-, w, p, hp, hadj⟩ := PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff.1 hC
  have hc := hp.isCycle
  have e : ∀ {i} (h : i < p.length), p.edges[i]'(by simpa using h) =
      s(p.getVert i, p.getVert (i + 1)) := fun {i} h => by
    rw [Walk.getElem_edges_eq_edge_getElem_darts]
    have h1 := p.fst_darts_getElem (i := i) (by simpa using h)
    have h2 := p.snd_darts_getElem (i := i) (by simpa using h)
    simp only [List.getElem_dropLast, List.getElem_tail] at h1 h2
    rw [p.getVert_eq_support_getElem h.le, p.getVert_eq_support_getElem h, ← h1, ← h2]
    rfl
  refine ⟨p.getVert, p.length, by simp, ?_, ?_, ?_, ?_⟩
  · intro i j h1 h2 h3 h4 h
    exact hc.getVert_injOn ⟨h1, h2⟩ ⟨h3, h4⟩ h
  · intro t
    obtain ⟨i, h, hi⟩ := Walk.mem_support_iff_exists_getVert.1 (hp.mem_support t)
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact ⟨p.length, by have := hc.three_le_length; omega, le_rfl, by rw [← h]; simp⟩
    · exact ⟨i, h0, hi, h⟩
  · intro i j hi hj h
    rw [← e hi, ← e hj] at h
    exact (hc.isTrail.edges_nodup.getElem_inj_iff).1 h
  · intro t t'
    rw [hadj, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, h⟩
      have hi' : i < p.length := by simpa using hi
      exact ⟨i, hi', by rw [← h, e hi']⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, by simpa using hi, by rw [h, e hi]⟩

/-- The run passes from `u` straight to `v`. -/
def Dir (f : ℕ → T) (N : ℕ) (u v : T) : Prop := ∃ i < N, f i = u ∧ f (i + 1) = v

variable (R : IsRun C f N) {p q p' q' : T}
include R

theorem IsRun.dir_or (h : C.Adj p q) : Dir f N p q ∨ Dir f N q p := by
  obtain ⟨i, hi, h⟩ := R.adj.1 h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨i, hi, h1.symm, h2.symm⟩
  · exact Or.inr ⟨i, hi, h2.symm, h1.symm⟩

theorem IsRun.adj_of_dir (h : Dir f N p q) : C.Adj p q := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  exact R.adj.2 ⟨i, hi, rfl⟩

variable {X : Type*} {F : T → X}

omit R in
theorem const_run {a b : ℕ} (h : ∀ k, a ≤ k → k < b → F (f k) = F (f (k + 1))) (hab : a ≤ b) :
    F (f a) = F (f b) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => exact (ih fun k h1 h2 => h k h1 (by omega)).trans (h b hb (by omega))

/-- Without the edges from `p` to `q` and from `p'` to `q'`, the piece that starts at `q` ends at
`p'`. -/
theorem IsRun.piece (h : Dir f N p q) (h' : Dir f N p' q')
    (hF : ∀ t t', C.Adj t t' → s(t, t') ≠ s(p, q) → s(t, t') ≠ s(p', q') → F t = F t') :
    F q = F p' := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  obtain ⟨j, hj, rfl, rfl⟩ := h'
  have step : ∀ k < N, k ≠ i → k ≠ j → F (f k) = F (f (k + 1)) := fun k hk h1 h2 =>
    hF _ _ (R.adj.2 ⟨k, hk, rfl⟩) (fun h => h1 (R.edge hk hi h)) (fun h => h2 (R.edge hk hj h))
  rcases Nat.lt_or_ge i j with h | h
  · exact const_run (fun k h1 h2 => step k (by omega) (by omega) (by omega)) h
  · have h1 := const_run (F := F) (f := f) (a := i + 1) (b := N)
      (fun k h1 h2 => step k (by omega) (by omega) (by omega)) (by omega)
    have h2 := const_run (F := F) (f := f) (a := 0) (b := j)
      (fun k h1 h2 => step k (by omega) (by omega) (by omega)) (by omega)
    rw [h1, R.closed, h2]

/-- Every place is on one of the two pieces. -/
theorem IsRun.on_piece (h : Dir f N p q) (h' : Dir f N p' q')
    (hF : ∀ t t', C.Adj t t' → s(t, t') ≠ s(p, q) → s(t, t') ≠ s(p', q') → F t = F t') (t : T) :
    F t = F q ∨ F t = F q' := by
  obtain ⟨k, hk1, hkN, rfl⟩ := R.surj t
  rcases Nat.lt_or_ge k N with hk | hk
  · have d : Dir f N (f k) (f (k + 1)) := ⟨k, hk, rfl, rfl⟩
    obtain ⟨i, hi, rfl, rfl⟩ := h
    obtain ⟨j, hj, rfl, rfl⟩ := h'
    have step : ∀ k < N, k ≠ i → k ≠ j → F (f k) = F (f (k + 1)) := fun k hk h1 h2 =>
      hF _ _ (R.adj.2 ⟨k, hk, rfl⟩) (fun h => h1 (R.edge hk hi h)) (fun h => h2 (R.edge hk hj h))
    have back : ∀ n ≤ k, (∀ l, n ≤ l → l < k → l ≠ i ∧ l ≠ j) → F (f n) = F (f k) :=
      fun n hn hl => const_run (fun l h1 h2 => step l (by omega) (hl l h1 h2).1 (hl l h1 h2).2) hn
    have top : (∀ l < k, l ≠ i ∧ l ≠ j) → F (f k) = F (f (max i j + 1)) := fun hl => by
      rw [← back 0 (by omega) fun l _ h => hl l h, ← R.closed]
      exact (const_run (F := F) (f := f) (fun l h1 h2 => step l (by omega) (by omega) (by omega))
        (by omega)).symm
    by_cases h1 : i < k <;> by_cases h2 : j < k
    · rcases Nat.lt_or_ge i j with h3 | h3
      · exact Or.inr (back (j + 1) h2 fun l _ _ => by omega).symm
      · exact Or.inl (back (i + 1) h1 fun l _ _ => by omega).symm
    · exact Or.inl (back (i + 1) h1 fun l _ _ => by omega).symm
    · exact Or.inr (back (j + 1) h2 fun l _ _ => by omega).symm
    · have := top fun l hl => by omega
      rcases le_total i j with h3 | h3
      · rw [max_eq_right h3] at this; exact Or.inr this
      · rw [max_eq_left h3] at this; exact Or.inl this
  · obtain rfl : k = N := by omega
    obtain ⟨i, hi, rfl, rfl⟩ := h
    obtain ⟨j, hj, rfl, rfl⟩ := h'
    have step : ∀ l < k, l ≠ i → l ≠ j → F (f l) = F (f (l + 1)) := fun l hk h1 h2 =>
      hF _ _ (R.adj.2 ⟨l, hk, rfl⟩) (fun h => h1 (R.edge hk hi h)) (fun h => h2 (R.edge hk hj h))
    rcases le_total i j with h3 | h3
    · exact Or.inr (const_run (F := F) (f := f) (a := j + 1) (b := k)
        (fun l h1 h2 => step l h2 (by omega) (by omega)) (by omega)).symm
    · exact Or.inl (const_run (F := F) (f := f) (a := i + 1) (b := k)
        (fun l h1 h2 => step l h2 (by omega) (by omega)) (by omega)).symm

/-- If the piece that starts at `q` always ends at `p'`, the edges `p q` and `p' q'` are passed the
same way round. -/
theorem IsRun.dir_of_piece (h : C.Adj p q) (h' : C.Adj p' q') (hne : s(p, q) ≠ s(p', q'))
    (hF : ∀ F : T → Prop, (∀ t t', C.Adj t t' → s(t, t') ≠ s(p, q) → s(t, t') ≠ s(p', q') →
      (F t ↔ F t')) → (F q ↔ F p')) :
    (Dir f N p q ∧ Dir f N p' q') ∨ (Dir f N q p ∧ Dir f N q' p') := by
  by_contra hcon
  have hr : (Dir f N p q ∧ Dir f N q' p') ∨ (Dir f N q p ∧ Dir f N p' q') := by
    have h1 := R.dir_or h
    have h2 := R.dir_or h'
    tauto
  clear hcon
  obtain ⟨i, j, hi, hj, hij, e1, e2, h3⟩ : ∃ i j, i < N ∧ j < N ∧ i ≠ j ∧
      s(p, q) = s(f i, f (i + 1)) ∧ s(p', q') = s(f j, f (j + 1)) ∧
      ((q = f (i + 1) ∧ p' = f (j + 1)) ∨ (q = f i ∧ p' = f j)) := by
    rcases hr with ⟨⟨i, hi, rfl, rfl⟩, ⟨j, hj, rfl, rfl⟩⟩ | ⟨⟨i, hi, rfl, rfl⟩, ⟨j, hj, rfl, rfl⟩⟩
    · exact ⟨i, j, hi, hj, by rintro rfl; exact hne Sym2.eq_swap, rfl, Sym2.eq_swap,
        Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, j, hi, hj, by rintro rfl; exact hne Sym2.eq_swap, Sym2.eq_swap, rfl,
        Or.inr ⟨rfl, rfl⟩⟩
  -- the places after the first of the two edges, up to the second
  have key := hF (fun t => ∃ k, min i j + 1 ≤ k ∧ k ≤ max i j ∧ f k = t) (by
    intro t t' htt h1 h2
    obtain ⟨k, hk, h⟩ := R.adj.1 htt
    rw [h] at h1 h2
    have h1 : k ≠ i := by rintro rfl; exact h1 e1.symm
    have h2 : k ≠ j := by rintro rfl; exact h2 e2.symm
    have : (∃ l, min i j + 1 ≤ l ∧ l ≤ max i j ∧ f l = f k) ↔
        ∃ l, min i j + 1 ≤ l ∧ l ≤ max i j ∧ f l = f (k + 1) := by
      constructor
      · rintro ⟨l, l1, l2, hl⟩
        rcases Nat.eq_zero_or_pos k with rfl | k0
        · rw [← R.closed] at hl
          have := R.inj (by omega) (by omega) (by omega) le_rfl hl
          omega
        · have := R.inj (by omega) (by omega) k0 hk.le hl
          exact ⟨k + 1, by omega, by omega, rfl⟩
      · rintro ⟨l, l1, l2, hl⟩
        have := R.inj (by omega) (by omega) (by omega) (by omega) hl
        exact ⟨k, by omega, by omega, rfl⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this, this.symm])
  have out : ∀ k, k = max i j + 1 → ¬ ∃ l, min i j + 1 ≤ l ∧ l ≤ max i j ∧ f l = f k := by
    rintro k rfl ⟨l, l1, l2, hl⟩
    have := R.inj (by omega) (by omega) (by omega) (by omega) hl
    omega
  have out' : ∀ k, k = min i j → ¬ ∃ l, min i j + 1 ≤ l ∧ l ≤ max i j ∧ f l = f k := by
    rintro k rfl ⟨l, l1, l2, hl⟩
    rcases Nat.eq_zero_or_pos (min i j) with h0 | h0
    · rw [h0, ← R.closed] at hl
      have := R.inj (by omega) (by omega) (by omega) le_rfl hl
      omega
    · have := R.inj (by omega) (by omega) (by omega) (by omega) hl
      omega
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases Nat.lt_or_ge i j with h | h
  · exact out (j + 1) (by omega) (key.1 ⟨i + 1, by omega, by omega, rfl⟩)
  · exact out (i + 1) (by omega) (key.2 ⟨j + 1, by omega, by omega, rfl⟩)
  · exact out' i (by omega) (key.2 ⟨j, by omega, by omega, rfl⟩)
  · exact out' j (by omega) (key.1 ⟨i, by omega, by omega, rfl⟩)

end TourDirection
