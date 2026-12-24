module

public import KnownResults.Combinatorics.Graph.BicirculantGrid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Bicirculants: a cycle through a square of nine components

* `SimpleGraph.SpokeRing.exists_cycleOn_arcs`: arcs of the rings of a bicirculant, joined one after the other, give a
  cycle.
* **`SimpleGraph.Grown.nine`**: a cycle through nine cells of a grid, three by three, with free places on two sides.
  An odd
  number of rows of an odd number of cells is grown from it.

Rings have an even number of places, four or more. One pattern serves for four places, another for six and more: in the
second one each cell keeps the edge between its places 0 and 5, which is replaced by the rest of a longer ring.

**Source.** The patterns were found by a computer search, and are ours. The grids are those of S. Bonvicini, T. Pisanski
and A. Žitnik, preprint [arXiv:2604.21607](https://arxiv.org/abs/2604.21607) (v1), Section 4, pp. 8–13.
-/

@[expose] public section

namespace SimpleGraph

/-- A vertex of a cycle has only two edges on it. -/
theorem CycleOn.eq_or_eq {V : Type*} {G : SimpleGraph V} {X : Set V} {E : Set (Sym2 V)} (h : CycleOn G X E)
    {x y z t : V} (hy : s(x, y) ∈ E) (hz : s(x, z) ∈ E) (hyz : y ≠ z) (ht : s(x, t) ∈ E) : t = y ∨ t = z := by
  obtain ⟨u, p, hp, -, hE⟩ := h
  have hx : x ∈ p.support := p.fst_mem_support_of_mem_edges ((hE _).2 hy)
  have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hx
  have key : ∀ {v}, s(x, v) ∈ E → v ∈ p.toSubgraph.neighborSet x := fun h => by
    rw [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
    exact (hE _).2 h
  obtain ⟨a, b, -, hab⟩ := Set.ncard_eq_two.1 h2
  have h3 := key hy
  have h4 := key hz
  have h5 := key ht
  rw [hab] at h3 h4 h5
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3 h4 h5
  rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> simp_all

variable {n : ℕ} {R S T : Set (ZMod n)} {K : AddSubgroup (ZMod n)} {s a b : ZMod n} {N : ℕ}
  {w : ℕ → ZMod n ⊕ ZMod n}

namespace SpokeRing

/-- Two places of a window that are the same vertex are equal. -/
theorem eq_of_lt (h : SpokeRing S K s N w) {c : ZMod n} {m i j : ℕ} (hi : m ≤ i) (hi' : i < m + N) (hj : m ≤ j)
    (hj' : j < m + N) (hij : ringAt w c i = ringAt w c j) : i = j := by
  have h1 := (h.ringAt_eq_iff).1 hij
  rcases Nat.lt_trichotomy i j with h2 | h2 | h2
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1)
    omega
  · exact h2
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1.symm)
    omega

/-- **A cycle made of arcs of rings.** The arc `t` goes from the place `p t` to the place `q t` of the ring of `c t`,
or back
if `f t`. -/
theorem exists_cycleOn_arcs (h : SpokeRing S K s N w) {l : ℕ} (hl : 2 ≤ l) {c : ℕ → ZMod n} {p q : ℕ → ℕ} {f : ℕ → Bool}
    (hpq : ∀ t ≤ l, p t ≤ q t ∧ q t < p t + N)
    (hdis : ∀ t t', t < t' → t' ≤ l → Disjoint (bicirculantCell K s (c t)) (bicirculantCell K s (c t')) ∨
      (c t = c t' ∧ ∃ m, m ≤ p t ∧ q t < m + N ∧ m ≤ p t' ∧ q t' < m + N ∧ (q t < p t' ∨ q t' < p t)))
    (hadj : ∀ t < l, (bicirculant R S T).Adj (ringAt w (c t) (bif f t then p t else q t))
      (ringAt w (c (t + 1)) (bif f (t + 1) then q (t + 1) else p (t + 1))))
    (hclose : (bicirculant R S T).Adj (ringAt w (c l) (bif f l then p l else q l))
      (ringAt w (c 0) (bif f 0 then q 0 else p 0))) :
    ∃ E, CycleOn (bicirculant R S T) {v | ∃ t ≤ l, ∃ i, p t ≤ i ∧ i ≤ q t ∧ ringAt w (c t) i = v} E ∧
      (∀ t < l, s(ringAt w (c t) (bif f t then p t else q t),
        ringAt w (c (t + 1)) (bif f (t + 1) then q (t + 1) else p (t + 1))) ∈ E) ∧
      s(ringAt w (c l) (bif f l then p l else q l), ringAt w (c 0) (bif f 0 then q 0 else p 0)) ∈ E := by
  set Z : ℕ → Set (ZMod n ⊕ ZMod n) := fun t => {v | ∃ i, p t ≤ i ∧ i ≤ q t ∧ ringAt w (c t) i = v} with hZ
  set y : ℕ → ZMod n ⊕ ZMod n := fun t => ringAt w (c t) (bif f t then p t else q t) with hy
  set x : ℕ → ZMod n ⊕ ZMod n := fun t => ringAt w (c t) (bif f t then q t else p t) with hx
  have hP : ∀ t, ∃ D, t ≤ l → PathOn (bicirculant R S T) (Z t) D (x t) (y t) := fun t => by
    by_cases ht : t ≤ l
    · obtain ⟨D, hD⟩ := h.arc R T (c t) (hpq t ht).1 (hpq t ht).2
      refine ⟨D, fun _ => ?_⟩
      cases hf : f t
      · simpa [hx, hy, hf] using hD
      · simpa [hx, hy, hf] using hD.symm
    · exact ⟨∅, fun h => absurd h ht⟩
  choose D hD using hP
  have hxZ : ∀ t ≤ l, x t ∈ Z t := fun t ht => by
    obtain ⟨r, -, hr, -⟩ := hD t ht; exact (hr _).1 r.start_mem_support
  have hyZ : ∀ t ≤ l, y t ∈ Z t := fun t ht => by
    obtain ⟨r, -, hr, -⟩ := hD t ht; exact (hr _).1 r.end_mem_support
  have hdZ : ∀ t t', t < t' → t' ≤ l → Disjoint (Z t) (Z t') := by
    intro t t' h1 h2
    refine Set.disjoint_left.2 fun v ⟨i, h3, h4, h5⟩ ⟨j, h6, h7, h8⟩ => ?_
    rcases hdis t t' h1 h2 with h9 | ⟨h9, m, m1, m2, m3, m4, m5⟩
    · exact Set.disjoint_left.1 h9 (h5 ▸ h.ringAt_mem _ i) (h8 ▸ h.ringAt_mem _ j)
    · rw [← h9] at h8
      have := h.eq_of_lt (m := m) (by omega) (by omega) (by omega) (by omega) (h5.trans h8.symm)
      omega
  have huniq : ∀ {t t' v}, t ≤ l → t' ≤ l → v ∈ Z t → v ∈ Z t' → t = t' := fun {t t' v} h1 h2 h3 h4 => by
    rcases Nat.lt_trichotomy t t' with h5 | h5 | h5
    · exact absurd h4 (Set.disjoint_left.1 (hdZ _ _ h5 h2) h3)
    · exact h5
    · exact absurd h3 (Set.disjoint_left.1 (hdZ _ _ h5 h1) h4)
  obtain ⟨E, hE, -, h2, h3⟩ := PathOn.chain hD hdZ hadj
  refine ⟨_, hE.close hclose fun h4 => ?_, fun t ht => .inr (h2 t ht), .inl rfl⟩
  rcases h3 _ h4 with ⟨j, hj, h5⟩ | ⟨j, hj, h5⟩
  · obtain ⟨r, -, hr, hr'⟩ := hD j hj
    have h6 := (hr _).1 (r.fst_mem_support_of_mem_edges ((hr' _).2 h5))
    have h7 := (hr _).1 (r.snd_mem_support_of_mem_edges ((hr' _).2 h5))
    have := huniq le_rfl hj (hyZ l le_rfl) h6
    have := huniq (Nat.zero_le _) hj (hxZ 0 (Nat.zero_le _)) h7
    omega
  · rcases Sym2.eq_iff.1 h5 with ⟨h6, -⟩ | ⟨h6, h7⟩
    · have := huniq le_rfl hj.le (hyZ l le_rfl) (h6 ▸ hyZ j hj.le)
      omega
    · have := huniq le_rfl hj (hyZ l le_rfl) (h6 ▸ hxZ (j + 1) hj)
      have := huniq (Nat.zero_le _) hj.le (hxZ 0 (Nat.zero_le _)) (h7 ▸ hyZ j hj.le)
      omega

end SpokeRing

/-! ### Patterns

An arc of a pattern is `(i, j, p, q)`: in the cell `(i, j)`, from the place `p` to the place `q`. Its places are those
below
`M` and `M` itself, which stands for the last place of the ring. -/

/-- A pattern through nine cells for rings of four places. -/
def nine₄ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (0, 0, 4, 3), (0, 0, 2, 2), (0, 0, 1, 1), (1, 0, 1, 1), (1, 0, 2, 2), (1, 1, 2, 2), (1, 2, 2, 2),
   (1, 2, 3, 4), (1, 2, 0, 0), (1, 1, 0, 0), (1, 0, 0, 0), (1, 0, 4, 3), (2, 0, 3, 4), (2, 0, 0, 0), (2, 0, 1, 1),
   (2, 0, 2, 2), (2, 1, 2, 2), (2, 2, 2, 2), (2, 2, 3, 4), (2, 2, 0, 0), (2, 2, 1, 1), (1, 2, 1, 1), (0, 2, 1, 1),
   (0, 2, 0, 0), (0, 2, 4, 3), (0, 2, 2, 2), (0, 1, 2, 2), (0, 1, 3, 3), (1, 1, 3, 3), (2, 1, 3, 4), (2, 1, 0, 0),
   (2, 1, 1, 1), (1, 1, 1, 1), (0, 1, 1, 1), (0, 1, 0, 0)]

/-- A pattern through nine cells for rings of six places or more. -/
def nine₆ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 0, 2, 2), (0, 0, 3, 3), (0, 0, 4, 4), (0, 1, 4, 4), (0, 1, 3, 3), (0, 1, 2, 2),
   (0, 1, 1, 1), (1, 1, 1, 1), (2, 1, 1, 1), (2, 1, 0, 0), (2, 1, 6, 5), (2, 1, 4, 4), (2, 0, 4, 4), (2, 0, 5, 6),
   (2, 0, 0, 0), (2, 0, 1, 1), (2, 0, 2, 2), (2, 0, 3, 3), (1, 0, 3, 3), (1, 0, 4, 4), (1, 1, 4, 4), (1, 1, 3, 3),
   (2, 1, 3, 3), (2, 1, 2, 2), (2, 2, 2, 2), (2, 2, 3, 3), (2, 2, 4, 4), (2, 2, 5, 6), (2, 2, 0, 0), (2, 2, 1, 1),
   (1, 2, 1, 1), (0, 2, 1, 1), (0, 2, 2, 2), (0, 2, 3, 3), (0, 2, 4, 4), (0, 2, 5, 6), (0, 2, 0, 0), (0, 1, 0, 0),
   (0, 1, 6, 5), (1, 1, 5, 6), (1, 1, 0, 0), (1, 2, 0, 0), (1, 2, 6, 5), (1, 2, 4, 4), (1, 2, 3, 3), (1, 2, 2, 2),
   (1, 1, 2, 2), (1, 0, 2, 2), (1, 0, 1, 1), (1, 0, 0, 0), (1, 0, 6, 5), (0, 0, 5, 6)]

/-- The arc `t` of a pattern. -/
def arcOf (L : List (ℕ × ℕ × ℕ × ℕ)) (t : ℕ) : ℕ × ℕ × ℕ × ℕ := L.getD t (0, 0, 0, 0)

/-- One place, or the arc from `M - 1` to the last place, or back. -/
def ArcOk (M : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  e.1 < 3 ∧ e.2.1 < 3 ∧ ((e.2.2.1 = e.2.2.2 ∧ e.2.2.1 < M) ∨ (e.2.2.1 + 1 = M ∧ e.2.2.2 = M) ∨
    (e.2.2.1 = M ∧ e.2.2.2 + 1 = M))

/-- The end of the arc `e` is joined to the beginning of the arc `e'`. -/
def StepOk (M : ℕ) (e e' : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (e.1 = e'.1 ∧ e.2.1 = e'.2.1 ∧ ((e.2.2.2 + 1 = e'.2.2.1 ∧ e'.2.2.1 < M) ∨ (e'.2.2.1 + 1 = e.2.2.2 ∧ e.2.2.2 < M) ∨
    (e.2.2.2 = M ∧ e'.2.2.1 = 0) ∨ (e.2.2.2 = 0 ∧ e'.2.2.1 = M))) ∨
  (e.1 = e'.1 ∧ (e'.2.1 = e.2.1 + 1 ∨ e.2.1 = e'.2.1 + 1) ∧ e.2.2.2 = e'.2.2.1 ∧ e.2.2.2 % 2 = 0 ∧ e.2.2.2 < M) ∨
  (e.2.1 = e'.2.1 ∧ (e'.1 = e.1 + 1 ∨ e.1 = e'.1 + 1) ∧ e.2.2.2 = e'.2.2.1 ∧ e.2.2.2 % 2 = 1 ∧ e.2.2.2 < M)

instance (M : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Decidable (ArcOk M e) := by unfold ArcOk; infer_instance

instance (M : ℕ) (e e' : ℕ × ℕ × ℕ × ℕ) : Decidable (StepOk M e e') := by unfold StepOk; infer_instance

/-- A pattern: its arcs are joined in a cycle, are disjoint and cover the nine cells. -/
structure Pattern (M l : ℕ) (e : ℕ → ℕ × ℕ × ℕ × ℕ) : Prop where
  arc : ∀ t < l + 1, ArcOk M (e t)
  step : ∀ t < l, StepOk M (e t) (e (t + 1))
  close : StepOk M (e l) (e 0)
  inj : ∀ t < l + 1, ∀ t' < t, ¬ ((e t).1 = (e t').1 ∧ (e t).2.1 = (e t').2.1 ∧
    min (e t).2.2.1 (e t).2.2.2 = min (e t').2.2.1 (e t').2.2.2)
  cover : ∀ i < 3, ∀ j < 3, ∀ p < M, ∃ t < l + 1, (e t).1 = i ∧ (e t).2.1 = j ∧ min (e t).2.2.1 (e t).2.2.2 = p

/-- The pattern joins the places `p` and `q` of the cell `(i, j)`. -/
def Links (l : ℕ) (e : ℕ → ℕ × ℕ × ℕ × ℕ) (i j p i' j' q : ℕ) : Prop :=
  ∃ t < l, ((e t).1 = i ∧ (e t).2.1 = j ∧ (e t).2.2.2 = p ∧ (e (t + 1)).1 = i' ∧ (e (t + 1)).2.1 = j' ∧
    (e (t + 1)).2.2.1 = q) ∨ ((e t).1 = i' ∧ (e t).2.1 = j' ∧ (e t).2.2.2 = q ∧ (e (t + 1)).1 = i ∧
    (e (t + 1)).2.1 = j ∧ (e (t + 1)).2.2.1 = p)

/-- The place `p` of a pattern in a ring of `N` places. -/
def placeOf (M N p : ℕ) : ℕ := if p = M then N - 1 else p

theorem Pattern.exists_cycleOn {M l : ℕ} {e : ℕ → ℕ × ℕ × ℕ × ℕ} {B : ℕ → ℕ → Prop} (P : Pattern M l e) (hl : 2 ≤ l)
    (h : Grid R S T K s N w a b) (hB : GridInj K a b B) (h₀ : ∀ i j, i < 3 → j < 3 → B i j) (hM : M % 2 = 0) (hM4 : 4
      ≤ M)
    (hMN : M ≤ N) (hlong : N = M ∨ ∀ t < l + 1, (e t).2.2.1 = (e t).2.2.2 → (e t).2.2.1 + 1 < M) :
    ∃ E, CycleOn (bicirculant R S T) {v | ∃ i j, (i < 3 ∧ j < 3) ∧ v ∈ bicirculantCell K s (i • b + j • a)} E ∧
      ∀ i j p i' j' q, Links l e i j p i' j' q →
        s(ringAt w (i • b + j • a) (placeOf M N p), ringAt w (i' • b + j' • a) (placeOf M N q)) ∈ E := by
  obtain ⟨m, hm⟩ := h.ring.even
  have hper : ∀ c q, ringAt w c (q + N) = ringAt w c q := fun c q => (h.ring.ringAt_eq_iff).2 (by simp)
  set c : ℕ → ZMod n := fun t => (e t).1 • b + (e t).2.1 • a with hc
  set p : ℕ → ℕ := fun t => min (e t).2.2.1 (e t).2.2.2 with hp
  set q : ℕ → ℕ := fun t => if (e t).2.2.1 = (e t).2.2.2 then (e t).2.2.1 else N - 1 with hq
  set f : ℕ → Bool := fun t => decide ((e t).2.2.2 < (e t).2.2.1) with hf
  have hex : ∀ t < l + 1, (bif f t then p t else q t) = placeOf M N (e t).2.2.2 := fun t ht => by
    have h1 := (P.arc t ht).2.2
    simp only [hf, hp, hq, placeOf, Bool.cond_decide]
    split_ifs <;> omega
  have hen : ∀ t < l + 1, (bif f t then q t else p t) = placeOf M N (e t).2.2.1 := fun t ht => by
    have h1 := (P.arc t ht).2.2
    simp only [hf, hp, hq, placeOf, Bool.cond_decide]
    split_ifs <;> omega
  have hstep : ∀ t t', t < l + 1 → t' < l + 1 → StepOk M (e t) (e t') → (bicirculant R S T).Adj
      (ringAt w (c t) (placeOf M N (e t).2.2.2)) (ringAt w (c t') (placeOf M N (e t').2.2.1)) := by
    rintro t t' - - (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · simp only [hc, h1, h2]
      have h6 : ringAt w ((e t').1 • b + (e t').2.1 • a) (N - 1 + 1) = ringAt w ((e t').1 • b + (e t').2.1 • a) 0 := by
        rw [Nat.sub_add_cancel (by omega), ← hper _ 0, Nat.zero_add]
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [placeOf, placeOf, ite_eq_right (by omega), ite_eq_right (by omega), ← h3]
        exact h.ring.ringAt_adj R T _ _
      · rw [placeOf, placeOf, ite_eq_right (by omega), ite_eq_right (by omega), ← h3]
        exact (h.ring.ringAt_adj R T _ _).symm
      · rw [placeOf, placeOf, ite_eq_left h3, ite_eq_right (by omega), h4, ← h6]
        exact h.ring.ringAt_adj R T _ _
      · rw [placeOf, placeOf, ite_eq_left h4, ite_eq_right (by omega), h3, ← h6]
        exact (h.ring.ringAt_adj R T _ _).symm
    · simp only [hc, ← h3, h1, placeOf, ite_eq_right (show ¬ (e t).2.2.2 = M by omega)]
      rcases h2 with h2 | h2
      · rw [h2]; exact h.right (Nat.even_iff.2 h4) _ _
      · rw [h2]; exact (h.right (Nat.even_iff.2 h4) _ _).symm
    · simp only [hc, ← h3, h1, placeOf, ite_eq_right (show ¬ (e t).2.2.2 = M by omega)]
      rcases h2 with h2 | h2
      · rw [h2]; exact h.down (Nat.odd_iff.2 h4) _ _
      · rw [h2]; exact (h.down (Nat.odd_iff.2 h4) _ _).symm
  obtain ⟨E, hE, h1, -⟩ := h.ring.exists_cycleOn_arcs (R := R) (T := T) hl (c := c) (p := p) (q := q) (f := f)
    (fun t ht => by
      have h1 := (P.arc t (by omega)).2.2
      simp only [hp, hq]
      split_ifs <;> omega)
    (fun t t' h1 h2 => by
      by_cases h3 : (e t).1 = (e t').1 ∧ (e t).2.1 = (e t').2.1
      · refine .inr ⟨by simp only [hc, h3.1, h3.2], 0, ?_⟩
        have h4 := P.inj t' (by omega) t h1
        have h5 := (P.arc t (by omega)).2.2
        have h6 := (P.arc t' (by omega)).2.2
        simp only [hp, hq]
        split_ifs <;> omega
      · have h5 := P.arc t (by omega)
        have h6 := P.arc t' (by omega)
        exact .inl (hB.disjoint (h₀ _ _ h5.1 h5.2.1) (h₀ _ _ h6.1 h6.2.1) h3))
    (fun t ht => by
      rw [hex t (by omega), hen (t + 1) (by omega)]
      exact hstep _ _ (by omega) (by omega) (P.step t ht))
    (by
      rw [hex l (by omega), hen 0 (by omega)]
      exact hstep _ _ (by omega) (by omega) P.close)
  refine ⟨E, ?_, ?_⟩
  · convert hE using 1
    ext v
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, hv⟩
      obtain ⟨k, rfl⟩ := (h.ring.mem_cell_iff _).1 hv
      have hk := Nat.mod_lt k (show 0 < N by omega)
      obtain ⟨t, ht, rfl, rfl, h4⟩ := P.cover i hi j hj (min (k % N) (M - 1)) (by omega)
      refine ⟨t, by omega, k % N, ?_, ?_, (h.ring.ringAt_eq_iff).2 (Nat.mod_mod _ _)⟩
      · simp only [hp, h4]; omega
      · have h5 := (P.arc t ht).2.2
        simp only [hq]
        split_ifs with h6
        · rcases hlong with h7 | h7
          · omega
          · have := h7 t ht h6; omega
        · omega
    · rintro ⟨t, ht, i, -, -, rfl⟩
      have h5 := P.arc t (by omega)
      exact ⟨_, _, ⟨h5.1, h5.2.1⟩, h.ring.ringAt_mem _ _⟩
  · rintro i j k i' j' k' ⟨t, ht, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have := h1 t ht
      rwa [hex t (by omega), hen (t + 1) (by omega)] at this
    · have := h1 t ht
      rw [hex t (by omega), hen (t + 1) (by omega)] at this
      rwa [Sym2.eq_swap]

theorem pattern_nine₄ : Pattern 4 35 (arcOf nine₄) := by constructor <;> decide +kernel

theorem pattern_nine₆ : Pattern 6 53 (arcOf nine₆) := by constructor <;> decide +kernel

instance (l : ℕ) (e : ℕ → ℕ × ℕ × ℕ × ℕ) (i j p i' j' q : ℕ) : Decidable (Links l e i j p i' j' q) := by
  unfold Links; infer_instance

/-- A place with its two ring edges in a cycle is free. -/
theorem SpokeRing.ringFree (h : SpokeRing S K s N w) {X : Set (ZMod n ⊕ ZMod n)} {E : Set (Sym2 (ZMod n ⊕ ZMod n))}
    (hE : CycleOn (bicirculant R S T) X E) {c : ZMod n} {p : ℕ} (h1 : s(ringAt w c p, ringAt w c (p + 1)) ∈ E)
    (h2 : s(ringAt w c p, ringAt w c (p + N - 1)) ∈ E) : RingFree w E c p := by
  have h4 := h.four_le
  intro e he
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 he
  rw [h.mem_ringEdges_iff]
  refine ⟨fun h3 => hE.eq_or_eq h1 h2 (fun h5 => ?_) h3, ?_⟩
  · have := h.eq_of_lt (m := p) (by omega) (by omega) (by omega) (by omega) h5
    omega
  · rintro (rfl | rfl)
    exacts [h1, h2]

/-- Two links between different rows, and two between different columns. -/
theorem Grid.isRich {B : ℕ → ℕ → Prop} (h : Grid R S T K s N w a b) (hB : GridInj K a b B)
    {E : Set (Sym2 (ZMod n ⊕ ZMod n))} {i₁ j₁ p₁ i₂ j₂ p₂ i₃ j₃ p₃ i₄ j₄ p₄ : ℕ} (h12 : i₁ ≠ i₂) (h34 : j₃ ≠ j₄)
    (e₁ : Even p₁) (e₂ : Even p₂) (e₃ : Odd p₃) (e₄ : Odd p₄)
    (b₁ : B i₁ j₁) (b₂ : B i₂ j₂ ∧ B i₂ (j₂ + 1)) (b₃ : B i₃ j₃) (b₄ : B i₄ j₄ ∧ B (i₄ + 1) j₄)
    (l₁ : s(ringAt w (i₁ • b + j₁ • a) p₁, ringAt w (i₁ • b + (j₁ + 1) • a) p₁) ∈ E)
    (l₂ : s(ringAt w (i₂ • b + j₂ • a) p₂, ringAt w (i₂ • b + (j₂ + 1) • a) p₂) ∈ E)
    (l₃ : s(ringAt w (i₃ • b + j₃ • a) p₃, ringAt w ((i₃ + 1) • b + j₃ • a) p₃) ∈ E)
    (l₄ : s(ringAt w (i₄ • b + j₄ • a) p₄, ringAt w ((i₄ + 1) • b + j₄ • a) p₄) ∈ E) : IsRich E := by
  have hne : ∀ {i j i' j' p q}, B i j → B i' j' → ¬ (i = i' ∧ j = j') →
      ringAt w (i • b + j • a) p ≠ ringAt w (i' • b + j' • a) q := fun h1 h2 h3 h4 =>
    Set.disjoint_left.1 (hB.disjoint h1 h2 h3) (h.ring.ringAt_mem _ _) (by rw [h4]; exact h.ring.ringAt_mem _ _)
  have n1 : s(ringAt w (i₁ • b + j₁ • a) p₁, ringAt w (i₁ • b + (j₁ + 1) • a) p₁) ≠
      s(ringAt w (i₂ • b + j₂ • a) p₂, ringAt w (i₂ • b + (j₂ + 1) • a) p₂) := fun h1 =>
    (Sym2.eq_iff.1 h1).elim (fun h2 => hne b₁ b₂.1 (by omega) h2.1) fun h2 => hne b₁ b₂.2 (by omega) h2.1
  have n2 : s(ringAt w (i₃ • b + j₃ • a) p₃, ringAt w ((i₃ + 1) • b + j₃ • a) p₃) ≠
      s(ringAt w (i₄ • b + j₄ • a) p₄, ringAt w ((i₄ + 1) • b + j₄ • a) p₄) := fun h1 =>
    (Sym2.eq_iff.1 h1).elim (fun h2 => hne b₃ b₄.1 (by omega) h2.1) fun h2 => hne b₃ b₄.2 (by omega) h2.1
  obtain ⟨x₁, x₁'⟩ := h.ring.exists_inl e₁
  obtain ⟨x₂, x₂'⟩ := h.ring.exists_inl e₂
  obtain ⟨x₃, x₃'⟩ := h.ring.exists_inr e₃
  obtain ⟨x₄, x₄'⟩ := h.ring.exists_inr e₄
  simp only [x₁', x₂'] at l₁ l₂ n1
  simp only [x₃', x₄'] at l₃ l₄ n2
  exact ⟨⟨_, _, _, _, l₁, l₂, n1⟩, _, _, _, _, l₃, l₄, n2⟩

/-- **Nine cells.** The last cells of the rows 0 and 1 are free at the place 3, and the row 2 at the place 0. -/
theorem Grown.nine {B : ℕ → ℕ → Prop} (h : Grid R S T K s N w a b) (hB : GridInj K a b B)
    (h₀ : ∀ i j, i < 3 → j < 3 → B i j) :
    Grown R S T K s w a b (fun i j => i < 3 ∧ j < 3)
      (fun i j p => (i < 2 ∧ j = 2 ∧ p = 3) ∨ (i = 2 ∧ j < 3 ∧ p = 0)) := by
  have h4 := h.ring.four_le
  obtain ⟨m, hm⟩ := h.ring.even
  have hper : ∀ c q, ringAt w c (q + N) = ringAt w c q := fun c q => (h.ring.ringAt_eq_iff).2 (by simp)
  have h3 : ∀ c, ringAt w c (3 + N - 1) = ringAt w c 2 := fun c => by rw [show 3 + N - 1 = 2 + N by omega, hper]
  rcases Nat.lt_or_ge 4 N with h5 | h5
  · obtain ⟨E, hE, hl⟩ := pattern_nine₆.exists_cycleOn (by omega) h hB h₀ (by omega) (by omega) (by omega)
      (.inr (by decide +kernel))
    refine ⟨E, hE, h.isRich hB (i₁ := 0) (j₁ := 0) (p₁ := 4) (i₂ := 1) (j₂ := 0) (p₂ := 4) (i₃ := 0) (j₃ := 1) (p₃ := 1)
      (i₄ := 1) (j₄ := 2) (p₄ := 1) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (h₀ _ _ (by omega) (by omega)) ⟨h₀ _ _ (by omega) (by omega), h₀ _ _ (by omega) (by omega)⟩
      (h₀ _ _ (by omega) (by omega)) ⟨h₀ _ _ (by omega) (by omega), h₀ _ _ (by omega) (by omega)⟩
      (hl 0 0 4 0 1 4 (by decide +kernel)) (hl 1 0 4 1 1 4 (by decide +kernel)) (hl 0 1 1 1 1 1 (by decide +kernel))
      (hl 1 2 1 2 2 1 (by decide +kernel)), ?_⟩
    have k1 : ∀ i < 2, Links 53 (arcOf nine₆) i 2 3 i 2 4 ∧ Links 53 (arcOf nine₆) i 2 3 i 2 2 := by decide +kernel
    have k2 : ∀ j < 3, Links 53 (arcOf nine₆) 2 j 0 2 j 1 ∧ Links 53 (arcOf nine₆) 2 j 0 2 j 6 := by decide +kernel
    rintro i j p (⟨hi, rfl, rfl⟩ | ⟨rfl, hj, rfl⟩)
    · refine ⟨by omega, by omega, h.ring.ringFree hE (hl _ _ _ _ _ _ (k1 i hi).1) ?_⟩
      rw [h3]; exact hl _ _ _ _ _ _ (k1 i hi).2
    · refine ⟨by omega, by omega, h.ring.ringFree hE (hl _ _ _ _ _ _ (k2 j hj).1) ?_⟩
      rw [Nat.zero_add]; exact hl _ _ _ _ _ _ (k2 j hj).2
  · obtain rfl : N = 4 := by omega
    obtain ⟨E, hE, hl⟩ := pattern_nine₄.exists_cycleOn (by omega) h hB h₀ (by omega) (by omega) (by omega) (.inl rfl)
    refine ⟨E, hE, h.isRich hB (i₁ := 1) (j₁ := 0) (p₁ := 2) (i₂ := 2) (j₂ := 0) (p₂ := 2) (i₃ := 0) (j₃ := 0) (p₃ := 1)
      (i₄ := 1) (j₄ := 2) (p₄ := 1) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (h₀ _ _ (by omega) (by omega)) ⟨h₀ _ _ (by omega) (by omega), h₀ _ _ (by omega) (by omega)⟩
      (h₀ _ _ (by omega) (by omega)) ⟨h₀ _ _ (by omega) (by omega), h₀ _ _ (by omega) (by omega)⟩
      (hl 1 0 2 1 1 2 (by decide +kernel)) (hl 2 0 2 2 1 2 (by decide +kernel)) (hl 0 0 1 1 0 1 (by decide +kernel))
      (hl 1 2 1 2 2 1 (by decide +kernel)), ?_⟩
    have k1 : ∀ i < 2, Links 35 (arcOf nine₄) i 2 4 i 2 0 ∧
        (Links 35 (arcOf nine₄) i 2 3 i 2 2 ∨ Links 35 (arcOf nine₄) i 2 4 i 2 2) := by decide +kernel
    have k2 : ∀ j < 3, Links 35 (arcOf nine₄) 2 j 0 2 j 1 ∧ Links 35 (arcOf nine₄) 2 j 0 2 j 4 := by decide +kernel
    rintro i j p (⟨hi, rfl, rfl⟩ | ⟨rfl, hj, rfl⟩)
    · refine ⟨by omega, by omega, h.ring.ringFree hE ?_ ?_⟩
      · rw [show 3 + 1 = 0 + 4 by rfl, hper]; exact hl _ _ _ _ _ _ (k1 i hi).1
      · rw [h3]; exact (k1 i hi).2.elim (hl _ _ _ _ _ _) (hl _ _ _ _ _ _)
    · refine ⟨by omega, by omega, h.ring.ringFree hE (hl _ _ _ _ _ _ (k2 j hj).1) ?_⟩
      rw [Nat.zero_add]; exact hl _ _ _ _ _ _ (k2 j hj).2

end SimpleGraph
