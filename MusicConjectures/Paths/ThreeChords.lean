module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Three edges that do not get in each other's way

The `h` places of a cyclic group are drawn on a circle, in the order of the multiples of a generator
`s`. Three steps `a < b < c < h / 2` join each place to six others, and the edges are shared out
between three cycles that go through every place once.

* `Good`: one edge of each cycle, all six ends different, such that the edges cross an even number
  of times. Two of them, `r` and `r'`, do not cross each other; they cut off two arcs, and the ends
  of the third edge are both in these arcs or both in the rest of the circle.
* **`exists_good`**: on 13 places or more there are always three such edges.

The proof is our own. Without such edges, for any two edges of different cycles that share no end
and do not cross, the third cycle goes back and forth between the arcs they cut off and the rest,
so the two parts are about equally large (`NoGood.balance`). So two edges for which this fails have
the same colour. If two of the steps differ by 3 or more, all their edges get the same colour,
which is too many (`NoGood.sub_le_two`). So the steps are `x - 1`, `x`, `x + 1`, and `4 x` is `h`
up to 2. Then the edges of the step `x - 1`, or those of `x + 1`, have one colour, and so have the
others.

P. Wu and Q. Peng, *Hamilton decompositions of abelian Cayley graphs in all even valencies*
(preprint of December 2026, not refereed; we know of no confirmation of it), prove that three such
edges exist in the proof of Theorem 5.1 pp. 13–16, for 19 places or more. They also compare the
sizes of the arcs, and use computed cases when one of the steps is `s`. The proof here does not
rest on it. -/

@[expose] public section

namespace ThreeChords

/-- Induction on the whole numbers from `m` on. -/
theorem up_induction {m : ℤ} {p : ∀ n, m ≤ n → Prop} (base : p m le_rfl)
    (succ : ∀ n (hn : m ≤ n), p n hn → p (n + 1) (by omega)) (n : ℤ) (hn : m ≤ n) : p n hn := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
  induction k with
  | zero => simpa using base
  | succ k ih => simpa [add_assoc] using succ _ (by omega) (ih (by omega))

open SimpleGraph

variable {T : Type*}

/-! ### Independent sets on a cycle -/

/-- Where each place has two neighbours, a set `S` without inner edges holds at most half of the
places; if it holds half of them, each edge has one end in `S`. -/
theorem two_mul_card_le [Fintype T] {D : SimpleGraph T}
    (hD : ∀ v, (D.neighborSet v).encard = 2) {S : Finset T}
    (hS : ∀ v ∈ S, ∀ w ∈ S, ¬ D.Adj v w) : 2 * S.card ≤ Fintype.card T ∧
      (2 * S.card = Fintype.card T → ∀ v w, D.Adj v w → (v ∈ S ↔ w ∉ S)) := by
  classical
  have deg : ∀ v, (Finset.univ.filter fun w => D.Adj v w).card = 2 := fun v => by
    have := hD v
    rw [show D.neighborSet v = ((Finset.univ.filter fun w => D.Adj v w : Finset T) : Set T) by
      ext w; simp, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h1 : ∀ v ∈ S, (Sᶜ.bipartiteAbove D.Adj v).card = 2 := fun v hv => by
    rw [← deg v]
    congr 1
    ext w
    simp only [Finset.mem_bipartiteAbove, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun hw => hS v hv w hw h, h⟩⟩
  have h2 : ∀ w ∈ Sᶜ, (S.bipartiteBelow D.Adj w).card ≤ 2 := fun w _ => by
    rw [← deg w]
    refine Finset.card_le_card fun v hv => ?_
    rw [Finset.mem_bipartiteBelow] at hv
    simpa using hv.2.symm
  have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := Sᶜ) D.Adj
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul] at h3
  have h4 := Finset.sum_le_sum h2
  rw [Finset.sum_const, smul_eq_mul] at h4
  have h5 := Finset.card_add_card_compl S
  refine ⟨by omega, fun h6 v w hvw => ?_⟩
  have h7 := (Finset.sum_eq_sum_iff_of_le h2).1 (by rw [Finset.sum_const, smul_eq_mul]; omega)
  have h8 : ∀ {v w}, D.Adj v w → w ∉ S → v ∈ S := fun {v w} h hw => by
    have h9 : S.bipartiteBelow D.Adj w = Finset.univ.filter fun v => D.Adj w v :=
      Finset.eq_of_subset_of_card_le (fun v hv => by
        rw [Finset.mem_bipartiteBelow] at hv
        simpa using hv.2.symm) (by rw [deg, h7 w (Finset.mem_compl.2 hw)])
    have : v ∈ S.bipartiteBelow D.Adj w := by rw [h9]; simpa using h.symm
    exact ((Finset.mem_bipartiteBelow _).1 this).1
  exact ⟨fun hv hw => hS v hv w hw hvw, h8 hvw⟩

/-! ### Three edges -/

variable [AddCommGroup T] {C : Fin 3 → SimpleGraph T} {s : T} {h : ℕ}

/-- The numbers strictly between `i` and `i'`, or `j` and `j'`. -/
def two (i i' j j' : ℤ) : Finset ℤ := Finset.Ioo i i' ∪ Finset.Ioo j j'

theorem mem_two {i i' j j' n : ℤ} : n ∈ two i i' j j' ↔ (i < n ∧ n < i') ∨ (j < n ∧ n < j') := by
  simp [two]

/-- One edge of each cycle: see the head of the file. -/
def Good (C : Fin 3 → SimpleGraph T) (s : T) (h : ℕ) : Prop :=
  ∃ r r' r'' : Fin 3, r ≠ r' ∧ r ≠ r'' ∧ r' ≠ r'' ∧ ∃ i i' j j' : ℤ,
    (i < i' ∧ i' < j ∧ j < j' ∧ j' < i + h) ∧ (C r).Adj (i • s) (i' • s) ∧
      (C r').Adj (j • s) (j' • s) ∧ ∃ u w, (C r'').Adj (u • s) (w • s) ∧
        ((u ∈ two i i' j j' ∧ w ∈ two i i' j j') ∨
          (u ∈ two i' j j' (i + h) ∧ w ∈ two i' j j' (i + h)))

/-- Three cycles without such edges. -/
structure NoGood [Fintype T] (C : Fin 3 → SimpleGraph T) (s : T) (h : ℕ) : Prop where
  card : Fintype.card T = h
  inj : ∀ m n : ℤ, m • s = n • s ↔ (h : ℤ) ∣ m - n
  deg : ∀ r v, ((C r).neighborSet v).encard = 2
  conn : ∀ r, (C r).Connected
  not_good : ¬ Good C s h

section

variable [Fintype T] (N : NoGood C s h)
include N

theorem NoGood.injOn {i : ℤ} : Set.InjOn (fun n : ℤ => n • s) (Set.Ico i (i + h)) := by
  intro m hm n hn e
  obtain ⟨k, hk⟩ := (N.inj m n).1 e
  simp only [Set.mem_Ico] at hm hn
  have : k = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith
    · nlinarith
  subst this
  omega

theorem NoGood.shift (n : ℤ) : (n + h) • s = n • s := (N.inj _ _).2 ⟨1, by ring⟩

/-- **The arcs are balanced.** Two edges of different cycles, side by side: neither the arcs that
they cut off nor the rest hold more than half of the places. If the rest holds half of them, the
third cycle goes back and forth between it and the other places. -/
theorem NoGood.balance [DecidableEq T] {r r' r'' : Fin 3} (h1 : r ≠ r') (h2 : r ≠ r'')
    (h3 : r' ≠ r'') {i i' j j' : ℤ} (o : i < i' ∧ i' < j ∧ j < j' ∧ j' < i + h)
    (e : (C r).Adj (i • s) (i' • s)) (e' : (C r').Adj (j • s) (j' • s)) :
    2 * (i' - i + j' - j - 2) ≤ h ∧ 2 * (h - (i' - i) - (j' - j) - 2) ≤ h ∧
      (2 * (h - (i' - i) - (j' - j) - 2) = h → ∀ v w, (C r'').Adj v w →
        (v ∈ (two i' j j' (i + h)).image (· • s) ↔ w ∉ (two i' j j' (i + h)).image (· • s))) := by
  have card : ∀ {k k' l l' : ℤ}, i ≤ k → k < k' → k' ≤ l → l < l' → l' ≤ i + h →
      (((two k k' l l').image (· • s)).card : ℤ) = k' - k + l' - l - 2 := by
    intro k k' l l' a1 a2 a3 a4 a5
    rw [Finset.card_image_of_injOn (N.injOn.mono (s₂ := Set.Ico i (i + h)) fun n hn => ?_), two,
      Finset.card_union_of_disjoint, Int.card_Ioo, Int.card_Ioo]
    · push_cast; omega
    · rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Ioo] at h1 h2
      omega
    · have := mem_two.1 (Finset.mem_coe.1 hn)
      simp only [Set.mem_Ico]
      omega
  have ind : ∀ S : Finset ℤ, (S = two i i' j j' ∨ S = two i' j j' (i + h)) →
      ∀ v ∈ S.image (· • s), ∀ w ∈ S.image (· • s), ¬ (C r'').Adj v w := by
    intro S hS v hv w hw a
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
    refine N.not_good ⟨r, r', r'', h1, h2, h3, i, i', j, j', o, e, e', u, t, a, ?_⟩
    rcases hS with rfl | rfl
    exacts [Or.inl ⟨hu, ht⟩, Or.inr ⟨hu, ht⟩]
  obtain ⟨b1, -⟩ := two_mul_card_le (N.deg r'') (ind _ (Or.inl rfl))
  obtain ⟨b2, b3⟩ := two_mul_card_le (N.deg r'') (ind _ (Or.inr rfl))
  have c1 := card (k := i) (k' := i') (l := j) (l' := j') le_rfl (by omega) (by omega) (by omega)
    (by omega)
  have c2 := card (k := i') (k' := j) (l := j') (l' := i + h) (by omega) (by omega) (by omega)
    (by omega) le_rfl
  rw [N.card] at b1 b2 b3
  refine ⟨by omega, by omega, fun h4 => b3 (by omega)⟩

/-! ### The colours of the edges of one step -/

/-- `g i` is the cycle of the edge from the place `i` to the place `i + p`. -/
def Col (C : Fin 3 → SimpleGraph T) (s : T) (p : ℤ) (g : ℤ → Fin 3) : Prop :=
  ∀ i, (C (g i)).Adj (i • s) ((i + p) • s)

variable {p q : ℤ} {g f : ℤ → Fin 3}

/-- Two different steps cannot have all their edges in the same cycle. -/
theorem NoGood.two_steps (hg : Col C s p g) (hf : Col C s q f) (h0 : 0 < p) (hpq : p < q)
    (hq : 2 * q < h) (e1 : ∀ i, g i = g 0) (e2 : f 0 = g 0) : False := by
  have a1 := hg 0
  have a2 := (hg (-p)).symm
  have a3 := hf 0
  rw [e2] at a3
  rw [e1] at a2
  have e : ((-p + p : ℤ)) • s = (0 : ℤ) • s := by simp
  rw [e] at a2
  obtain ⟨x, y, -, hxy⟩ := Set.encard_eq_two.1 (N.deg (g 0) ((0 : ℤ) • s))
  have mem : ∀ {w}, (C (g 0)).Adj ((0 : ℤ) • s) w → w = x ∨ w = y := fun {w} hw => by
    rw [← mem_neighborSet, hxy] at hw; simpa using hw
  have ne : ∀ {m n : ℤ}, 0 < m - n → m - n < h → m • s ≠ n • s := fun {m n} h1 h2 h3 => by
    have := Int.le_of_dvd h1 ((N.inj m n).1 h3)
    omega
  have n1 : (0 + p) • s ≠ (-p) • s := ne (by omega) (by omega)
  have n2 : (0 + q) • s ≠ (-p) • s := ne (by omega) (by omega)
  have n3 : (0 + q) • s ≠ (0 + p) • s := ne (by omega) (by omega)
  rcases mem a1 with b1 | b1 <;> rcases mem a2 with b2 | b2 <;> rcases mem a3 with b3 | b3
  all_goals first
    | exact n1 (b1.trans b2.symm)
    | exact n2 (b3.trans b2.symm)
    | exact n3 (b3.trans b1.symm)

omit [Fintype T] N in
theorem const_of_step (e : ∀ i, g (i + 1) = g i) (i : ℤ) : g i = g 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [e, ih]
  | pred i ih => rw [← ih, ← e (-(i : ℤ) - 1), sub_add_cancel]

omit [Fintype T] N in
theorem exists_third {r r' : Fin 3} (h1 : r ≠ r') : ∃ r'', r ≠ r'' ∧ r' ≠ r'' := by
  revert r r'; decide

/-- Edges side by side whose arcs are not balanced are in the same cycle. -/
theorem NoGood.beside [DecidableEq T] (hg : Col C s p g) (hf : Col C s q f) {i j : ℤ} (p0 : 0 < p)
    (q0 : 0 < q) (h1 : i + p < j) (h2 : j + q < i + h)
    (h3 : 2 * (p + q) + 4 < h ∨ h + 4 < 2 * (p + q)) :
    g i = f j := by
  by_contra ne
  obtain ⟨r, n1, n2⟩ := exists_third ne
  have := N.balance ne n1 n2 ⟨by omega, h1, by omega, h2⟩ (hg i) (hf j)
  omega

/-- An edge inside another one, when the two do not take up nearly the whole circle: they are in the
same cycle. -/
theorem NoGood.inside [DecidableEq T] (hg : Col C s p g) (hf : Col C s q f) {i j : ℤ} (p0 : 0 < p)
    (qh : q < h) (h1 : i < j) (h2 : j + p < i + q) (h3 : 2 * (q - p) + 4 < h) : g j = f i := by
  by_contra ne
  obtain ⟨r, n1, n2⟩ := exists_third ne
  have e := (hf i).symm
  rw [← N.shift i] at e
  have := N.balance ne n1 n2 ⟨by omega, h2, by omega, by omega⟩ (hg j) e
  omega

/-- Two steps differ by 2 at most. -/
theorem NoGood.sub_le_two [DecidableEq T] (hg : Col C s p g) (hf : Col C s q f) (p0 : 0 < p)
    (hq : 2 * q < h) (h3 : 2 * (q - p) + 4 < h) : q - p ≤ 2 := by
  by_contra h4
  have k := fun i j h1 h2 => N.inside hg hf (i := i) (j := j) p0 (by omega) h1 h2 h3
  have e : ∀ i, g i = g 0 := const_of_step fun i => by
    rw [k (i - 1) (i + 1) (by omega) (by omega), k (i - 1) i (by omega) (by omega)]
  exact N.two_steps hg hf p0 (by omega) hq e (by rw [← k 0 1 (by omega) (by omega), e])

/-- Two steps make a quarter of the circle on average, up to 2 in all, or nearly half of it. -/
theorem NoGood.add_near [DecidableEq T] (hg : Col C s p g) (hf : Col C s q f) (p0 : 0 < p)
    (hpq : p < q) (hq : 2 * q < h) (h1 : p + q + 3 ≤ h) :
    h ≤ 2 * (p + q) + 4 ∧ 2 * (p + q) ≤ h + 4 := by
  by_contra h3
  have k := fun i j h1 h2 => N.beside hg hf (i := i) (j := j) p0 (by omega) h1 h2 (by omega)
  have e : ∀ i, g i = g 0 := const_of_step fun i => by
    rw [k (i + 1) (i + p + 2) (by omega) (by omega), k i (i + p + 2) (by omega) (by omega)]
  exact N.two_steps hg hf p0 hpq hq e
    ((k (-p - 1) 0 (by omega) (by omega)).symm.trans (e _))

/-- Two edges of one step side by side are in the same cycle if their arcs are not balanced; then
the whole step is in one cycle. -/
theorem NoGood.const [DecidableEq T] (hg : Col C s p g) (p0 : 0 < p) (h1 : 2 * p + 3 ≤ h)
    (h2 : 4 * p + 4 < h ∨ h + 4 < 4 * p) (i : ℤ) : g i = g 0 := by
  have k := fun i j h1 h2 => N.beside hg hg (i := i) (j := j) p0 p0 h1 h2 (by omega)
  refine const_of_step (fun i => ?_) i
  rw [k (i + 1) (i + p + 2) (by omega) (by omega), k i (i + p + 2) (by omega) (by omega)]

/-- **The case in between**: `h = 4 (p + 1)`. If the edges from `t` and `t'` are in the same cycle,
and the edge from `j` is in another one, the third cycle goes back and forth in two different ways.
-/
theorem NoGood.eq_of_eq [DecidableEq T] (hg : Col C s p g) (p0 : 0 < p) (hp : (h : ℤ) = 4 * (p + 1))
    {j t t' : ℤ} (h1 : j + p < t) (h2 : t < t') (h3 : t' + p < j + h) (e : g t = g t') :
    g t = g j := by
  by_contra ne
  obtain ⟨r, n1, n2⟩ := exists_third (Ne.symm ne)
  have b := (N.balance (Ne.symm ne) n1 n2 ⟨by omega, h1, by omega, by omega⟩ (hg j)
    (hg t)).2.2 (by omega)
  have b' := (N.balance (r' := g t') (by rw [← e]; exact Ne.symm ne) n1 (by rwa [← e])
    ⟨by omega, by omega, by omega, h3⟩ (hg j) (hg t')).2.2 (by omega)
  set O := (two (j + p) t (t + p) (j + h)).image (· • s)
  set O' := (two (j + p) t' (t' + p) (j + h)).image (· • s)
  have mem : ∀ (S : Finset ℤ), (∀ n ∈ S, j ≤ n ∧ n < j + h) → ∀ n, j ≤ n → n < j + h →
      (n • s ∈ S.image (· • s) ↔ n ∈ S) := by
    intro S hS n a1 a2
    refine ⟨fun hn => ?_, fun hn => Finset.mem_image_of_mem _ hn⟩
    obtain ⟨m, hm, e⟩ := Finset.mem_image.1 hn
    have := hS m hm
    rwa [← N.injOn (i := j) (Set.mem_Ico.2 this) (Set.mem_Ico.2 ⟨a1, a2⟩) e]
  have same : ∀ v w, (v ∈ O ↔ v ∈ O') → (w ∈ O ↔ w ∈ O') := by
    intro v w hv
    obtain ⟨path⟩ := (N.conn r).preconnected v w
    induction path with
    | nil => exact hv
    | cons a _ ih =>
      refine ih ?_
      have := b _ _ a
      have := b' _ _ a
      tauto
  have r1 : ∀ n ∈ two (j + p) t (t + p) (j + h), j ≤ n ∧ n < j + h := fun n hn => by
    have := mem_two.1 hn; omega
  have r2 : ∀ n ∈ two (j + p) t' (t' + p) (j + h), j ≤ n ∧ n < j + h := fun n hn => by
    have := mem_two.1 hn; omega
  have := same (j • s) (t • s) (by
    rw [mem _ r1 j le_rfl (by omega), mem _ r2 j le_rfl (by omega), mem_two, mem_two]
    omega)
  rw [mem _ r1 t (by omega) (by omega), mem _ r2 t (by omega) (by omega), mem_two, mem_two] at this
  omega

/-- In that case too, the whole step is in one cycle. -/
theorem NoGood.const_mid [DecidableEq T] (hg : Col C s p g) (hp : (h : ℤ) = 4 * (p + 1))
    (h2 : 2 ≤ p) (i : ℤ) : g i = g 0 := by
  refine const_of_step (fun j => ?_) i
  -- four places seen from both `j` and `j + 1`: two of them have the same colour
  obtain ⟨x, y, hxy, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin 4 => g (j + p + 2 + k.val)) (by simp)
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  have hx : x.val < y.val := hlt
  have hy := y.2
  rw [← N.eq_of_eq hg (by omega) hp (j := j + 1) (by omega) (by omega) (by omega) e,
    ← N.eq_of_eq hg (by omega) hp (j := j) (by omega) (by omega) (by omega) e]

end

/-- **Three edges that do not get in each other's way** exist on 13 places or more. -/
theorem exists_good [Fintype T] (h13 : 13 ≤ h) (card : Fintype.card T = h)
    (inj : ∀ m n : ℤ, m • s = n • s ↔ (h : ℤ) ∣ m - n)
    (deg : ∀ r v, ((C r).neighborSet v).encard = 2) (conn : ∀ r, (C r).Connected)
    {a b c : ℤ} (a0 : 0 < a) (hab : a < b)
    (hbc : b < c) (hc : 2 * c < h)
    (edge : ∀ p, p = a ∨ p = b ∨ p = c → ∀ i : ℤ, ∃ r, (C r).Adj (i • s) ((i + p) • s)) :
    Good C s h := by
  classical
  by_contra no
  have N : NoGood C s h := ⟨card, inj, deg, conn, no⟩
  choose fa ha using edge a (Or.inl rfl)
  choose fb hb using edge b (Or.inr (Or.inl rfl))
  choose fc hc' using edge c (Or.inr (Or.inr rfl))
  have ha : Col C s a fa := ha
  have hb : Col C s b fb := hb
  have hc' : Col C s c fc := hc'
  -- the steps follow each other
  have d1 := N.sub_le_two ha hb a0 (by omega) (by omega)
  have d2 := N.sub_le_two hb hc' (by omega) hc (by omega)
  have d3 := N.sub_le_two ha hc' a0 hc (by omega)
  have link : ∀ i, fa (i + 1) = fc i := fun i =>
    N.inside ha hc' a0 (by omega) (by omega) (by omega) (by omega)
  -- and they are a quarter of the circle
  have s1 := N.add_near ha hb a0 hab (by omega) (by omega)
  have s2 := N.add_near hb hc' (by omega) hbc hc (by omega)
  have ka : (∀ i, fa i = fa 0) → False := fun e =>
    N.two_steps ha hc' a0 (by omega) hc e (by rw [← link, e])
  rcases lt_trichotomy (h : ℤ) (4 * (a + 1)) with k | k | k
  · have e := N.const hc' (by omega) (by omega) (by omega)
    exact ka fun i => by
      have l := link (i - 1)
      have l0 := link (-1)
      rw [sub_add_cancel] at l
      rw [neg_add_cancel] at l0
      rw [l, l0, e, e (-1)]
  · exact ka (N.const_mid ha k (by omega))
  · exact ka (N.const ha a0 (by omega) (by omega))

/-- **Six steps come from three numbers** below `h / 2`: a set `L` of six elements, without 0, that
holds the opposite of each of its elements. -/
theorem exists_steps {L : Finset T} (inj : ∀ m n : ℤ, m • s = n • s ↔ (h : ℤ) ∣ m - n)
    (sur : ∀ t : T, ∃ n : ℤ, t = n • s) (h0 : 0 < h) (six : L.card = 6) (zero : 0 ∉ L)
    (neg : ∀ x ∈ L, -x ∈ L) : ∃ a b c : ℤ, 0 < a ∧ a < b ∧ b < c ∧ 2 * c < h ∧
      a • s ∈ L ∧ b • s ∈ L ∧ c • s ∈ L := by
  classical
  set N := (Finset.Ioo (0 : ℤ) h).filter fun n => n • s ∈ L with hN
  have mem : ∀ {n}, n ∈ N ↔ (0 < n ∧ n < h) ∧ n • s ∈ L := by simp [N]
  have hc : (h : ℤ) • s = 0 := by simpa using (inj h 0).2 (by simp)
  have cN : N.card = 6 := by
    rw [← six]
    refine Finset.card_bij (fun n _ => n • s) (fun n hn => (mem.1 hn).2) (fun m hm n hn e => ?_)
      fun t ht => ?_
    · obtain ⟨⟨m1, m2⟩, -⟩ := mem.1 hm
      obtain ⟨⟨n1, n2⟩, -⟩ := mem.1 hn
      have := Int.eq_zero_of_abs_lt_dvd ((inj m n).1 e) (by rw [abs_lt]; omega)
      omega
    · obtain ⟨n, rfl⟩ := sur t
      have e : (n % h) • s = n • s := (inj _ _).2 (by
        rw [Int.emod_def]; exact ⟨-(n / h), by ring⟩)
      have p1 := Int.emod_nonneg n (show (h : ℤ) ≠ 0 by omega)
      have p2 := Int.emod_lt_of_pos n (show (0 : ℤ) < h by omega)
      refine ⟨n % h, mem.2 ⟨⟨lt_of_le_of_ne p1 fun h' => zero ?_, p2⟩, e ▸ ht⟩, e⟩
      rw [← e, ← h', zero_zsmul] at ht
      exact ht
  have flip : ∀ {n}, n ∈ N → (h : ℤ) - n ∈ N := fun {n} hn => by
    obtain ⟨⟨n1, n2⟩, n3⟩ := mem.1 hn
    exact mem.2 ⟨⟨by omega, by omega⟩, by rw [sub_zsmul, hc, zero_add]; exact neg _ n3⟩
  have c1 : (N.filter fun n : ℤ => 2 * n < h).card =
      (N.filter fun n : ℤ => (h : ℤ) < 2 * n).card := by
    refine Finset.card_nbij' (fun n : ℤ => (h : ℤ) - n) (fun n : ℤ => (h : ℤ) - n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn ⊢
      exact ⟨flip hn.1, by omega⟩
    · intro n hn
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn ⊢
      exact ⟨flip hn.1, by omega⟩
    · intro n _; simp
    · intro n _; simp
  have c2 : (N.filter fun n : ℤ => 2 * n = h).card ≤ 1 := Finset.card_le_one.2 fun m hm n hn => by
    have := (Finset.mem_filter.1 hm).2
    have := (Finset.mem_filter.1 hn).2
    omega
  have c3 := Finset.card_filter_add_card_filter_not (s := N) fun n : ℤ => 2 * n < h
  have c4 := Finset.card_filter_add_card_filter_not (s := N.filter fun n : ℤ => ¬ 2 * n < h)
    fun n : ℤ => 2 * n = h
  have e1 : (N.filter fun n : ℤ => ¬ 2 * n < h).filter (fun n : ℤ => 2 * n = h) =
      N.filter fun n : ℤ => 2 * n = h := by
    ext n; simp only [Finset.mem_filter]; grind
  have e2 : (N.filter fun n : ℤ => ¬ 2 * n < h).filter (fun n : ℤ => ¬ 2 * n = h) =
      N.filter fun n : ℤ => (h : ℤ) < 2 * n := by
    ext n; simp only [Finset.mem_filter]; grind
  rw [e1, e2] at c4
  have three : (N.filter fun n : ℤ => 2 * n < h).card = 3 := by omega
  let o := (N.filter fun n : ℤ => 2 * n < h).orderEmbOfFin three
  have ho : ∀ k, o k ∈ N ∧ 2 * o k < h := fun k =>
    Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ three k)
  exact ⟨o 0, o 1, o 2, (mem.1 (ho 0).1).1.1, o.strictMono (by decide), o.strictMono (by decide),
    (ho 2).2, (mem.1 (ho 0).1).2, (mem.1 (ho 1).1).2, (mem.1 (ho 2).1).2⟩

/-! ### Going round the circle -/

/-- **One tour.** `f` does not change from a place to the next, but at the six ends; for each of
the three edges it takes one value on the two ends, and one on the two places after them. Then it
takes one value everywhere. -/
theorem const_round {α : Type*} {f : ℤ → α} {i i' j j' u w : ℤ}
    (o : i < i' ∧ i' < j ∧ j < j' ∧ j' < i + h) (uw : u ≠ w)
    (hu : (u ∈ two i i' j j' ∧ w ∈ two i i' j j') ∨
      (u ∈ two i' j j' (i + h) ∧ w ∈ two i' j j' (i + h))) (per : f (i + h) = f i)
    (step : ∀ n, i ≤ n → n < i + h → n ≠ i → n ≠ i' → n ≠ j → n ≠ j' → n ≠ u → n ≠ w →
      f n = f (n + 1)) (e1 : f i = f i') (e1' : f (i + 1) = f (i' + 1)) (e2 : f j = f j')
    (e2' : f (j + 1) = f (j' + 1)) (e3 : f u = f w) (e3' : f (u + 1) = f (w + 1)) (n : ℤ)
    (hn : i ≤ n) (hn' : n < i + h) : f n = f i := by
  wlog huw : u < w generalizing u w
  · exact this uw.symm (hu.imp And.symm And.symm)
      (fun n a1 a2 a3 a4 a5 a6 a7 a8 => step n a1 a2 a3 a4 a5 a6 a8 a7) e3.symm e3'.symm
      (lt_of_le_of_ne (not_lt.1 huw) uw.symm)
  have run : ∀ x y, x ≤ y → i ≤ x → y ≤ i + h → (∀ n, x ≤ n → n < y →
      n ≠ i ∧ n ≠ i' ∧ n ≠ j ∧ n ≠ j' ∧ n ≠ u ∧ n ≠ w) → f x = f y := by
    intro x y hxy
    induction y, hxy using ThreeChords.up_induction with
    | base => exact fun _ _ _ => rfl
    | succ y hy ih =>
      intro a1 a2 a3
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a3 y hy (by omega)
      rw [ih a1 (by omega) fun n c1 c2 => a3 n c1 (by omega)]
      exact step y (by omega) (by omega) b1 b2 b3 b4 b5 b6
  -- the value after each of the six ends
  have ends : f (i + 1) = f i ∧ f (i' + 1) = f i ∧ f (j + 1) = f i ∧ f (j' + 1) = f i ∧
      f (u + 1) = f i ∧ f (w + 1) = f i := by
    have six : ∀ v₁ v₂ v₃ v₄ v₅ v₆ : ℤ, v₁ = i → v₁ < v₂ → v₂ < v₃ → v₃ < v₄ → v₄ < v₅ →
        v₅ < v₆ → v₆ < i + h → (∀ n, (n = i ∨ n = i' ∨ n = j ∨ n = j' ∨ n = u ∨ n = w) →
          n = v₁ ∨ n = v₂ ∨ n = v₃ ∨ n = v₄ ∨ n = v₅ ∨ n = v₆) →
        f (v₁ + 1) = f v₂ ∧ f (v₂ + 1) = f v₃ ∧ f (v₃ + 1) = f v₄ ∧ f (v₄ + 1) = f v₅ ∧
          f (v₅ + 1) = f v₆ ∧ f (v₆ + 1) = f i := by
      intro v₁ v₂ v₃ v₄ v₅ v₆ h1 h2 h3 h4 h5 h6 h7 all
      have r : ∀ x y, x < y → i ≤ x → y ≤ i + h →
          (∀ n, x < n → n < y → n ≠ v₁ ∧ n ≠ v₂ ∧ n ≠ v₃ ∧ n ≠ v₄ ∧ n ≠ v₅ ∧ n ≠ v₆) →
          f (x + 1) = f y := fun x y a1 a2 a3 a4 =>
        run _ _ (by omega) (by omega) a3 fun n b1 b2 => by
          have := a4 n (by omega) b2
          have := all n
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at this <;> omega
      rw [← per]
      exact ⟨r _ _ h2 (by omega) (by omega) (by omega), r _ _ h3 (by omega) (by omega) (by omega),
        r _ _ h4 (by omega) (by omega) (by omega), r _ _ h5 (by omega) (by omega) (by omega),
        r _ _ h6 (by omega) (by omega) (by omega), r _ _ h7 (by omega) le_rfl (by omega)⟩
    obtain ⟨o1, o2, o3, o4⟩ := o
    simp only [mem_two] at hu
    rcases hu with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
    · have := six i u w i' j j' rfl (by omega) (by omega) (by omega) o2 o3 o4 (by omega)
      grind
    · have := six i u i' j w j' rfl (by omega) (by omega) o2 (by omega) (by omega) o4 (by omega)
      grind
    · omega
    · have := six i i' j u w j' rfl o1 o2 (by omega) (by omega) (by omega) o4 (by omega)
      grind
    · have := six i i' u w j j' rfl o1 (by omega) (by omega) (by omega) o3 o4 (by omega)
      grind
    · have := six i i' u j j' w rfl o1 (by omega) (by omega) o3 (by omega) (by omega) (by omega)
      grind
    · omega
    · have := six i i' j j' u w rfl o1 o2 o3 (by omega) (by omega) (by omega) (by omega)
      grind
  induction n, hn using ThreeChords.up_induction with
  | base => rfl
  | succ n hn ih =>
    have ih := ih (by omega)
    by_cases h1 : n = i ∨ n = i' ∨ n = j ∨ n = j' ∨ n = u ∨ n = w
    · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ends
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · push Not at h1
      rw [← step n hn (by omega) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2, ih]

end ThreeChords
