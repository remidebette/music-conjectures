module

public import MusicConjectures.Paths.IndexTwoPairs
public import MusicConjectures.Paths.IndexTwoRows

/-!
# A step of index two, the two other steps of even index

The step `s` alone makes two tours, `a` and `b` generate the group, and both make an even number of
tours, one of them at least 4. The switches of `FourNeighbours.lean` never give the exchange of
`IndexTwo.lean` here: with them `s` turns every edge. One switch at another height is enough. The
group is laid out in columns, zigzags and a staircase fill all gaps but two, and the two switches
left are put in with `exists_two_switches`: the height of the first is free, and that of the second
is one where the two parts of the tour meet.

* `good_two_first`, `good_two_last`: the free switch in the last gap but one, or in the last.
* `exists_good_pair`: good switches, two of them at a given difference `d`.
* `isHamiltonDecomposableInto_of_even`: the three tours.

The case of Alspach's conjecture (Research problem 59, Discrete Math. 50 (1984) 115) is a theorem of
E. E. Westlund, *Hamilton decompositions of certain 6-regular Cayley graphs on Abelian groups with
a cyclic subgroup of index two*, Discrete Math. 312 (2012) 3228–3235, Main result p. 3229; the proof
here is ours.
-/

@[expose] public section

namespace IndexTwo

open SimpleGraph SwitchedTorus ColourSwitch TourDirection ColumnTours

universe u

variable {A : Type u} [AddCommGroup A] {a b s : A} {L c : ℤ} {H : ℕ} {θ κ φ : A →+ ZMod 2}

section grid

variable (G : Grid a b L H c) (st : Steps a b) {M : ℕ} {w : ℕ → ℤ}
include G st

/-- The edges of the step `b` across a gap, when only the gaps before `M` are switched. -/
theorem adj_over (hM : M ≤ H) {i : ℕ} (hi : i ≤ H) {y : ℤ}
    (h : i < M → ¬ L ∣ y - w i ∧ ¬ L ∣ y - (w i + 1)) :
    (switched b a (Grid.corners a b M w)).Adj (place a b i y) (place a b i y + b) := by
  refine adj_left st.symm ?_ ?_
  · rw [G.mem_corners (by omega) hi]; exact fun k => (h k.1).1 k.2
  · rw [Grid.place_sub_left, G.mem_corners (by omega) hi]
    exact fun k => (h k.1).2 (by convert k.2 using 1; ring)

omit G in
/-- The edges of the step `a` on the two sides of a switched gap. -/
theorem adj_rung {i : ℕ} (hi : i < M) :
    (switched b a (Grid.corners a b M w)).Adj (place a b i (w i)) (place a b i (w i) + a) ∧
    (switched b a (Grid.corners a b M w)).Adj (place a b (i + 1) (w i))
      (place a b (i + 1) (w i) + a) := by
  have m : place a b i (w i) ∈ Grid.corners a b M w := ⟨i, hi, rfl⟩
  exact ⟨adj_right st.symm (Or.inl m), adj_right st.symm (Or.inr (by
    rwa [Grid.place_sub_right]))⟩

/-- Zigzags and a staircase in the gaps before `M`, nothing after: one tour. -/
theorem connected_word {r k : ℕ} (hM : M = 2 * r + k) (hMH : M ≤ H) (hk : 1 ≤ k)
    (hg : Int.gcd c L = k + 1) :
    (switched b a (Grid.corners a b M (word r))).Connected := by
  have hL := G.three_le
  have hkL : (k : ℤ) < L := by
    have : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
    have := Int.le_of_dvd (by omega) this
    omega
  subst hM
  set K := switched b a (Grid.corners a b (2 * r + k) (word r))
  have cross : ∀ i ≤ H, ∀ j, (i < 2 * r + k → ¬ L ∣ j - word r i ∧ ¬ L ∣ j - (word r i + 1)) →
      Grid.comp K a b i j = Grid.comp K a b (i + 1) j := fun i hi j h => by
    refine ConnectedComponent.sound (Adj.reachable ?_)
    rw [← Grid.place_add_right]
    exact adj_over G st hMH hi h
  have S : Stair (Grid.comp K a b) L r k := by
    refine ⟨⟨fun i hi j h1 h2 => cross i (by omega) j fun _ => ⟨h1, h2⟩, fun i hi => ?_,
      fun i hi => ?_⟩, hk, hkL, hL⟩
    · refine ConnectedComponent.sound (Adj.reachable ?_)
      rw [← Grid.place_add_left]; exact (adj_rung st hi).1
    · refine ConnectedComponent.sound (Adj.reachable ?_)
      rw [← Grid.place_add_left]; exact (adj_rung st hi).2
  have blank : ∀ i, 2 * r + k ≤ i → i ≤ H → ∀ j, Grid.comp K a b i j =
      Grid.comp K a b (2 * r + k) j := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ i hi ih =>
      exact fun h j => (cross i (by omega) j (by omega)).symm.trans (ih (by omega) j)
  have wrap : ∀ x, Grid.comp K a b (2 * r + k) x = Grid.comp K a b 0 (x + c) := fun x => by
    rw [← blank H hMH le_rfl, cross H le_rfl x (by omega), Grid.comp, place_succ G]; rfl
  have E := S.ends (G.comp_period K)
  have all := S.all (G.comp_period K) (E.closed_same (by rw [hg]; push_cast; ring) wrap)
  refine G.connected (x := Grid.comp K a b 0 0) fun i hi j => ?_
  rcases le_total i (2 * r + k) with h | h
  · exact all i h j
  · rw [blank i h hi]; exact all _ le_rfl j

/-- The columns, whatever the heights. -/
theorem connected_columns (hw : ∀ i < H, ¬ L ∣ w (i + 1) - w i) :
    (switched a b (Grid.corners a b H w)).Connected := by
  have hL : 0 < L := by have := G.three_le; omega
  exact G.connected ((G.columns st (by omega) le_rfl w).all hL
    (fun j h => G.first_column st (by omega) le_rfl w j (fun _ => h) (by omega)) hw)

omit G st in
/-- Somewhere in a column two neighbours differ. -/
theorem exists_step {P : A → Prop} {i : ℕ} {j j' : ℤ}
    (h : P (place a b i j) ↔ ¬ P (place a b i j')) :
    ∃ y, P (place a b i y) ↔ ¬ P (place a b i (y + 1)) := by
  by_contra hn
  push Not at hn
  have step : ∀ y, P (place a b i y) ↔ P (place a b i (y + 1)) := fun y => by
    have := hn y; tauto
  have all : ∀ y : ℤ, P (place a b i y) ↔ P (place a b i 0) := fun y => by
    induction y using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [← step, ih]
    | pred n ih => rw [step, sub_add_cancel, ih]
  have h1 := all j
  have h2 := all j'
  tauto

omit st in
/-- The heights of all switches; those of neighbouring gaps are different, since `P` is the same at
the two ends of an edge `a` beside a switch. -/
theorem exists_heights {P : A → Prop} {r k m z : ℕ} {D y : ℤ} (hH : H = 2 * r + k + 2)
    (hm : m = 2 * r + k ∧ z = 2 * r + k + 1 ∨ m = 2 * r + k + 1 ∧ z = 2 * r + k)
    (hD : m = 2 * r + k → ¬ L ∣ D - word r (2 * r + k - 1))
    (c2 : P (place a b m D) ↔ P (place a b m (D + 1)))
    (c3 : P (place a b (m + 1) D) ↔ P (place a b (m + 1) (D + 1)))
    (gapz : ∀ j, P (place a b z j) ↔ P (place a b (z + 1) j))
    (R1 : ∀ i < 2 * r + k, P (place a b (i + 1) (word r i)) ↔ P (place a b (i + 1) (word r i + 1)))
    (hy : P (place a b z y) ↔ ¬ P (place a b z (y + 1))) :
    ∃ w : ℕ → ℤ, (∀ i < 2 * r + k, w i = word r i) ∧ w m = D ∧ w z = y ∧
      ∀ i < H, ¬ L ∣ w (i + 1) - w i := by
  have hL := G.three_le
  -- `P` on a column only depends on the height modulo `L`
  have cg : ∀ i {x x' : ℤ}, L ∣ x - x' → (P (place a b i x) ↔ P (place a b i x')) :=
    fun i x x' h => by rw [place_congr G h]
  obtain ⟨w, w1, wm, wz, wH⟩ : ∃ w : ℕ → ℤ, (∀ i < 2 * r + k, w i = word r i) ∧ w m = D ∧ w z = y ∧
      w H = w (H - 1) + 1 := by
    refine ⟨fun i => if i < 2 * r + k then word r i else if i = m then D else if i = z then y else
      (if H - 1 = m then D else y) + 1, fun i hi => ite_eq_left hi, ?_, ?_, ?_⟩
    · beta_reduce; rw [ite_eq_right (by omega), ite_eq_left rfl]
    · beta_reduce; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    · beta_reduce
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (show ¬ H - 1 < 2 * r + k by omega)]
      by_cases h : H - 1 = m
      · simp only [h, ite_true]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega)]
  have cg' : ∀ i {x x' : ℤ}, L ∣ x - x' → (P (place a b i (x + 1)) ↔ P (place a b i (x' + 1))) :=
    fun i x x' h => cg i (by convert h using 1; ring)
  have flip : ∀ {x y : ℤ}, L ∣ x - y → L ∣ y - x := fun h => by
    rw [← Int.dvd_neg]; convert h using 1; ring
  -- neighbouring gaps have different heights
  have hw : ∀ i < H, ¬ L ∣ w (i + 1) - w i := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) (2 * r + k) with h | h
    · rw [w1 _ h, w1 _ (by omega)]; exact not_dvd_word_step hL r i
    rcases h.eq_or_lt with h | h
    · rw [w1 i (by omega)]
      by_cases hm' : m = 2 * r + k
      · rw [← h, ← hm', wm, show i = 2 * r + k - 1 by omega]; exact hD hm'
      · have hz : i + 1 = z := by omega
        rw [hz, wz]
        intro hd
        have e := R1 i (by omega)
        rw [hz, ← cg _ hd, ← cg' _ hd] at e
        tauto
    rcases (show i = 2 * r + k ∨ i = 2 * r + k + 1 by omega) with h' | h'
    · by_cases hm' : m = 2 * r + k
      · have hz : i + 1 = z := by omega
        rw [hz, wz, show i = m by omega, wm]
        intro hd
        rw [show m + 1 = z by omega, ← cg _ hd, ← cg' _ hd] at c3
        tauto
      · have hz : i = z := by omega
        rw [show i + 1 = m by omega, wm, hz, wz]
        intro hd
        have e1 := gapz y
        have e2 := gapz (y + 1)
        rw [show z + 1 = m by omega] at e1 e2
        rw [cg _ hd, cg' _ hd] at c2
        tauto
    · rw [show i + 1 = H by omega, wH, show H - 1 = i by omega, add_sub_cancel_left]
      intro hd
      have := Int.le_of_dvd one_pos hd
      omega
  exact ⟨w, w1, wm, wz, hw⟩

variable (ta : θ a = 1) (tb : θ b = 0) {r k : ℕ} {D : ℤ}
include ta tb

/-- **Two switches more.** `P` tells the two parts apart that the switch at height `D` in the gap
`m` makes; `z` is the other free gap. The two parts reach column `z`. -/
theorem good_two [Finite A] (hH : H = 2 * r + k + 2) (hk : 1 ≤ k) (hg : Int.gcd c L = k + 1)
    {m z : ℕ} (hm : m = 2 * r + k ∧ z = 2 * r + k + 1 ∨ m = 2 * r + k + 1 ∧ z = 2 * r + k)
    (hD : m = 2 * r + k → ¬ L ∣ D - word r (2 * r + k - 1))
    (reach : ∀ P : A → Prop, Stair (fun i j => P (place a b i j)) L r k →
      (∀ j, P (place a b (2 * r + k + 2) j) ↔ P (place a b 0 (j + c))) →
      (∀ j, P (place a b z j) ↔ P (place a b (z + 1) j)) →
      (P (place a b m D) ↔ P (place a b m (D + 1))) →
      (P (place a b (m + 1) D) ↔ P (place a b (m + 1) (D + 1))) →
      (P (place a b m D) ↔ ¬ P (place a b (m + 1) D)) →
      ∃ j j', P (place a b z j) ↔ ¬ P (place a b z j')) :
    ∃ w : ℕ → ℤ, (∀ i < 2 * r + k, w i = word r i) ∧ w m = D ∧ Grid.GoodAt a b H w := by
  have hL := G.three_le
  have hkL : (k : ℤ) < L := by
    have : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
    have := Int.le_of_dvd (by omega) this
    omega
  set S := Grid.corners a b (2 * r + k) (word r) with hSdef
  have mem : ∀ {i : ℕ}, i ≤ H → ∀ {j : ℤ}, place a b i j ∈ S ↔ i < 2 * r + k ∧ L ∣ j - word r i :=
    fun {_} hi {_} => G.mem_corners (by omega) hi
  have V : Valid a b S := G.valid (by omega) (fun i _ => not_dvd_word_step hL r i) (by omega)
  have free : ∀ {i : ℕ}, 2 * r + k ≤ i → i ≤ H → ∀ j : ℤ, place a b i j ∉ S ∧
      place a b i j - a ∉ S ∧ place a b i j + a ∉ S := fun h1 h2 j => by
    rw [Grid.place_sub_left, Grid.place_add_left, mem h2, mem h2, mem h2]; omega
  have hmH : m < H := by omega
  have hzH : z < H := by omega
  have hmz : m ≠ z := by omega
  obtain ⟨p0, p1, p2⟩ := free (i := m) (by omega) (by omega) D
  obtain ⟨P, c1, c2, c3, across, rung, join⟩ := exists_two_switches st V ta tb
    (connected_word G st rfl (by omega) hk hg) p0 p1 p2
  rw [Grid.place_add_left] at c2 c3
  rw [Grid.place_add_right] at c1 c3
  rw [Grid.place_add_right] at c3
  have cross : ∀ i ≤ H, i ≠ m → ∀ j,
      (i < 2 * r + k → ¬ L ∣ j - word r i ∧ ¬ L ∣ j - (word r i + 1)) →
      (P (place a b i j) ↔ P (place a b (i + 1) j)) := fun i hi him j h => by
    rw [← Grid.place_add_right]
    refine across _ (adj_over G st (by omega) hi h) (place_ne_col G hi hmH.le him _ _) ?_
    rw [Grid.place_add_left]; exact place_ne_col G hi hmH.le him _ _
  have R1 : ∀ i < 2 * r + k, (P (place a b i (word r i)) ↔ P (place a b i (word r i + 1))) ∧
      (P (place a b (i + 1) (word r i)) ↔ P (place a b (i + 1) (word r i + 1))) := fun i hi => by
    have := adj_rung st (M := 2 * r + k) (w := word r) hi
    simp only [← Grid.place_add_left]
    exact ⟨rung _ this.1, rung _ this.2⟩
  have stair : Stair (fun i j => P (place a b i j)) L r k :=
    ⟨⟨fun i hi j h1 h2 => propext (cross i (by omega) (by omega) j fun _ => ⟨h1, h2⟩),
      fun i hi => propext (R1 i hi).1, fun i hi => propext (R1 i hi).2⟩, hk, hkL, hL⟩
  have gapz : ∀ j, P (place a b z j) ↔ P (place a b (z + 1) j) := fun j =>
    cross z hzH.le hmz.symm j (by omega)
  obtain ⟨j, j', hj⟩ := reach P stair (fun j => by
    rw [← hH, cross H le_rfl (by omega) j (by omega), place_succ G]) gapz c2 c3 c1
  obtain ⟨y, hy⟩ := exists_step hj
  obtain ⟨q0, q1, q2⟩ := free (i := z) (by omega) hzH.le y
  have con := join _ q0 q1 q2 (place_ne_col G hzH.le hmH.le hmz.symm _ _)
    (by rw [Grid.place_add_left]; exact place_ne_col G hzH.le hmH.le hmz.symm _ _)
    (by rw [Grid.place_add_left]; exact place_ne_col G hzH.le hmH.le hmz.symm _ _)
    (by rwa [Grid.place_add_left])
  obtain ⟨w, w1, wm, wz, hw⟩ := exists_heights G hH hm hD c2 c3 gapz (fun i hi => (R1 i hi).2) hy
  have eS : Grid.corners a b H w = insert (place a b m D) (insert (place a b z y) S) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (2 * r + k) with h | h
      · exact Or.inr (Or.inr ⟨i, h, by rw [w1 i h]⟩)
      · rcases (show i = m ∨ i = z by omega) with rfl | rfl
        · exact Or.inl (by rw [wm])
        · exact Or.inr (Or.inl (by rw [wz]))
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact ⟨m, hmH, by rw [wm]⟩
      · exact ⟨z, hzH, by rw [wz]⟩
      · exact ⟨i, by omega, by rw [w1 i hi]⟩
  exact ⟨w, w1, wm, G.valid (by omega) hw (by omega), connected_columns G st hw,
    by rw [eS]; exact con⟩

omit ta tb st in
theorem emod_two_of_dvd {x y : ℤ} (hL : L % 2 = 0) (h : L ∣ x - y) : x % 2 = y % 2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨l, rfl⟩ : ∃ l, L = 2 * l := ⟨L / 2, by omega⟩
  rw [mul_assoc] at ht
  omega

/-- The free switch in the first of the two gaps. -/
theorem good_two_first [Finite A] (hH : H = 2 * r + k + 2) (hk : 1 ≤ k) (hk2 : k % 2 = 1)
    (hg : Int.gcd c L = k + 1) (hL2 : L % 2 = 0) (hD2 : D % 2 = 0) (hD : ¬ L ∣ D - (k - 1)) :
    ∃ w : ℕ → ℤ, (∀ i < 2 * r + k, w i = word r i) ∧ w (2 * r + k) = D ∧ Grid.GoodAt a b H w := by
  have hL := G.three_le
  refine good_two G st ta tb hH hk hg (z := 2 * r + k + 1) (Or.inl ⟨rfl, rfl⟩) (fun _ => ?_) ?_
  · rw [show 2 * r + k - 1 = 2 * r + (k - 1) by omega, word_add]
    push_cast [hk]; exact hD
  intro P S wrap gz c2 c3 c1
  have per : ∀ i j, (fun i j => P (place a b i j)) i (j + L) = (fun i j => P (place a b i j)) i j :=
    fun i j => by simp only [G.place_period]
  have E := S.ends per
  obtain ⟨m1, m2, m3⟩ := emod_facts (L := L) (by omega) D
  have m4 := emod_two_of_dvd G hL2 m3
  -- the row `D` leads to the first column
  obtain ⟨j', hj'⟩ : ∃ j', P (place a b (2 * r + k) D) = P (place a b 0 j') := by
    rw [place_congr G m3]
    rcases lt_or_ge (D % L) k with h | h
    · have : D % L ≠ k - 1 := fun h' => hD (by rw [← h']; exact m3)
      exact ⟨_, E.two _ m1 (by omega)⟩
    · exact ⟨_, E.straight _ (by omega) m2⟩
  refine ⟨D, j' - c, ?_⟩
  have e1 := wrap (j' - c)
  have e2 := gz (j' - c)
  rw [sub_add_cancel] at e1
  rw [e2, e1, ← hj']
  tauto

/-- The free switch in the last gap. -/
theorem good_two_last [Finite A] (hH : H = 2 * r + k + 2) (hk : 1 ≤ k)
    (hg : Int.gcd c L = k + 1) (hL2 : L % 2 = 0) (hc2 : c % 2 = 0) (hD2 : D % 2 = 1) :
    ∃ w : ℕ → ℤ, (∀ i < 2 * r + k, w i = word r i) ∧ w (2 * r + k + 1) = D ∧
      Grid.GoodAt a b H w := by
  have hL := G.three_le
  refine good_two G st ta tb hH hk hg (z := 2 * r + k) (Or.inr ⟨rfl, rfl⟩) (fun h => by omega) ?_
  intro P S wrap gz c2 c3 c1
  have per : ∀ i j, (fun i j => P (place a b i j)) i (j + L) = (fun i j => P (place a b i j)) i j :=
    fun i j => by simp only [G.place_period]
  have E := S.ends per
  -- a height that is not 0 or 1 leads from the first column to the other end
  have key : ∀ e : ℤ, 2 ≤ e % L → ∃ j, P (place a b (2 * r + k) j) = P (place a b 0 e) := by
    intro e he
    obtain ⟨m1, m2, m3⟩ := emod_facts (L := L) (by omega) e
    rw [place_congr G m3]
    rcases le_or_gt (e % L) k with h | h
    · refine ⟨e % L - 2, ?_⟩
      have := E.two (e % L - 2) (by omega) (by omega)
      rwa [sub_add_cancel] at this
    · exact ⟨_, E.straight _ h m2⟩
  have e1 := wrap D
  have e2 := wrap (D + 1)
  have g1 := gz D
  obtain ⟨m1, m2, m3⟩ := emod_facts (L := L) (by omega) (D + c)
  have m4 := emod_two_of_dvd G hL2 m3
  obtain ⟨j, hj⟩ : ∃ j, P (place a b (2 * r + k) j) = P (place a b 0 (D + c)) := by
    by_cases h : (D + c) % L = 1
    · obtain ⟨j, hj⟩ := key (D + 1 + c) (by
        rw [show D + 1 + c = D + c + 1 by ring, Int.add_emod, h, Int.emod_eq_of_lt (a := 1)
          (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]; norm_num)
      refine ⟨j, hj.trans (propext ?_)⟩
      tauto
    · exact key _ (by omega)
  refine ⟨D, j, ?_⟩
  rw [hj]
  tauto

end grid

theorem word_emod_two (r i : ℕ) : word r i % 2 = i % 2 := by
  simp only [word]; split_ifs <;> omega

section pair

variable (ta : θ a = 1) (tb : θ b = 0) (ka : κ a = 0) (kb : κ b = 1)
include ta tb ka kb

theorem place_parity (i : ℕ) (j : ℤ) :
    θ (place a b i j) = j ∧ κ (place a b i j) = i := by
  simp [place, ta, tb, ka, kb]

/-- **Good switches, two of them at the difference `d`.** `a` makes more tours than `b`, both an
even number; `d` is not a multiple of `a`, nor `b` or `-b`, and `θ` and `κ` differ on it. -/
theorem exists_good_pair [Finite A] (G : Grid a b L H c) (st : Steps a b)
    (hgH : Int.gcd c L < H + 1) {d : A} (hd : d ∉ AddSubgroup.zmultiples a) (db : d ≠ b)
    (db' : d + b ≠ 0) (td : θ d ≠ κ d) :
    ∃ S : Set A, Valid a b S ∧ (switched a b S).Connected ∧ (switched b a S).Connected ∧
      ∃ x ∈ S, x + d ∈ S := by
  have hL := G.three_le
  have par := place_parity ta tb ka kb
  have zc : ∀ {x : ℤ}, (x : ZMod 2) = 0 → x % 2 = 0 := fun h =>
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h)
  -- the parities of the grid
  have L2 : L % 2 = 0 := zc (by
    rw [← (par 0 L).1, show place a b 0 L = 0 by simp [place, G.period], map_zero])
  have ec : place a b (H + 1) 0 = place a b 0 c := by rw [place_succ G, zero_add]
  have c2 : c % 2 = 0 := zc (by rw [← (par 0 c).1, ← ec, (par _ _).1]; simp)
  have H2 : (H + 1) % 2 = 0 := by
    have : ((H + 1 : ℕ) : ZMod 2) = 0 := by rw [← (par (H + 1) 0).2, ec, (par _ _).2]; simp
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).1 this)
  have g2 : Int.gcd c L % 2 = 0 := by
    have : 2 ∣ Int.gcd c L := Int.dvd_gcd (by exact_mod_cast Int.dvd_of_emod_eq_zero c2)
      (by exact_mod_cast Int.dvd_of_emod_eq_zero L2)
    omega
  have g0 : 0 < Int.gcd c L := Int.gcd_pos_of_ne_zero_right _ (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Int.gcd c L = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos g0).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, H = 2 * r + k + 2 := ⟨(H - k - 2) / 2, by omega⟩
  -- `d` or `-d` lies one to `H - 1` columns further
  have main : ∀ {d : A} {p : ℕ} {t : ℤ}, d = place a b p t → 1 ≤ p → p + 1 ≤ H → d ≠ b → θ d ≠ κ d →
      ∃ w : ℕ → ℤ, Grid.GoodAt a b H w ∧ ∃ x ∈ Grid.corners a b H w,
        x + d ∈ Grid.corners a b H w := by
    intro d p t hd p1 pH db td
    have pt : (p + t) % 2 = 1 := by
      rw [hd, (par _ _).1, (par _ _).2] at td
      by_contra h
      refine td ?_
      rw [← sub_eq_zero]
      have : ((t - p : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by omega)
      simpa using this
    have fin : ∀ {w : ℕ → ℤ} {i j : ℕ}, Grid.GoodAt a b H w → i < H → j < H → i + p = j →
        w i + t = w j → ∃ w : ℕ → ℤ, Grid.GoodAt a b H w ∧ ∃ x ∈ Grid.corners a b H w,
          x + d ∈ Grid.corners a b H w := by
      rintro w i _ good hi hj rfl ht
      exact ⟨w, good, _, ⟨i, hi, rfl⟩, ⟨i + p, hj, by rw [hd, add_place, ht]⟩⟩
    rcases p1.eq_or_lt with rfl | p2
    · -- one column further
      have t0 : ¬ L ∣ t := fun h => db (by
        rw [hd, place_congr G (y' := 0) (by simpa using h)]; simp [place])
      have wl : word r (2 * r + k - 1) = k - 1 := by
        rw [show 2 * r + k - 1 = 2 * r + (k - 1) by omega, word_add]; omega
      obtain ⟨w, w1, w2, good⟩ := good_two_first G st ta tb hr (by omega) (by omega)
        (by rw [hk]) L2 (D := k - 1 + t) (by push_cast at pt; omega) (by simpa using t0)
      exact fin good (i := 2 * r + k - 1) (j := 2 * r + k) (by omega) (by omega) (by omega)
        (by rw [w1 _ (by omega), w2, wl])
    · -- further away
      have wp := word_emod_two r (2 * r + k + 1 - p)
      obtain ⟨w, w1, w2, good⟩ := good_two_last G st ta tb hr (by omega)
        (by rw [hk]) L2 c2 (D := word r (2 * r + k + 1 - p) + t) (by omega)
      exact fin good (i := 2 * r + k + 1 - p) (j := 2 * r + k + 1) (by omega) (by omega) (by omega)
        (by rw [w1 _ (by omega), w2])
  obtain ⟨p, hp, t, rfl⟩ := G.surj d
  have p0 : p ≠ 0 := by
    rintro rfl; exact hd (by simp [place])
  rcases hp.lt_or_eq with h | h
  · obtain ⟨w, ⟨g1, g2, g3⟩, hx⟩ := main rfl (by omega) h db td
    exact ⟨_, g1, g2, g3, hx⟩
  · -- from the other side
    have e : -place a b p t = place a b 1 (-t - c) := by
      rw [neg_eq_iff_add_eq_zero, add_place, h, place_succ G,
        show t + (-t - c) + c = 0 by ring]
      simp [place]
    obtain ⟨w, ⟨g1, g2, g3⟩, x, hx, hx'⟩ := main e le_rfl (by omega)
      (fun h' => db' (by
        have := add_neg_cancel (place a b p t)
        rwa [h'] at this)) (by
        rw [map_neg, map_neg]; exact fun h => td (neg_injective h))
    exact ⟨_, g1, g2, g3, _, hx', by rwa [neg_add_cancel_right]⟩

end pair

/-- With an even number of columns, the parity of the column is a homomorphism. -/
theorem exists_parity (G : Grid a b L H c) (h2 : (H + 1) % 2 = 0) :
    ∃ κ : A →+ ZMod 2, κ a = 0 ∧ κ b = 1 := by
  choose I hI J hJ using G.surj
  have key : ∀ {k m : ℤ}, k • b = m • a → k % 2 = 0 := fun h => by
    have := (col_dvd G h).1
    obtain ⟨t, rfl⟩ := this
    obtain ⟨n, hn⟩ : ∃ n, H + 1 = 2 * n := ⟨(H + 1) / 2, by omega⟩
    rw [hn]; push_cast; rw [mul_assoc]; omega
  have cast : ∀ {x y : ℤ}, (x - y) % 2 = 0 → (x : ZMod 2) = y := fun h => by
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (Int.dvd_of_emod_eq_zero h)
  have hx : ∀ x, ((I x : ℕ) : ℤ) • b = x - J x • a := fun x => by
    rw [natCast_zsmul]; exact eq_sub_of_add_eq (hJ x).symm
  refine ⟨AddMonoidHom.mk' (fun x => ((I x : ℤ) : ZMod 2)) fun x y => ?_, ?_, ?_⟩
  · rw [← Int.cast_add]
    refine cast (key (m := J x + J y - J (x + y)) ?_)
    rw [sub_smul, add_smul, hx, hx, hx, sub_smul, add_smul]; abel
  · change ((I a : ℤ) : ZMod 2) = 0
    rw [← Int.cast_zero]
    refine cast (key (m := 1 - J a) ?_)
    rw [sub_zero, hx, sub_smul, one_smul]
  · change ((I b : ℤ) : ZMod 2) = 1
    rw [← Int.cast_one]
    refine cast (key (m := -J b) ?_)
    rw [sub_smul, hx, one_smul, neg_smul]; abel

/-- If twice `a` and twice `b` are multiples of `s`, the numbers of tours of `a` and of `b` are not
the same number above 2. -/
theorem index_ne {L' c' : ℤ} (G : Grid a b L H c) (G' : Grid b a L' H c') (h4 : 3 ≤ H)
    (h2 : (H + 1) % 2 = 0) (ha : a + a ∈ AddSubgroup.zmultiples s)
    (hb : b + b ∈ AddSubgroup.zmultiples s) : False := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ha
  obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1 hb
  obtain ⟨p, -, t, rfl⟩ := G.surj s
  have e : ∀ n : ℤ, n • place a b p t = (n * p) • b + (n * t) • a := fun n => by
    rw [place, smul_add, ← natCast_zsmul, smul_smul, smul_smul]
  rw [e, ← two_zsmul] at hk hl
  have d1 := (col_dvd G (k := k * p) (m := 2 - k * t) (by rw [sub_smul, ← hk]; abel)).1
  have d2 := (col_dvd G' (k := 2 - k * t) (m := k * p) (by rw [sub_smul, ← hk]; abel)).1
  have d3 := (col_dvd G' (k := l * t) (m := 2 - l * p) (by rw [sub_smul, ← hl]; abel)).1
  have d4 := (col_dvd G (k := 2 - l * p) (m := l * t) (by rw [sub_smul, ← hl]; abel)).1
  have d5 : ((H + 1 : ℕ) : ℤ) ∣ 4 := by
    have h1 := Int.dvd_sub ((d2.mul_right (l * p)).add (d4.mul_left 2)) (d1.mul_right (l * t))
    have : (2 - k * t) * (l * p) + 2 * (2 - l * p) - k * p * (l * t) +
        2 * (k * p * (l * t)) = 4 := by ring
    rw [← this]
    exact Int.dvd_add h1 ((d1.mul_right _).mul_left 2)
  have hH : H = 3 := by have := Int.le_of_dvd (by norm_num) d5; omega
  subst hH
  have four : ∀ {x : ℤ}, ((3 + 1 : ℕ) : ℤ) ∣ x → (x : ZMod 4) = 0 := fun h =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h
  have f1 := four d1
  have f2 := four d2
  have f3 := four d3
  have f4 := four d4
  push_cast at f1 f2 f3 f4
  have none : ∀ k l t p : ZMod 4,
      k * p = 0 → 2 - k * t = 0 → l * t = 0 → 2 - l * p = 0 → False := by decide
  exact none _ _ _ _ f1 f2 f3 f4

theorem HasCross.neg (h : HasCross a b (-s) φ) : HasCross a b s φ := by
  obtain ⟨C, hC, hd, hsup, f, N, u, v, R, d1, d2, huv⟩ := h
  refine ⟨C, hC, hd, hsup, f, N, u + -s, v + -s, R, d2, by simpa using d1, fun h => huv ?_⟩
  simpa using h

/-- **Both other steps of even index, one of them at least 4.** The multiples of `s` are the kernel
of `φ`; `a` is not one of them; `a` and `b` generate the group. -/
theorem hasCross_of_even [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤)
    (pa : φ a = 1) (φs : φ s = 0) (hs : ∀ x, φ x = 0 → x ∈ AddSubgroup.zmultiples s)
    (sb : s ≠ b) (sb' : s + b ≠ 0) (ea : Even (AddSubgroup.zmultiples a).index)
    (eb : Even (AddSubgroup.zmultiples b).index)
    (h4 : 4 ≤ (AddSubgroup.zmultiples a).index ∨ 4 ≤ (AddSubgroup.zmultiples b).index) :
    HasCross a b s φ := by
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have o2 : (1 : ZMod 2) + 1 = 0 := by decide
  have n01 : (0 : ZMod 2) ≠ 1 := by decide
  have dbl : ∀ x : A, x + x ∈ AddSubgroup.zmultiples s := fun x => hs _ (by
    rw [map_add]; rcases two (φ x) with h | h <;> rw [h]; exacts [add_zero _, o2])
  -- what is not a multiple of `s` twice is not one of a step that makes 4 tours or more
  have big : ∀ {a b : A} {L c : ℤ} {H : ℕ}, Grid a b L H c → 3 ≤ H →
      b + b ∉ AddSubgroup.zmultiples a := fun {a b L c H} G h3 h => by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    have := Int.le_of_dvd (by norm_num) (col_dvd G (k := 2) (m := m) (by rw [hm, two_zsmul])).1
    omega
  -- the parities of the columns, and `s`
  have hom : ∀ {a b : A} {L c : ℤ} {H : ℕ}, Grid a b L H c → (H + 1) % 2 = 0 → φ a = 1 →
      ∃ κ : A →+ ZMod 2, κ a = 0 ∧ κ b = 1 ∧ κ s = 1 := by
    intro a b L c H G h2 pa
    obtain ⟨κ, ka, kb⟩ := exists_parity G h2
    refine ⟨κ, ka, kb, (two _).resolve_left fun h => ?_⟩
    have zero : ∀ x, φ x = 0 → κ x = 0 := fun x hx => by
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hs x hx)
      rw [map_zsmul, h, smul_zero]
    rcases two (φ b) with pb | pb
    · exact n01 ((zero b pb).symm.trans kb)
    · have := zero (a + b) (by rw [map_add, pa, pb, o2])
      rw [map_add, ka, kb, zero_add] at this
      exact n01 this.symm
  obtain ⟨L, H, c, G, hI⟩ := exists_grid_index st hab
  obtain ⟨L', H', c', G', hI'⟩ := exists_grid_index st.symm (by rwa [Set.pair_comm])
  rw [hI] at ea h4
  rw [hI'] at eb h4
  have H2 : (H + 1) % 2 = 0 := Nat.even_iff.1 ea
  have H2' : (H' + 1) % 2 = 0 := Nat.even_iff.1 eb
  have ne : H ≠ H' := by
    rintro rfl
    exact index_ne (s := s) G G' (by omega) H2 (dbl a) (dbl b)
  have g1 := Nat.le_of_dvd (by omega) (G.gcd_dvd G')
  have g2 := Nat.le_of_dvd (by omega) (G'.gcd_dvd G)
  rcases two (φ b) with pb | pb
  · -- only `a` leaves the multiples of `s`
    obtain ⟨κ, ka, kb, ks⟩ := hom G H2 pa
    rcases lt_or_gt_of_ne ne with h | h
    · obtain ⟨S, hS, h1, h2, x, hx, hx'⟩ := exists_good_pair (θ := κ) (κ := φ) kb ka pb pa G'
        st.symm (by omega) (d := s) (fun h' => big G' (by omega) (by
          obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h'
          have := dbl a
          rw [← hm] at this
          obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 this
          exact AddSubgroup.mem_zmultiples_iff.2 ⟨n * m, by rw [mul_smul, hn]⟩))
        (by rintro rfl; exact n01 (φs.symm.trans pa))
        (fun h' => n01 (by rw [← map_zero φ, ← h', map_add, φs, pa, zero_add]))
        (by rw [ks, φs]; exact n01.symm)
      exact (hasCross_of_same st hS.symm pa pb h2 h1 φs pa hx hx').symm
    · obtain ⟨S, hS, h1, h2, x, hx, hx'⟩ := exists_good_pair (θ := φ) (κ := κ) pa pb ka kb G
        st (by omega) (d := s) (fun h' => n01 (by
          obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h'
          rw [← ks, ← hm, map_zsmul, ka, smul_zero])) sb sb' (by rw [ks, φs]; exact n01)
      exact (hasCross_of_same st hS pa pb h1 h2 φs pa hx hx').symm
  · -- both do
    have main : ∀ {a b : A} {L c : ℤ} {H : ℕ}, Grid a b L H c → Steps a b → 3 ≤ H →
        (H + 1) % 2 = 0 → Int.gcd c L < H + 1 → φ a = 1 → φ b = 1 → HasCross b a s φ := by
      intro a b L c H G st h3 H2 hg pa pb
      obtain ⟨κ, ka, kb, ks⟩ := hom G H2 pa
      have ta : (φ + κ) a = 1 := by rw [AddMonoidHom.add_apply, pa, ka, add_zero]
      have tb : (φ + κ) b = 0 := by rw [AddMonoidHom.add_apply, pb, kb, o2]
      have ts : (φ + κ) s = 1 := by rw [AddMonoidHom.add_apply, φs, ks, zero_add]
      have pair := fun d => exists_good_pair (d := d) ta tb ka kb G st hg
      by_cases hd : s - b ∈ AddSubgroup.zmultiples a
      · have hd' : s + b ∉ AddSubgroup.zmultiples a := fun h => big G h3 (by
          have := AddSubgroup.sub_mem _ h hd
          rwa [show s + b - (s - b) = b + b by abel] at this)
        have t1 : (φ + κ) (s + b) = 1 := by rw [map_add, ts, tb, add_zero]
        obtain ⟨S, hS, h1, h2, x, hx, hx'⟩ := pair (s + b) hd'
          (fun h => n01 (by rw [← tb, ← t1, h]))
          (fun h => n01 (by rw [← map_zero (φ + κ), ← h, map_add, t1, tb, add_zero]))
          (by rw [t1, map_add, ks, kb, o2]; exact n01.symm)
        exact (hasCross_of_opposite st hS ta tb h1 h2 (s := -s) (by rw [map_neg, ts]; decide) pa hx'
          (by rwa [show x + (s + b) + -s - b = x by abel])).neg
      · have t1 : (φ + κ) (s - b) = 1 := by rw [map_sub, ts, tb, sub_zero]
        obtain ⟨S, hS, h1, h2, x, hx, hx'⟩ := pair (s - b) hd
          (fun h => n01 (by rw [← tb, ← t1, h]))
          (fun h => n01 (by rw [← map_zero (φ + κ), ← h, map_add, t1, tb, add_zero]))
          (by rw [t1, map_sub, ks, kb, sub_self]; exact n01.symm)
        exact hasCross_of_opposite st hS ta tb h1 h2 ts pa hx (by rwa [← add_sub_assoc] at hx')
    rcases lt_or_gt_of_ne ne with h | h
    · exact main G' st.symm (by omega) H2' (by omega) pb pa
    · exact (main G st (by omega) H2 (by omega) pa pb).symm

end IndexTwo
