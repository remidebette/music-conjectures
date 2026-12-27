module

public import KnownResultsPaperLib.Combinatorics.Graph.SwitchedTorus
public import KnownResultsPaperLib.Combinatorics.Graph.ColourSwitch
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Four neighbours: the graph of two steps splits into two Hamilton cycles

**`isHamiltonDecomposableInto_two`**: let `a` and `b` generate a finite commutative group, with
`a`, `-a`, `b`, `-b` four different elements. The graph joining `x` to `x ± a` and `x ± b` splits
into two Hamilton cycles (closed tours through every element) that share no edge.

The result is the main theorem of J.-C. Bermond, O. Favaron and M. Maheo, *Hamiltonian
decomposition of Cayley graphs of degree 4*, J. Combin. Theory Ser. B 46 (1989) 142–153, Main
Theorem p. 143, with the hypotheses of their section 2 (`2a ≠ 0`, `2b ≠ 0`, `a ≠ ±b`). A graph
with four neighbours can also come from steps equal to their own opposite; G. Fan, D. R. Lick and
J. Liu, *Pseudo-Cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Theorem 3.6 p. 56, include them. Those cases are in
`FourNeighboursAll.lean`.

The proof does not follow either paper. The group is laid out in columns, the cosets of the
multiples of `a` (`Grid`, `exists_grid`); one colour switch is made in each gap between two
columns, and in two cases one more on the way from the last column back to the first
(`Grid.good_open`, `Grid.good_wrap`). The heights of the switches and the proof that each colour
is then one cycle are in `SwitchedTorus.lean`. `Grid.good` needs at least as many columns as the
greatest common divisor of the height and the offset; if this fails for `(a, b)` it holds for `(b,
a)` (`Grid.gcd_dvd`).
-/

@[expose] public section

namespace ColourSwitch

open SimpleGraph SwitchedTorus

universe u

variable {A : Type u} [AddCommGroup A] {a b : A}

/-- The place `(i, j)`: `i` steps `b`, then `j` steps `a`. -/
def place (a b : A) (i : ℕ) (j : ℤ) : A := i • b + j • a

/-- The group laid out in `H + 1` columns of height `L`; going right from the last column leads
back to the first one, `c` places higher. -/
structure Grid (a b : A) (L : ℤ) (H : ℕ) (c : ℤ) : Prop where
  three_le : 3 ≤ L
  period : L • a = 0
  wrap : (H + 1) • b = c • a
  inj : ∀ i ≤ H, ∀ i' ≤ H, ∀ j j', place a b i j = place a b i' j' → i = i' ∧ L ∣ j - j'
  surj : ∀ x, ∃ i ≤ H, ∃ j, x = place a b i j

namespace Grid

variable {L c : ℤ} {H : ℕ}

theorem place_add_left (i : ℕ) (j : ℤ) : place a b i j + a = place a b i (j + 1) := by
  simp only [place, add_smul, one_smul]; abel

theorem place_sub_left (i : ℕ) (j : ℤ) : place a b i j - a = place a b i (j - 1) := by
  simp only [place, sub_smul, one_smul]; abel

theorem place_add_right (i : ℕ) (j : ℤ) : place a b i j + b = place a b (i + 1) j := by
  simp only [place, add_smul, one_smul]; abel

theorem place_sub_right (i : ℕ) (j : ℤ) : place a b (i + 1) j - b = place a b i j := by
  rw [← place_add_right]; abel

variable (G : Grid a b L H c)
include G

theorem place_period (i : ℕ) (j : ℤ) : place a b i (j + L) = place a b i j := by
  simp only [place, add_smul, G.period, add_zero]

theorem place_wrap (j : ℤ) : place a b H j + b = place a b 0 (j + c) := by
  rw [place_add_right]
  simp only [place, G.wrap, add_smul, zero_smul, zero_add]; abel

theorem place_zero_sub (j : ℤ) : place a b 0 j - b = place a b H (j - c) := by
  rw [sub_eq_iff_eq_add, G.place_wrap, sub_add_cancel]

omit G in
/-- The switches at height `w i` in the columns `i < N`. -/
def corners (a b : A) (N : ℕ) (w : ℕ → ℤ) : Set A := {x | ∃ i < N, x = place a b i (w i)}

theorem mem_corners {N : ℕ} (hN : N ≤ H + 1) {w : ℕ → ℤ} {i : ℕ} (hi : i ≤ H) {j : ℤ} :
    place a b i j ∈ corners a b N w ↔ i < N ∧ L ∣ j - w i := by
  constructor
  · rintro ⟨i', hi', h⟩
    obtain ⟨rfl, h⟩ := G.inj i hi i' (by omega) _ _ h
    exact ⟨hi', h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨i, h1, periodic_of_dvd (G.place_period i) h2⟩

theorem valid {N : ℕ} (hN : N ≤ H + 1) {w : ℕ → ℤ} (hw : ∀ i < H, ¬ L ∣ w (i + 1) - w i)
    (hq : N = H + 1 → ¬ L ∣ w 0 - (w H + c)) : Valid a b (corners a b N w) := by
  have h3 := G.three_le
  rintro x ⟨i, hi, rfl⟩
  constructor
  · rw [place_add_left, G.mem_corners hN (by omega)]
    rintro ⟨-, h⟩
    rw [add_sub_cancel_left] at h
    have := Int.le_of_dvd one_pos h
    omega
  · rcases Nat.lt_or_ge i H with h | h
    · rw [place_add_right, G.mem_corners hN (by omega)]
      rintro ⟨-, h'⟩
      exact hw i h (by rw [← Int.dvd_neg]; convert h' using 1; ring)
    · obtain rfl : i = H := by omega
      rw [G.place_wrap, G.mem_corners hN (by omega)]
      rintro ⟨-, h'⟩
      exact hq (by omega) (by rw [← Int.dvd_neg]; convert h' using 1; ring)

omit G in
/-- The component of a place, for a colour `K`. -/
def comp (K : SimpleGraph A) (a b : A) (i : ℕ) (j : ℤ) : K.ConnectedComponent :=
  K.connectedComponentMk (place a b i j)

theorem connected {K : SimpleGraph A} {x : K.ConnectedComponent}
    (h : ∀ i ≤ H, ∀ j, comp K a b i j = x) : K.Connected := by
  refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
  obtain ⟨i, hi, j, rfl⟩ := G.surj x
  obtain ⟨i', hi', j', rfl⟩ := G.surj y
  exact ConnectedComponent.exact ((h i hi j).trans (h i' hi' j').symm)

theorem comp_period (K : SimpleGraph A) (i : ℕ) (j : ℤ) :
    comp K a b i (j + L) = comp K a b i j := by
  rw [comp, G.place_period]; rfl

section colours

variable (st : Steps a b) {N : ℕ} (hN : N ≤ H + 1) (hHN : H ≤ N) (w : ℕ → ℤ)
include st hN hHN

/-- The colour that follows the step `b` is a strip. -/
theorem strip : Strip (comp (switched b a (corners a b N w)) a b) L H w where
  row i hi j h1 h2 := by
    refine ConnectedComponent.sound (Adj.reachable ?_)
    rw [← place_add_right]
    refine adj_left st.symm ?_ ?_
    · rw [G.mem_corners hN hi.le]; exact fun h => h1 h.2
    · rw [place_sub_left, G.mem_corners hN hi.le]
      exact fun h => h2 (by convert h.2 using 1; ring)
  left i hi := by
    refine ConnectedComponent.sound (Adj.reachable ?_)
    rw [← place_add_left]
    exact adj_right st.symm (Or.inl ((G.mem_corners hN hi.le).2 ⟨by omega, by simp⟩))
  right i hi := by
    refine ConnectedComponent.sound (Adj.reachable ?_)
    rw [← place_add_left]
    refine adj_right st.symm (Or.inr ?_)
    rw [place_sub_right]
    exact (G.mem_corners hN hi.le).2 ⟨by omega, by simp⟩

theorem strip_wrap (x : ℤ) (h1 : N = H + 1 → ¬ L ∣ x - w H)
    (h2 : N = H + 1 → ¬ L ∣ x - (w H + 1)) :
    comp (switched b a (corners a b N w)) a b H x =
      comp (switched b a (corners a b N w)) a b 0 (x + c) := by
  refine ConnectedComponent.sound (Adj.reachable ?_)
  rw [← G.place_wrap]
  refine adj_left st.symm ?_ ?_
  · rw [G.mem_corners hN le_rfl]; exact fun h => h1 (by omega) h.2
  · rw [place_sub_left, G.mem_corners hN le_rfl]
    exact fun h => h2 (by omega) (by convert h.2 using 1; ring)

/-- The colour that follows the step `a` is a row of cut columns. -/
theorem columns : Columns (comp (switched a b (corners a b N w)) a b) L H w where
  per := G.comp_period _
  col i hi j h1 h2 := by
    refine ConnectedComponent.sound (Adj.reachable ?_)
    rw [← place_add_left]
    refine adj_left st ?_ ?_
    · rw [G.mem_corners hN hi]; exact fun h => h2 h.2
    · rw [place_sub_right, G.mem_corners hN (by omega)]; exact fun h => h1 h.2
  low i hi := by
    refine ConnectedComponent.sound (Adj.reachable ?_)
    rw [← place_add_right]
    exact adj_right st (Or.inl ((G.mem_corners hN hi.le).2 ⟨by omega, by simp⟩))
  high i hi := by
    refine ConnectedComponent.sound (Adj.reachable ?_)
    rw [← place_add_right]
    refine adj_right st (Or.inr ?_)
    rw [place_sub_left, G.mem_corners hN hi.le]
    exact ⟨by omega, by simp⟩

theorem first_column (j : ℤ) (h1 : 0 < N → ¬ L ∣ j - w 0)
    (h2 : N = H + 1 → ¬ L ∣ j - (w H + c)) :
    comp (switched a b (corners a b N w)) a b 0 j =
      comp (switched a b (corners a b N w)) a b 0 (j + 1) := by
  refine ConnectedComponent.sound (Adj.reachable ?_)
  rw [← place_add_left]
  refine adj_left st ?_ ?_
  · rw [G.mem_corners hN (by omega)]; exact fun h => h1 h.1 h.2
  · rw [G.place_zero_sub, G.mem_corners hN le_rfl]
    exact fun h => h2 (by omega) (by convert h.2 using 1; ring)

end colours

omit G in
/-- The switches at height `w i` in the columns `i < N` are good. -/
def GoodAt (a b : A) (N : ℕ) (w : ℕ → ℤ) : Prop :=
  Valid a b (corners a b N w) ∧ (switched a b (corners a b N w)).Connected ∧
    (switched b a (corners a b N w)).Connected

/-- One switch in each gap between two columns, none on the wrap. -/
theorem good_open (st : Steps a b) (w : ℕ → ℤ) (hw : ∀ i < H, ¬ L ∣ w (i + 1) - w i)
    (key : ∀ {α : Type u} (f : ℕ → ℤ → α), (∀ i j, f i (j + L) = f i j) → Strip f L H w →
      (∀ x, f H x = f 0 (x + c)) → ∀ i ≤ H, ∀ j, f i j = f 0 0) :
    GoodAt a b H w := by
  have hL : 0 < L := by have := G.three_le; omega
  refine ⟨G.valid (by omega) hw (by omega), ?_, ?_⟩
  · exact G.connected ((G.columns st (by omega) le_rfl w).all hL
      (fun j h => G.first_column st (by omega) le_rfl w j (fun _ => h) (by omega)) hw)
  · exact G.connected (key _ (G.comp_period _) (G.strip st (by omega) le_rfl w)
      fun x => G.strip_wrap st (by omega) le_rfl w x (by omega) (by omega))

/-- One switch in each gap between two columns, and one on the wrap. -/
theorem good_wrap (st : Steps a b) (w : ℕ → ℤ) (hw : ∀ i < H, ¬ L ∣ w (i + 1) - w i)
    (hq : ¬ L ∣ w 0 - (w H + c)) (hH : H % 2 = 0)
    (key : ∀ {α : Type u} (f : ℕ → ℤ → α), (∀ i j, f i (j + L) = f i j) → Strip f L H w →
      Wrap (f 0) (f H) L c (w H) → ∀ i ≤ H, ∀ j, f i j = f 0 0) :
    GoodAt a b (H + 1) w := by
  have hL : 0 < L := by have := G.three_le; omega
  have hN : H + 1 ≤ H + 1 := le_rfl
  have hHN : H ≤ H + 1 := by omega
  have mem : place a b H (w H) ∈ corners a b (H + 1) w := ⟨H, by omega, rfl⟩
  refine ⟨G.valid hN hw (fun _ => hq), ?_, ?_⟩
  · refine G.connected ((G.columns st hN hHN w).all_wrap hL (q := w H + c)
      (fun j h h' => G.first_column st hN hHN w j (fun _ => h) (fun _ => h')) hw hq hH ?_)
    refine ConnectedComponent.sound (Adj.reachable ?_)
    rw [← G.place_wrap]
    exact adj_right st (Or.inl mem)
  · refine G.connected (key _ (G.comp_period _) (G.strip st hN hHN w)
      ⟨fun x h1 h2 => G.strip_wrap st hN hHN w x (fun _ => h1) (fun _ => h2), ?_, ?_⟩)
    · refine ConnectedComponent.sound (Adj.reachable ?_)
      rw [← place_add_left]
      exact adj_right st.symm (Or.inl mem)
    · refine ConnectedComponent.sound (Adj.reachable ?_)
      rw [show w H + 1 + c = w H + c + 1 by ring, ← place_add_left, ← G.place_wrap]
      exact adj_right st.symm (Or.inr (by rwa [add_sub_cancel_right]))

/-! ### The cases -/

/-- The gaps and heights are those of a staircase, and nothing is switched on the wrap. -/
theorem good_stair (st : Steps a b) (r k : ℕ) (hH : H = 2 * r + k) (hk : 1 ≤ k) (hkL : (k : ℤ) < L)
    (key : ∀ {α : Type u} (F E : ℤ → α), Ends F E L k → (∀ x, E x = F (x + c)) →
      ∀ x, F x = F 0 ∧ E x = F 0) : GoodAt a b H (word r) := by
  subst hH
  refine G.good_open st (word r) (fun i _ => not_dvd_word_step G.three_le r i) fun f hf S hw => ?_
  have S' : Stair f L r k := ⟨S, hk, hkL, G.three_le⟩
  exact S'.all hf (key _ _ (S'.ends hf) hw)

/-- The same, with one more switch on the wrap at height `y`. -/
theorem good_stair_wrap (st : Steps a b) (r k : ℕ) (hH : H = 2 * r + k) (hk : 1 ≤ k)
    (hkL : (k : ℤ) < L) (hk2 : k % 2 = 0) (y : ℤ) (hy : ¬ L ∣ y - (k - 1)) (hy' : ¬ L ∣ y + c)
    (key : ∀ {α : Type u} (F E : ℤ → α), Ends F E L k → Wrap F E L c y →
      ∀ x, F x = F 0 ∧ E x = F 0) :
    GoodAt a b (H + 1) fun i => if i = 2 * r + k then y else word r i := by
  subst hH
  have h0 : word r 0 = 0 := by simp only [word]; split_ifs <;> omega
  have hl : word r (2 * r + k - 1) = k - 1 := by simp only [word]; split_ifs <;> omega
  have e1 : ∀ i < 2 * r + k, word r i = if i = 2 * r + k then y else word r i := fun i hi => by
    rw [ite_eq_right (by omega)]
  refine G.good_wrap st (fun i => if i = 2 * r + k then y else word r i) (fun i hi => ?_) ?_
    (by omega) fun f hf S hw => ?_
  · simp only [← e1 i hi]
    split_ifs with h
    · obtain rfl : i = 2 * r + k - 1 := by omega
      rwa [hl]
    · exact not_dvd_word_step G.three_le r i
  · have h : ¬ 0 = 2 * r + k := by omega
    simp only [h, ite_true, ite_false, h0]
    rw [← Int.dvd_neg]; simpa using hy'
  · have S' : Stair f L r k := ⟨S.congr fun i hi => (e1 i hi).symm, hk, hkL, G.three_le⟩
    simp only [ite_true] at hw
    exact S'.all hf (key _ _ (S'.ends hf) hw)

/-- Turning the step `b` round. -/
theorem neg : Grid a (-b) L H (-c) := by
  have e : ∀ i j, place a (-b) i j = -place a b i (-j) := fun i j => by
    simp only [place, smul_neg, neg_smul, neg_add, neg_neg]
  refine ⟨G.three_le, G.period, by rw [smul_neg, G.wrap, neg_smul], ?_, ?_⟩
  · intro i hi i' hi' j j' h
    rw [e, e, neg_inj] at h
    obtain ⟨h1, h2⟩ := G.inj i hi i' hi' _ _ h
    exact ⟨h1, by rw [← Int.dvd_neg]; convert h2 using 1; ring⟩
  · intro x
    obtain ⟨i, hi, j, h⟩ := G.surj (-x)
    exact ⟨i, hi, -j, by rw [e, neg_neg, ← h, neg_neg]⟩

omit G in
/-- The switches chosen: none for a single column; else zigzags, then a staircase of `k` switches,
in some cases with one more switch at the top or on the wrap. -/
def Shape (L : ℤ) (H : ℕ) (c : ℤ) (N : ℕ) (w : ℕ → ℤ) : Prop :=
  (H = 0 ∧ N = 0) ∨
  (N = H ∧ ∃ r k : ℕ, w = word r ∧ 1 ≤ k ∧ (k : ℤ) < L ∧
    ((H = 2 * r + k ∧ (k = 2 ∨ (((k + 1 : ℕ) : ℤ) ∣ c ∧ ((k + 1 : ℕ) : ℤ) ∣ L) ∨
        (k % 2 = 1 ∧ (k : ℤ) ∣ L))) ∨
      (H = 2 * r + k + 1 ∧ L ∣ c ∧ L % 2 = 1 ∧ (k : ℤ) + 1 = L))) ∨
  (N = H + 1 ∧ ∃ (r k : ℕ) (y : ℤ), H = 2 * r + k ∧ (k : ℤ) < L ∧
    (w = fun i => if i = 2 * r + k then y else word r i) ∧
    ((k = 2 ∧ y = 1 - c) ∨ (y = k ∧ 2 ≤ k ∧ k % 2 = 0 ∧ 1 ≤ r ∧ L % 2 = 0)))

omit G in
/-- Switches of one of the shapes are good, for the step `b` or for the step `-b`. -/
def GoodShape (a b : A) (L : ℤ) (H : ℕ) (c : ℤ) : Prop :=
  ∃ N w, Shape L H c N w ∧ GoodAt a b N w

omit G in
/-- Good switches of one of the shapes, none of them on the wrap. -/
def OpenShape (a b : A) (L : ℤ) (H : ℕ) (c : ℤ) : Prop :=
  ∃ w, Shape L H c H w ∧ GoodAt a b H w

/-- The greatest common divisor is 1 and the number of columns is odd, at least 3. -/
theorem good_one (st : Steps a b) (hg : Int.gcd c L = 1) (hH : H % 2 = 0) (hH0 : 2 ≤ H) :
    OpenShape a b L H c ∨ OpenShape a (-b) L H (-c) := by
  have hL := G.three_le
  have main : ∀ {b : A} {c : ℤ}, Grid a b L H c → Steps a b → ∀ d : ℕ, 1 ≤ d → L ∣ d * c - 1 →
      2 * (d : ℤ) < L → OpenShape a b L H c := fun G st d h1 h2 h3 =>
    ⟨_, Or.inr (Or.inl ⟨rfl, _, 2, rfl, by omega, by push_cast; omega,
      Or.inl ⟨by omega, Or.inl rfl⟩⟩),
      G.good_stair st ((H - 2) / 2) 2 (by omega) (by omega) (by push_cast; omega)
        fun F E S hw => S.closed_one h1 h2 h3 hw⟩
  obtain ⟨n, hn⟩ := exists_nat_mul (L := L) (c := c) (d := 1) (by omega) (by simp [hg])
  obtain ⟨h1, h2, h3⟩ := emod_facts (L := L) (by omega) ((n : ℤ) + 1)
  have hd : L ∣ ((n : ℤ) + 1) % L * c - 1 := by
    have := Int.dvd_add (h3.mul_right c) hn
    rw [← Int.dvd_neg]; convert this using 1; ring
  generalize ((n : ℤ) + 1) % L = d at h1 h2 hd
  lift d to ℕ using h1
  have nd1 : ¬ L ∣ 1 := fun h => by have := Int.le_of_dvd one_pos h; omega
  have nd2 : ¬ L ∣ 2 := fun h => by have := Int.le_of_dvd two_pos h; omega
  have d0 : d ≠ 0 := by
    rintro rfl
    exact nd1 (by rw [← Int.dvd_neg]; simpa using hd)
  have d2 : 2 * (d : ℤ) ≠ L := fun h => nd2 (by
    have := Int.dvd_sub (dvd_mul_right L c) (hd.mul_left 2)
    rw [← h] at this ⊢; convert this using 1; ring)
  rcases lt_or_gt_of_ne d2 with h | h
  · exact Or.inl (main G st d (by omega) hd h)
  · refine Or.inr (main G.neg st.neg (L - d).toNat (by omega) ?_ ?_)
    · rw [Int.toNat_of_nonneg (by omega)]
      have := Int.dvd_sub hd (dvd_mul_right L c)
      convert this using 1; ring
    · rw [Int.toNat_of_nonneg (by omega)]; omega

/-- The number of columns has the parity of the greatest common divisor of `c` and `L`, and is not
smaller: no switch on the wrap is needed. -/
theorem openShape (st : Steps a b) (hgH : Int.gcd c L ≤ H + 1)
    (hpar : Int.gcd c L % 2 = (H + 1) % 2) :
    OpenShape a b L H c ∨ OpenShape a (-b) L H (-c) := by
  have hL := G.three_le
  have hgL : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
  have hgc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have hgL' := Int.le_of_dvd (by omega) hgL
  have hg0 : 0 < Int.gcd c L := Int.gcd_pos_of_ne_zero_right _ (by omega)
  obtain ⟨g, hg⟩ : ∃ g, g = Int.gcd c L := ⟨_, rfl⟩
  rw [← hg] at hgH hgL hgc hgL' hg0 hpar
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · -- one column
    refine Or.inl ⟨0, Or.inl ⟨rfl, rfl⟩, G.good_open st 0 (by omega) fun f hf _ hw => ?_⟩
    intro i hi j
    obtain rfl : i = 0 := by omega
    exact class_eq (hf 0) (c := c) (by omega) (fun x _ _ => hw x)
      (by rw [← hg, show g = 1 by omega]; simp)
  rcases Nat.lt_or_ge g 2 with h1 | h1
  · exact G.good_one st (by omega) (by omega) (by omega)
  · refine Or.inl ⟨_, Or.inr (Or.inl ⟨rfl, _, g - 1, rfl, by omega, by omega,
      Or.inl ⟨by omega, Or.inr (Or.inl (by
        rw [show g - 1 + 1 = g by omega]; exact ⟨hgc, hgL⟩))⟩⟩),
      G.good_stair st ((H + 1 - g) / 2) (g - 1) (by omega) (by omega) (by omega)
        fun F E S hw => S.closed_same ?_ hw⟩
    rw [← hg]; omega

/-- The greatest common divisor is 2 and the number of columns is odd: one switch on the wrap. -/
theorem good_wrap_two (st : Steps a b) (hg : Int.gcd c L = 2) (hH : H % 2 = 0) (hH0 : 2 ≤ H) :
    GoodAt a b (H + 1) fun i => if i = 2 * ((H - 2) / 2) + 2 then 1 - c
      else word ((H - 2) / 2) i := by
  have hL := G.three_le
  have hc0 : ¬ L ∣ c := fun h => by
    have : (Int.gcd c L : ℤ) = L := (Int.gcd_eq_right_iff_dvd (by omega)).2 h
    omega
  refine G.good_stair_wrap st ((H - 2) / 2) 2 (by omega) (by omega) (by push_cast; omega) rfl
    (1 - c) ?_ ?_ fun F E S hw => S.closed_two hg hc0 hw
  · intro h; exact hc0 (by rw [← Int.dvd_neg]; convert h using 1; push_cast; ring)
  · rw [sub_add_cancel]; intro h; have := Int.le_of_dvd one_pos h; omega

/-- The greatest common divisor `g ≥ 4` is even and the number of columns is odd, and larger: one
switch on the wrap. -/
theorem good_wrap_even (st : Steps a b) {g : ℕ} (hg : g = Int.gcd c L) (h2 : g % 2 = 0)
    (h4 : 4 ≤ g) (hH : H % 2 = 0) (hgH : g ≤ H + 1) :
    GoodAt a b (H + 1) fun i => if i = 2 * ((H + 2 - g) / 2) + (g - 2) then ((g - 2 : ℕ) : ℤ)
      else word ((H + 2 - g) / 2) i := by
  have hL := G.three_le
  have hgL : (g : ℤ) ∣ L := hg ▸ Int.gcd_dvd_right ..
  have hgc : (g : ℤ) ∣ c := hg ▸ Int.gcd_dvd_left ..
  have hgL' := Int.le_of_dvd (by omega) hgL
  refine G.good_stair_wrap st ((H + 2 - g) / 2) (g - 2) (by omega) (by omega) (by omega)
    (by omega) ((g - 2 : ℕ) : ℤ) ?_ ?_ fun F E S hw => S.closed_even ?_ (by omega) hw
  · rw [sub_sub_cancel]; intro h; have := Int.le_of_dvd one_pos h; omega
  · intro h
    have h4 := Int.dvd_sub (hgL.trans h) hgc
    rw [add_sub_cancel_right] at h4
    have := Int.le_of_dvd (by omega) h4
    omega
  · rw [← hg]; push_cast [show 2 ≤ g by omega]; ring

/-- The greatest common divisor `g` is odd and the number of columns is even, and larger: no switch
on the wrap. -/
theorem good_odd (st : Steps a b) {g : ℕ} (hg : g = Int.gcd c L) (h2 : g % 2 = 1)
    (hH : H % 2 = 1) (hgH : g ≤ H) : GoodAt a b H (word ((H - g) / 2)) := by
  have hL := G.three_le
  have hgL : (g : ℤ) ∣ L := hg ▸ Int.gcd_dvd_right ..
  have hgc : (g : ℤ) ∣ c := hg ▸ Int.gcd_dvd_left ..
  rcases eq_or_lt_of_le (Int.le_of_dvd (by omega) hgL) with h3 | h3
  · -- `c` is zero
    have hc0 : L ∣ c := h3 ▸ hgc
    obtain ⟨r, hr⟩ : ∃ r, H = 2 * r + (g - 1) + 1 := ⟨(H - g) / 2, by omega⟩
    subst hr
    rw [show (2 * r + (g - 1) + 1 - g) / 2 = r by omega]
    refine G.good_open st (word r) (fun i _ => not_dvd_word_step hL r i) fun f hf S hw => ?_
    have hw' : ∀ x, f (2 * r + (g - 1) + 1) x = f 0 x := fun x => by
      rw [hw]; exact periodic_of_dvd (hf 0) (by simpa using hc0)
    have hk : ((g - 1 : ℕ) : ℤ) = L - 1 := by omega
    have S' : Stair f L r (g - 1) :=
      ⟨⟨fun i hi => S.row i (by omega), fun i hi => S.left i (by omega),
        fun i hi => S.right i (by omega)⟩, by omega, by omega, hL⟩
    have hl : word r (2 * r + (g - 1)) = L - 1 := by rw [word_add, hk]
    have en := S'.ends hf
    rw [hk] at en
    have hz : ∀ i, f i L = f i 0 := fun i => by simpa using hf i 0
    have all := en.closed_full (E := f (2 * r + (g - 1) + 1)) (by omega)
      (by have := S.left _ (Nat.lt_succ_self _); rwa [hl, sub_add_cancel, hz] at this)
      (by have := S.right _ (Nat.lt_succ_self _); rwa [hl, sub_add_cancel, hz] at this)
      (fun j h0 h1 => by
        refine S.row _ (Nat.lt_succ_self _) j ?_ ?_
        · rw [hl]; exact not_dvd_sub (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [hl, sub_add_cancel]
          intro h
          have := Int.le_of_dvd h0 (by simpa using Int.dvd_add h (dvd_refl L))
          omega) hw'
    intro i hi j
    rcases Nat.lt_or_ge (2 * r + (g - 1)) i with h | h
    · obtain rfl : i = 2 * r + (g - 1) + 1 := by omega
      exact (all j).2.2
    · exact S'.all hf (fun x => ⟨(all x).1, (all x).2.1⟩) i h j
  · exact G.good_stair st ((H - g) / 2) g (by omega) (by omega) h3
      fun F E S hw => S.closed_odd (by rw [← hg]) (by omega) hw

/-- **All cases**: at least as many columns as the greatest common divisor of `c` and `L`. -/
theorem goodShape (st : Steps a b) (hgH : Int.gcd c L ≤ H + 1) :
    GoodShape a b L H c ∨ GoodShape a (-b) L H (-c) := by
  have hL := G.three_le
  have hgL : (Int.gcd c L : ℤ) ∣ L := Int.gcd_dvd_right ..
  have hgc : (Int.gcd c L : ℤ) ∣ c := Int.gcd_dvd_left ..
  have hgL' := Int.le_of_dvd (by omega) hgL
  have hg0 : 0 < Int.gcd c L := Int.gcd_pos_of_ne_zero_right _ (by omega)
  by_cases hpar : Int.gcd c L % 2 = (H + 1) % 2
  · exact (G.openShape st hgH hpar).imp (fun ⟨w, h⟩ => ⟨H, w, h⟩) fun ⟨w, h⟩ => ⟨H, w, h⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Int.gcd c L := ⟨_, rfl⟩
  rw [← hg] at hgH hgL hgc hgL' hg0 hpar
  have hH : 0 < H := by
    rcases Nat.eq_zero_or_pos H with rfl | hH
    exacts [by omega, hH]
  refine Or.inl ?_
  rcases Nat.mod_two_eq_zero_or_one g with h2 | h2
  · rcases Nat.lt_or_ge g 3 with h3 | h3
    · obtain rfl : g = 2 := by omega
      exact ⟨H + 1, _, Or.inr (Or.inr ⟨rfl, _, 2, 1 - c, by omega, by push_cast; omega, rfl,
        Or.inl ⟨rfl, rfl⟩⟩), G.good_wrap_two st hg.symm (by omega) (by omega)⟩
    · have hL2 : (2 : ℤ) ∣ L := (show (2 : ℤ) ∣ g by omega).trans hgL
      exact ⟨H + 1, _, Or.inr (Or.inr ⟨rfl, _, g - 2, ((g - 2 : ℕ) : ℤ), by omega, by omega, rfl,
        Or.inr ⟨rfl, by omega, by omega, by omega, by omega⟩⟩),
        G.good_wrap_even st hg h2 (by omega) (by omega) hgH⟩
  · have good := G.good_odd st hg h2 (by omega) (by omega)
    rcases eq_or_lt_of_le hgL' with h3 | h3
    · obtain ⟨r, hr⟩ : ∃ r, H = 2 * r + (g - 1) + 1 := ⟨(H - g) / 2, by omega⟩
      exact ⟨H, _, Or.inr (Or.inl ⟨rfl, (H - g) / 2, g - 1, rfl, by omega, by omega,
        Or.inr ⟨by omega, h3 ▸ hgc, by omega, by omega⟩⟩), good⟩
    · exact ⟨H, _, Or.inr (Or.inl ⟨rfl, (H - g) / 2, g, rfl, by omega, h3,
        Or.inl ⟨by omega, Or.inr (Or.inr ⟨by omega, hgL⟩)⟩⟩), good⟩

theorem good (st : Steps a b) (hgH : Int.gcd c L ≤ H + 1) : Good a b := by
  rcases G.goodShape st hgH with ⟨N, w, -, h⟩ | ⟨N, w, -, h⟩
  · exact ⟨_, h⟩
  · exact Good.of_neg st ⟨_, h⟩

end Grid

/-- The layout of a finite group generated by `a` and `b`: as many columns as the multiples of `a`
have classes. -/
theorem exists_grid_index [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤) :
    ∃ L H c, Grid a b L H c ∧ (AddSubgroup.zmultiples a).index = H + 1 := by
  set Z := AddSubgroup.zmultiples a
  have hgen : ∀ x : A, ∃ m n : ℤ, m • b + n • a = x := fun x => by
    have : x ∈ AddSubgroup.closure {a, b} := hab ▸ AddSubgroup.mem_top x
    obtain ⟨n, m, h⟩ := AddSubgroup.mem_closure_pair.1 this
    exact ⟨m, n, by rw [← h, add_comm]⟩
  have hord : addOrderOf (b : A ⧸ Z) = Z.index := by
    refine addOrderOf_eq_card_of_forall_mem_zmultiples fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨m, n, rfl⟩ := hgen x
    refine ⟨m, ?_⟩
    have : ((n • a : A) : A ⧸ Z) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨n, rfl⟩
    simp only [QuotientAddGroup.mk_add, this, add_zero, QuotientAddGroup.mk_zsmul]
  have mem : ∀ m : ℤ, m • b ∈ Z ↔ (Z.index : ℤ) ∣ m := fun m => by
    rw [← hord, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
      QuotientAddGroup.eq_zero_iff]
  have hh : 0 < Z.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  obtain ⟨H, hH⟩ := Nat.exists_eq_add_of_le' hh
  obtain ⟨c, hc⟩ := (mem Z.index).2 dvd_rfl
  have hc : c • a = (H + 1) • b := by rw [← hH, ← natCast_zsmul]; exact hc
  have ha := addOrderOf_pos a
  refine ⟨addOrderOf a, H, c, ⟨?_, by simp [addOrderOf_nsmul_eq_zero], hc.symm, ?_, ?_⟩, hH⟩
  · have h1 : addOrderOf a ≠ 1 := fun h => st.left_ne (AddMonoid.addOrderOf_eq_one_iff.1 h)
    have h2 : addOrderOf a ≠ 2 := fun h => st.left (by
      have := addOrderOf_nsmul_eq_zero a; rwa [h, two_nsmul] at this)
    omega
  · intro i hi i' hi' j j' h
    have h1 : ((i : ℤ) - i') • b = (j' - j) • a := by
      simp only [place] at h
      rw [sub_smul, sub_smul, natCast_zsmul, natCast_zsmul, sub_eq_sub_iff_add_eq_add, h, add_comm]
    have h2 : ((i : ℤ) - i') = 0 := by
      have h3 := (mem _).1 (h1 ▸ (⟨j' - j, rfl⟩ : (j' - j) • a ∈ Z))
      exact Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, by omega⟩)
    refine ⟨by omega, ?_⟩
    rw [h2, zero_smul] at h1
    rw [← Int.dvd_neg, neg_sub]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h1.symm
  · intro x
    obtain ⟨m, n, rfl⟩ := hgen x
    obtain ⟨h1, h2, h3⟩ := emod_facts (L := ((H + 1 : ℕ) : ℤ)) (by omega) m
    obtain ⟨q, hq⟩ := h3
    refine ⟨(m % (H + 1 : ℕ)).toNat, by omega, q * c + n, ?_⟩
    rw [place, ← natCast_zsmul b, Int.toNat_of_nonneg h1, add_smul, mul_smul, hc, ← add_assoc,
      ← natCast_zsmul b, ← mul_smul, ← add_smul]
    congr 2
    linarith

theorem exists_grid [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤) :
    ∃ L H c, Grid a b L H c :=
  let ⟨L, H, c, G, _⟩ := exists_grid_index st hab; ⟨L, H, c, G⟩

/-- The common divisor seen from one step divides the number of columns seen from the other. -/
theorem Grid.gcd_dvd {L L' c c' : ℤ} {H H' : ℕ} (G : Grid a b L H c) (G' : Grid b a L' H' c') :
    Int.gcd c L ∣ H' + 1 := by
  obtain ⟨h1, h2, h3⟩ := emod_facts (L := ((H + 1 : ℕ) : ℤ)) (by omega) c'
  obtain ⟨q, hq⟩ := h3
  have e : place a b (c' % (H + 1 : ℕ)).toNat (q * c) = place a b 0 (H' + 1 : ℕ) := by
    rw [place, place, zero_smul, zero_add, natCast_zsmul, G'.wrap, ← natCast_zsmul b,
      Int.toNat_of_nonneg h1, mul_smul, ← G.wrap, ← natCast_zsmul b, ← mul_smul, ← add_smul]
    congr 1
    linarith
  have h4 := (G.inj _ (by omega) _ (by omega) _ _ e).2
  have h5 := Int.dvd_sub ((Int.gcd_dvd_left c L).mul_left q) ((Int.gcd_dvd_right c L).trans h4)
  rw [sub_sub_cancel] at h5
  exact_mod_cast h5

/-- Two steps that generate a finite commutative group have good switches. -/
theorem Steps.good [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤) :
    Good a b := by
  obtain ⟨L, H, c, G⟩ := exists_grid st hab
  obtain ⟨L', H', c', G'⟩ := exists_grid st.symm (by rwa [Set.pair_comm])
  by_cases h : Int.gcd c L ≤ H + 1
  · exact G.good st h
  · have h1 := Nat.le_of_dvd (by omega) (G.gcd_dvd G')
    have h2 := Nat.le_of_dvd (by omega) (G'.gcd_dvd G)
    exact (G'.good st.symm (by omega)).symm

/-- **Four neighbours** (Bermond, Favaron and Maheo). A finite commutative group with two steps
`a` and `b` that generate it, such that `a`, `-a`, `b`, `-b` are different: the graph joining `x` to
`x ± a` and `x ± b` splits into two Hamilton cycles. -/
theorem isHamiltonDecomposableInto_two [Finite A] (st : Steps a b)
    (hab : AddSubgroup.closure {a, b} = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b}) 2 :=
  (st.good hab).isHamiltonDecomposableInto st

end ColourSwitch
