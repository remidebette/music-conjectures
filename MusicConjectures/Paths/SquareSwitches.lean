module

public import MusicConjectures.Paths.StepBlocks

/-!
# Exchanges on squares, for three steps

Three steps `u 0`, `u 1`, `u 2` of a commutative group give six neighbours. At first each step has
its own colour. A *square* has the corners `x`, `x + u i`, `x + u j`, `x + u i + u j`; an exchange
gives its two edges along `u i` the colour `j` and its two edges along `u j` the colour `i`. `S k`
is the set of the first corners of the squares whose steps are the two others than `u k`.

* `Apart`: no edge is in two squares. Then each place keeps two edges of each colour.
* **`isHamiltonDecomposableInto_of_squares`**: if moreover each colour is in one piece, there are
  three Hamilton cycles.
* `const_of_cut`: along the multiples of a step, one missing edge does no harm.
* `const_of_three`: three cosets joined by two squares are in one piece.

These exchanges are used throughout the literature on the problem, for instance in J.-C. Bermond,
O. Favaron and M. Maheo, J. Combin. Theory Ser. B 46 (1989) 142–153.
-/

@[expose] public section

namespace SquareSwitches

open SimpleGraph StepBlocks

universe v

variable {A : Type v} [AddCommGroup A] {u : Fin 3 → A} {S : Fin 3 → Set A}

/-- The edge from `x` along `u i` is in a square whose other step is `u j`; `u k` is the third. -/
def Cut (u : Fin 3 → A) (S : Fin 3 → Set A) (j k : Fin 3) (x : A) : Prop :=
  x ∈ S k ∨ x - u j ∈ S k

open Classical in
/-- The colours after the exchanges. -/
noncomputable def col (u : Fin 3 → A) (S : Fin 3 → Set A) (i : Fin 3) (x : A) : Fin 3 :=
  if Cut u S (i + 1) (i + 2) x then i + 1 else if Cut u S (i + 2) (i + 1) x then i + 2 else i

/-- No edge is in two squares. -/
structure Apart (u : Fin 3 → A) (S : Fin 3 → Set A) : Prop where
  same : ∀ j k x, j ≠ k → ¬ (x ∈ S k ∧ x - u j ∈ S k)
  other : ∀ i x, ¬ (Cut u S (i + 1) (i + 2) x ∧ Cut u S (i + 2) (i + 1) x)

theorem col_first {i : Fin 3} {x : A} (h : Cut u S (i + 1) (i + 2) x) : col u S i x = i + 1 :=
  ite_eq_left h

theorem col_second (H : Apart u S) {i : Fin 3} {x : A} (h : Cut u S (i + 2) (i + 1) x) :
    col u S i x = i + 2 := by
  rw [col, ite_eq_right fun h' => H.other i x ⟨h', h⟩, ite_eq_left h]

theorem col_free {i : Fin 3} {x : A} (h : ¬ Cut u S (i + 1) (i + 2) x)
    (h' : ¬ Cut u S (i + 2) (i + 1) x) : col u S i x = i := by
  rw [col, ite_eq_right h, ite_eq_right h']

/-- The colour of an edge that is in the squares of the first kind or in those of the second. -/
def pick (i : Fin 3) (p q r s : Bool) : Fin 3 :=
  bif p || q then i + 1 else bif r || s then i + 2 else i

/-- The six edges at a corner of some squares. For each kind of square, the four letters say whether
the place is its first corner, that along one step, that along the other, or the last one. -/
theorem six_table : ∀ (c : Fin 3) (p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ r₀ r₁ r₂ r₃ : Bool),
    ((p₀ && p₂) || ((p₁ && p₃) || ((p₀ && p₁) || ((p₂ && p₃) ||
      ((q₀ && q₂) || ((q₁ && q₃) || ((q₀ && q₁) || ((q₂ && q₃) ||
      ((r₀ && r₂) || ((r₁ && r₃) || ((r₀ && r₁) || ((r₂ && r₃) ||
      (((p₀ || p₂) && (r₀ || r₁)) || (((p₁ || p₃) && (r₂ || r₃)) ||
      (((q₀ || q₂) && (p₀ || p₁)) || (((q₁ || q₃) && (p₂ || p₃)) ||
      (((r₀ || r₂) && (q₀ || q₁)) || ((r₁ || r₃) && (q₂ || q₃))))))))))))))))))) = false →
    ((if pick 0 p₀ p₂ r₀ r₁ = c then 1 else 0) + (if pick 0 p₁ p₃ r₂ r₃ = c then 1 else 0)) +
    ((if pick 1 q₀ q₂ p₀ p₁ = c then 1 else 0) + (if pick 1 q₁ q₃ p₂ p₃ = c then 1 else 0)) +
    ((if pick 2 r₀ r₂ q₀ q₁ = c then 1 else 0) + (if pick 2 r₁ r₃ q₂ q₃ = c then 1 else 0)) =
      2 := by
  decide +kernel

open Classical in
theorem col_eq_pick (i : Fin 3) (x : A) : col u S i x =
    pick i (decide (x ∈ S (i + 2))) (decide (x - u (i + 1) ∈ S (i + 2)))
      (decide (x ∈ S (i + 1))) (decide (x - u (i + 2) ∈ S (i + 1))) := by
  simp only [col, pick, Cut, cond_eq_ite, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h1 : x ∈ S (i + 2) ∨ x - u (i + 1) ∈ S (i + 2) <;>
    by_cases h2 : x ∈ S (i + 1) ∨ x - u (i + 2) ∈ S (i + 1) <;>
      simp only [h1, h2, ite_true, ite_false]

/-- Each place keeps two edges of each colour. -/
theorem Apart.two (H : Apart u S) (x : A) (c : Fin 3) :
    (Finset.univ.filter fun m => hue u (col u S) x m = c).card = 2 := by
  classical
  have key := six_table c
    (decide (x ∈ S 2)) (decide (x - u 0 ∈ S 2)) (decide (x - u 1 ∈ S 2))
    (decide (x - u 0 - u 1 ∈ S 2))
    (decide (x ∈ S 0)) (decide (x - u 1 ∈ S 0)) (decide (x - u 2 ∈ S 0))
    (decide (x - u 1 - u 2 ∈ S 0))
    (decide (x ∈ S 1)) (decide (x - u 2 ∈ S 1)) (decide (x - u 0 ∈ S 1))
    (decide (x - u 2 - u 0 ∈ S 1))
  have sa : ∀ j k y, j ≠ k → (decide (y ∈ S k) && decide (y - u j ∈ S k)) = false :=
    fun j k y h => by simpa using fun h1 h2 => H.same j k y h ⟨h1, h2⟩
  have ot : ∀ i y, ((decide (y ∈ S (i + 2)) || decide (y - u (i + 1) ∈ S (i + 2))) &&
      (decide (y ∈ S (i + 1)) || decide (y - u (i + 2) ∈ S (i + 1)))) = false := fun i y => by
    have := H.other i y
    simp only [Cut] at this
    rw [Bool.eq_false_iff]
    simpa using this
  have c01 : x - u 0 - u 1 = x - u 1 - u 0 := sub_right_comm _ _ _
  have c12 : x - u 1 - u 2 = x - u 2 - u 1 := sub_right_comm _ _ _
  have c20 : x - u 2 - u 0 = x - u 0 - u 2 := sub_right_comm _ _ _
  simp only [Bool.or_eq_false_iff (x := _ && _)] at key
  have := key ⟨sa 1 2 x (by decide), sa 1 2 _ (by decide), sa 0 2 x (by decide),
    by rw [c01]; exact sa 0 2 _ (by decide),
    sa 2 0 x (by decide), sa 2 0 _ (by decide), sa 1 0 x (by decide),
    by rw [c12]; exact sa 1 0 _ (by decide),
    sa 0 1 x (by decide), sa 0 1 _ (by decide), sa 2 1 x (by decide),
    by rw [c20]; exact sa 2 1 _ (by decide),
    ot 0 x, by rw [c20]; exact ot 0 (x - u 0), ot 1 x, by rw [c01]; exact ot 1 (x - u 1),
    ot 2 x, by rw [c12]; exact ot 2 (x - u 2)⟩
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_bool, hue, Bool.cond_true, Bool.cond_false, col_eq_pick]
  rw [show x - u 0 - u (0 + 2) = x - u 2 - u 0 from c20.symm,
    show x - u 1 - u (1 + 2) = x - u 0 - u 1 from c01.symm,
    show x - u 2 - u (2 + 2) = x - u 1 - u 2 from c12.symm]
  exact this

/-- **Exchanges on squares that share no edge**: if each colour is in one piece, there are three
Hamilton cycles. A colour is in one piece when what is constant along its edges is constant. -/
theorem isHamiltonDecomposableInto_of_squares [Finite A] (six : Function.Injective (val u))
    (H : Apart u S) (con : ∀ c, ∀ F : A → Bool,
      (∀ i x, col u S i x = c → F (x + u i) = F x) → ∀ x y, F x = F y) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 3 := by
  classical
  refine isHamiltonDecomposableInto_of_colours six H.two fun c =>
    (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
  have := con c (fun z => decide ((graph u (col u S) c).Reachable x z)) (fun i z h => by
    have adj : (graph u (col u S) c).Adj z (z + u i) :=
      (graph_adj six).2 ⟨(i, true), rfl, h⟩
    simp only [decide_eq_decide]
    exact ⟨fun h1 => h1.trans adj.symm.reachable, fun h1 => h1.trans adj.reachable⟩) x y
  simpa using this

/-! ### Cosets with a missing edge -/

section cosets

variable [Finite A] {B : Type*} {F : A → B} {a x z : A}

/-- Along the multiples of `a`, one missing edge does no harm. -/
theorem const_of_cut (H : ∀ y, y - x ∈ AddSubgroup.zmultiples a → y ≠ z → F (y + a) = F y) {y : A}
    (hy : y - x ∈ AddSubgroup.zmultiples a) : F y = F x := by
  -- the missing edge may be taken on the coset
  obtain ⟨w, hw, H⟩ : ∃ w, w - x ∈ AddSubgroup.zmultiples a ∧
      ∀ y, y - x ∈ AddSubgroup.zmultiples a → y ≠ w → F (y + a) = F y := by
    by_cases hz : z - x ∈ AddSubgroup.zmultiples a
    · exact ⟨z, hz, H⟩
    · exact ⟨x, by simp, fun y hy _ => H y hy fun e => hz (e ▸ hy)⟩
  have run : ∀ n < addOrderOf a, F (w + a + n • a) = F (w + a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [← ih (by omega), succ_nsmul, ← add_assoc]
      refine H _ ?_ fun e => ?_
      · rw [show w + a + n • a - x = w - x + (n + 1) • a by rw [succ_nsmul]; abel]
        exact add_mem hw (AddSubgroup.nsmul_mem_zmultiples _ _)
      · have h0 : (n + 1) • a = 0 := by
          rw [succ_nsmul, add_comm]; simpa [add_assoc] using e
        exact absurd (Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)) (by omega)
  have all : ∀ y, y - x ∈ AddSubgroup.zmultiples a → F y = F (w + a) := by
    intro y hy
    have h1 : y - (w + a) ∈ AddSubgroup.zmultiples a := by
      rw [show y - (w + a) = y - x - (w - x) - a by abel]
      exact sub_mem (sub_mem hy hw) (AddSubgroup.mem_zmultiples a)
    classical
    obtain ⟨n, hn, h2⟩ := Finset.mem_image.1
      ((isOfFinAddOrder_of_finite a).mem_zmultiples_iff_mem_range_addOrderOf.1 h1)
    rw [← run n (Finset.mem_range.1 hn), h2, add_sub_cancel]
  rw [all y hy, all x (by simp)]

/-- Two squares join three cosets of the multiples of `a`: one has corners `z`, `z + a` and `w`,
`w + a`, the other `z'`, `z' + a` and `w'`, `w' + a`, with `z` and `z'` in the same coset. -/
theorem const_of_three {w z' w' : A} (H : ∀ y, y ≠ z → y ≠ w → y ≠ z' → y ≠ w' → F (y + a) = F y)
    (h : F z = F w) (h' : F z' = F w') (h1 : F (z' + a) = F (w' + a))
    (zz : z' - z ∈ AddSubgroup.zmultiples a)
    (wz : w - z ∉ AddSubgroup.zmultiples a) (wz' : w' - z ∉ AddSubgroup.zmultiples a)
    (ww : w' - w ∉ AddSubgroup.zmultiples a)
    (all : ∀ y, y - z ∈ AddSubgroup.zmultiples a ∨ y - w ∈ AddSubgroup.zmultiples a ∨
      y - w' ∈ AddSubgroup.zmultiples a) (x y : A) : F x = F y := by
  have side : ∀ y, y - w ∈ AddSubgroup.zmultiples a → F y = F w := fun y hy =>
    const_of_cut (z := w) (fun y hy hw => H y
      (fun e => wz (by have := neg_mem hy; rwa [e, neg_sub] at this)) hw
      (fun e => wz (by have := sub_mem zz (e ▸ hy); rwa [sub_sub_sub_cancel_left] at this))
      (fun e => ww (e ▸ hy))) hy
  have side' : ∀ y, y - w' ∈ AddSubgroup.zmultiples a → F y = F w' := fun y hy =>
    const_of_cut (z := w') (fun y hy hw => H y
      (fun e => wz' (by have := neg_mem hy; rwa [e, neg_sub] at this))
      (fun e => ww (by have := neg_mem hy; rwa [e, neg_sub] at this))
      (fun e => wz' (by have := sub_mem zz (e ▸ hy); rwa [sub_sub_sub_cancel_left] at this))
      hw) hy
  have mid : ∀ y, y - z ∈ AddSubgroup.zmultiples a → F y = F z := fun y hy =>
    const_of_cut (z := z) (fun y hy hz => by
      by_cases e : y = z'
      · rw [e, h1, side' (w' + a) (by simp), h']
      · exact H y hz (fun e => wz (e ▸ hy)) e fun e => wz' (e ▸ hy)) hy
  have w1 : F w' = F z := by rw [← h', mid z' zz]
  have : ∀ y, F y = F z := fun y => by
    rcases all y with hy | hy | hy
    exacts [mid y hy, (side y hy).trans h.symm, (side' y hy).trans w1]
  rw [this x, this y]

end cosets

end SquareSwitches
