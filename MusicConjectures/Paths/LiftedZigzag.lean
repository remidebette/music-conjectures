module

public import MusicConjectures.Paths.LiftedPlans
public import MusicConjectures.Paths.ZigzagRows

/-!
# Two bundles with even shifts, an odd number of columns

Two tours modulo the step `s` (`LiftedTours.lean`), `s` of even order `m`, an odd number `d ≥ 3` of
classes, and both shifts even. Each tour gives away all the edges of its last gap (`Zigzag`,
`ZigzagRows.lean`), and the first makes single exchanges in all the other gaps but two.

* `isHamiltonDecomposableInto_of_even_shifts`: the two bundles and the step `s` split into three
  Hamilton cycles. No condition is asked of the tours, and any edge of the second one will do.

The exchange of a whole gap is that of J. Liu, J. Combin. Theory Ser. B 88 (2003), quoted by
E. E. Westlund, Discrete Math. 331 (2014) 117–132, Theorem 4.9 p. 121; that one of the two ways to
read the first tour always fits, whatever edge of the second is taken, is ours.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c : ℤ} {p : ℤ → A}

/-! ### Edges given column by column -/

open Classical in
/-- One if `P` holds, and zero otherwise. -/
noncomputable def ind (P : Prop) : ℕ∞ := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := ite_eq_left h

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := ite_eq_right h

/-- At most two neighbours, counted. -/
theorem encard_two {V : Type*} {G : SimpleGraph V} {v u w : V} {P Q : Prop} (huw : u ≠ w)
    (h : ∀ x, G.Adj v x ↔ P ∧ x = u ∨ Q ∧ x = w) :
    (G.neighborSet v).encard = ind P + ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, true_and, false_and, or_false,
    false_or, or_self] at h <;> simp only [hP, hQ, ind, ite_true, ite_false]
  · rw [show G.neighborSet v = {u, w} from Set.ext h, Set.encard_pair huw]; rfl
  · rw [show G.neighborSet v = {u} from Set.ext h, Set.encard_singleton]; rfl
  · rw [show G.neighborSet v = {w} from Set.ext h, Set.encard_singleton]; rfl
  · rw [show G.neighborSet v = ∅ from Set.ext h, Set.encard_empty]; rfl

/-- The edges of the tour at the places `E`. -/
def across (s : A) (p : ℤ → A) (E : ℤ → ℤ → Prop) : SimpleGraph A :=
  fromRel fun x x' => ∃ i y, E i y ∧ x = pt s p i y ∧ x' = pt s p (i + 1) y

/-- The edges of the step `s` at the places `V`. -/
def along (s : A) (p : ℤ → A) (V : ℤ → ℤ → Prop) : SimpleGraph A :=
  fromRel fun x x' => ∃ i y, V i y ∧ x = pt s p i y ∧ x' = pt s p i (y + 1)

section adj

variable (T : Tour s m d p c) {E V : ℕ → ℤ → Prop}
  (pE : ∀ g y y', (m : ℤ) ∣ y - y' → E g y → E g y')
  (pV : ∀ g y y', (m : ℤ) ∣ y - y' → V g y → V g y')

include T pE in
theorem squares_sat (h0 : 0 < d) {i y i' y' : ℤ} (h : pt s p i y = pt s p i' y')
    (h' : squares d c E i y) : squares d c E i' y' := by
  obtain ⟨n, hn⟩ := T.inj h
  obtain rfl : i = i' + n * d := by linarith
  have e : (i' + n * d) / (d : ℤ) = i' / d + n := Int.add_mul_ediv_right _ _ (by omega)
  rw [squares, Int.add_mul_emod_self_right, e] at h'
  rw [T.pt_shift, T.pt_eq] at h
  exact pE _ _ _ (by convert h using 1; ring) h'

include T pE in
theorem across_adj (hd : 3 ≤ d) {i y : ℤ} {w : A} :
    (across s p (squares d c E)).Adj (pt s p i y) w ↔
      squares d c E i y ∧ w = pt s p (i + 1) y ∨
        squares d c E (i - 1) y ∧ w = pt s p (i - 1) y := by
  rw [across, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨j, z, h', h, rfl⟩ | ⟨j, z, h', rfl, h⟩⟩
    · exact Or.inl ⟨squares_sat T pE (by omega) h.symm h', (T.pt_move h 1).symm⟩
    · have := T.pt_move h (-1)
      rw [add_neg_cancel_right] at this
      exact Or.inr ⟨squares_sat T pE (by omega) this.symm h', this.symm⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨(T.pt_ne hd i y y one_ne_zero (by omega) (by omega)).symm, Or.inl ⟨i, y, h, rfl, rfl⟩⟩
    · exact ⟨(T.pt_ne hd i y y (k := -1) (by omega) (by omega) (by omega)).symm,
        Or.inr ⟨i - 1, y, h, rfl, by rw [sub_add_cancel]⟩⟩

include T pV in
theorem along_adj (hd : 0 < d) (hm : 3 ≤ m) {i y : ℤ} {w : A} :
    (along s p (squares d c V)).Adj (pt s p i y) w ↔
      squares d c V i y ∧ w = pt s p i (y + 1) ∨
        squares d c V i (y - 1) ∧ w = pt s p i (y - 1) := by
  rw [along, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨j, z, h', h, rfl⟩ | ⟨j, z, h', rfl, h⟩⟩
    · exact Or.inl ⟨squares_sat T pV hd h.symm h', by rw [← pt_add, ← pt_add, h]⟩
    · have : pt s p j z = pt s p i (y - 1) := by rw [← pt_sub, h, pt_sub, add_sub_cancel_right]
      exact Or.inr ⟨squares_sat T pV hd this h', this⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨(pt_up_ne T hm i y one_ne_zero (by omega) (by omega)).symm,
        Or.inl ⟨i, y, h, rfl, rfl⟩⟩
    · exact ⟨(pt_up_ne T hm i y (k := -1) (by omega) (by omega) (by omega)).symm,
        Or.inr ⟨i, y - 1, h, rfl, by rw [sub_add_cancel]⟩⟩

theorem across_le {E : ℤ → ℤ → Prop} : across s p E ≤ graph s p := by
  intro x x' h
  rw [across, fromRel_adj] at h
  rw [graph, fromRel_adj]
  refine ⟨h.1, h.2.imp ?_ ?_⟩ <;> rintro ⟨i, y, -, h⟩ <;> exact ⟨i, y, h⟩

include T in
theorem along_le (hm : 3 ≤ m) {V : ℤ → ℤ → Prop} : along s p V ≤ circulantGraph {s} := by
  intro x x' h
  rw [along, fromRel_adj] at h
  rw [step_adj (T.step_ne hm)]
  rcases h with ⟨-, ⟨i, y, -, rfl, rfl⟩ | ⟨i, y, -, rfl, rfl⟩⟩
  · left; rw [pt_add]
  · right; rw [pt_sub, add_sub_cancel_right]

include T pE pV in
/-- If every place of the first `d` columns gives as many edges as it takes, all do. -/
theorem encard_across (hd : 3 ≤ d) (hm : 3 ≤ m)
    (deg : ∀ g < d, ∀ y, ind (E g y) + ind (squares d c E ((g : ℤ) - 1) y) =
      ind (V g y) + ind (V g (y - 1))) (v : A) :
    ((across s p (squares d c E)).neighborSet v).encard =
      ((along s p (squares d c V)).neighborSet v).encard := by
  obtain ⟨i, y, rfl⟩ := T.surj v
  rw [T.pt_mod (by omega) i y]
  have hg : (i % d).toNat < d := by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  generalize (i % d).toNat = g at *
  generalize y + i / d * c = z
  have e1 : pt s p ((g : ℤ) + 1) z ≠ pt s p (g - 1) z := by
    have := T.pt_ne hd (g - 1) z z (k := 2) (by omega) (by omega) (by omega)
    rwa [show (g : ℤ) - 1 + 2 = g + 1 by ring] at this
  have e2 : pt s p g (z + 1) ≠ pt s p g (z - 1) := by
    have := pt_up_ne T hm g (z - 1) (k := 2) (by omega) (by omega) (by omega)
    rwa [show z - 1 + 2 = z + 1 by ring] at this
  rw [encard_two e1 fun w => across_adj T pE hd, encard_two e2 fun w => along_adj T pV (by omega)
      hm]
  simp only [squares_nat hg]
  exact deg g hg z

end adj

/-- Two bundles and what they give and take; then the first gives `R₂` to the second for `P₂`. -/
theorem isHamiltonDecomposableInto_of_exchanges_switch [Finite A] {q : ℤ → A} {c' : ℤ}
    (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 3 ≤ d) (hm : 3 ≤ m) {R P R' P' : SimpleGraph
        A}
    (l1 : R ≤ graph s p) (l2 : P ≤ circulantGraph {s}) (l1' : R' ≤ graph s q)
    (l2' : P' ≤ circulantGraph {s})
    (H : ∀ v, (R.neighborSet v).encard = (P.neighborSet v).encard)
    (H' : ∀ v, (R'.neighborSet v).encard = (P'.neighborSet v).encard)
    {G : SimpleGraph A} (D : Disjoint (graph s p) (graph s q))
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) (D' : Disjoint P P')
    {R₂ P₂ : SimpleGraph A} (l₂ : R₂ ≤ graph s p \ R ⊔ P) (l₂' : P₂ ≤ graph s q \ R' ⊔ P')
    (H₂ : ∀ v, (R₂.neighborSet v).encard = (P₂.neighborSet v).encard)
    (c₁ : ((graph s p \ R ⊔ P) \ R₂ ⊔ P₂).Connected)
    (c₂ : ((graph s q \ R' ⊔ P') \ P₂ ⊔ R₂).Connected)
    (c₃ : ((circulantGraph {s} \ P ⊔ R) \ P' ⊔ R').Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  set F : SimpleGraph A := circulantGraph {s}
  set F' := F \ P ⊔ R
  have dF := disjoint_step T hd hm
  have dF' := disjoint_step T' hd hm
  have l3 : P' ≤ F' := fun x y h => Or.inl ⟨l2' h, fun h' => (disjoint_left.1 D') _ _ h' h⟩
  have dq : Disjoint (graph s q) F' := by
    rw [disjoint_left] at D dF' ⊢
    rintro x y h (h' | h')
    · exact dF' _ _ h h'.1
    · exact D _ _ (l1 h') h
  have e1 := sup_exchange l1 l2
  have e2 := sup_exchange l1' l3
  have dp := disjoint_exchange dF l1 l2
  have dK : Disjoint (graph s p \ R ⊔ P) (graph s q ⊔ F') := by
    rw [disjoint_left] at D dF' dp ⊢
    rintro x y h (h' | h')
    · rcases h with h | h
      · exact D _ _ h.1 h'
      · exact dF' _ _ h' (l2 h)
    · exact dp _ _ h h'
  have D₁₂ : Disjoint (graph s p \ R ⊔ P) (graph s q \ R' ⊔ P') := dK.mono_right (e2 ▸ le_sup_left)
  have D₃ : Disjoint ((graph s p \ R ⊔ P) ⊔ (graph s q \ R' ⊔ P')) (F' \ P' ⊔ R') :=
    disjoint_sup_left.2 ⟨dK.mono_right (e2 ▸ le_sup_right), disjoint_exchange dq l1' l3⟩
  rw [← sup_exchange l₂ l₂'] at D₃
  refine isHamiltonDecomposableInto_three
    (fun v => (encard_exchange D₁₂ l₂ l₂' v (H₂ v)).trans
      ((encard_exchange dF l1 l2 v (H v)).trans (encard_graph T hd v)))
    (fun v => (encard_exchange D₁₂.symm l₂' l₂ v (H₂ v).symm).trans
      ((encard_exchange dq l1' l3 v (H' v)).trans (encard_graph T' hd v)))
    (fun v => (encard_exchange dq.symm l3 l1' v (H' v).symm).trans
      ((encard_exchange dF.symm l2 l1 v (H v).symm).trans (encard_step T hm v)))
    (disjoint_exchange D₁₂ l₂ l₂') (disjoint_sup_left.1 D₃).1 (disjoint_sup_left.1 D₃).2
    (fun x y => ?_) c₁ c₂ c₃
  have h0 : ((graph s p \ R ⊔ P) \ R₂ ⊔ P₂).Adj x y ∨ ((graph s q \ R' ⊔ P') \ P₂ ⊔ R₂).Adj x y ↔
      (graph s p \ R ⊔ P).Adj x y ∨ (graph s q \ R' ⊔ P').Adj x y := by
    rw [← sup_adj, ← sup_adj, sup_exchange l₂ l₂']
  have h1 : (graph s p \ R ⊔ P).Adj x y ∨ F'.Adj x y ↔
      (graph s p).Adj x y ∨ F.Adj x y := by rw [← sup_adj, ← sup_adj, e1]
  have h2 : (graph s q \ R' ⊔ P').Adj x y ∨
      (F' \ P' ⊔ R').Adj x y ↔ (graph s q).Adj x y ∨ F'.Adj x y := by
    rw [← sup_adj, ← sup_adj, e2]
  rw [← or_assoc, h0, or_assoc, ← hG, h2]
  rw [or_left_comm, h1, sup_adj, sup_adj, or_left_comm, or_assoc]

/-- **Two bundles and what they give and take.** -/
theorem isHamiltonDecomposableInto_of_exchanges [Finite A] {q : ℤ → A} {c' : ℤ}
    (T : Tour s m d p c) (T' : Tour s m d q c') (hd : 3 ≤ d) (hm : 3 ≤ m) {R P R' P' : SimpleGraph
        A}
    (l1 : R ≤ graph s p) (l2 : P ≤ circulantGraph {s}) (l1' : R' ≤ graph s q)
    (l2' : P' ≤ circulantGraph {s})
    (H : ∀ v, (R.neighborSet v).encard = (P.neighborSet v).encard)
    (H' : ∀ v, (R'.neighborSet v).encard = (P'.neighborSet v).encard)
    {G : SimpleGraph A} (D : Disjoint (graph s p) (graph s q))
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) (D' : Disjoint P P')
    (c₁ : (graph s p \ R ⊔ P).Connected) (c₂ : (graph s q \ R' ⊔ P').Connected)
    (c₃ : ((circulantGraph {s} \ P ⊔ R) \ P' ⊔ R').Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  refine isHamiltonDecomposableInto_of_exchanges_switch T T' hd hm l1 l2 l1' l2' H H' D hG D'
    (R₂ := ⊥) (P₂ := ⊥) bot_le bot_le (fun _ => rfl) ?_ ?_ c₃
  · rwa [sdiff_bot, sup_bot_eq]
  · rwa [sdiff_bot, sup_bot_eq]

/-! ### One gap given away -/

/-- Exchanges `B` in the gaps `1` to `d - 2` that share no edge, in the last of them at odd
heights. -/
structure Exchanges (m d : ℕ) (B : ℕ → ℤ → Prop) : Prop where
  per : ∀ g y y', (m : ℤ) ∣ y - y' → B g y → B g y'
  supp : ∀ g y, B g y → 1 ≤ g ∧ g + 1 < d
  up : ∀ g y, B g y → ¬ B g (y + 1)
  side : ∀ g y, B g y → ¬ B (g + 1) y
  last : ∀ y, B (d - 2) y → y % 2 = 1

/-- Single exchanges `B` in the gaps `1` to `d - 2`, at the heights 0 and 1 in turn. -/
structure Singles (m d : ℕ) (B : ℕ → ℤ → Prop) (st : ℕ → Option ℕ) : Prop
    extends Exchanges m d B where
  st0 : st 0 = none
  std : st (d - 1) = none
  tr : ∀ g < d - 1, Trans m 1 0 (B g) (st g) (st (g + 1))

/-- What the tour gives: its last gap, and the squares `B`. -/
def gives (d : ℕ) (B : ℕ → ℤ → Prop) (g : ℕ) (y : ℤ) : Prop := g + 1 = d ∨ B g y ∨ B g (y - 1)

/-- What the tour takes. -/
def takes (d : ℕ) (B : ℕ → ℤ → Prop) (g : ℕ) (y : ℤ) : Prop :=
  g = 0 ∧ y % 2 = 1 ∨ g + 1 = d ∧ y % 2 = 0 ∨ B g y ∨ 1 ≤ g ∧ B (g - 1) y

namespace Exchanges

variable {B : ℕ → ℤ → Prop} (P : Exchanges m d B)
include P

theorem gives_per (g : ℕ) (y y' : ℤ) (h : (m : ℤ) ∣ y - y') (h' : gives d B g y) :
    gives d B g y' :=
  h'.imp_right (Or.imp (P.per _ _ _ h) (P.per _ _ _ (by convert h using 1; ring)))

theorem takes_per (hm : m % 2 = 0) (g : ℕ) (y y' : ℤ) (h : (m : ℤ) ∣ y - y')
    (h' : takes d B g y) : takes d B g y' := by
  have e : y % 2 = y' % 2 := by
    have h1 := (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hm)).trans h
    push_cast at h1
    omega
  unfold takes at h' ⊢
  rw [← e]
  exact h'.imp_right (Or.imp_right (Or.imp (P.per _ _ _ h) (And.imp_right (P.per _ _ _ h))))

theorem deg (hd : 3 ≤ d) (g : ℕ) (hg : g < d) (y : ℤ) :
    ind (gives d B g y) + ind (squares d c (gives d B) ((g : ℤ) - 1) y) =
      ind (takes d B g y) + ind (takes d B g (y - 1)) := by
  rcases Nat.eq_zero_or_pos g with rfl | h1
  · have a0 : ∀ y, ¬ B 0 y := fun y h => by have := P.supp 0 y h; omega
    have e1 : ¬ gives d B 0 y := by
      rintro (h | h | h)
      exacts [by omega, a0 _ h, a0 _ h]
    have e2 : squares d c (gives d B) (((0 : ℕ) : ℤ) - 1) y := by
      rw [squares_pred (by omega)]; exact Or.inl (by omega)
    have e3 : ∀ y, takes d B 0 y ↔ y % 2 = 1 := fun y => by
      constructor
      · rintro (h | h | h | h)
        exacts [h.2, by omega, absurd h (a0 _), by omega]
      · exact fun h => Or.inl ⟨rfl, h⟩
    rw [ind_neg e1, ind_pos e2, e3, e3]
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · rw [ind_neg (by omega), ind_pos (by omega)]
    · rw [ind_pos (by omega), ind_neg (by omega), add_comm]
  have e0 : squares d c (gives d B) ((g : ℤ) - 1) y ↔ B (g - 1) y ∨ B (g - 1) (y - 1) := by
    rw [show (g : ℤ) - 1 = ((g - 1 : ℕ) : ℤ) by omega, squares_nat (by omega), gives]
    exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
  have u2 := P.up (g - 1) (y - 1)
  rw [sub_add_cancel] at u2
  by_cases h2 : g + 1 = d
  · have a0 : ∀ y, ¬ B g y := fun y h => by have := P.supp g y h; omega
    have l := fun y => P.last y
    rw [show d - 2 = g - 1 by omega] at l
    have e3 : ∀ y, takes d B g y ↔ y % 2 = 0 ∨ B (g - 1) y := fun y => by
      constructor
      · rintro (h | h | h | h)
        exacts [by omega, Or.inl h.2, absurd h (a0 _), Or.inr h.2]
      · rintro (h | h)
        exacts [Or.inr (Or.inl ⟨h2, h⟩), Or.inr (Or.inr (Or.inr ⟨h1, h⟩))]
    rw [ind_pos (show gives d B g y from Or.inl h2), e0, e3, e3]
    have l1 := l y
    have l2 := l (y - 1)
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · have h3 : ¬ B (g - 1) y := fun h' => by have := l1 h'; omega
      rw [ind_pos (Or.inl h : y % 2 = 0 ∨ B (g - 1) y)]
      by_cases h4 : B (g - 1) (y - 1)
      · rw [ind_pos (Or.inr h4), ind_pos (Or.inr h4)]
      · rw [ind_neg (by tauto), ind_neg (by rintro (h' | h'); exacts [by omega, h4 h'])]
    · have h3 : ¬ B (g - 1) (y - 1) := fun h' => by have := l2 h'; omega
      rw [ind_pos (Or.inl (by omega) : (y - 1) % 2 = 0 ∨ B (g - 1) (y - 1)), add_comm]
      by_cases h4 : B (g - 1) y
      · rw [ind_pos (Or.inl h4), ind_pos (Or.inr h4)]
      · rw [ind_neg (by tauto), ind_neg (by rintro (h' | h'); exacts [by omega, h4 h'])]
  · have e4 : ∀ y, takes d B g y ↔ B g y ∨ B (g - 1) y := fun y => by
      constructor
      · rintro (h | h | h | h)
        exacts [by omega, by omega, Or.inl h, Or.inr h.2]
      · exact fun h => Or.inr (Or.inr (h.imp_right fun h => ⟨h1, h⟩))
    have e5 : gives d B g y ↔ B g y ∨ B g (y - 1) :=
      ⟨fun h => h.resolve_left h2, Or.inr⟩
    rw [e0, e4, e4, e5]
    have u1 := P.up g (y - 1)
    have u3 := P.side (g - 1) y
    have u4 := P.side (g - 1) (y - 1)
    rw [sub_add_cancel] at u1
    rw [Nat.sub_add_cancel h1] at u3 u4
    by_cases h1 : B g y <;> by_cases h2 : B g (y - 1) <;> by_cases h3 : B (g - 1) y <;>
      by_cases h4 : B (g - 1) (y - 1) <;> simp_all [ind]

/-- An edge of the tour that is not given is kept. -/
theorem rung (T : Tour s m d p c) (hd : 3 ≤ d) {g : ℕ} (hg : g + 1 < d) {y : ℤ} (h1 : ¬ B g y)
    (h2 : ¬ B g (y - 1)) : (graph s p \ across s p (squares d c (gives d B)) ⊔
      along s p (squares d c (takes d B))).Adj (pt s p g y) (pt s p (g + 1 : ℕ) y) := by
  refine Or.inl ⟨by push_cast; exact (graph_adj T hd).2 (Or.inl rfl), fun h' => ?_⟩
  push_cast at h'
  rcases (across_adj T P.gives_per hd).1 h' with ⟨h3, -⟩ | ⟨-, h3⟩
  · rcases (squares_nat (by omega) y).1 h3 with h3 | h3 | h3
    exacts [by omega, h1 h3, h2 h3]
  · have := T.pt_ne hd (g - 1) y y (k := 2) (by omega) (by omega) (by omega)
    rw [show (g : ℤ) - 1 + 2 = g + 1 by ring] at this
    exact this h3

/-- An edge of `s` that is taken is there. -/
theorem post (T : Tour s m d p c) (hd : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m) {g : ℕ} (hg : g < d)
    {y : ℤ} (h : takes d B g y) : (graph s p \ across s p (squares d c (gives d B)) ⊔
      along s p (squares d c (takes d B))).Adj (pt s p g y) (pt s p g (y + 1)) :=
  Or.inr ((along_adj T (P.takes_per hm) (by omega) (by omega)).2
    (Or.inl ⟨(squares_nat hg y).2 h, rfl⟩))

/-- A bundle with one gap given away is one tour, if its rows are joined. -/
theorem connected_of_rows (T : Tour s m d p c) (hd : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (rows : ∀ {α : Type v} {β : ℕ → ℤ → α}, (∀ g y y', (m : ℤ) ∣ y - y' → β g y = β g y') →
      (∀ g < d - 1, ∀ y, ¬ B g y → ¬ B g (y - 1) → β g y = β (g + 1) y) →
      (∀ g < d - 1, ∀ y, B g y → β g y = β g (y + 1) ∧ β (g + 1) y = β (g + 1) (y + 1)) →
      (∀ y : ℤ, y % 2 = 1 → β 0 y = β 0 (y + 1)) →
      (∀ y : ℤ, y % 2 = 0 → β (d - 1) y = β (d - 1) (y + 1)) →
      ∀ g ≤ d - 1, ∀ y, β g y = β 0 0) :
    (graph s p \ across s p (squares d c (gives d B)) ⊔
      along s p (squares d c (takes d B))).Connected := by
  set G := graph s p \ across s p (squares d c (gives d B)) ⊔ along s p (squares d c (takes d B))
  have post : ∀ g < d, ∀ y, takes d B g y →
      G.connectedComponentMk (pt s p g y) = G.connectedComponentMk (pt s p g (y + 1)) :=
    fun g hg y h => ConnectedComponent.sound (P.post T hd hm h4 hg h).reachable
  have key := rows (β := fun g y => G.connectedComponentMk (pt s p g y))
    (fun g y y' h' => by simp only [T.pt_eq.2 h'])
    (fun g hg y h1 h2 => ConnectedComponent.sound (P.rung T hd (by omega) h1 h2).reachable)
    (fun g hg y h => ⟨post g (by omega) y (Or.inr (Or.inr (Or.inl h))),
      post (g + 1) (by omega) y (Or.inr (Or.inr (Or.inr ⟨by omega, by simpa using h⟩)))⟩)
    (fun y h => post 0 (by omega) y (Or.inl ⟨rfl, h⟩))
    (fun y h => post (d - 1) (by omega) y (Or.inr (Or.inl ⟨by omega, h⟩)))
  refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj x
  obtain ⟨i', z', rfl⟩ := T.surj y
  have low : ∀ i : ℤ, (i % d).toNat ≤ d - 1 := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((key _ (low i) _).trans (key _ (low i') _).symm)

end Exchanges

/-- **A bundle with one gap given away is one tour.** -/
theorem Singles.connected {B : ℕ → ℤ → Prop} {st : ℕ → Option ℕ} (P : Singles m d B st)
    (T : Tour s m d p c) (hd : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m) :
    (graph s p \ across s p (squares d c (gives d B)) ⊔
      along s p (squares d c (takes d B))).Connected :=
  P.connected_of_rows T hd hm h4 fun per straight turn left right =>
    zigzag_rows hm h4 per P.st0 P.std P.tr straight turn left right

/-- No single exchange. -/
theorem singles_none : Singles m d (fun _ _ => False) fun _ => none where
  per _ _ _ _ h := h
  supp _ _ h := h.elim
  up _ _ h := h.elim
  side _ _ h := h.elim
  last _ h := h.elim
  st0 := rfl
  std := rfl
  tr _ _ := Trans.idle _ fun _ h => h

/-- The height of the exchange in the gap `g`. -/
def rZ (X g : ℕ) : ℤ := if g < X then (if g % 2 = 1 then 0 else 1) else if g % 2 = 0 then 0 else 1

/-- The state before the gap `g`. -/
def stZ (X g : ℕ) : Option ℕ :=
  if g ≤ X ∧ g % 2 = 0 ∧ 1 ≤ g ∨ X < g ∧ g % 2 = 1 then some 0 else none

/-- The single exchanges in every gap from 1 to `d - 2` but `X`. -/
def around (m d X g : ℕ) (y : ℤ) : Prop := (1 ≤ g ∧ g + 1 < d ∧ g ≠ X) ∧ (m : ℤ) ∣ y - rZ X g

theorem singles_around {X : ℕ} (hd : d % 2 = 1) (hd3 : 3 ≤ d) (h4 : 4 ≤ m) (X1 : 1 ≤ X)
    (Xd : X + 1 < d) (hm : m % 2 = 0) : Singles m d (around m d X) (stZ X) where
  per g y y' h h' := ⟨h'.1, by convert Int.dvd_sub h'.2 h using 1; ring⟩
  supp g y h := ⟨h.1.1, h.1.2.1⟩
  up g y h h' := by
    have := small (Int.dvd_sub h'.2 h.2) (by omega) (by omega); omega
  side g y h h' := by
    have h1 := Int.dvd_sub h'.2 h.2
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := h
    obtain ⟨⟨b1, b2, b3⟩, -⟩ := h'
    unfold rZ at h1
    have := small h1 (by split_ifs <;> omega) (by split_ifs <;> omega)
    split_ifs at this <;> omega
  last y h := by
    obtain ⟨⟨a1, a2, a3⟩, h⟩ := h
    have h1 := (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hm)).trans h
    rw [rZ, ite_eq_right (by omega), ite_eq_right (by omega)] at h1
    push_cast at h1
    omega
  st0 := ite_eq_right (by omega)
  std := ite_eq_right (by omega)
  tr g hg := by
    by_cases hU : 1 ≤ g ∧ g + 1 < d ∧ g ≠ X
    · by_cases h1 : g < X ∧ g % 2 = 1 ∨ X < g ∧ g % 2 = 0
      · rw [show stZ X g = none from ite_eq_right (by omega),
          show stZ X (g + 1) = some 0 from ite_eq_left (by omega)]
        refine Trans.first 0 (by omega) fun y => ?_
        have : rZ X g = 0 := by unfold rZ; split_ifs <;> omega
        simp [around, hU, this]
      · rw [show stZ X g = some 0 from ite_eq_left (by omega),
          show stZ X (g + 1) = none from ite_eq_right (by omega)]
        refine Trans.second 0 (by omega) fun y => ?_
        have : rZ X g = 1 := by unfold rZ; split_ifs <;> omega
        simp [around, hU, this]
    · have h3 : stZ X (g + 1) = stZ X g := by
        by_cases h1 : g ≤ X ∧ g % 2 = 0 ∧ 1 ≤ g ∨ X < g ∧ g % 2 = 1
        · exact (ite_eq_left (by omega)).trans (ite_eq_left h1).symm
        · exact (ite_eq_right (by omega)).trans (ite_eq_right h1).symm
      rw [h3]
      exact Trans.idle _ fun y h => hU h.1

/-! ### Joining -/

section join

variable {q : ℤ → A} {c' : ℤ}

/-- An edge of `s` that is taken, read at its lower end. -/
theorem takes_of_adj (T : Tour s m d p c) {V : ℕ → ℤ → Prop}
    (pV : ∀ g y y', (m : ℤ) ∣ y - y' → V g y → V g y') (hd : 0 < d) (hm : 3 ≤ m) {v : A}
    (h : (along s p (squares d c V)).Adj v (v + s)) :
    ∃ g < d, ∃ y, v = pt s p g y ∧ V g y := by
  obtain ⟨i, y, rfl⟩ := T.surj v
  rw [pt_add, along_adj T pV hd hm] at h
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact ⟨_, by have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega, _,
      T.pt_mod hd i y, h⟩
  · have := pt_up_ne T hm i (y - 1) (k := 2) (by omega) (by omega) (by omega)
    rw [show y - 1 + 2 = y + 1 by ring] at this
    exact absurd h this

/-- Joining, for any exchanges `B` of the first tour, if the rows and the columns are joined. The
last edge of the second tour goes from the column 0 of the first to its column `X`. The first tour
gives `R₂` to the second for `P₂`. -/
theorem isHamiltonDecomposableInto_of_rows_columns_switch [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd3 : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {X : ℕ} {b : ℤ} (X1 : 1 ≤ X)
    (Xd : X + 1 < d) (q0 : ∀ y, pt s q (d - 1 : ℕ) y = pt s p (0 : ℕ) y)
    (qX : ∀ y, pt s q (0 : ℕ) y = pt s p X (y + b)) {B : ℕ → ℤ → Prop} (S : Exchanges m d B)
    {R₂ P₂ : SimpleGraph A}
    (l₂ : R₂ ≤ graph s p \ across s p (squares d c (gives d B)) ⊔
      along s p (squares d c (takes d B)))
    (l₂' : P₂ ≤ graph s q \ across s q (squares d c' (gives d fun _ _ => False)) ⊔
      along s q (squares d c' (takes d fun _ _ => False)))
    (H₂ : ∀ v, (R₂.neighborSet v).encard = (P₂.neighborSet v).encard)
    (rows : ((graph s p \ across s p (squares d c (gives d B)) ⊔
      along s p (squares d c (takes d B))) \ R₂ ⊔ P₂).Connected)
    (rows' : ((graph s q \ across s q (squares d c' (gives d fun _ _ => False)) ⊔
      along s q (squares d c' (takes d fun _ _ => False))) \ P₂ ⊔ R₂).Connected)
    (free : ∀ y, B X y ∨ B (X - 1) y → (y - b) % 2 = 0)
    (cols : ∀ {α : Type v} {ρ : ℕ → ℤ → α}, (∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y') →
      (∀ g < d, ∀ y, g + 1 < d → gives d B g y → ρ g y = ρ (g + 1) y) →
      (∀ g < d, ∀ y, ¬ takes d B g y → ¬ (g = 0 ∧ y % 2 = 0 ∨ g = X ∧ (y - b) % 2 = 1) →
        ρ g y = ρ g (y + 1)) →
      (∀ y, ρ (d - 1) y = ρ 0 (y + c)) → (∀ y, ρ 0 y = ρ X (y + (c' + b))) →
      ∀ g ≤ d - 1, ∀ y, ρ g y = ρ 0 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have hm3 : 3 ≤ m := by omega
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have S' : Singles m d (fun _ _ => False) fun _ => none := singles_none
  set R := across s p (squares d c (gives d B))
  set P := along s p (squares d c (takes d B))
  set R' := across s q (squares d c' (gives d fun _ _ => False))
  set P' := along s q (squares d c' (takes d fun _ _ => False))
  have col : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → pt s p g y = pt s p g' y' →
      g = g' ∧ (m : ℤ) ∣ y - y' := fun {g g' y y'} h1 h2 h3 => by
    have h4 := small (T.inj h3) (by omega) (by omega)
    obtain rfl : g = g' := by omega
    exact ⟨rfl, T.pt_eq.1 h3⟩
  -- the edges of `s` that each tour takes, seen in the first
  have own : ∀ g < d, ∀ y, P.Adj (pt s p g y) (pt s p g (y + 1)) →
      takes d B g y := by
    intro g hg y h
    rw [← pt_add] at h
    obtain ⟨g', hg', y', h1, h2⟩ := takes_of_adj T (S.takes_per hm) (by omega) hm3 h
    obtain ⟨rfl, h3⟩ := col hg hg' h1
    exact S.takes_per hm _ _ _ (by rw [← Int.dvd_neg]; convert h3 using 1; ring) h2
  have other : ∀ g < d, ∀ y, P'.Adj (pt s p g y) (pt s p g (y + 1)) →
      g = 0 ∧ y % 2 = 0 ∨ g = X ∧ (y - b) % 2 = 1 := by
    intro g hg y h
    rw [← pt_add] at h
    obtain ⟨g', hg', y', h1, h2⟩ := takes_of_adj T' (S'.takes_per hm) (by omega) hm3 h
    rcases h2 with ⟨rfl, h2⟩ | ⟨h3, h2⟩ | h2 | ⟨-, h2⟩
    · rw [qX] at h1
      obtain ⟨rfl, h3⟩ := col hg (by omega) h1
      have := h2m.trans h3
      exact Or.inr ⟨rfl, by omega⟩
    · obtain rfl : g' = d - 1 := by omega
      rw [q0] at h1
      obtain ⟨rfl, h3⟩ := col hg (by omega) h1
      have := h2m.trans h3
      exact Or.inl ⟨rfl, by omega⟩
    · exact h2.elim
    · exact h2.elim
  have lP : P ≤ circulantGraph {s} := along_le T hm3
  have lP' : P' ≤ circulantGraph {s} := along_le T' hm3
  have meet : ∀ v, P.Adj v (v + s) → ¬ P'.Adj v (v + s) := by
    intro v h1 h2
    obtain ⟨i, y, rfl⟩ := T.surj v
    rw [T.pt_mod (by omega) i y, pt_add] at h1 h2
    have hg : (i % d).toNat < d := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
    generalize (i % d).toNat = g at *
    generalize y + i / d * c = z at *
    have h1 := own g hg z h1
    rcases other g hg z h2 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩ | h1 | ⟨h1, -⟩
      exacts [by omega, by omega, by have := S.supp _ _ h1; omega, by omega]
    · rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | ⟨-, h1⟩
      · omega
      · omega
      · have := free z (Or.inl h1); omega
      · have := free z (Or.inr h1); omega
  have D' : Disjoint P P' := by
    rw [disjoint_left]
    intro v v' h1 h2
    rcases (step_adj (T.step_ne hm3)).1 (lP h1) with rfl | rfl
    · exact meet v h1 h2
    · refine meet (v - s) ?_ ?_ <;> rw [sub_add_cancel]
      exacts [h1.symm, h2.symm]
  refine isHamiltonDecomposableInto_of_exchanges_switch T T' hd3 hm3 (R := R) (P := P) (R' := R')
    (P' := P') across_le lP across_le lP'
    (encard_across T S.gives_per (S.takes_per hm) hd3 hm3 (S.deg hd3))
    (encard_across T' S'.gives_per (S'.takes_per hm) hd3 hm3 (S'.deg hd3)) D hG D'
    l₂ l₂' H₂ rows rows' ?_
  -- the columns
  set K := (circulantGraph {s} \ P ⊔ R) \ P' ⊔ R'
  let ρ : ℕ → ℤ → K.ConnectedComponent := fun g y => K.connectedComponentMk (pt s p g y)
  have rung : ∀ g < d, ∀ y, gives d B g y →
      ρ g y = K.connectedComponentMk (pt s p (g + 1) y) := by
    intro g hg y h
    have h1 : R.Adj (pt s p g y) (pt s p (g + 1) y) :=
      (across_adj T S.gives_per hd3).2 (Or.inl ⟨(squares_nat hg y).2 h, rfl⟩)
    exact ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inr h1, fun h' =>
      disjoint_left.1 (disjoint_step T hd3 hm3) _ _ (across_le h1) (lP' h')⟩))
  have vert : ∀ g < d, ∀ y, ¬ takes d B g y →
      ¬ (g = 0 ∧ y % 2 = 0 ∨ g = X ∧ (y - b) % 2 = 1) → ρ g y = ρ g (y + 1) := by
    intro g hg y h1 h2
    refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inl ⟨?_, fun h' =>
      h1 (own g hg y h')⟩, fun h' => h2 (other g hg y h')⟩))
    rw [step_adj (T.step_ne hm3), pt_add]
    exact Or.inl rfl
  have final := cols (ρ := ρ) (fun g y y' h' => by simp only [ρ]; rw [T.pt_eq.2 h'])
    (fun g hg y _ h => by simpa [ρ] using rung g hg y h) vert
    (fun y => by
      rw [show ρ (d - 1) y = _ from rung (d - 1) (by omega) y (Or.inl (by omega))]
      have := T.pt_shift 1 0 y
      rw [zero_add, one_mul, one_mul] at this
      rw [show ((d - 1 : ℕ) : ℤ) + 1 = d by omega, this]; rfl)
    (fun y => by
      have h1 : R'.Adj (pt s q (d - 1 : ℕ) y) (pt s q ((d - 1 : ℕ) + 1) y) :=
        (across_adj T' S'.gives_per hd3).2
          (Or.inl ⟨(squares_nat (by omega) y).2 (Or.inl (by omega)), rfl⟩)
      have h2 : K.connectedComponentMk (pt s q (d - 1 : ℕ) y) =
          K.connectedComponentMk (pt s q ((d - 1 : ℕ) + 1) y) :=
        ConnectedComponent.sound (Adj.reachable (Or.inr h1))
      have := T'.pt_shift 1 0 y
      rw [zero_add, one_mul, one_mul] at this
      have h3 := qX (y + c')
      push_cast at h3
      rw [q0, show ((d - 1 : ℕ) : ℤ) + 1 = d by omega, this, h3, add_assoc] at h2
      exact h2)
  refine (connected_iff _).2 ⟨fun v v' => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj v
  obtain ⟨i', z', rfl⟩ := T.surj v'
  have low : ∀ i : ℤ, (i % d).toNat ≤ d - 1 := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((final _ (low i) _).trans (final _ (low i') _).symm)

/-- Joining, for any exchanges `B` of the first tour, if the rows and the columns are joined. The
last edge of the second tour goes from the column 0 of the first to its column `X`. -/
theorem isHamiltonDecomposableInto_of_rows_columns [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd3 : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {X : ℕ} {b : ℤ} (X1 : 1 ≤ X)
    (Xd : X + 1 < d) (q0 : ∀ y, pt s q (d - 1 : ℕ) y = pt s p (0 : ℕ) y)
    (qX : ∀ y, pt s q (0 : ℕ) y = pt s p X (y + b)) {B : ℕ → ℤ → Prop} (S : Exchanges m d B)
    (rows : (graph s p \ across s p (squares d c (gives d B)) ⊔
      along s p (squares d c (takes d B))).Connected)
    (free : ∀ y, B X y ∨ B (X - 1) y → (y - b) % 2 = 0)
    (cols : ∀ {α : Type v} {ρ : ℕ → ℤ → α}, (∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y') →
      (∀ g < d, ∀ y, g + 1 < d → gives d B g y → ρ g y = ρ (g + 1) y) →
      (∀ g < d, ∀ y, ¬ takes d B g y → ¬ (g = 0 ∧ y % 2 = 0 ∨ g = X ∧ (y - b) % 2 = 1) →
        ρ g y = ρ g (y + 1)) →
      (∀ y, ρ (d - 1) y = ρ 0 (y + c)) → (∀ y, ρ 0 y = ρ X (y + (c' + b))) →
      ∀ g ≤ d - 1, ∀ y, ρ g y = ρ 0 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  refine isHamiltonDecomposableInto_of_rows_columns_switch T T' hd3 hm h4 D hG X1 Xd q0 qX S
    (R₂ := ⊥) (P₂ := ⊥) bot_le bot_le (fun _ => rfl) ?_ ?_ free cols
  · rwa [sdiff_bot, sup_bot_eq]
  · rw [sdiff_bot, sup_bot_eq]; exact singles_none.connected T' hd3 hm h4

/-- **Joining, the first tour well read.** The last edge of the second tour goes from the column 0
of the first to its column `X`. -/
theorem isHamiltonDecomposableInto_of_aligned [Finite A] (T : Tour s m d p c) (T' : Tour s m d q c')
    (hd : d % 2 = 1) (hd3 : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) {X : ℕ} {b : ℤ} (X1 : 1 ≤ X)
    (Xd : X + 1 < d) (q0 : ∀ y, pt s q (d - 1 : ℕ) y = pt s p (0 : ℕ) y)
    (qX : ∀ y, pt s q (0 : ℕ) y = pt s p X (y + b)) (par : X = 1 ∨ (X + b) % 2 = 0)
    (hc : c % 2 = 0) (hc' : c' % 2 = 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have h2m : (2 : ℤ) ∣ m := by exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have S := singles_around (m := m) hd hd3 h4 X1 Xd hm
  refine isHamiltonDecomposableInto_of_rows_columns T T' hd3 hm h4 D hG X1 Xd q0 qX S.toExchanges
    (S.connected T hd3 hm h4) (fun y h => ?_) fun {α ρ} per rung vert zN zX => ?_
  · rcases h with h | ⟨⟨a1, a2, a3⟩, h1⟩
    · exact absurd rfl h.1.2.2
    · have h1 := h2m.trans h1
      unfold rZ at h1
      split_ifs at h1 <;> omega
  exact zigzag_columns (ρ := ρ) (m := m) (N := d - 1) (X := X) (r := rZ X) (c := c)
    (w := c' + b) (by omega) X1 (by omega) per
    (fun g h1 h2 h3 => by
      have h : around m d X g (rZ X g) := ⟨⟨h1, by omega, h3⟩, by simp⟩
      exact ⟨rung g (by omega) _ (by omega) (Or.inr (Or.inl h)),
        rung g (by omega) (rZ X g + 1) (by omega) (Or.inr (Or.inr (by simpa using h)))⟩)
    (fun g h1 h2 h3 y h5 h6 => vert g (by omega) y (by
      rintro (⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩)
      exacts [by omega, by omega, h5 h.2, h6 (by have := h.1; omega)
        (by have := h.1; omega) h.2]) (by omega)) zN zX
    (fun y h1 h2 => vert (d - 1) (by omega) y (by
      rintro (⟨h, -⟩ | ⟨-, h⟩ | h | ⟨-, h⟩)
      exacts [by omega, by omega, by have := h.1; omega,
        h2 (by have := h.1; omega) h.2]) (by omega))
    (fun y h1 h2 => vert X (by omega) y (by
      rintro (⟨h, -⟩ | ⟨h, -⟩ | h | ⟨-, h⟩)
      exacts [by omega, by omega, h.1.2.2 rfl, h2 (by have := h.1; omega) h.2]) (by omega))

/-- **Two bundles with even shifts.** The step `s` has even order `m`, there is an odd number
`d ≥ 3` of classes, and each tour comes back an even number of steps `s` away. The two bundles and
the step `s` split into three Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_even_shifts [Finite A] (T : Tour s m d p c)
    (T' : Tour s m d q c') (hd : d % 2 = 1) (hd3 : 3 ≤ d) (hm : m % 2 = 0) (h4 : 4 ≤ m)
    (hc : c % 2 = 0) (hc' : c' % 2 = 0) (D : Disjoint (graph s p) (graph s q)) {G : SimpleGraph A}
    (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  -- the first tour, read from the last place of the second, in the direction `ε`
  obtain ⟨i, η, h1⟩ := T.surj (q (d - 1 : ℕ))
  obtain ⟨j, θ, h2⟩ := T.surj (q 0)
  have go : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∀ (X : ℕ) (n : ℤ), 1 ≤ X → X + 1 < d →
      ε * (j - i) = X + n * d → (X = 1 ∨ (X + (θ - η)) % 2 = 0) →
      PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
    intro ε hε X n X1 Xd hX par
    obtain ⟨T₁, G₁⟩ := T.read hε i η
    have ε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    have ec : (ε * c) % 2 = 0 := by rcases hε with rfl | rfl <;> omega
    have enc : (n * (ε * c)) % 2 = 0 := by rw [Int.mul_emod, ec]; simp
    refine isHamiltonDecomposableInto_of_aligned T₁ T' hd hd3 hm h4 (by rw [G₁]; exact D)
      (by rw [G₁]; exact hG) (X := X) (b := θ - η + n * (ε * c)) X1 Xd (fun y => ?_) (fun y => ?_)
      (by omega) ec hc'
    · rw [pt, h1]; simp only [pt, Nat.cast_zero, mul_zero, zero_add]
    · have e : j = ε * X + i + (ε * n) * d := by linear_combination ε * hX - (j - i) * ε2
      rw [e, T.pt_shift] at h2
      rw [pt, Nat.cast_zero, h2]
      simp only [pt]; module
  have ne : ¬ (d : ℤ) ∣ j - i := by
    intro h
    obtain ⟨n, hn⟩ := h
    have h3 : pt s q (d - 1 : ℕ) (θ + n * c - η) = pt s q 0 0 := by
      rw [show j = i + n * d by linarith, T.pt_shift] at h2
      rw [pt, h1, show pt s q 0 0 = q 0 by simp [pt], h2]; simp only [pt]; module
    have := small (T'.inj h3) (by omega) (by omega)
    omega
  have r0 := Int.emod_nonneg (j - i) (show (d : ℤ) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos (j - i) (show (0 : ℤ) < d by omega)
  have r2 : (j - i) % d ≠ 0 := fun h => ne (Int.dvd_of_emod_eq_zero h)
  have r3 := Int.emod_add_mul_ediv (j - i) d
  set x := (j - i) % (d : ℤ)
  set n := (j - i) / (d : ℤ)
  by_cases h : x + 1 < d ∧ (x = 1 ∨ (x + (θ - η)) % 2 = 0)
  · exact go 1 (Or.inl rfl) x.toNat n (by omega) (by omega)
      (by rw [Int.toNat_of_nonneg r0]; linarith) (by omega)
  · exact go (-1) (Or.inr rfl) (d - x).toNat (-n - 1) (by omega) (by omega)
      (by rw [Int.toNat_of_nonneg (by omega)]; linarith) (by omega)

end join

end LiftedTours
