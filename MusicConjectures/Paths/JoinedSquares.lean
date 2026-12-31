module

public import MusicConjectures.Paths.DoubledRows
public import MusicConjectures.Paths.TwoNeighbours

/-!
# Circles of steps joined by squares

Four steps `s`, `a`, `b` and `c`, where `b - c` is a multiple of `s`. Two elements are in one
*class* if they differ by a multiple of `s`. The edges along `a`, `b` and `c` make circles of
classes. A square with two edges along `b` and two along `a` exchanges its edges between two
colours, so that each class keeps two edges of each colour, while two circles of `b` become one.

* `LiftedTours.isHamiltonDecomposableInto_of_edge_colours`: three colours of the edges along `a`,
  `b` and `c`, with two edges of each colour at each element, where each colour joins all classes,
  give four Hamilton cycles.
* **`LiftedTours.isHamiltonDecomposableInto_of_joined_squares`**: the same for a set `P` of squares
  along `b` and a set `Q` along `c`, given by their first corners, if no two of them have a common
  edge and each of the three colours joins all classes.

`OneColumn.lean` and `DoubledSheet.lean` use this. The exchange of edges between two colours along a
square is a standard way to join cycles; see J.-C. Bermond, O. Favaron and M. Maheo, *Hamiltonian
decomposition of Cayley graphs of degree 4*, J. Combin. Theory Ser. B 46 (1989) 142–153.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s a b c : A}

/-- What does not change along `s` depends on the class only. -/
theorem eq_of_cls_eq {β : Type*} {f : A → β} (h : ∀ x, f (x + s) = f x) {x y : A}
    (e : cls s x = cls s y) : f x = f y := by
  obtain ⟨k, rfl⟩ := cls_eq.1 e
  induction k with
  | zero => simp
  | succ n ih => rw [ih (cls_eq.2 ⟨n, rfl⟩), add_smul, one_smul, ← add_assoc, h]
  | pred n ih =>
    rw [ih (cls_eq.2 ⟨-n, rfl⟩), ← h (x + (-(n : ℤ) - 1) • s)]
    congr 1; module

/-- The rows and columns see all of a relation that contains the classes modulo `s`. -/
theorem exists_points {g q : ℕ} {row : A → ℕ} {col : A → ZMod q} (row_lt : ∀ x, row x < g)
    (sep : ∀ x y, row x = row y → col x = col y → cls s x = cls s y)
    (place : ∀ j < g, ∀ K, ∃ x, row x = j ∧ col x = K) {E : A → A → Prop} (eq : Equivalence E)
    (hE : ∀ x y, cls s x = cls s y → E x y) : ∃ R : ℕ × ZMod q → ℕ × ZMod q → Prop,
      Equivalence R ∧ (∀ j < g, ∀ K, ∃ x, row x = j ∧ col x = K) ∧
      (∀ x y, E x y ↔ R (row x, col x) (row y, col y)) := by
  have ex : ∀ u : ℕ × ZMod q, ∃ x, u.1 < g → row x = u.1 ∧ col x = u.2 := fun u => by
    by_cases h : u.1 < g
    · obtain ⟨x, hx⟩ := place _ h u.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose pt hpt using ex
  have near : ∀ x, E x (pt (row x, col x)) := fun x => by
    obtain ⟨h1, h2⟩ := hpt (row x, col x) (row_lt x)
    exact hE _ _ (sep _ _ h1.symm h2.symm)
  exact ⟨fun u v => E (pt u) (pt v), ⟨fun _ => eq.refl _, eq.symm, eq.trans⟩, place, fun x y =>
    ⟨fun h => eq.trans (eq.symm (near x)) (eq.trans h (near y)),
      fun h => eq.trans (near x) (eq.trans h (eq.symm (near y)))⟩⟩

/-- The edges of the colour `r`, where the edges of each step have a colour at their start. -/
def colourGraph (a b c : A) (ka kb kc : A → Fin 3) (r : Fin 3) : SimpleGraph A :=
  fromRel fun v w => w = v + a ∧ ka v = r ∨ w = v + b ∧ kb v = r ∨ w = v + c ∧ kc v = r

theorem colourGraph_adj {ka kb kc : A → Fin 3} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) {r : Fin 3}
    {v w : A} : (colourGraph a b c ka kb kc r).Adj v w ↔
      (w = v + a ∧ ka v = r ∨ w = v + b ∧ kb v = r ∨ w = v + c ∧ kc v = r) ∨
        (v = w + a ∧ ka w = r ∨ v = w + b ∧ kb w = r ∨ v = w + c ∧ kc w = r) := by
  rw [colourGraph, fromRel_adj, and_iff_right_iff_imp]
  rintro h rfl
  simp only [left_eq_add, a0, b0, c0, false_and, or_self] at h

/-- **Three colours for three steps**, `b` and `c` in one class modulo `s`. If each colour has two
edges at each element, to two classes, and joins all classes, the graph splits into four Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_of_edge_colours [Finite A] (order : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (a2 : a + a ∉ AddSubgroup.zmultiples s)
    (b2 : b + b ∉ AddSubgroup.zmultiples s) (ab : a - b ∉ AddSubgroup.zmultiples s)
    (ab' : a + b ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    {ka kb kc : A → Fin 3} (as : ∀ x, ka (x + s) = ka x) (bs : ∀ x, kb (x + s) = kb x)
    (cs : ∀ x, kc (x + s) = kc x)
    (two : ∀ r x, ∃ y z, cls s y ≠ cls s z ∧ ∀ w,
      (colourGraph a b c ka kb kc r).Adj x w ↔ w = y ∨ w = z)
    (one : ∀ r, ∀ R : A → A → Prop, Equivalence R → (∀ x y, cls s x = cls s y → R x y) →
      (∀ x, ka x = r → R x (x + a)) → (∀ x, kb x = r → R x (x + b)) →
      (∀ x, kc x = r → R x (x + c)) → ∀ x y, R x y) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  have h7 := index.le
  have z0 := zero_mem (AddSubgroup.zmultiples s)
  have ac : a - c ∉ AddSubgroup.zmultiples s := fun h => ab (by
    have := sub_mem h bc
    rwa [show a - c - (b - c) = a - b by abel] at this)
  have ac' : a + c ∉ AddSubgroup.zmultiples s := fun h => ab' (by
    have := add_mem h bc
    rwa [show a + c + (b - c) = a + b by abel] at this)
  have b2c : b + c ∉ AddSubgroup.zmultiples s := fun h => b2 (by
    have := add_mem h bc
    rwa [show b + c + (b - c) = b + b by abel] at this)
  have c2 : c + c ∉ AddSubgroup.zmultiples s := fun h => b2c (by
    have := add_mem h bc
    rwa [show c + c + (b - c) = b + c by abel] at this)
  have a1 : a ∉ AddSubgroup.zmultiples s := fun h => a2 (add_mem h h)
  have b1 : b ∉ AddSubgroup.zmultiples s := fun h => b2 (add_mem h h)
  have c1 : c ∉ AddSubgroup.zmultiples s := fun h => c2 (add_mem h h)
  have nz : ∀ {x : A}, x ∉ AddSubgroup.zmultiples s → x ≠ 0 := fun h e => h (e ▸ z0)
  have clt : ∀ (x : A) {t : A}, t ∉ AddSubgroup.zmultiples s → cls s x ≠ cls s (x + t) :=
    fun x t ht h => ht (by
      obtain ⟨k, hk⟩ := cls_eq.1 h
      rw [add_right_cancel_iff.1 (by rw [add_comm t, hk, add_comm] : t + x = k • s + x)]
      exact AddSubgroup.zsmul_mem_zmultiples s k)
  have adj := fun r v w => colourGraph_adj (ka := ka) (kb := kb) (kc := kc) (nz a1) (nz b1) (nz c1)
    (r := r) (v := v) (w := w)
  choose p k T G using fun r => exists_tour_of_two_neighbours (s := s)
    (X := colourGraph a b c ka kb kc r) (fun x y h => by
      rw [adj] at h ⊢
      simp only [add_right_comm _ s, add_left_inj, as, bs, cs]
      exact h) (two r) (fun x y h => by
      rcases (adj r x y).1 h with (h | h | h) | (h | h | h) <;> rw [h.1]
      exacts [clt x a1, clt x b1, clt x c1, (clt y a1).symm, (clt y b1).symm, (clt y c1).symm])
      (by omega) fun R eq h h' => one r R eq h
        (fun x hx => h' _ _ ((adj r _ _).2 (Or.inl (Or.inl ⟨rfl, hx⟩))))
        (fun x hx => h' _ _ ((adj r _ _).2 (Or.inl (Or.inr (Or.inl ⟨rfl, hx⟩)))))
        (fun x hx => h' _ _ ((adj r _ _).2 (Or.inl (Or.inr (Or.inr ⟨rfl, hx⟩)))))
  refine isHamiltonDecomposableInto_of_shared_bundles order index a2 b2 ab ab' bc ne T
    (fun r r' h => ?_) fun v w => ?_
  · rw [disjoint_left]
    intro v w h1 h2
    rw [G, adj] at h1 h2
    have n1 := nz a2; have n2 := nz b2; have n3 := nz c2
    have n4 := nz ab; have n5 := nz ab'; have n6 := nz ac; have n7 := nz ac'; have n8 := nz b2c
    apply h
    rcases h1 with (⟨e, h1⟩ | ⟨e, h1⟩ | ⟨e, h1⟩) | (⟨e, h1⟩ | ⟨e, h1⟩ | ⟨e, h1⟩) <;>
      rcases h2 with (⟨f, h2⟩ | ⟨f, h2⟩ | ⟨f, h2⟩) | (⟨f, h2⟩ | ⟨f, h2⟩ | ⟨f, h2⟩) <;>
      first | exact h1.symm.trans h2 | (exfalso; grind)
  · simp only [G, adj]
    rw [circulantGraph_adj, circulantGraph_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_iff_eq_add']
    have s0 : s ≠ 0 := fun h => by rw [h, addOrderOf_zero] at order; omega
    have : ∀ {v t : A}, t ≠ 0 → v ≠ v + t := fun h e => h (left_eq_add.1 e)
    have na := nz a1; have nb := nz b1; have nc := nz c1
    constructor
    · rintro ⟨h, (h' | h' | h' | h') | (h' | h' | h' | h')⟩
      exacts [Or.inr ⟨h, Or.inl h'⟩, Or.inl ⟨_, Or.inr (Or.inl ⟨h', rfl⟩)⟩,
        Or.inl ⟨_, Or.inr (Or.inr (Or.inl ⟨h', rfl⟩))⟩,
        Or.inl ⟨_, Or.inr (Or.inr (Or.inr ⟨h', rfl⟩))⟩, Or.inr ⟨h, Or.inr h'⟩,
        Or.inl ⟨_, Or.inl (Or.inl ⟨h', rfl⟩)⟩, Or.inl ⟨_, Or.inl (Or.inr (Or.inl ⟨h', rfl⟩))⟩,
        Or.inl ⟨_, Or.inl (Or.inr (Or.inr ⟨h', rfl⟩))⟩]
    · rintro (⟨r, (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)⟩ | ⟨h, h'⟩)
      · exact ⟨h ▸ this na, by tauto⟩
      · exact ⟨h ▸ this nb, by tauto⟩
      · exact ⟨h ▸ this nc, by tauto⟩
      · exact ⟨h ▸ (this na).symm, by tauto⟩
      · exact ⟨h ▸ (this nb).symm, by tauto⟩
      · exact ⟨h ▸ (this nc).symm, by tauto⟩
      · exact ⟨h, by tauto⟩

/-- The colours of the six edges at a place, `x + a`, `x - a`, `x + b`, `x - b`, `x + c`, `x - c`,
from the corners there: `p` for the first stack of squares and `r` for the second, at `x`, `x - b`,
`x - a` and `x - b - a`. -/
def edgeColours (p₁ p₂ p₃ p₄ r₁ r₂ r₃ r₄ : Bool) : Fin 6 → Fin 3 :=
  ![bif p₁ || p₂ then 0 else bif r₁ || r₂ then 1 else 2,
    bif p₃ || p₄ then 0 else bif r₃ || r₄ then 1 else 2,
    bif p₁ || p₃ then 2 else 0, bif p₂ || p₄ then 2 else 0,
    bif r₁ || r₃ then 2 else 1, bif r₂ || r₄ then 2 else 1]

/-- The class of the other end of each of the six edges. -/
def edgeClass : Fin 6 → Fin 4 := ![0, 1, 2, 3, 2, 3]

/-- Each colour is used twice, towards two different classes. -/
def UsedTwice (K : Fin 6 → Fin 3) : Prop :=
  ∀ r, ∃ y z, edgeClass y ≠ edgeClass z ∧ ∀ t, K t = r ↔ t = y ∨ t = z

instance (K : Fin 6 → Fin 3) : Decidable (UsedTwice K) := by unfold UsedTwice; infer_instance

/-- Each colour is used twice at a place, towards two different classes. -/
theorem edgeColours_two : ∀ p₁ p₂ : Bool, (p₁ → ¬ p₂) → ∀ r₁ : Bool, (p₁ → ¬ r₁) → (r₁ → ¬ p₂) →
    ∀ r₂ : Bool, (p₁ → ¬ r₂) → (p₂ → ¬ r₂) → (r₁ → ¬ r₂) → ∀ p₃ : Bool, (p₁ → ¬ p₃) → (r₁ → ¬ p₃) →
    ∀ p₄ : Bool, (p₃ → ¬ p₄) → (p₂ → ¬ p₄) → (r₂ → ¬ p₄) →
    ∀ r₃ : Bool, (p₃ → ¬ r₃) → (r₃ → ¬ p₄) → (p₁ → ¬ r₃) → (r₁ → ¬ r₃) →
    ∀ r₄ : Bool, (p₃ → ¬ r₄) → (p₄ → ¬ r₄) → (r₃ → ¬ r₄) → (p₂ → ¬ r₄) → (r₂ → ¬ r₄) →
    UsedTwice (edgeColours p₁ p₂ p₃ p₄ r₁ r₂ r₃ r₄) := by
  intro p₁ p₂ h₁ r₁ h₂ h₃ r₂ h₄ h₅ h₆ p₃ h₇ h₈ p₄ h₉ h₁₀ h₁₁ r₃ h₁₂ h₁₃ h₁₄ h₁₅ r₄
  revert h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  cases p₁ <;> cases p₂ <;> cases r₁ <;> cases r₂ <;> cases p₃ <;> cases p₄ <;> cases r₃ <;>
    cases r₄ <;> simp only [Bool.false_eq_true, false_imp_iff, true_imp_iff, not_true_eq_false,
      not_false_eq_true, imp_true_iff, imp_false] <;> decide

open Classical in
/-- **Four cycles from squares.** `b - c` is a multiple of `s`. `P` marks the first corners `x` of
squares `x`, `x + b`, `x + a`, `x + a + b`, where the circles of `b` exchange edges with those of
`a`, and `Q` those where the circles of `c` do. No two squares have an edge in common. If the
circles of `b`, those of `c` and those of `a` are each joined after the exchanges, there are four
Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_joined_squares [Finite A] (order : 3 ≤ addOrderOf s)
    (index : EnoughClasses (addOrderOf s) (AddSubgroup.zmultiples s).index)
    (a2 : a + a ∉ AddSubgroup.zmultiples s)
    (b2 : b + b ∉ AddSubgroup.zmultiples s) (ab : a - b ∉ AddSubgroup.zmultiples s)
    (ab' : a + b ∉ AddSubgroup.zmultiples s) (bc : b - c ∈ AddSubgroup.zmultiples s) (ne : b ≠ c)
    {P Q : A → Prop} (Pcls : ∀ x y, cls s x = cls s y → (P x ↔ P y))
    (Qcls : ∀ x y, cls s x = cls s y → (Q x ↔ Q y))
    (pb : ∀ x, P x → ¬ P (x - b)) (pa : ∀ x, P x → ¬ P (x - a))
    (qb : ∀ x, Q x → ¬ Q (x - b)) (qa : ∀ x, Q x → ¬ Q (x - a))
    (o1 : ∀ x, P x → ¬ Q x) (o2 : ∀ x, P x → ¬ Q (x - b)) (o3 : ∀ x, Q x → ¬ P (x - b))
    (o4 : ∀ x, P x → ¬ Q (x - a)) (o5 : ∀ x, Q x → ¬ P (x - a))
    (one : ∀ E : A → A → Prop, Equivalence E → (∀ x y, cls s x = cls s y → E x y) →
      (∀ x, ¬ P x → ¬ P (x - a) → E x (x + b)) → (∀ x, P x ∨ P (x - b) → E x (x + a)) →
      ∀ x y, E x y)
    (two : ∀ E : A → A → Prop, Equivalence E → (∀ x y, cls s x = cls s y → E x y) →
      (∀ x, ¬ Q x → ¬ Q (x - a) → E x (x + c)) → (∀ x, Q x ∨ Q (x - b) → E x (x + a)) →
      ∀ x y, E x y)
    (three : ∀ E : A → A → Prop, Equivalence E → (∀ x y, cls s x = cls s y → E x y) →
      (∀ x, ¬ P x → ¬ P (x - b) → ¬ Q x → ¬ Q (x - b) → E x (x + a)) →
      (∀ x, P x ∨ P (x - a) → E x (x + b)) → (∀ x, Q x ∨ Q (x - a) → E x (x + c)) →
      ∀ x y, E x y) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {s, a, b, c}) 4 := by
  have cb : ∀ x, cls s (x + c) = cls s (x + b) := fun x => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 bc
    exact cls_eq.2 ⟨k, by rw [hk]; abel⟩
  have cb' : ∀ x, cls s (x - c) = cls s (x - b) := fun x => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 bc
    exact cls_eq.2 ⟨-k, by rw [neg_smul, hk]; abel⟩
  have s1 : ∀ x, cls s (x + s) = cls s x := fun x =>
    cls_eq.2 ⟨-1, by rw [neg_smul, one_smul]; abel⟩
  have Ps : ∀ x, P (x + s) ↔ P x := fun x => Pcls _ _ (s1 x)
  have Qs : ∀ x, Q (x + s) ↔ Q x := fun x => Qcls _ _ (s1 x)
  have ab1 : ∀ x : A, x - a - b = x - b - a := fun x => sub_right_comm _ _ _
  have ac1 : ∀ x : A, x - c - a = x - a - c := fun x => sub_right_comm _ _ _
  have Qc : ∀ x, Q (x - c) ↔ Q (x - b) := fun x => Qcls _ _ (cb' x)
  have Qca : ∀ x, Q (x - c - a) ↔ Q (x - b - a) := fun x => by
    rw [ac1, ← ab1]; exact Qcls _ _ (cb' _)
  -- the colours of the three steps
  let ka : A → Fin 3 := fun x => if P x ∨ P (x - b) then 0 else
    if Q x ∨ Q (x - b) then 1 else 2
  let kb : A → Fin 3 := fun x => if P x ∨ P (x - a) then 2 else 0
  let kc : A → Fin 3 := fun x => if Q x ∨ Q (x - a) then 2 else 1
  have clt : ∀ (x : A) {t u : A}, t - u ∉ AddSubgroup.zmultiples s →
      cls s (x + t) ≠ cls s (x + u) := fun x t u ht h => ht (by
    obtain ⟨k, hk⟩ := cls_eq.1 h
    refine neg_mem_iff.1 ⟨k, ?_⟩
    simp only
    rw [← add_right_inj (x + t), ← hk]; abel)
  have nz : ∀ {x : A}, x ∉ AddSubgroup.zmultiples s → x ≠ 0 := fun h e => h (e ▸ zero_mem _)
  have n1 : ∀ x, cls s (x + a) ≠ cls s (x - a) := fun x => by
    rw [sub_eq_add_neg]; exact clt x (by rwa [sub_neg_eq_add])
  have n2 : ∀ x, cls s (x + b) ≠ cls s (x - b) := fun x => by
    rw [sub_eq_add_neg]; exact clt x (by rwa [sub_neg_eq_add])
  have n3 : ∀ x, cls s (x + a) ≠ cls s (x + b) := fun x => clt x ab
  have n4 : ∀ x, cls s (x + a) ≠ cls s (x - b) := fun x => by
    rw [sub_eq_add_neg]; exact clt x (by rwa [sub_neg_eq_add])
  have n5 : ∀ x, cls s (x - a) ≠ cls s (x + b) := fun x => by
    rw [sub_eq_add_neg]; exact clt x fun h => ab' (by
      have := neg_mem h
      rwa [show -(-a - b) = a + b by abel] at this)
  have n6 : ∀ x, cls s (x - a) ≠ cls s (x - b) := fun x => by
    rw [sub_eq_add_neg, sub_eq_add_neg]; exact clt x fun h => ab (by
      have := neg_mem h
      rwa [show -(-a - -b) = a - b by abel] at this)
  have a0 : a ≠ 0 := fun h => a2 (by rw [h, add_zero]; exact zero_mem _)
  have b0 : b ≠ 0 := fun h => b2 (by rw [h, add_zero]; exact zero_mem _)
  have c0 : c ≠ 0 := fun h => b2 (by
    rw [h, sub_zero] at bc; exact add_mem bc bc)
  have adj : ∀ r x w, (colourGraph a b c ka kb kc r).Adj x w ↔
      (w = x + a ∧ ka x = r ∨ w = x + b ∧ kb x = r ∨ w = x + c ∧ kc x = r) ∨
        (w = x - a ∧ ka (x - a) = r ∨ w = x - b ∧ kb (x - b) = r ∨
          w = x - c ∧ kc (x - c) = r) := fun r x w => by
    rw [colourGraph_adj a0 b0 c0]
    have e : ∀ {t : A} {k : A → Fin 3}, (x = w + t ∧ k w = r) ↔ (w = x - t ∧ k (x - t) = r) :=
      fun {t k} => ⟨fun ⟨h, h'⟩ => ⟨by rw [h, add_sub_cancel_right], by
        rwa [h, add_sub_cancel_right]⟩, fun ⟨h, h'⟩ => ⟨by rw [h, sub_add_cancel], by rwa [h]⟩⟩
    rw [e, e, e]
  refine isHamiltonDecomposableInto_of_edge_colours order index a2 b2 ab ab' bc ne (ka := ka)
    (kb := kb) (kc := kc) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun r x => ?_) fun r => ?_
  · simp only [ka, add_sub_right_comm, Ps, Qs]
  · simp only [kb, add_sub_right_comm, Ps]
  · simp only [kc, add_sub_right_comm, Qs]
  · -- two edges of each colour
    let K : Fin 6 → Fin 3 := edgeColours (P x) (P (x - b)) (P (x - a)) (P (x - b - a))
      (Q x) (Q (x - b)) (Q (x - a)) (Q (x - b - a))
    obtain ⟨y, z, hyz, h⟩ : ∃ y z, edgeClass y ≠ edgeClass z ∧ ∀ t, K t = r ↔ t = y ∨ t = z :=
      edgeColours_two _ _ (by simpa using pb x) _ (by simpa using o1 x) (by simpa using o3 x)
        _ (by simpa using o2 x) (by simpa using o1 (x - b)) (by simpa using qb x)
        _ (by simpa using pa x) (by simpa using o5 x)
        _ (by simpa [ab1] using pb (x - a)) (by simpa using pa (x - b)) (by simpa using o5 (x - b))
        _ (by simpa using o1 (x - a)) (by simpa [ab1] using o3 (x - a)) (by simpa using o4 x)
        (by simpa using qa x) _ (by simpa [ab1] using o2 (x - a)) (by simpa using o1 (x - b - a))
        (by simpa [ab1] using qb (x - a)) (by simpa using o4 (x - b)) (by simpa using qa (x - b)) r
    let X : Fin 6 → A := ![x + a, x - a, x + b, x - b, x + c, x - c]
    let C : Fin 4 → A ⧸ AddSubgroup.zmultiples s :=
      ![cls s (x + a), cls s (x - a), cls s (x + b), cls s (x - b)]
    have hC : ∀ t, cls s (X t) = C (edgeClass t) := by
      intro t
      fin_cases t
      exacts [rfl, rfl, rfl, rfl, cb x, cb' x]
    have inj : ∀ y z, y ≠ z → C y ≠ C z := by
      intro y z h
      fin_cases y <;> fin_cases z
      exacts [absurd rfl h, n1 x, n3 x, n4 x, (n1 x).symm, absurd rfl h, n5 x, n6 x,
        (n3 x).symm, (n5 x).symm, absurd rfl h, n2 x, (n4 x).symm, (n6 x).symm, (n2 x).symm,
        absurd rfl h]
    refine ⟨X y, X z, by rw [hC, hC]; exact inj _ _ hyz, fun w => ?_⟩
    have k0 : K 0 = ka x := by simp [K, edgeColours, ka, Bool.cond_eq_ite]
    have k1 : K 1 = ka (x - a) := by simp [K, edgeColours, ka, Bool.cond_eq_ite, ab1]
    have k2 : K 2 = kb x := by simp [K, edgeColours, kb, Bool.cond_eq_ite]
    have k3 : K 3 = kb (x - b) := by simp [K, edgeColours, kb, Bool.cond_eq_ite]
    have k4 : K 4 = kc x := by simp [K, edgeColours, kc, Bool.cond_eq_ite]
    have k5 : K 5 = kc (x - c) := by simp [K, edgeColours, kc, Bool.cond_eq_ite, Qc, Qca]
    have e : (colourGraph a b c ka kb kc r).Adj x w ↔ ∃ t, w = X t ∧ K t = r := by
      rw [adj, ← k0, ← k1, ← k2, ← k3, ← k4, ← k5]
      constructor
      · rintro ((h | h | h) | h | h | h)
        exacts [⟨0, h⟩, ⟨2, h⟩, ⟨4, h⟩, ⟨1, h⟩, ⟨3, h⟩, ⟨5, h⟩]
      · rintro ⟨t, h⟩
        fin_cases t
        exacts [.inl (.inl h), .inr (.inl h), .inl (.inr (.inl h)), .inr (.inr (.inl h)),
          .inl (.inr (.inr h)), .inr (.inr (.inr h))]
    rw [e]
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact ((h t).1 ht).imp (congrArg X) (congrArg X)
    · rintro (rfl | rfl)
      exacts [⟨_, rfl, (h _).2 (.inl rfl)⟩, ⟨_, rfl, (h _).2 (.inr rfl)⟩]
  · -- each colour joins all classes
    revert r
    refine LiftedTours.forall_fin_three.2 ⟨fun E eq hE ea eb ec => ?_, fun E eq hE ea eb ec => ?_,
      fun E eq hE ea eb ec => ?_⟩
    · exact one E eq hE (fun x h h' => eb x (ite_eq_right (not_or.2 ⟨h, h'⟩)))
        fun x h => ea x (ite_eq_left h)
    · refine two E eq hE (fun x h h' => ec x (ite_eq_right (not_or.2 ⟨h, h'⟩))) fun x h => ea x ?_
      change ite _ _ _ = _
      rw [ite_eq_right, ite_eq_left h]
      rintro (h' | h') <;> rcases h with h | h
      exacts [o1 _ h' h, o2 _ h' h, o3 _ h h', o1 _ h' h]
    · refine three E eq hE (fun x h1 h2 h3 h4 => ea x ?_) (fun x h => eb x (ite_eq_left h))
        fun x h => ec x (ite_eq_left h)
      change ite _ _ (ite _ _ _) = _
      rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right (not_or.2 ⟨h3, h4⟩)]

end LiftedTours
