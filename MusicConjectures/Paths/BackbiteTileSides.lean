module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ReduceModChar

/-!
# Turning tiles: closed rows made of tiles with two opposite edges

A **tile** `t` has four corners `C t m k`, notes, with `m k : Bool`. Its **edges** are the pairs
`C t false k`, `C t true k`, one for each `k`; to **turn** the tile is to exchange `m` and `k`
(`act`). So a family of corners `C` is a set of edges in which each tile has two opposite sides.

We are interested in the families whose edges make one closed row through all the notes. Two facts on
such a family are enough here (`Sides`): a function of the notes that is constant along every edge
is constant; and for each tile `t` there is a function `S t` with values in `ZMod 2` that changes
along the two edges of `t` and along no other edge. It tells the two arcs which are left when the
edges of `t` are taken out. Then `alt C S t u`, the change of `S t` across the tile `u`, says for
`t ≠ u` that the edges of the two tiles **alternate** round the row, and for `t = u` that the tile
is **free**: turning it leaves one closed row.

* `Sides.turn`: a free tile can be turned; `alt_turn` is what this does to `alt`.
* `Sides.exists_alt`: if turning the tiles of `M` leaves one closed row, each tile of `M` alternates
  with one of `M`, or is free.
* `Sides.round`: two tiles that alternate, neither of them free, can both be turned by turning free
  tiles only, if a free tile is joined to them by a chain of tiles that alternate.

This is steps 3 and 4 of "All closed rows are linked, for two odd steps" in
`notes/problems/arxiv-2610.05068.md`. The effect of a turn on `alt` is the local complement of
L. Traldi, "On the linear algebra of local complementation", arXiv:1101.1246, Definition 10, p. 4;
with three ways through each tile, turns at one tile link all closed rows (Kotzig's theorem,
Theorem 7 there, p. 3). `Sides.exists_alt` is a case of the exchange axiom of delta-matroids:
C. Chun, I. Moffatt, S. D. Noble, R. Rueckriemen, "Matroids, delta-matroids and embedded graphs",
J. Combin. Theory Ser. A 167 (2019), 7-59, arXiv:1403.0920, Axiom 2.1, p. 4.
-/

@[expose] public section

namespace Backbite.Tiles

variable {V T : Type*}

/-- Turn the tiles of `M`: exchange the two pairs of opposite sides. -/
def act (M : T → Bool) (C : T → Bool → Bool → V) (t : T) (m k : Bool) : V :=
  bif M t then C t k m else C t m k

theorem act_act (M N : T → Bool) (C : T → Bool → Bool → V) :
    act M (act N C) = act (fun t => M t ^^ N t) C := by
  funext t m k
  cases h : M t <;> cases h' : N t <;> simp [act, h, h']

theorem act_none (C : T → Bool → Bool → V) : act (fun _ => false) C = C := rfl

/-- The edges of `C` make one closed row, and `S t` tells its two arcs between the edges of `t`. -/
structure Sides [DecidableEq T] (C : T → Bool → Bool → V) (S : T → V → ZMod 2) : Prop where
  one (P : V → ZMod 2) : (∀ u k, P (C u false k) = P (C u true k)) → ∀ v w, P v = P w
  side (t u : T) (k : Bool) : S t (C u false k) + S t (C u true k) = if u = t then 1 else 0

/-- The change of `S t` across the tile `u`. -/
def alt (C : T → Bool → Bool → V) (S : T → V → ZMod 2) (t u : T) : ZMod 2 :=
  S t (C u false false) + S t (C u false true)

theorem two_eq_zero : (2 : ZMod 2) = 0 := rfl

theorem add_self (x : ZMod 2) : x + x = 0 := by linear_combination x * two_eq_zero

theorem eq_of_add {x y : ZMod 2} (h : x + y = 0) : x = y := by
  grind

theorem zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

variable [DecidableEq T] {C : T → Bool → Bool → V} {S : T → V → ZMod 2} {t u e f : T}

/-- Turn one tile. -/
abbrev single (t : T) : T → Bool := fun u => decide (u = t)

theorem act_single_self (m k : Bool) : act (single t) C t m k = C t k m := by simp [act]

theorem act_single_of_ne (h : u ≠ t) (m k : Bool) : act (single t) C u m k = C u m k := by
  simp [act, h]

namespace Sides

theorem eq_of_ne (h : Sides C S) (hu : u ≠ t) (k : Bool) :
    S t (C u false k) = S t (C u true k) :=
  eq_of_add (by rw [h.side, ite_eq_right hu])

/-- The change of `S t` across a tile is the same on both sides. -/
theorem alt_true (h : Sides C S) (t u : T) :
    S t (C u true false) + S t (C u true true) = alt C S t u := by
  have h1 := h.side t u false
  have h2 := h.side t u true
  unfold alt
  grind

/-- **A free tile can be turned**: the edges still make one closed row. -/
theorem turn (h : Sides C S) (ht : alt C S t t = 1) :
    Sides (act (single t) C) fun u v => S u v + (if u = t then 0 else alt C S u t) * S t v := by
  have h1 := fun k => (h.side t t k).trans (ite_eq_left rfl)
  have ht' := h.alt_true t t
  rw [ht] at ht'
  unfold alt at ht
  constructor
  · intro P hP
    have hu : ∀ u ≠ t, ∀ k, P (C u false k) = P (C u true k) := fun u hu k => by
      simpa only [act_single_of_ne hu] using hP u k
    have h0 := hP t false
    have h0' := hP t true
    simp only [act_single_self] at h0 h0'
    set β := P (C t false false) + P (C t true false) with hβ
    have key := h.one (fun v => P v + β * S t v) fun u k => by
      by_cases hut : u = t
      · subst hut
        refine eq_of_add ?_
        have h2 := h1 k
        cases k <;> grind
      · simp only [hu u hut k, h.eq_of_ne hut k]
    have hz : β = 0 := by
      have := key (C t false false) (C t false true)
      have h2 : β * (S t (C t false false) + S t (C t false true)) = β := by rw [ht, mul_one]
      grind
    intro v w
    simpa [hz] using key v w
  · intro u w k
    by_cases hw : w = t
    · subst hw
      simp only [act_single_self]
      by_cases hu : u = w
      · subst hu
        simp only [ite_true, zero_mul, add_zero]
        cases k
        · exact ht
        · exact ht'
      · have hu' : w ≠ u := fun e => hu e.symm
        simp only [ite_eq_right hu, ite_eq_right hu']
        cases k
        · have h3 : S u (C w false false) + S u (C w false true) = alt C S u w := rfl
          linear_combination (norm := (ring_nf; reduce_mod_char)) h3 + alt C S u w * ht
        · linear_combination (norm := (ring_nf; reduce_mod_char)) h.alt_true u w +
            alt C S u w * ht'
    · simp only [act_single_of_ne hw]
      have := h.side t w k
      rw [ite_eq_right hw] at this
      linear_combination h.side u w k + (if u = t then 0 else alt C S u t) * this

end Sides

/-- What turning the tile `t` does to a table `A`. -/
def turnTable (A : T → T → ZMod 2) (t x y : T) : ZMod 2 :=
  if x = t ∨ y = t then A x y else A x y + A x t * A t y

/-- **The turning rule.** After a free tile `t` is turned, two other tiles that both alternate with
`t` begin to alternate, or stop; a tile that alternates with `t` becomes free, or is so no longer.
Nothing else changes. -/
theorem Sides.alt_turn (h : Sides C S) (ht : alt C S t t = 1) (x y : T) :
    alt (act (single t) C) (fun u v => S u v + (if u = t then 0 else alt C S u t) * S t v) x y =
      turnTable (alt C S) t x y := by
  unfold turnTable
  by_cases hy : y = t
  · subst hy
    rw [ite_eq_left (Or.inr rfl)]
    simp only [alt, act_single_self]
    have h1 := h.side y y false
    have h2 := h.side x y false
    by_cases hx : x = y
    · subst hx
      simp only [ite_true] at h1 ⊢
      rw [show S x (C x false false) + S x (C x false true) = 1 from ht]
      grind
    · rw [ite_eq_right fun e => hx e.symm] at h2
      rw [ite_eq_left rfl] at h1
      simp only [ite_eq_right hx]
      grind
  · by_cases hx : x = t
    · subst hx; simp [alt, act_single_of_ne hy]
    · simp only [hx, hy, or_self, ite_false, alt, act_single_of_ne hy]
      grind

/-- **Exchange.** If turning the tiles of `M` leaves one closed row, each tile of `M` alternates with
one of `M`, or is free itself. -/
theorem Sides.exists_alt (h : Sides C S) {M : T → Bool}
    (hM : ∀ P : V → ZMod 2, (∀ u k, P (act M C u false k) = P (act M C u true k)) →
      ∀ v w, P v = P w) (ht : M t = true) : ∃ u, M u = true ∧ alt C S t u = 1 := by
  by_contra! hc
  have h0 : ∀ u, M u = true → alt C S t u = 0 := fun u hu =>
    (zero_or_one _).resolve_right (hc u hu)
  have := hM (S t) (fun u k => by
    cases hu : M u
    · have hut : u ≠ t := by rintro rfl; simp [ht] at hu
      simpa [act, hu] using h.eq_of_ne hut k
    · simp only [act, hu, Bool.cond_true]
      cases k
      · exact eq_of_add (h0 u hu)
      · exact eq_of_add ((h.alt_true t u).trans (h0 u hu))) (C t false false) (C t true false)
  have h1 := h.side t t false
  rw [this, add_self, ite_eq_left rfl] at h1
  exact zero_ne_one h1

/-- Two tiles that alternate, neither of them free: turning both leaves one closed row. -/
theorem Sides.one_pair (h : Sides C S) (he : alt C S e e = 0) (hf : alt C S f f = 0)
    (hef : alt C S e f = 1) (hfe : alt C S f e = 1) (P : V → ZMod 2)
    (hP : ∀ u k, P (act (fun u => decide (u = e) ^^ decide (u = f)) C u false k) =
      P (act (fun u => decide (u = e) ^^ decide (u = f)) C u true k)) (v w : V) : P v = P w := by
  have hne : e ≠ f := by rintro rfl; simp [he] at hef
  have pe : ∀ k, P (C e k false) = P (C e k true) := fun k => by
    simpa [act, hne] using hP e k
  have pf : ∀ k, P (C f k false) = P (C f k true) := fun k => by
    simpa [act, hne.symm] using hP f k
  set α := P (C e false false) + P (C e true false) with hα
  set β := P (C f false false) + P (C f true false) with hβ
  have key := h.one (fun v => P v + α * S e v + β * S f v) fun u k => by
    refine eq_of_add ?_
    have h1 := h.side e u k
    have h2 := h.side f u k
    by_cases hue : u = e
    · subst hue
      rw [ite_eq_left rfl] at h1
      rw [ite_eq_right hne] at h2
      cases k
      · grind
      · grind
    · by_cases huf : u = f
      · subst huf
        rw [ite_eq_right hue] at h1
        rw [ite_eq_left rfl] at h2
        cases k
        · grind
        · grind
      · have h3 : P (C u false k) = P (C u true k) := by simpa [act, hue, huf] using hP u k
        rw [ite_eq_right hue] at h1
        rw [ite_eq_right huf] at h2
        grind
  unfold alt at he hf hef hfe
  have hb : β = 0 := by
    have := key (C e false false) (C e false true)
    grind
  have ha : α = 0 := by
    have := key (C f false false) (C f false true)
    grind
  simpa [ha, hb] using key v w

/-! ### Alternating is symmetric -/

/-- Every note is a corner of an even number of tiles, in the form used here. -/
def Paired [Fintype T] (C : T → Bool → Bool → V) : Prop :=
  ∀ P : V → ZMod 2, ∑ u, (P (C u false false) + P (C u true false) + P (C u false true) +
    P (C u true true)) = 0

omit [DecidableEq T] in
theorem Paired.act [Fintype T] (h : Paired C) (M : T → Bool) : Paired (act M C) := by
  intro P
  rw [← h P]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases hu : M u <;> simp only [Tiles.act, hu, Bool.cond_true, Bool.cond_false]
  grind

/-- If `t` alternates with `u`, then `u` with `t`. -/
theorem Sides.alt_comm [Fintype T] (h : Sides C S) (hC : Paired C) (t u : T) :
    alt C S t u = alt C S u t := by
  by_cases htu : t = u
  · rw [htu]
  have key := hC fun v => S t v * S u v
  have : ∀ w, S t (C w false false) * S u (C w false false) +
      S t (C w true false) * S u (C w true false) + S t (C w false true) * S u (C w false true) +
      S t (C w true true) * S u (C w true true) =
      (if w = u then alt C S t u else 0) + if w = t then alt C S u t else 0 := by
    intro w
    have a0 := h.side t w false
    have a1 := h.side t w true
    have b0 := h.side u w false
    have b1 := h.side u w true
    unfold alt
    by_cases hw : w = t
    · subst hw
      simp only [ite_true, ite_eq_right htu] at a0 a1 b0 b1 ⊢
      rw [← eq_of_add b0, ← eq_of_add b1]
      grind
    · by_cases hw' : w = u
      · subst hw'
        simp only [ite_true, ite_eq_right hw] at a0 a1 b0 b1 ⊢
        rw [← eq_of_add a0, ← eq_of_add a1]
        grind
      · simp only [ite_eq_right hw, ite_eq_right hw'] at a0 a1 b0 b1 ⊢
        rw [← eq_of_add a0, ← eq_of_add a1, ← eq_of_add b0, ← eq_of_add b1]
        grind
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  exact eq_of_add key

/-! ### The round -/

/-- One free tile is turned. -/
def Turn (C C' : T → Bool → Bool → V) : Prop :=
  ∃ S t, Sides C S ∧ alt C S t t = 1 ∧ C' = act (single t) C

/-- The tiles met after `k` steps from `e` or `f`, each alternating with the one before. -/
def Lev (A : T → T → ZMod 2) (e f : T) : ℕ → T → Prop
  | 0, x => x = e ∨ x = f
  | k + 1, y => ∃ x, Lev A e f k x ∧ A x y = 1

/-- **The round.** The tiles `e` and `f` alternate and neither is free; a free tile is joined to one
of them by a chain of `k` steps. Then both can be turned, by turning free tiles only: turn the free
tile at the end of a shortest chain, use a shorter chain, and turn this tile back. -/
theorem Sides.round [Fintype T] (k : ℕ) : ∀ {C : T → Bool → Bool → V} {S : T → V → ZMod 2},
    Sides C S → Paired C → alt C S e e = 0 → alt C S f f = 0 → alt C S e f = 1 →
    (∃ r, Lev (alt C S) e f k r ∧ alt C S r r = 1) →
    Relation.ReflTransGen Turn C (act (fun u => decide (u = e) ^^ decide (u = f)) C) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro C S h hC he hf hef ⟨r, hr, hrr⟩
  have hfe : alt C S f e = 1 := (h.alt_comm hC _ _).trans hef
  by_cases hmin : ∃ j < k, ∃ r, Lev (alt C S) e f j r ∧ alt C S r r = 1
  · obtain ⟨j, hj, hx⟩ := hmin
    exact ih j hj h hC he hf hef hx
  have hlow : ∀ j < k, ∀ x, Lev (alt C S) e f j x → alt C S x x = 0 := fun j hj x hx =>
    (zero_or_one _).resolve_right fun h1 => hmin ⟨j, hj, x, hx, h1⟩
  have hre : e ≠ r := by rintro rfl; simp [he] at hrr
  have hrf : f ≠ r := by rintro rfl; simp [hf] at hrr
  -- turning `r` first or last is the same
  have comm : ∀ M : T → Bool, act (single r) (act M (act (single r) C)) = act M C := fun M => by
    rw [act_act, act_act]
    congr 1
    funext u
    cases M u <;> cases single r u <;> rfl
  have h' := h.turn hrr
  have hA := h.alt_turn hrr
  -- it is enough to turn both after `r`
  suffices key : Relation.ReflTransGen Turn (act (single r) C)
      (act (fun u => decide (u = e) ^^ decide (u = f)) (act (single r) C)) ∧
      ∃ S', Sides (act (fun u => decide (u = e) ^^ decide (u = f)) (act (single r) C)) S' by
    obtain ⟨k1, S', k2⟩ := key
    refine .head ⟨S, r, h, hrr, rfl⟩ (k1.tail ⟨S', r, k2, ?_, (comm _).symm⟩)
    obtain ⟨u, hu, h1⟩ := k2.exists_alt (t := r) (M := single r)
      (by rw [comm]; exact h.one_pair he hf hef hfe) (by simp)
    obtain rfl : u = r := by simpa using hu
    exact h1
  have good : ∀ {C₁ C₂ : T → Bool → Bool → V}, Relation.ReflTransGen Turn C₁ C₂ →
      (∃ S, Sides C₁ S) → ∃ S, Sides C₂ S := by
    intro C₁ C₂ hr h1
    induction hr with
    | refl => exact h1
    | tail _ hs _ => obtain ⟨S, t, hS, ht, rfl⟩ := hs; exact ⟨_, hS.turn ht⟩
  suffices key : Relation.ReflTransGen Turn (act (single r) C)
      (act (fun u => decide (u = e) ^^ decide (u = f)) (act (single r) C)) from
    ⟨key, good key ⟨_, h'⟩⟩
  match k, hr with
  | 0, hr => rcases hr with rfl | rfl <;> contradiction
  | 1, ⟨x, hx, hxr⟩ =>
    -- `r` alternates with `e`, say: after `r`, turn `e`, then `f`
    have go : ∀ {e f : T}, e ≠ r → f ≠ r → alt C S e e = 0 → alt C S f f = 0 → alt C S e f = 1 →
        alt C S f e = 1 → alt C S e r = 1 → Relation.ReflTransGen Turn (act (single r) C)
          (act (fun u => decide (u = e) ^^ decide (u = f)) (act (single r) C)) := by
      intro e f hre hrf he hf hef hfe hxr
      have hne : f ≠ e := by rintro rfl; simp [he] at hef
      have her : alt C S r e = 1 := (h.alt_comm hC _ _).trans hxr
      have hrr' : alt C S f r = alt C S r f := h.alt_comm hC _ _
      have e1 : alt (act (single r) C) (fun u v => S u v + (if u = r then 0 else alt C S u r) *
          S r v) e e = 1 := by rw [hA]; simp [turnTable, hre, he, hxr, her]
      refine .head ⟨_, e, h', e1, rfl⟩ (.single ⟨_, f, h'.turn e1, ?_, ?_⟩)
      · rw [h'.alt_turn e1]
        simp only [turnTable, hA, hne, hre, hrf, or_self, ite_false, hf, hef, hfe, hxr, her, hrr']
        rcases zero_or_one (alt C S r f) with h0 | h0 <;> rw [h0] <;> decide
      · rw [act_act (single f)]
        congr 1
        funext u
        exact Bool.xor_comm _ _
    rcases hx with rfl | rfl
    · exact go hre hrf he hf hef hfe hxr
    · have := go hrf hre hf he hfe hef hxr
      simpa only [Bool.xor_comm] using this
  | k + 2, hr =>
    obtain ⟨x, hx, hxr⟩ := hr
    -- `r` does not alternate with a tile met earlier
    have far : ∀ j ≤ k, ∀ y, Lev (alt C S) e f j y → alt C S y r = 0 := fun j hj y hy =>
      (zero_or_one _).resolve_right fun h1 => by
        have := hlow (j + 1) (by omega) r ⟨y, hy, h1⟩
        simp [hrr] at this
    have ne : ∀ j < k + 2, ∀ y, Lev (alt C S) e f j y → y ≠ r := by
      rintro j hj y hy rfl
      have := hlow j hj y hy
      simp [hrr] at this
    have e0 := far 0 (by omega) e (Or.inl rfl)
    have f0 := far 0 (by omega) f (Or.inr rfl)
    have lift : ∀ j ≤ k + 1, ∀ y, Lev (alt C S) e f j y →
        Lev (alt (act (single r) C)
          fun u v => S u v + (if u = r then 0 else alt C S u r) * S r v) e f j y := by
      intro j
      induction j with
      | zero => exact fun _ y hy => hy
      | succ j ihj =>
        rintro hj y ⟨z, hz, hzy⟩
        refine ⟨z, ihj (by omega) z hz, ?_⟩
        rw [hA, turnTable, ite_eq_right (not_or.mpr ⟨ne j (by omega) z hz, ne (j + 1) (by omega) y
          ⟨z, hz, hzy⟩⟩), far j (by omega) z hz, zero_mul, add_zero, hzy]
    refine ih (k + 1) (by omega) h' (hC.act _) ?_ ?_ ?_ ⟨x, lift _ le_rfl x hx, ?_⟩
    · rw [hA]; simp [turnTable, hre, he, e0]
    · rw [hA]; simp [turnTable, hrf, hf, f0]
    · rw [hA]; simp [turnTable, hre, hrf, hef, e0]
    · have hrx := (h.alt_comm hC r x).trans hxr
      rw [hA]; simp [turnTable, ne (k + 1) (by omega) x hx, hlow (k + 1) (by omega) x hx, hxr, hrx]

end Backbite.Tiles
