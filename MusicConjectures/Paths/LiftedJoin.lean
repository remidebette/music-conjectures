module

public import MusicConjectures.Paths.LiftedTours
public import MusicConjectures.Paths.LiftedChoice

/-!
# Two lifted tours and the step between them: three Hamilton cycles

Two tours modulo the step `s` (`LiftedTours.lean`), `s` of order `m`. Each, moved by the multiples
of `s`, is a bundle of an odd number of closed tours, more than one.

* `squares`: a choice of heights in each gap, as squares that do not depend on how a place is
  written.
* `Layout`: which gaps of the first bundle are used, and at which heights.
* **`isHamiltonDecomposableInto_of_layout`**: if the exchanges of a layout join the first bundle,
  the two bundles and the step `s` split into three Hamilton cycles.
* `Plan`: a layout whose exchanges are a block and pairs, on an odd number of classes; they join
  the first bundle (`Plan.connected`).
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers

universe v

variable {A : Type v} [AddCommGroup A] {s : A} {m d : ℕ} {c : ℤ} {p : ℤ → A}

/-! ### Squares given gap by gap -/

/-- The squares at the heights `B g` in the gap `g < d`, repeated all along the walk. -/
def squares (d : ℕ) (c : ℤ) (B : ℕ → ℤ → Prop) (i y : ℤ) : Prop :=
  B (i % d).toNat (y + i / d * c)

/-- Heights gap by gap that can be used together. -/
structure Heights (m d : ℕ) (c : ℤ) (B : ℕ → ℤ → Prop) : Prop where
  per : ∀ g y y', (m : ℤ) ∣ y - y' → B g y → B g y'
  up : ∀ g < d, ∀ y, B g y → ¬ B g (y + 1)
  side : ∀ g, g + 1 < d → ∀ y, B g y → ¬ B (g + 1) y
  wrap : ∀ y, B (d - 1) y → ¬ B 0 (y + c)

theorem squares_nat {B : ℕ → ℤ → Prop} {g : ℕ} (hg : g < d) (y : ℤ) :
    squares d c B g y ↔ B g y := by
  rw [squares, Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by
      omega)]
  simp

theorem squares_pred {B : ℕ → ℤ → Prop} (hd : 0 < d) (y : ℤ) :
    squares d c B (((0 : ℕ) : ℤ) - 1) y ↔ B (d - 1) (y - c) := by
  have h1 : (((0 : ℕ) : ℤ) - 1) % d = d - 1 := by
    rw [show ((0 : ℕ) : ℤ) - 1 = d - 1 + d * (-1) by push_cast; ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have h2 : (((0 : ℕ) : ℤ) - 1) / d = -1 := by
    rw [show ((0 : ℕ) : ℤ) - 1 = d - 1 + d * (-1) by push_cast; ring,
      Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring
  rw [squares, h1, h2, show ((d : ℤ) - 1).toNat = d - 1 by omega,
    show y + -1 * c = y - c by ring]

variable {B : ℕ → ℤ → Prop} (T : Tour s m d p c) (H : Heights m d c B) (h0 : 0 < d)

include T h0 in
/-- Every place is in one of the first `d` columns. -/
theorem Tour.pt_mod (i y : ℤ) : pt s p i y = pt s p ((i % d).toNat : ℕ) (y + i / d * c) := by
  have h1 := Int.emod_nonneg i (show (d : ℤ) ≠ 0 by omega)
  rw [Int.toNat_of_nonneg h1, ← T.pt_shift]
  congr 1
  have := Int.emod_add_mul_ediv i d
  linarith

omit h0 in
include T H in
theorem cut_squares (h2 : 2 ≤ d) : Cut s p (squares d c B) where
  sat {i y i' y'} h h' := by
    obtain ⟨n, hn⟩ := T.inj h
    obtain rfl : i = i' + n * d := by linarith
    have e : (i' + n * d) / (d : ℤ) = i' / d + n := Int.add_mul_ediv_right _ _ (by omega)
    rw [squares, Int.add_mul_emod_self_right, e] at h'
    rw [T.pt_shift, T.pt_eq] at h
    exact H.per _ _ _ (by convert h using 1; ring) h'
  up i y h := by
    have h1 := Int.emod_nonneg i (show (d : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
    have := H.up _ (by omega) _ h
    rwa [add_right_comm] at this
  side i y h := by
    have h1 := Int.emod_nonneg i (show (d : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
    have h4 := Int.emod_add_mul_ediv i d
    unfold squares at h ⊢
    set q := i / (d : ℤ)
    set r := i % (d : ℤ)
    rcases lt_or_ge (r + 1) (d : ℤ) with h5 | h5
    · have e : i + 1 = r + 1 + d * q := by linarith
      rw [e, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega),
        Int.emod_eq_of_lt (by omega) h5, Int.ediv_eq_zero_of_lt (by omega) h5, zero_add,
        show (r + 1).toNat = r.toNat + 1 by omega]
      exact H.side _ (by omega) _ h
    · have e : i + 1 = 0 + d * (q + 1) := by linarith
      rw [e, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega), Int.zero_emod,
        Int.zero_ediv, zero_add, show y + (q + 1) * c = y + q * c + c by ring]
      rw [show r.toNat = d - 1 by omega] at h
      exact H.wrap _ h

/-! ### One bundle becomes one tour -/

section row

variable (hd : 3 ≤ d) (hm : 3 ≤ m)
include T H hd

theorem rung_iff {i y : ℤ} : (rungs s p (squares d c B)).Adj (pt s p i y) (pt s p (i + 1) y) ↔
    squares d c B i y ∨ squares d c B i (y - 1) := by
  rw [rungs_adj T hd (cut_squares T H (by omega))]
  have := T.pt_ne hd (i - 1) y y (k := 2) (by omega) (by omega) (by omega)
  rw [show i - 1 + 2 = i + 1 by ring] at this
  simp [this]

include hm in
theorem post_iff {i y : ℤ} : (posts s p (squares d c B)).Adj (pt s p i y) (pt s p i (y + 1)) ↔
    squares d c B i y ∨ squares d c B (i - 1) y := by
  rw [posts_adj T hm (cut_squares T H (by omega))]
  have := pt_up_ne T hm i (y - 1) (k := 2) (by omega) (by omega) (by omega)
  rw [show y - 1 + 2 = y + 1 by ring] at this
  simp [this]

include hm in
/-- **The first bundle.** Heights `0, 2, …` and `1, 3, …` in the first two gaps, and pairs in later
gaps, make the bundle one tour. -/
theorem connected_row {k : ℕ} {h : ℤ} (hk : 1 ≤ k) (hg : Int.gcd c m = 2 * k + 1)
    (s0 : ∀ y, B 0 y ↔ Ev m k y) (s1 : ∀ y, B 1 y ↔ Od m k y)
    (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) {st : ℕ → Option ℕ} (st2 : st 2 = none) (std : st d = none)
    (tr : ∀ g, 2 ≤ g → g < d → Trans m k h (B g) (st g) (st (g + 1))) :
    (graph s p \ rungs s p (squares d c B) ⊔ posts s p (squares d c B)).Connected := by
  set G := graph s p \ rungs s p (squares d c B) ⊔ posts s p (squares d c B)
  have key := rows_const (fun g y => G.connectedComponentMk (pt s p g y)) B (m := m) (d := d)
    (k := k) (c := c) (h := h) (by omega) hk (by omega) hg
    (fun g y y' h' => by rw [T.pt_eq.2 h'])
    (fun y => by
      have := T.pt_shift 1 0 y
      rw [zero_add, one_mul, one_mul] at this
      rw [this]; rfl)
    (fun g hg y h1 h2 => ConnectedComponent.sound (Adj.reachable (Or.inl
      ⟨by push_cast; exact (graph_adj T hd).2 (Or.inl rfl), fun h' => by
        push_cast at h'
        rw [rung_iff T H hd, squares_nat hg, squares_nat hg] at h'
        tauto⟩)))
    (fun g hg y h1 => by
      have h2 := (squares_nat (c := c) hg y).2 h1
      constructor <;> refine ConnectedComponent.sound (Adj.reachable (Or.inr ?_)) <;>
        rw [post_iff T H hd hm]
      · exact Or.inl h2
      · refine Or.inr ?_
        push_cast
        rwa [add_sub_cancel_right])
    s0 s1 hh st st2 std tr
  refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
  obtain ⟨i, z, rfl⟩ := T.surj x
  obtain ⟨i', z', rfl⟩ := T.surj y
  have low : ∀ i : ℤ, (i % d).toNat ≤ d := fun i => by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
  rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
  exact ConnectedComponent.exact ((key _ (low i) _).trans (key _ (low i') _).symm)

end row

/-! ### Two blocks alone: the second bundle -/

/-- The heights of the second bundle: two gaps. -/
def pairs (m j : ℕ) (g : ℕ) (y : ℤ) : Prop := g = 0 ∧ Ev m j y ∨ g = 1 ∧ Od m j y

theorem Ev.per {j : ℕ} {y y' : ℤ} (h : (m : ℤ) ∣ y - y') (h' : Ev m j y) : Ev m j y' := by
  obtain ⟨i, hi, h'⟩ := h'
  exact ⟨i, hi, by convert Int.dvd_sub h' h using 1; ring⟩

theorem Od.per {j : ℕ} {y y' : ℤ} (h : (m : ℤ) ∣ y - y') (h' : Od m j y) : Od m j y' := by
  obtain ⟨i, hi, h'⟩ := h'
  exact ⟨i, hi, by convert Int.dvd_sub h' h using 1; ring⟩

theorem ev_up {j : ℕ} (hj : 2 * j < m) {y : ℤ} (h : Ev m j y) : ¬ Ev m j (y + 1) := by
  obtain ⟨i, hi, h⟩ := h
  rintro ⟨i', hi', h'⟩
  have := small (Int.dvd_sub h' h) (by omega) (by omega); omega

theorem od_up {j : ℕ} (hj : 2 * j < m) {y : ℤ} (h : Od m j y) : ¬ Od m j (y + 1) := by
  obtain ⟨i, hi, h⟩ := h
  rintro ⟨i', hi', h'⟩
  have := small (Int.dvd_sub h' h) (by omega) (by omega); omega

theorem ev_od {j : ℕ} (hj : 2 * j < m) {y : ℤ} (h : Ev m j y) : ¬ Od m j y := by
  obtain ⟨i, hi, h⟩ := h
  rintro ⟨i', hi', h'⟩
  have := small (Int.dvd_sub h' h) (by omega) (by omega); omega

theorem heights_pairs {j : ℕ} (hd : 3 ≤ d) (hj : 2 * j < m) : Heights m d c (pairs m j) where
  per g y y' h h' := h'.imp (fun k => ⟨k.1, k.2.per h⟩) (fun k => ⟨k.1, k.2.per h⟩)
  up g _ y := by
    rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) (⟨h1, h'⟩ | ⟨h1, h'⟩)
    exacts [ev_up hj h h', by omega, by omega, od_up hj h h']
  side g _ y := by
    rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) (⟨h1, h'⟩ | ⟨h1, h'⟩)
    exacts [by omega, ev_od hj h h', by omega, by omega]
  wrap y := by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega

include T in
theorem connected_pairs {j : ℕ} (hd : 3 ≤ d) (hm : 3 ≤ m) (hj : 1 ≤ j)
    (hg : Int.gcd c m = 2 * j + 1) (hjm : 2 * j < m) :
    (graph s p \ rungs s p (squares d c (pairs m j)) ⊔
      posts s p (squares d c (pairs m j))).Connected :=
  connected_row T (heights_pairs hd hjm) hd hm hj hg (h := 0) (fun y => by simp [pairs])
    (fun y => by simp [pairs]) (by simp) (st := fun _ => none) rfl rfl
    fun g h1 _ => Trans.idle _ fun y => by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega

/-! ### The plan of the first bundle -/

/-- The gaps used after the first two: from `lo` to `hi`, and from `u` to `d`. -/
def Used (d lo hi u g : ℕ) : Prop := lo ≤ g ∧ g < hi ∨ u ≤ g ∧ g < d

/-- All heights of the first bundle; `r g` is that of the gap `g ≥ 3`. -/
def chosen (m d k lo hi u : ℕ) (r : ℕ → ℤ) (g : ℕ) (y : ℤ) : Prop :=
  g = 0 ∧ Ev m k y ∨ g = 1 ∧ Od m k y ∨ Used d lo hi u g ∧ (m : ℤ) ∣ y - r g

/-- The column `Y` is in a chain from `lo` to `hi`; the columns from `u` on are in a chain that ends
at the column 0; `x` is in no chain. The gaps before and after `Y` have the heights `ρ₁` and
`ρ₂`. -/
structure Layout (m d k : ℕ) (c ρ₁ ρ₂ : ℤ) (x Y lo hi u : ℕ) (r : ℕ → ℤ) : Prop where
  lo3 : 3 ≤ lo
  loY : lo ≤ Y
  Yhi : Y ≤ hi
  hiu : hi < u
  ud : u ≤ d
  hid : hi < d
  x3 : 3 ≤ x
  xd : x < d
  xY : x ≠ Y
  cover : ∀ g < d, g < 3 ∨ g = x ∨ (lo ≤ g ∧ g ≤ hi) ∨ u ≤ g
  free : ¬ Used d lo hi u x ∧ ¬ Used d lo hi u (x - 1)
  side : ∀ g, Used d lo hi u g → Used d lo hi u (g + 1) → ¬ (m : ℤ) ∣ r g - r (g + 1)
  wrap : Used d lo hi u (d - 1) → ∀ i : ℕ, i < k → ¬ (m : ℤ) ∣ r (d - 1) + c - 2 * i
  below : lo < Y → r (Y - 1) = ρ₁
  above : Y < hi → r Y = ρ₂

/-- A layout whose exchanges go two by two. -/
structure Plan (m d k : ℕ) (c h : ℤ) (e e' x Y lo hi u : ℕ) (r : ℕ → ℤ) (st : ℕ → Option ℕ) :
    Prop extends Layout m d k c (h + 2 * e + 1) (h + 2 * e') x Y lo hi u r where
  st2 : st 2 = none
  std : st d = none
  tr : ∀ g, 2 ≤ g → g < d →
    Trans m k h (fun y => Used d lo hi u g ∧ (m : ℤ) ∣ y - r g) (st g) (st (g + 1))

namespace Layout

variable {k x Y lo hi u : ℕ} {ρ₁ ρ₂ : ℤ} {r : ℕ → ℤ} (P : Layout m d k c ρ₁ ρ₂ x Y lo hi u r)
include P

theorem heights (hk : 2 * k < m) (hm : 3 ≤ m) : Heights m d c (chosen m d k lo hi u r) where
  per g y y' h h' := by
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.per h⟩
    · exact Or.inr (Or.inl ⟨h1, h2.per h⟩)
    · exact Or.inr (Or.inr ⟨h1, by convert Int.dvd_sub h2 h using 1; ring⟩)
  up g _ y := by
    have := P.lo3; have := P.hiu; have := P.loY; have := P.Yhi
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact ev_up hk h2 h4
    · omega
    · unfold Used at h3; omega
    · omega
    · exact od_up hk h2 h4
    · unfold Used at h3; omega
    · unfold Used at h1; omega
    · unfold Used at h1; omega
    · have := small (Int.dvd_sub h4 h2) (by omega) (by omega); omega
  side g _ y := by
    have := P.lo3; have := P.hiu; have := P.loY; have := P.Yhi
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    · omega
    · exact ev_od hk h2 h4
    · unfold Used at h3; omega
    · omega
    · omega
    · unfold Used at h3; omega
    · omega
    · unfold Used at h1; omega
    · exact P.side g h1 h3 (by convert Int.dvd_sub h4 h2 using 1; ring)
  wrap y := by
    have := P.lo3; have := P.hiu; have := P.loY; have := P.Yhi; have := P.ud
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    any_goals omega
    on_goal 2 => unfold Used at h3; omega
    obtain ⟨i, hi, h4⟩ := h4
    exact P.wrap h1 i hi (by convert Int.dvd_sub h4 h2 using 1; ring)

theorem not_two {y : ℤ} : ¬ chosen m d k lo hi u r 2 y := by
  have := P.lo3; have := P.hiu; have := P.loY; have := P.Yhi
  rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
  · omega
  · omega
  · unfold Used at h1; omega

theorem not_x {y : ℤ} : ¬ chosen m d k lo hi u r x y ∧ ¬ chosen m d k lo hi u r (x - 1) y := by
  have := P.x3
  obtain ⟨f1, f2⟩ := P.free
  constructor <;> rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
  any_goals omega
  exacts [f1 h1, f2 h1]

theorem at_Y {y : ℤ} (h' : chosen m d k lo hi u r Y y ∨ chosen m d k lo hi u r (Y - 1) y) :
    (m : ℤ) ∣ y - ρ₁ ∨ (m : ℤ) ∣ y - ρ₂ := by
  have := P.lo3; have := P.hiu; have := P.loY; have := P.Yhi
  rcases h' with (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩) | (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩)
  any_goals omega
  · rw [P.above (by unfold Used at h1; omega)] at h2; exact Or.inr h2
  · rw [P.below (by unfold Used at h1; omega)] at h2; exact Or.inl h2

end Layout

/-! ### Joining -/

section join

variable {q : ℤ → A} {c' : ℤ} (T' : Tour s m d q c')

include T' in
/-- The edges of `s` that the second bundle takes. -/
theorem posts_pairs (hd : 3 ≤ d) (hm : 3 ≤ m) {j : ℕ} (hj : 2 * j < m) {v : A}
    (h : (posts s q (squares d c' (pairs m j))).Adj v (v + s)) : ∃ y : ℤ,
      v = pt s q 0 y ∧ Ev m j y ∨ v = pt s q 1 y ∧ (Ev m j y ∨ Od m j y) ∨
        v = pt s q 2 y ∧ Od m j y := by
  have H := heights_pairs (d := d) (c := c') hd hj
  obtain ⟨i, y, rfl⟩ := T'.surj v
  rw [pt_add, post_iff T' H hd hm] at h
  have key : ∀ i : ℤ, squares d c' (pairs m j) i y → ∃ y₀ : ℤ,
      pt s q i y = pt s q 0 y₀ ∧ Ev m j y₀ ∨ pt s q i y = pt s q 1 y₀ ∧ Od m j y₀ := by
    intro i h
    refine ⟨y + i / d * c', ?_⟩
    have e := T'.pt_mod (by omega) i y
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at e
    · exact Or.inl ⟨e, h2⟩
    · exact Or.inr ⟨e, h2⟩
  rcases h with h | h
  · obtain ⟨y₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := key i h
    · exact ⟨y₀, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨y₀, Or.inr (Or.inl ⟨h1, Or.inr h2⟩)⟩
  · obtain ⟨y₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := key (i - 1) h <;> have h3 := T'.pt_move h1 1 <;>
      rw [sub_add_cancel] at h3
    · exact ⟨y₀, Or.inr (Or.inl ⟨h3, Or.inl h2⟩)⟩
    · exact ⟨y₀, Or.inr (Or.inr ⟨h3, h2⟩)⟩

variable {k j e e' x Y lo hi u : ℕ} {h a b w ρ₁ ρ₂ : ℤ} {r : ℕ → ℤ}
  {st : ℕ → Option ℕ}

include T T' in
/-- **Joining by a layout.** Three columns in a row of the second bundle are the columns `2, x, Y`
of the first, or `Y, x, 2`, and the heights do not meet. -/
theorem isHamiltonDecomposableInto_of_layout [Finite A] (hd : 3 ≤ d) (hm : 3 ≤ m) (hk : 1 ≤ k)
    (hj : 1 ≤ j) (hkm : 2 * k < m) (hjm : 2 * j < m)
    (g₂ : Int.gcd c' m = 2 * j + 1) (P : Layout m d k c ρ₁ ρ₂ x Y lo hi u r)
    (row : (graph s p \ rungs s p (squares d c (chosen m d k lo hi u r)) ⊔
      posts s p (squares d c (chosen m d k lo hi u r))).Connected) (D : Disjoint (graph s p) (graph
          s q))
    {G : SimpleGraph A} (hG : graph s p ⊔ graph s q ⊔ circulantGraph {s} = G)
    (q1 : ∀ y, pt s q 1 y = pt s p x (y + w))
    (hq : ((∀ y, pt s q 0 y = pt s p 2 (y + a)) ∧ (∀ y, pt s q 2 y = pt s p Y (y + b)) ∧
        (∀ y, Od m k y → ¬ Ev m j (y - a)) ∧ ∀ y, Od m j (y - b) →
          ¬ (m : ℤ) ∣ y - ρ₁ ∧ ¬ (m : ℤ) ∣ y - ρ₂) ∨
      ((∀ y, pt s q 2 y = pt s p 2 (y + a)) ∧ (∀ y, pt s q 0 y = pt s p Y (y + b)) ∧
        (∀ y, Od m k y → ¬ Od m j (y - a)) ∧ ∀ y, Ev m j (y - b) →
          ¬ (m : ℤ) ∣ y - ρ₁ ∧ ¬ (m : ℤ) ∣ y - ρ₂)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  have H := P.heights hkm hm
  have H' := heights_pairs (d := d) (c := c') hd hjm
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ : 3 ≤ lo ∧ lo ≤ Y ∧ Y ≤ hi ∧ hi < u ∧ u ≤ d ∧ hi < d ∧
      3 ≤ x ∧ x < d ∧ x ≠ Y :=
    ⟨P.lo3, P.loY, P.Yhi, P.hiu, P.ud, P.hid, P.x3, P.xd, P.xY⟩
  set S := squares d c (chosen m d k lo hi u r) with hS
  set S' := squares d c' (pairs m j) with hS'
  have col : ∀ {g g' : ℕ} {y y' : ℤ}, g < d → g' < d → pt s p g y = pt s p g' y' →
      g = g' ∧ (m : ℤ) ∣ y - y' := fun {g g' y y'} h1 h2 h3 => by
    have h4 := small (T.inj h3) (by omega) (by omega)
    obtain rfl : g = g' := by omega
    exact ⟨rfl, T.pt_eq.1 h3⟩
  -- the edges of `s` taken by the second bundle, seen in the first
  have seen : ∃ E F : ℤ → Prop, (∀ y y', (m : ℤ) ∣ y - y' → E y → E y') ∧
      (∀ y y', (m : ℤ) ∣ y - y' → F y → F y') ∧
      (∀ g < d, ∀ y, (posts s q S').Adj (pt s p g y) (pt s p g (y + 1)) →
        g = 2 ∧ E (y - a) ∨ g = x ∧ (Ev m j (y - w) ∨ Od m j (y - w)) ∨ g = Y ∧ F (y - b)) ∧
      (∀ y, Od m k y → ¬ E (y - a)) ∧ (∀ y, F (y - b) →
          ¬ (m : ℤ) ∣ y - ρ₁ ∧ ¬ (m : ℤ) ∣ y - ρ₂) ∧
      ((E = Ev m j ∧ F = Od m j ∧ (∀ y, pt s q 0 y = pt s p 2 (y + a)) ∧
        ∀ y, pt s q 2 y = pt s p Y (y + b)) ∨
      (E = Od m j ∧ F = Ev m j ∧ (∀ y, pt s q 2 y = pt s p 2 (y + a)) ∧
        ∀ y, pt s q 0 y = pt s p Y (y + b))) := by
    have mid : ∀ {g : ℕ} {y y₀ : ℤ}, g < d → pt s p g y = pt s q 1 y₀ →
        (Ev m j y₀ ∨ Od m j y₀) → g = x ∧ (Ev m j (y - w) ∨ Od m j (y - w)) := by
      intro g y y₀ hg h1 h2
      rw [q1] at h1
      obtain ⟨h3, h4⟩ := col hg n8 h1
      have h5 : (m : ℤ) ∣ y₀ - (y - w) := by rw [← Int.dvd_neg]; convert h4 using 1; ring
      exact ⟨h3, h2.imp (Ev.per h5) (Od.per h5)⟩
    have end' : ∀ {g g' : ℕ} {z : ℤ} {i : ℤ} {E : ℤ → Prop}, (∀ y y', (m : ℤ) ∣ y - y' → E y → E y')
        →
        g < d → g' < d → (∀ y, pt s q i y = pt s p g' (y + z)) → ∀ {y y₀ : ℤ},
          pt s p g y = pt s q i y₀ → E y₀ → g = g' ∧ E (y - z) := by
      intro g g' z i E per hg hg' h0 y y₀ h1 h2
      rw [h0] at h1
      obtain ⟨h3, h4⟩ := col hg hg' h1
      exact ⟨h3, per _ _ (by rw [← Int.dvd_neg]; convert h4 using 1; ring) h2⟩
    have pe : ∀ y y', (m : ℤ) ∣ y - y' → Ev m j y → Ev m j y' := fun _ _ => Ev.per
    have po : ∀ y y', (m : ℤ) ∣ y - y' → Od m j y → Od m j y' := fun _ _ => Od.per
    rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · refine ⟨Ev m j, Od m j, pe, po, fun g hg y hy => ?_, h3, h4, Or.inl ⟨rfl, rfl, h1, h2⟩⟩
      rw [← pt_add] at hy
      obtain ⟨y₀, ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩⟩ := posts_pairs T' hd hm hjm hy
      · exact Or.inl (end' pe hg (g' := 2) (by omega) h1 h5 h6)
      · exact Or.inr (Or.inl (mid hg h5 h6))
      · exact Or.inr (Or.inr (end' po hg (by omega) h2 h5 h6))
    · refine ⟨Od m j, Ev m j, po, pe, fun g hg y hy => ?_, h3, h4, Or.inr ⟨rfl, rfl, h1, h2⟩⟩
      rw [← pt_add] at hy
      obtain ⟨y₀, ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩⟩ := posts_pairs T' hd hm hjm hy
      · exact Or.inr (Or.inr (end' pe hg (by omega) h2 h5 h6))
      · exact Or.inr (Or.inl (mid hg h5 h6))
      · exact Or.inl (end' po hg (g' := 2) (by omega) h1 h5 h6)
  obtain ⟨E, F, pE, pF, sn, hE, hF, hor⟩ := seen
  -- the edges of `s` taken by the first bundle
  have own : ∀ g : ℕ, 1 ≤ g → g < d → ∀ y, (posts s p S).Adj (pt s p g y) (pt s p g (y + 1)) →
      chosen m d k lo hi u r g y ∨ chosen m d k lo hi u r (g - 1) y := by
    intro g h1 h2 y hy
    rw [post_iff T H hd hm, squares_nat h2, show (g : ℤ) - 1 = ((g - 1 : ℕ) : ℤ) by omega,
      squares_nat (by omega)] at hy
    exact hy
  have own0 : ∀ y, (posts s p S).Adj (pt s p (0 : ℕ) y) (pt s p (0 : ℕ) (y + 1)) →
      chosen m d k lo hi u r 0 y ∨ chosen m d k lo hi u r (d - 1) (y - c) := by
    intro y hy
    rwa [post_iff T H hd hm, squares_nat (by omega), squares_pred (by omega)] at hy
  have meet : ∀ v, (posts s p S).Adj v (v + s) → ¬ (posts s q S').Adj v (v + s) := by
    intro v h1 h2
    obtain ⟨i, y, rfl⟩ := T.surj v
    rw [T.pt_mod (by omega) i y] at h1 h2
    have hg : (i % d).toNat < d := by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
    generalize (i % d).toNat = g at *
    generalize y + i / d * c = z at *
    rw [pt_add] at h1 h2
    rcases sn g hg z h2 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · rcases own 2 (by omega) hg z h1 with h4 | h4
      · exact P.not_two h4
      · rcases h4 with ⟨h5, -⟩ | ⟨-, h5⟩ | ⟨h5, -⟩
        · omega
        · exact hE z h5 h3
        · unfold Used at h5; omega
    · rcases own g (by omega) hg z h1 with h4 | h4
      exacts [P.not_x.1 h4, P.not_x.2 h4]
    · have := hF z h3
      have := P.at_Y (own g (by omega) hg z h1)
      tauto
  have D' : Disjoint (posts s p S) (posts s q S') := by
    rw [disjoint_left]
    intro v v' h1 h2
    rcases (step_adj (T.step_ne hm)).1 (posts_le T hm h1) with rfl | rfl
    · exact meet v h1 h2
    · refine meet (v - s) ?_ ?_ <;> rw [sub_add_cancel]
      exacts [h1.symm, h2.symm]
  refine isHamiltonDecomposableInto_of_cuts T T' hd hm (cut_squares T H (by omega))
    (cut_squares T' H' (by omega)) D hG D'
    row
    (connected_pairs T' hd hm hj g₂ hjm) ?_
  -- the columns
  set K := (circulantGraph {s} \ posts s p S ⊔ rungs s p S) \ posts s q S' ⊔ rungs s q S'
  let ρ : ℕ → ℤ → K.ConnectedComponent := fun g y => K.connectedComponentMk (pt s p g y)
  have per : ∀ g y y', (m : ℤ) ∣ y - y' → ρ g y = ρ g y' := fun g y y' h' => by
    simp only [ρ]; rw [T.pt_eq.2 h']
  have wrap : ∀ y, ρ d y = ρ 0 (y + c) := fun y => by
    have := T.pt_shift 1 0 y
    rw [zero_add, one_mul, one_mul] at this
    simp only [ρ]; rw [this]; rfl
  have across : ∀ g < d, ∀ y, chosen m d k lo hi u r g y →
      ρ g y = ρ (g + 1) y ∧ ρ g (y + 1) = ρ (g + 1) (y + 1) := by
    intro g hg y hy
    have hy := (squares_nat (c := c) hg y).2 hy
    have go : ∀ z, (rungs s p S).Adj (pt s p g z) (pt s p (g + 1) z) → ρ g z = ρ (g + 1) z := by
      intro z hz
      refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inr ?_, fun h' => ?_⟩))
      · push_cast; exact hz
      · refine disjoint_left.1 (disjoint_step T hd hm) _ _ (rungs_le hz) ?_
        have := posts_le T' hm h'
        push_cast at this; exact this
    exact ⟨go y ((rung_iff T H hd).2 (Or.inl hy)),
      go (y + 1) ((rung_iff T H hd).2 (Or.inr (by rwa [add_sub_cancel_right])))⟩
  have across' : ∀ (g : ℕ), g < d → ∀ y, pairs m j g y →
      K.connectedComponentMk (pt s q g y) = K.connectedComponentMk (pt s q (g + 1) y) ∧
      K.connectedComponentMk (pt s q g (y + 1)) = K.connectedComponentMk (pt s q (g + 1) (y + 1)) :=
          by
    intro g hg y hy
    have hy := (squares_nat (c := c') hg y).2 hy
    exact ⟨ConnectedComponent.sound (Adj.reachable (Or.inr ((rung_iff T' H' hd).2 (Or.inl hy)))),
      ConnectedComponent.sound (Adj.reachable (Or.inr ((rung_iff T' H' hd).2
        (Or.inr (by rwa [add_sub_cancel_right])))))⟩
  have vert : ∀ g < d, ∀ y, ¬ (posts s p S).Adj (pt s p g y) (pt s p g (y + 1)) →
      ¬ (g = 2 ∧ E (y - a) ∨ g = x ∧ (Ev m j (y - w) ∨ Od m j (y - w)) ∨ g = Y ∧ F (y - b)) →
      ρ g y = ρ g (y + 1) := by
    intro g hg y h1 h2
    refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨Or.inl ⟨?_, h1⟩, fun h' =>
      h2 (sn g hg y h')⟩))
    rw [step_adj (T.step_ne hm), pt_add]
    exact Or.inl rfl
  have a0 : ∀ y, Ev m j y → K.connectedComponentMk (pt s q 0 y) = K.connectedComponentMk (pt s q 1
      y) ∧
      K.connectedComponentMk (pt s q 0 (y + 1)) = K.connectedComponentMk (pt s q 1 (y + 1)) :=
    fun y hy => by simpa using across' 0 (by omega) y (Or.inl ⟨rfl, hy⟩)
  have a1 : ∀ y, Od m j y → K.connectedComponentMk (pt s q 1 y) = K.connectedComponentMk (pt s q 2
      y) ∧
      K.connectedComponentMk (pt s q 1 (y + 1)) = K.connectedComponentMk (pt s q 2 (y + 1)) :=
    fun y hy => by simpa [one_add_one_eq_two] using across' 1 (by omega) y (Or.inr ⟨rfl, hy⟩)
  have shift : ∀ {g : ℕ} {z y y' : ℤ}, (m : ℤ) ∣ y - y' → ρ g (y + z) = ρ g (y' + z) :=
    fun h' => per _ _ _ (by convert h' using 1; ring)
  have xmid : ∀ y, ¬ Ev m j y → ¬ Od m j y → ρ x (y + w) = ρ x (y + 1 + w) := by
    intro y h1 h2
    rw [add_right_comm]
    refine vert x n8 (y + w) (fun h' => ?_) ?_
    · rcases own x (by omega) n8 _ h' with h4 | h4
      exacts [P.not_x.1 h4, P.not_x.2 h4]
    · rintro (⟨h3, -⟩ | ⟨-, h3⟩ | ⟨h3, -⟩)
      · omega
      · rw [add_sub_cancel_right] at h3; tauto
      · exact n9 h3
  have two : ∀ y, ¬ Od m k y → ¬ E (y - a) → ρ 2 y = ρ 2 (y + 1) := by
    intro y h1 h2
    refine vert 2 (by omega) y (fun h' => ?_) ?_
    · rcases own 2 (by omega) (by omega) _ h' with h4 | h4
      · exact P.not_two h4
      · rcases h4 with ⟨h5, -⟩ | ⟨-, h5⟩ | ⟨h5, -⟩
        · omega
        · exact h1 h5
        · unfold Used at h5; omega
    · rintro (⟨-, h3⟩ | ⟨h3, -⟩ | ⟨h3, -⟩)
      exacts [h2 h3, by omega, by omega]
  have cutl : ∀ g, lo ≤ g → g ≤ hi → ∀ y, (lo < g → ¬ (m : ℤ) ∣ y - r (g - 1)) →
      (g < hi → ¬ (m : ℤ) ∣ y - r g) →
      ¬ (posts s p S).Adj (pt s p g y) (pt s p g (y + 1)) := by
    intro g h1 h2 y h3 h4 h'
    rcases own g (by omega) (by omega) _ h' with
      (⟨h5, -⟩ | ⟨h5, -⟩ | ⟨h5, h6⟩) | (⟨h5, -⟩ | ⟨h5, -⟩ | ⟨h5, h6⟩)
    any_goals omega
    · exact h4 (by unfold Used at h5; omega) h6
    · exact h3 (by unfold Used at h5; omega) h6
  have final := columns_const (ρ := ρ) (m := m) (d := d) (k := k) (j := j) (x := x) (Y := Y)
    (lo := lo) (hi := hi) (u := u) (c := c) (a := a) (b := b) (w := w) (r := r) hk hkm hj hjm n2 n3
        n5
    P.cover per wrap (fun y hy => across 0 (by omega) y (Or.inl ⟨rfl, hy⟩))
    (fun y hy => across 1 (by omega) y (Or.inr (Or.inl ⟨rfl, hy⟩)))
    (fun g hg => across g (by omega) _ (Or.inr (Or.inr ⟨hg, by simp⟩)))
    (fun y h1 h2 => vert 0 (by omega) y (fun h' => by
      rcases own0 y h' with (⟨-, h5⟩ | ⟨h5, -⟩ | ⟨h5, h6⟩) | (⟨h5, -⟩ | ⟨h5, -⟩ | ⟨h5, h6⟩)
      · exact h1 h5
      · omega
      · unfold Used at h5; omega
      · omega
      · omega
      · exact h2 (by unfold Used at h5; omega) (by convert h6 using 1; ring)) (by omega))
    (fun y h1 h2 => vert 1 (by omega) y (fun h' => by
      rcases own 1 le_rfl (by omega) y h' with
        (⟨h5, -⟩ | ⟨-, h5⟩ | ⟨h5, h6⟩) | (⟨-, h5⟩ | ⟨h5, -⟩ | ⟨h5, h6⟩)
      · omega
      · exact h2 h5
      · unfold Used at h5; omega
      · exact h1 h5
      · omega
      · unfold Used at h5; omega) (by omega))
    (fun g h1 h2 h3 y h4 h5 => vert g (by omega) y (cutl g h1 h2 y h4 h5) (by
      have := P.cover x n8
      have hx : g ≠ x := by
        rintro rfl
        obtain ⟨f1, f2⟩ := P.free
        unfold Used at f1 f2
        omega
      omega))
    (fun g h1 h2 y h3 h4 => vert g (by omega) y (fun h' => by
      rcases own g (by omega) (by omega) _ h' with
        (⟨h5, -⟩ | ⟨h5, -⟩ | ⟨h5, h6⟩) | (⟨h5, -⟩ | ⟨h5, -⟩ | ⟨h5, h6⟩)
      any_goals omega
      exact h4 (by unfold Used at h5; omega) h6) (by
      have hx : g ≠ x := by
        rintro rfl
        have := P.free.1
        unfold Used at this
        omega
      omega)) ?_
  · refine (connected_iff _).2 ⟨fun v v' => ?_, ⟨0⟩⟩
    obtain ⟨i, z, rfl⟩ := T.surj v
    obtain ⟨i', z', rfl⟩ := T.surj v'
    have low : ∀ i : ℤ, (i % d).toNat ≤ d := fun i => by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega); omega
    rw [T.pt_mod (by omega) i, T.pt_mod (by omega) i']
    exact ConnectedComponent.exact ((final _ (low i) _).trans (final _ (low i') _).symm)
  · have vY : ∀ y, (lo < Y → ¬ (m : ℤ) ∣ y - r (Y - 1)) → (Y < hi → ¬ (m : ℤ) ∣ y - r Y) →
        ¬ F (y - b) → ρ Y y = ρ Y (y + 1) := fun y h1 h2 h3 =>
      vert Y (by omega) y (cutl Y n2 n3 y h1 h2) (by
        rintro (⟨h4, -⟩ | ⟨h4, -⟩ | ⟨-, h4⟩)
        exacts [by omega, n9 h4.symm, h3 h4])
    rcases hor with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
    · refine Or.inl ⟨⟨hj, hjm, fun _ _ => shift, fun _ _ => shift, fun _ _ => shift, fun y hy => ?_,
        fun y hy => ?_, xmid⟩, two, vY⟩
      · have := a0 y hy
        rwa [h1, h1, q1, q1] at this
      · have := a1 y hy
        rwa [h2, h2, q1, q1] at this
    · refine Or.inr ⟨⟨hj, hjm, fun _ _ => shift, fun _ _ => shift, fun _ _ => shift, fun y hy => ?_,
        fun y hy => ?_, xmid⟩, two, vY⟩
      · have := a0 y hy
        rwa [h2, h2, q1, q1] at this
      · have := a1 y hy
        rwa [h1, h1, q1, q1] at this

omit T' in
include T in
/-- By a plan, the first bundle becomes one tour. -/
theorem Plan.connected (P : Plan m d k c h e e' x Y lo hi u r st) (hd : 3 ≤ d) (hm : 3 ≤ m)
    (hk : 1 ≤ k) (hkm : 2 * k < m) (g₁ : Int.gcd c m = 2 * k + 1)
    (hh : ((2 * k + 1 : ℕ) : ℤ) ∣ h) :
    (graph s p \ rungs s p (squares d c (chosen m d k lo hi u r)) ⊔
      posts s p (squares d c (chosen m d k lo hi u r))).Connected := by
  have := P.lo3; have := P.hiu; have := P.loY; have := P.Yhi
  refine connected_row T (P.heights hkm hm) hd hm hk g₁ (fun y => ?_) (fun y => ?_) hh P.st2 P.std
      fun g h1 h2 => ?_
  · simp only [chosen, Used]; constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      exacts [h, by omega, by omega]
    · exact fun h => Or.inl ⟨trivial, h⟩
  · simp only [chosen, Used]; constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      exacts [by omega, h, by omega]
    · exact fun h => Or.inr (Or.inl ⟨trivial, h⟩)
  · convert P.tr g h1 h2 using 1
    funext y
    simp only [chosen, eq_iff_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
      exacts [by omega, by omega, h]
    · exact fun h => Or.inr (Or.inr h)

end join

end LiftedTours
