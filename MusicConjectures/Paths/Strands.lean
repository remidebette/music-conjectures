module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Strands: tours cut and tied again

Every point of `A` stands for a strand with two ends, `(a, false)` below and `(a, true)` above. A
permutation `π` ties the upper end of `a` to the lower end of `π a` (`tie`). A map `σ` on the ends,
its own inverse, says how the ends are joined inside: at the start each strand is whole, and
`exch σ a b` cuts the strands `a` and `b` and joins the two lower ends, and the two upper ends.
Following `tie` and `σ` in turn gives closed tours; `One` says that there is only one.

* `Inv.of_merge`: an exchange between two tours makes one of them.
* `Inv.of_same`: an exchange between two strands that are passed in the same direction joins
  nothing and separates nothing.
* **`one_or_one`**: if there is one tour, and `a`, `b`, `c` are three strands whole at two heights
  that follow each other, then exchange `a b` at the first height and `b c` at the second, or
  `c b` at the first and `b a` at the second: one of the two leaves one tour.

This is our own; `Layers.lean` in `KnownResultsPaperLib` has the graphs it is used for.
-/

@[expose] public section

namespace Strands

variable {A : Type*}

/-- The upper end of `a` is tied to the lower end of `π a`. -/
def tie (π : Equiv.Perm A) (e : A × Bool) : A × Bool :=
  if e.2 then (π e.1, false) else (π.symm e.1, true)

theorem tie_tie (π : Equiv.Perm A) (e : A × Bool) : tie π (tie π e) = e := by
  rcases e with ⟨a, _ | _⟩ <;> simp [tie]

/-- `P` takes one value on each tour. -/
def Inv (π : Equiv.Perm A) (σ : A × Bool → A × Bool) (P : A × Bool → Bool) : Prop :=
  (∀ e, P (tie π e) = P e) ∧ ∀ e, P (σ e) = P e

/-- There is only one tour. -/
def One (π : Equiv.Perm A) (σ : A × Bool → A × Bool) : Prop :=
  ∀ P, Inv π σ P → ∀ e e', P e = P e'

/-- `O` tells the ends where a strand is entered from those where it is left. -/
def Orient (π : Equiv.Perm A) (σ : A × Bool → A × Bool) (O : A × Bool → Bool) : Prop :=
  (∀ e, O (tie π e) = !O e) ∧ ∀ e, O (σ e) = !O e

/-- The strand `a` is whole. -/
def Whole (σ : A × Bool → A × Bool) (a : A) : Prop := ∀ β, σ (a, β) = (a, !β)

/-- **Follow the ends** from `e` in `S` until `S` is met again: the end `e'` found there is on the
same tour, and passed in the other direction. -/
theorem partner {E : Type*} [Finite E] {τ σ : E → E} (hτ : ∀ e, τ (τ e) = e)
    (hσ : ∀ e, σ (σ e) = e) {S : Set E} (hS : ∀ e ∈ S, σ e ∈ S) {O : E → Bool}
    (oτ : ∀ e, O (τ e) = !O e) (oσ : ∀ e, e ∉ S → O (σ e) = !O e) {e : E} (he : e ∈ S) :
    ∃ e' ∈ S, O e' = !O e ∧
      ∀ P : E → Bool, (∀ e, P (τ e) = P e) → (∀ e, e ∉ S → P (σ e) = P e) → P e' = P e := by
  classical
  have hi : Function.Injective (σ ∘ τ) :=
    (Function.LeftInverse.injective hσ).comp (Function.LeftInverse.injective hτ)
  have ex : ∃ k, τ ((σ ∘ τ)^[k] e) ∈ S := by
    obtain ⟨m, h0, hm⟩ := hi.mem_periodicPts e
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨k, ?_⟩
    have : σ (τ ((σ ∘ τ)^[k] e)) = e := by
      have := hm.eq
      rwa [Function.iterate_succ_apply'] at this
    rw [← hσ (τ _), this]
    exact hS e he
  have walk : ∀ k ≤ Nat.find ex, O ((σ ∘ τ)^[k] e) = O e ∧
      ∀ P : E → Bool, (∀ e, P (τ e) = P e) → (∀ e, e ∉ S → P (σ e) = P e) →
        P ((σ ∘ τ)^[k] e) = P e := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨rfl, fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have out := Nat.find_min ex (show k < Nat.find ex by omega)
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨?_, fun P p1 p2 => ?_⟩
      · rw [Function.comp_apply, oσ _ out, oτ, h1, Bool.not_not]
      · rw [Function.comp_apply, p2 _ out, p1, h2 P p1 p2]
  obtain ⟨h1, h2⟩ := walk _ le_rfl
  exact ⟨_, Nat.find_spec ex, by rw [oτ, h1], fun P p1 p2 => by rw [p1, h2 P p1 p2]⟩

/-- On each tour, the ends in `S` are an even number. -/
theorem even_ends {E : Type*} [Fintype E] [DecidableEq E] {τ σ : E → E} (hτ : ∀ e, τ (τ e) = e)
    (hσ : ∀ e, σ (σ e) = e) (nτ : ∀ e, τ e ≠ e) (nσ : ∀ e, σ e ≠ e) (S : Finset E)
    (hS : ∀ e ∈ S, σ e ∈ S) {P : E → Bool} (p1 : ∀ e, P (τ e) = P e)
    (p2 : ∀ e, e ∉ S → P (σ e) = P e) : ∑ e ∈ S, (if P e then 1 else 0 : ZMod 2) = 0 := by
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have h1 : ∑ e, (if P e then 1 else 0 : ZMod 2) = 0 :=
    Finset.sum_involution (fun e _ => τ e) (fun e _ => by rw [p1]; exact two _)
      (fun e _ _ => nτ e) (fun _ _ => Finset.mem_univ _) fun e _ => hτ e
  have h2 : ∑ e ∈ Sᶜ, (if P e then 1 else 0 : ZMod 2) = 0 :=
    Finset.sum_involution (fun e _ => σ e)
      (fun e h => by rw [p2 e (Finset.mem_compl.1 h)]; exact two _)
      (fun e _ _ => nσ e)
      (fun e h => Finset.mem_compl.2 fun h' => Finset.mem_compl.1 h (hσ e ▸ hS _ h'))
      fun e _ => hσ e
  rw [← Finset.sum_add_sum_compl S, h2, add_zero] at h1
  exact h1

variable [DecidableEq A]

/-- Cut the strands `a` and `b`, and join the two lower ends, and the two upper ends. -/
def exch (σ : A × Bool → A × Bool) (a b : A) (e : A × Bool) : A × Bool :=
  if e.1 = a then (b, e.2) else if e.1 = b then (a, e.2) else σ e

variable {π : Equiv.Perm A} {σ : A × Bool → A × Bool} {a b c : A}

theorem exch_left (β : Bool) : exch σ a b (a, β) = (b, β) := by simp [exch]

theorem exch_right (hab : a ≠ b) (β : Bool) : exch σ a b (b, β) = (a, β) := by
  simp [exch, hab.symm]

theorem exch_of_ne {e : A × Bool} (h1 : e.1 ≠ a) (h2 : e.1 ≠ b) : exch σ a b e = σ e := by
  simp [exch, h1, h2]

/-- The joining is its own inverse and joins no end to itself. -/
structure Joining (σ : A × Bool → A × Bool) : Prop where
  inv : ∀ e, σ (σ e) = e
  ne : ∀ e, σ e ≠ e

omit [DecidableEq A] in
theorem Joining.fst_ne (h : Joining σ) (ha : Whole σ a) {e : A × Bool} (he : e.1 ≠ a) :
    (σ e).1 ≠ a := by
  intro h'
  have : σ (σ e) = (a, !(σ e).2) := by rw [← ha, ← h']
  rw [h.inv] at this
  exact he (by rw [this])

theorem Joining.exch (h : Joining σ) (hab : a ≠ b) (ha : Whole σ a) (hb : Whole σ b) :
    Joining (exch σ a b) := by
  constructor <;> rintro ⟨x, β⟩ <;> by_cases h1 : x = a
  · subst h1; rw [exch_left, exch_right hab]
  · by_cases h2 : x = b
    · subst h2; rw [exch_right hab, exch_left]
    · rw [exch_of_ne (e := (x, β)) h1 h2, exch_of_ne (h.fst_ne ha h1) (h.fst_ne hb h2), h.inv]
  · subst h1; rw [exch_left]; exact fun h => hab (congrArg Prod.fst h).symm
  · by_cases h2 : x = b
    · subst h2; rw [exch_right hab]; exact fun h => hab (congrArg Prod.fst h)
    · rw [exch_of_ne (e := (x, β)) h1 h2]; exact h.ne _

theorem Whole.exch (hc : Whole σ c) (h1 : c ≠ a) (h2 : c ≠ b) : Whole (exch σ a b) c := fun β => by
  rw [exch_of_ne h1 h2, hc]

section merge

variable [Finite A] {O P : A × Bool → Bool}

omit [Finite A] in
/-- Outside the two strands an exchange changes nothing. -/
theorem Inv.off (hP : Inv π (exch σ a b) P) {e : A × Bool}
    (he : e ∉ {e : A × Bool | e.1 = a ∨ e.1 = b}) : P (σ e) = P e := by
  simp only [Set.mem_ofPred_eq, not_or] at he
  rw [← exch_of_ne (σ := σ) he.1 he.2, hP.2]

omit [DecidableEq A] [Finite A] in
theorem closed (ha : Whole σ a) (hb : Whole σ b) :
    ∀ e ∈ {e : A × Bool | e.1 = a ∨ e.1 = b}, σ e ∈ {e : A × Bool | e.1 = a ∨ e.1 = b} := by
  rintro ⟨x, β⟩ (h | h) <;> simp only at h <;> subst h
  · left; rw [ha]
  · right; rw [hb]

omit [Finite A] in
/-- What is left to check on the two strands. -/
theorem Inv.of_ends (hP : Inv π (exch σ a b) P) (ha : Whole σ a) (hb : Whole σ b)
    (h1 : P (a, true) = P (a, false)) (h2 : P (b, true) = P (b, false)) : Inv π σ P := by
  refine ⟨hP.1, fun e => ?_⟩
  by_cases he : e ∈ {e : A × Bool | e.1 = a ∨ e.1 = b}
  · obtain ⟨x, β⟩ := e
    rcases he with h | h <;> simp only at h <;> subst h
    · rw [ha]; cases β <;> simp [h1]
    · rw [hb]; cases β <;> simp [h2]
  · exact hP.off he

/-- **Merging.** `Z` tells the tours of `a` and `b` apart: after the exchange they are one, and no
other tours are joined or cut. -/
theorem Inv.of_merge (hj : Joining σ) (hO : Orient π σ O) (ha : Whole σ a) (hb : Whole σ b)
    {Z : A × Bool → Bool} (hZ : Inv π σ Z) (hab : Z (a, false) ≠ Z (b, false))
    (hP : Inv π (exch σ a b) P) : Inv π σ P := by
  have oa : O (a, true) = !O (a, false) := by rw [← hO.2, ha]; rfl
  have ob : O (b, true) = !O (b, false) := by rw [← hO.2, hb]; rfl
  have za : Z (a, true) = Z (a, false) := by rw [← hZ.2 (a, false), ha]; rfl
  have zb : Z (b, true) = Z (b, false) := by rw [← hZ.2 (b, false), hb]; rfl
  refine hP.of_ends ha hb ?_ ?_
  · obtain ⟨⟨x, β⟩, hx, h1, h2⟩ := partner (tie_tie π) hj.inv (closed ha hb) hO.1
      (fun e _ => hO.2 e) (e := (a, false)) (Or.inl rfl)
    have h3 := h2 Z hZ.1 fun e _ => hZ.2 e
    have h4 := h2 P hP.1 fun e he => hP.off he
    rcases hx with h | h <;> simp only at h <;> subst h <;> cases β
    · simp at h1
    · exact h4
    · exact absurd h3.symm hab
    · exact absurd (h3.symm.trans zb) hab
  · obtain ⟨⟨x, β⟩, hx, h1, h2⟩ := partner (tie_tie π) hj.inv (closed ha hb) hO.1
      (fun e _ => hO.2 e) (e := (b, false)) (Or.inr rfl)
    have h3 := h2 Z hZ.1 fun e _ => hZ.2 e
    have h4 := h2 P hP.1 fun e he => hP.off he
    rcases hx with h | h <;> simp only at h <;> subst h <;> cases β
    · exact absurd h3 hab
    · exact absurd (za.symm.trans h3) hab
    · simp at h1
    · exact h4

/-- **An exchange that changes nothing.** The two strands are passed in the same direction. -/
theorem Inv.of_same (hj : Joining σ) (hO : Orient π σ O) (ha : Whole σ a) (hb : Whole σ b)
    (hne : a ≠ b) (hab : O (a, false) = O (b, false)) (hP : Inv π (exch σ a b) P) :
    Inv π σ P := by
  have oa : O (a, true) = !O (a, false) := by rw [← hO.2, ha]; rfl
  have ob : O (b, true) = !O (b, false) := by rw [← hO.2, hb]; rfl
  have p0 : P (b, false) = P (a, false) := by rw [← hP.2 (a, false), exch_left]
  have p1 : P (b, true) = P (a, true) := by rw [← hP.2 (a, true), exch_left]
  have key : P (a, true) = P (a, false) := by
    obtain ⟨⟨x, β⟩, hx, h1, h2⟩ := partner (tie_tie π) hj.inv (closed ha hb) hO.1
      (fun e _ => hO.2 e) (e := (a, true)) (Or.inl rfl)
    have h4 := h2 P hP.1 fun e he => hP.off he
    rcases hx with h | h <;> simp only at h <;> subst h <;> cases β
    · exact h4.symm
    · simp at h1
    · exact h4.symm.trans p0
    · rw [oa, ob, hab] at h1; simp at h1
  exact hP.of_ends ha hb key (by rw [p0, p1, key])

end merge

section two

omit [DecidableEq A] in
/-- One tour, three strands `a`, `b`, `c` whole at two heights in a row. `Q` takes one value on
each piece that is left when all six are cut. If it does not tell the two outer ends of each of the
three apart, it takes one value on all of them. -/
theorem One.outer (hj : Joining σ) (h1 : One π σ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (wa : Whole σ a ∧ Whole σ (π a)) (wb : Whole σ b ∧ Whole σ (π b))
    (wc : Whole σ c ∧ Whole σ (π c)) (sep : ∀ x ∈ [a, b, c], ∀ y ∈ [a, b, c], π x ≠ y)
    {Q : A × Bool → Bool} (q1 : ∀ e, Q (tie π e) = Q e)
    (q2 : ∀ e : A × Bool, e.1 ∉ [a, b, c, π a, π b, π c] → Q (σ e) = Q e)
    (ea : Q (a, false) = Q (π a, true)) (eb : Q (b, false) = Q (π b, true))
    (ec : Q (c, false) = Q (π c, true)) :
    Q (a, false) = Q (b, false) ∧ Q (b, false) = Q (c, false) := by
  classical
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at sep
  obtain ⟨⟨s1, s2, s3⟩, ⟨s4, s5, s6⟩, s7, s8, s9⟩ := sep
  have hab' : π a ≠ π b := fun h => hab (π.injective h)
  have hac' : π a ≠ π c := fun h => hac (π.injective h)
  have hbc' : π b ≠ π c := fun h => hbc (π.injective h)
  let R : A × Bool → Bool := fun e =>
    if e = (a, true) ∨ e = (π a, false) then Q (a, false) else
    if e = (b, true) ∨ e = (π b, false) then Q (b, false) else
    if e = (c, true) ∨ e = (π c, false) then Q (c, false) else Q e
  have out : ∀ e : A × Bool, e.1 ≠ a → e.1 ≠ b → e.1 ≠ c → e.1 ≠ π a → e.1 ≠ π b →
      e.1 ≠ π c → R e = Q e := by
    rintro ⟨y, γ⟩ g1 g2 g3 g4 g5 g6
    simp only at g1 g2 g3 g4 g5 g6
    simp [R, g1, g2, g3, g4, g5, g6]
  have low : ∀ x β, x = a ∨ x = b ∨ x = c → R (x, β) = Q (x, false) := by
    rintro x β (rfl | rfl | rfl) <;> cases β <;>
      simp [R, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, s1.symm, s2.symm, s3.symm, s4.symm,
        s5.symm, s6.symm, s7.symm, s8.symm, s9.symm]
  have high : ∀ x β, x = a ∨ x = b ∨ x = c → R (π x, β) = Q (x, false) := by
    rintro x β (rfl | rfl | rfl) <;> cases β <;>
      simp [R, hab', hac', hbc', hab'.symm, hac'.symm, hbc'.symm, s1, s2, s3, s4, s5, s6, s7, s8,
        s9, ea, eb, ec]
  have hR : Inv π σ R := by
    constructor
    · rintro ⟨x, _ | _⟩
      · have : tie π (x, false) = (π.symm x, true) := rfl
        have h := q1 (x, false)
        rw [this] at h ⊢
        simp only [R, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, or_false, false_or,
          reduceCtorEq, Equiv.symm_apply_eq, h]
      · have : tie π (x, true) = (π x, false) := rfl
        have h := q1 (x, true)
        rw [this] at h ⊢
        simp only [R, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, or_false, false_or,
          reduceCtorEq, π.injective.eq_iff, h]
    · rintro ⟨x, β⟩
      by_cases hx : x ∈ [a, b, c, π a, π b, π c]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [wa.1, low _ _ (by simp), low _ _ (by simp)]
        · rw [wb.1, low _ _ (by simp), low _ _ (by simp)]
        · rw [wc.1, low _ _ (by simp), low _ _ (by simp)]
        · rw [wa.2, high _ _ (by simp), high _ _ (by simp)]
        · rw [wb.2, high _ _ (by simp), high _ _ (by simp)]
        · rw [wc.2, high _ _ (by simp), high _ _ (by simp)]
      · have h := q2 (x, β) hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
        rw [out (x, β) x1 x2 x3 x4 x5 x6, out _ (hj.fst_ne wa.1 x1) (hj.fst_ne wb.1 x2)
          (hj.fst_ne wc.1 x3) (hj.fst_ne wa.2 x4) (hj.fst_ne wb.2 x5) (hj.fst_ne wc.2 x6), h]
  have h := h1 R hR
  have g1 := h (a, false) (b, false)
  have g2 := h (b, false) (c, false)
  rw [low _ _ (by simp), low _ _ (by simp)] at g1 g2
  exact ⟨g1, g2⟩

/-- The finite part of `one_or_one`: two colourings of the six outer ends, `x, x, y, y, z, z` and
`y', x', x', z', z', y'`. -/
theorem outer_table (x y z x' y' z' : Bool)
    (par : ((x && y') ^^ (y && z') ^^ (x && x') ^^ (z && z') ^^ (y && x') ^^ (z && y')) = false)
    (out : ∀ f : Bool → Bool → Bool, f x y' = f y z' → f x x' = f z z' → f y x' = f z y' →
      f x y' = f x x' ∧ f x x' = f y x') : (x = y ∧ y = z) ∨ (x' = y' ∧ y' = z') := by
  have h1 := out (fun p q => p ^^ q)
  have h2 := out (fun p q => p && q)
  have h3 := out (fun p q => p && !q)
  have h4 := out (fun p q => !p && q)
  have h5 := out (fun p _ => p)
  have h6 := out (fun _ q => q)
  clear out
  cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;> simp_all

/-- **Two exchanges in a row, one of the two orders.** -/
theorem one_or_one [Finite A] (hj : Joining σ) (h1 : One π σ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (wa : Whole σ a ∧ Whole σ (π a)) (wb : Whole σ b ∧ Whole σ (π b))
    (wc : Whole σ c ∧ Whole σ (π c)) (sep : ∀ x ∈ [a, b, c], ∀ y ∈ [a, b, c], π x ≠ y) :
    One π (exch (exch σ a b) (π b) (π c)) ∨ One π (exch (exch σ c b) (π b) (π a)) := by
  have := Fintype.ofFinite A
  have sep' := sep
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at sep'
  obtain ⟨⟨s1, s2, s3⟩, ⟨s4, s5, s6⟩, s7, s8, s9⟩ := sep'
  have hab' : π a ≠ π b := fun h => hab (π.injective h)
  have hac' : π a ≠ π c := fun h => hac (π.injective h)
  have hbc' : π b ≠ π c := fun h => hbc (π.injective h)
  -- what both orders leave alone
  have off : ∀ {u v w : A}, (∀ x ∈ [u, v, w], x ∈ [a, b, c]) → ∀ {P : A × Bool → Bool},
      Inv π (exch (exch σ u v) (π v) (π w)) P →
      ∀ e : A × Bool, e.1 ∉ [a, b, c, π a, π b, π c] → P (σ e) = P e := by
    intro u v w hu P hP e he
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      not_or] at hu he
    have h := hP.2 e
    rwa [exch_of_ne (by grind) (by grind), exch_of_ne (by grind) (by grind)] at h
  have mid : ∀ {P : A × Bool → Bool}, (∀ e, P (tie π e) = P e) → ∀ x, P (π x, false) = P (x, true)
      :=
    fun hP x => hP (x, true)
  by_contra hcon
  simp only [not_or, One, not_forall] at hcon
  obtain ⟨⟨P, hP, e, e', he⟩, P', hP', f, f', hf⟩ := hcon
  have o1 := off (by simp) hP
  have o2 := off (by simp) hP'
  have m1 := fun x => mid hP.1 x
  have m2 := fun x => mid hP'.1 x
  have a1 : ∀ β, P (b, β) = P (a, β) := fun β => by
    have := hP.2 (a, β)
    rwa [exch_of_ne s4.symm s7.symm, exch_left] at this
  have a2 : ∀ β, P (π c, β) = P (π b, β) := fun β => by
    have := hP.2 (π b, β); rwa [exch_left] at this
  have a3 : P (π a, true) = P (π a, false) := by
    have := hP.2 (π a, false)
    rwa [exch_of_ne hab' hac', exch_of_ne s1 s2, wa.2] at this
  have a4 : P (c, true) = P (c, false) := by
    have := hP.2 (c, false)
    rwa [exch_of_ne s6.symm s9.symm, exch_of_ne hac.symm hbc.symm, wc.1] at this
  have b1 : ∀ β, P' (b, β) = P' (c, β) := fun β => by
    have := hP'.2 (c, β)
    rwa [exch_of_ne s6.symm s3.symm, exch_left] at this
  have b2 : ∀ β, P' (π a, β) = P' (π b, β) := fun β => by
    have := hP'.2 (π b, β); rwa [exch_left] at this
  have b3 : P' (π c, true) = P' (π c, false) := by
    have := hP'.2 (π c, false)
    rwa [exch_of_ne hbc'.symm hac'.symm, exch_of_ne s9 s8, wc.2] at this
  have b4 : P' (a, true) = P' (a, false) := by
    have := hP'.2 (a, false)
    rwa [exch_of_ne s4.symm s1.symm, exch_of_ne hac hab, wa.1] at this
  have hS : ∀ e ∈ ({a, b, c, π a, π b, π c} : Finset A) ×ˢ (Finset.univ : Finset Bool),
      σ e ∈ ({a, b, c, π a, π b, π c} : Finset A) ×ˢ (Finset.univ : Finset Bool) := by
    rintro ⟨x, β⟩ hx
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      and_true] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by simp [wa.1 β], by simp [wb.1 β], by simp [wc.1 β], by simp [wa.2 β],
      by simp [wb.2 β], by simp [wc.2 β]]
  have par := even_ends (tie_tie π) hj.inv
    (fun e => by rcases e with ⟨x, _ | _⟩ <;> simp [tie]) hj.ne _ hS
    (P := fun e => P e && P' e) (fun e => by simp only [hP.1, hP'.1]) (fun e he => by
      have he : e.1 ∉ [a, b, c, π a, π b, π c] := by simpa using he
      simp only [o1 e he, o2 e he])
  rw [Finset.sum_product] at par
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fintype.univ_bool, reduceCtorEq, not_or, hab, hac, hbc, hab', hac', hbc', s1.symm, s2.symm,
    s3.symm, s4.symm,
    s5.symm, s6.symm, s7.symm, s8.symm, s9.symm, not_false_eq_true, and_self, m1, m2] at par
  have full : ∀ {R : A × Bool → Bool}, (∀ e, R (tie π e) = R e) →
      (∀ e : A × Bool, e.1 ∉ [a, b, c, π a, π b, π c] → R (σ e) = R e) →
      (∀ x ∈ [a, b, c, π a, π b, π c], R (x, true) = R (x, false)) → ∀ e e', R e = R e' := by
    intro R r1 r2 r3
    refine h1 R ⟨r1, fun e => ?_⟩
    by_cases he : e.1 ∈ [a, b, c, π a, π b, π c]
    · have w : Whole σ e.1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h | h | h | h | h <;> rw [h]
        exacts [wa.1, wb.1, wc.1, wa.2, wb.2, wc.2]
      obtain ⟨x, β⟩ := e
      rw [w]
      cases β <;> simp [r3 x he]
    · exact r2 e he
  have x1 := a1 false
  have x2 := a1 true
  have x3 := a2 false
  have x4 := a2 true
  have y1 := b1 false
  have y2 := b1 true
  have y3 := b2 false
  have y4 := b2 true
  rw [m1, m1] at x3
  rw [m1] at a3
  rw [m2, m2] at y3
  rw [m2] at b3
  have t := outer_table (P (a, false)) (P (a, true)) (P (π b, true)) (P' (c, false))
    (P' (a, false)) (P' (π b, true)) ?_ ?_
  · rcases t with ⟨t1, t2⟩ | ⟨t1, t2⟩
    · refine he (full hP.1 o1 ?_ e e')
      simp only [List.forall_mem_cons, m1]
      exact ⟨t1.symm, (x2.trans t1.symm).trans x1.symm, a4, a3, t2.symm.trans x2.symm,
        x4.trans (t2.symm.trans (x2.symm.trans x3.symm)), by simp⟩
    · refine hf (full hP'.1 o2 ?_ f f')
      simp only [List.forall_mem_cons, m2]
      have l : P' (b, true) = P' (c, false) := y3.symm.trans (b4.trans t1.symm)
      exact ⟨b4, l.trans y1.symm, y2.symm.trans l, y4.trans (t2.symm.trans b4.symm),
        t2.symm.trans (b4.symm.trans y3), b3, by simp⟩
  · clear full o1 o2 off hS mid he hf m1 m2 a1 a2 b1 b2
    rw [x1, a3, x4, y1, y4, b3, ← y2, ← y3, b4, ← a4, x3, x2] at par
    revert par
    generalize P (a, false) = x, P (a, true) = y, P (π b, true) = z, P' (c, false) = x',
      P' (a, false) = y', P' (π b, true) = z'
    revert x y z x' y' z'
    decide
  · intro φ e1 e2 e3
    have := h1.outer hj hab hac hbc wa wb wc sep (Q := fun e => φ (P e) (P' e))
      (fun e => by simp only [hP.1, hP'.1]) (fun e he => by simp only [o1 e he, o2 e he])
      (by grind) (by grind) (by grind)
    grind

end two

end Strands
