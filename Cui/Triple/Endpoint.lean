module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The integer counting step of the one-axis case

Points in one fibre are separated at their first differing digit. The
branch set of each point records all such first differences. Its total
size is bounded in the manuscript by the determinant calculation. Here
that upper bound is a hypothesis. No determinant identity is assumed in
the purely local inequality.
-/

@[expose] public section

namespace TriplePriority.Endpoint
open Finset

variable {α : Type*} {p b : ℕ}

/-- A separating digit for two points belongs to both branch sets. -/
def Separates (F : Finset α) (d : Fin b → α → Fin p) (B : α → Finset (Fin b)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ i ∈ B x, i ∈ B y ∧ d i x ≠ d i y

/-- The local inequality and its equality case, without logarithms or real powers. -/
theorem fibre_count (hp : 2 < p) (F : Finset α) (d : Fin b → α → Fin p)
    (B : α → Finset (Fin b)) (h : Separates F d B) :
    2 * F.card ≤ p + ∑ x ∈ F, (B x).card ∧
      (2 * F.card = p + ∑ x ∈ F, (B x).card →
        F.card = p ∧ ∃ i, (∀ x ∈ F, B x = {i}) ∧ F.image (d i) = univ) := by
  classical
  by_cases hf : 1 < F.card
  · obtain ⟨a,ha,c,hc,hac⟩ := one_lt_card.mp hf
    have pos (x) (hx : x ∈ F) : 0 < (B x).card := by
      by_cases hxa : x = a
      · obtain ⟨i, hi, _⟩ := h x hx c hc (hxa ▸ hac)
        exact card_pos.mpr ⟨i,hi⟩
      obtain ⟨i, hi, _⟩ := h x hx a ha hxa
      exact card_pos.mpr ⟨i,hi⟩
    let S := F.filter fun x => (B x).card = 1
    have bound : 2 * F.card ≤ S.card + ∑ x ∈ F, (B x).card := by
      rw [show 2 * F.card = ∑ _x ∈ F, 2 by simp [Nat.mul_comm], show S = F.filter (fun x => (B x).card = 1) from rfl,
        card_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro x hx
      have := pos x hx
      split <;> omega
    by_cases hS : S.Nonempty
    · obtain ⟨z,hz⟩ := hS
      obtain ⟨hzF,hzB⟩ := mem_filter.mp hz
      obtain ⟨i,hi⟩ := card_eq_one.mp hzB
      have common (x) (hx : x ∈ S) : B x = {i} := by
        by_cases hxz : x = z
        · exact hxz ▸ hi
        obtain ⟨hxF,hxB⟩ := mem_filter.mp hx
        obtain ⟨j,hj,hj',_⟩ := h x hxF z hzF hxz
        have hji : j = i := mem_singleton.mp (hi ▸ hj')
        subst j
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj)
          (by simp [hxB])).symm
      have distinct (x) (hx : x ∈ S) (y) (hy : y ∈ F) (e : d i x = d i y) : x = y := by
        by_contra hne
        obtain ⟨j,hj,_,hn⟩ := h x (mem_filter.mp hx).1 y hy hne
        have hji : j = i := mem_singleton.mp ((common x hx) ▸ hj)
        exact hn (hji.symm ▸ e)
      have hcard : (S.image (d i)).card = S.card := card_image_iff.mpr
        (fun x hx y hy e => distinct x hx y (mem_filter.mp hy).1 e)
      have hle := card_le_univ (S.image (d i))
      rw [hcard, Fintype.card_fin] at hle
      refine ⟨by omega, fun he => ?_⟩
      have hfull : S.card = p := by omega
      have hcover : S.image (d i) = univ :=
        eq_univ_of_card _ (by rw [hcard, hfull, Fintype.card_fin])
      have hSF : F = S := by
        apply Subset.antisymm _ (filter_subset ..)
        intro y hy
        obtain ⟨x,hx,e⟩ := mem_image.mp (show d i y ∈ S.image (d i) by simp [hcover])
        exact distinct x hx y hy e ▸ hx
      rw [hSF]
      exact ⟨hfull, i, common, hcover⟩
    · have hzero := not_nonempty_iff_eq_empty.mp hS
      rw [hzero,card_empty] at bound
      constructor <;> omega
  · constructor <;> omega

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M : ℕ}

/-- Endpoint equality for any finite label set with at most M labels. -/
theorem axis_count (hp : 2 < p) (S : Finset α) (f : α → τ)
    (d : Fin b → α → Fin p) (B : α → Finset (Fin b))
    (hsep : ∀ j, Separates (S.filter (fun x => f x = j)) d B)
    (hm : S.card = p * M) (hM : Fintype.card τ ≤ M)
    (hbudget : (∑ x ∈ S, (B x).card) ≤ S.card) :
    Fintype.card τ = M ∧ (∑ x ∈ S, (B x).card) = S.card ∧
      ∀ j, let F := S.filter (fun x => f x = j)
           F.card = p ∧ ∃ i, (∀ x ∈ F, B x = {i}) ∧ F.image (d i) = univ := by
  let F (j) := S.filter (fun x => f x = j)
  have h j := fibre_count hp (F j) d B (hsep j)
  have hsize : (∑ j, 2 * (F j).card) = 2 * S.card := by
    simpa [F, Nat.mul_comm] using sum_fiberwise S f (fun _ => (2 : ℕ))
  have hcost : (∑ j, (p + ∑ x ∈ F j, (B x).card)) =
      p * Fintype.card τ + ∑ x ∈ S, (B x).card := by
    rw [sum_add_distrib, show (∑ _j : τ, p) = p * Fintype.card τ by simp [Nat.mul_comm]]
    exact congrArg (p * Fintype.card τ + ·) (sum_fiberwise S f (fun x => (B x).card))
  have hsum : (∑ j, 2 * (F j).card) ≤ ∑ j, (p + ∑ x ∈ F j, (B x).card) :=
    sum_le_sum fun j _ => (h j).1
  rw [hsize, hcost] at hsum
  have hmul := Nat.mul_le_mul_left p hM
  refine ⟨Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) (by omega), by omega, ?_⟩
  have he : (∑ j, 2 * (F j).card) = ∑ j, (p + ∑ x ∈ F j, (B x).card) := by
    rw [hsize,hcost]
    omega
  exact fun j => (h j).2 ((sum_eq_sum_iff_of_le (fun k _ => (h k).1)).mp he j (mem_univ _))

/-- Positions where the path to x has at least two occupied children.
Positions are ordered from least significant to most significant. -/
noncomputable def branches (S : Finset α) (f : α → τ) (d : Fin b → α → Fin p) (x : α) :
    Finset (Fin b) := by
  classical
  exact univ.filter fun i => ∃ y ∈ S, f y = f x ∧ d i y ≠ d i x ∧ ∀ j < i, d j y = d j x

omit [Fintype τ] in
/-- An actual digit tree gives the separation property whenever the digit
word distinguishes the points of each fibre. -/
theorem branches_separate (S : Finset α) (f : α → τ) (d : Fin b → α → Fin p)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → (∀ i, d i x = d i y) → x = y) (j : τ) :
    Separates (S.filter (fun x => f x = j)) d (branches S f d) := by
  classical
  intro x hx y hy hxy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have he := hx'.trans hy'.symm
  let D := univ.filter fun i => d i x ≠ d i y
  have hD : D.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hxy (hinj x hx y hy he h))
    exact ⟨i,mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := D.min' hD
  have hne : d i x ≠ d i y := (mem_filter.mp (min'_mem D hD)).2
  have pre (k) (hk : k < i) : d k x = d k y := by
    by_contra hn
    exact hk.not_ge (min'_le D k (mem_filter.mpr ⟨mem_univ _,hn⟩))
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, y, hy, he.symm, hne.symm,
            fun k hk => (pre k hk).symm⟩,
         mem_filter.mpr ⟨mem_univ _, x, hx, he, hne, pre⟩, hne⟩

/-- Endpoints of branch level i as a subset of the original points. -/
noncomputable def ends (S : Finset α) (B : α → Finset (Fin b)) (i : Fin b) : Finset α :=
  S.filter fun x => i ∈ B x

theorem sum_ends (S : Finset α) (B : α → Finset (Fin b)) :
    (∑ i, (ends S B i).card) = ∑ x ∈ S, (B x).card := by
  simp only [ends, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← card_filter]
  have he : univ.filter (fun i => i ∈ B x) = B x := by ext; simp
  rw [he]

/-- The counting part of §2.3. The two inputs on D are the endpoint
inclusion and the determinant bound. Each fibre has p points and uses
a full set of digits at a single level. Every endpoint bound is sharp. -/
theorem endpoints_sharp (hp : 2 < p) (S : Finset α) (f : α → τ)
    (d : Fin b → α → Fin p) (D : Fin b → ℕ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → (∀ i, d i x = d i y) → x = y)
    (hm : S.card = p * M) (hM : Fintype.card τ ≤ M)
    (he : ∀ i, (ends S (branches S f d) i).card ≤ D i)
    (hd : (∑ i, D i) ≤ S.card) :
    Fintype.card τ = M ∧ (∑ i, D i) = S.card ∧
    (∀ i, (ends S (branches S f d) i).card = D i) ∧
    ∀ j, let F := S.filter (fun x => f x = j)
         F.card = p ∧ ∃ i, (∀ x ∈ F, branches S f d x = {i}) ∧ F.image (d i) = univ := by
  have hle : (∑ i, (ends S (branches S f d) i).card) ≤ ∑ i, D i :=
    sum_le_sum (fun i _ => he i)
  have hb := hle.trans hd
  rw [sum_ends] at hb
  obtain ⟨hsize,hcount,hall⟩ := axis_count hp S f d (branches S f d)
    (branches_separate S f d hinj) hm hM hb
  have hsum := (sum_ends S (branches S f d)).trans hcount
  have hc : (∑ i, D i) = S.card := le_antisymm hd (hsum ▸ hle)
  have heq := (sum_eq_sum_iff_of_le (fun i _ => he i)).mp (hsum.trans hc.symm)
  exact ⟨hsize, hc, fun i => heq i (mem_univ _), hall⟩

end TriplePriority.Endpoint
