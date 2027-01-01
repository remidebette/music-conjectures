module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Balanced column trees and exact projections

Rows and columns can have different index types. At each node, actual children
are indexed by all of Fin n. Only columns newly entering the column piece
must have the geometric progression property. No orthogonality of K or
uniformity of the numbers of leaves under different children is assumed.
-/

@[expose] public section

noncomputable section
namespace A11.Tree

open Finset Matrix

variable {X Y 𝕜 : Type*} [Field 𝕜]

/-- Local character calculation needed at a first entrance. -/
def Phase (K : Matrix X Y 𝕜) (y : Y) (U : Finset X) (V W : Finset Y)
    {n : ℕ} (digit : X → Fin n) : Prop :=
  ∀ z ∈ W, z ∉ V → ∃ c ω : 𝕜, ω ≠ 1 ∧ ω ^ n = 1 ∧
    ∀ x ∈ U, K x z = K x y * (c * ω ^ (digit x).val)

/-- For a single-child step with unchanged columns the test is empty. -/
theorem Phase.same (K : Matrix X Y 𝕜) (y : Y) (U : Finset X) (V : Finset Y)
    {n : ℕ} (d : X → Fin n) : Phase K y U V V d :=
  fun _ hz h ↦ (h hz).elim

/-- First difference on the reflected digit. Here stride = p^h, n = p.
Higher row digits disappear exactly because the ratio character is killed
by stride * n. An earlier difference need not meet this hypothesis. -/
theorem Phase.of_digit (K : Matrix X Y 𝕜) (y : Y) (U : Finset X) (V W : Finset Y)
    {n : ℕ} (d : X → Fin n) (row : X → ℕ) (base stride : ℕ)
    (hd : ∀ x ∈ U, ∃ t : ℕ, row x = base + stride * ((d x).val + n * t))
    (hr : ∀ z ∈ W, z ∉ V → ∃ c ν : 𝕜, ν ^ stride ≠ 1 ∧ ν ^ (stride * n) = 1 ∧
      ∀ x ∈ U, K x z = K x y * (c * ν ^ row x)) : Phase K y U V W d := by
  intro z hw hv
  obtain ⟨c, ν, hne, hpow, hx⟩ := hr z hw hv
  rw [pow_mul] at hpow
  refine ⟨c * ν ^ base, ν ^ stride, hne, hpow, ?_⟩
  intro x hu
  obtain ⟨t, ht⟩ := hd x hu
  rw [hx x hu, ht, pow_add, pow_mul, pow_add, pow_mul (ν ^ stride) n t, hpow,
    one_pow, mul_one, mul_assoc c]

variable [Fintype Y]

/-- The tree at a piece U,V for a fixed column y. A unary split is allowed.
The column piece after a split is identical for all children. -/
inductive Node (K : Matrix X Y 𝕜) (y : Y) : Finset X → Finset Y → Type _ where
  | leaf (x : X) : Node K y {x} univ
  | split (U : Finset X) (V W : Finset Y) (n : ℕ) (hn : n ≠ 0)
      (digit : X → Fin n) (hsub : V ⊆ W) (hp : Phase K y U V W digit)
      (child : ∀ i : Fin n, Node K y (U.filter fun x ↦ digit x = i) W) : Node K y U V

variable {K : Matrix X Y 𝕜} {y : Y} {U : Finset X} {V : Finset Y}

/-- The marked rectangle occurs as a node of this particular tree. -/
def Node.visits (A : Finset X) (B : Finset Y) :
    {U : Finset X} → {V : Finset Y} → Node K y U V → Prop
  | _, _, .leaf x => A = {x} ∧ B = univ
  | _, _, .split U V _ _ _ _ _ _ child =>
      (A = U ∧ B = V) ∨ ∃ i, (child i).visits A B

/-- L r U V records an admissible node with r digits still to read.
Crucially, a move is usable for *every* actual child. -/
structure Progress (K : Matrix X Y 𝕜) (y : Y) (L : ℕ → Finset X → Finset Y → Prop) : Prop where
  terminal : ∀ U V, L 0 U V → ∃ x, U = {x} ∧ V = univ
  advance : ∀ r U V, L (r + 1) U V →
    ∃ (n : ℕ) (d : X → Fin n) (W : Finset Y), n ≠ 0 ∧ V ⊆ W ∧ Phase K y U V W d ∧
      ∀ i, L r (U.filter fun x ↦ d x = i) W

/-- A specified initial path ending at the marked piece A,B. Its choice
of digit at a node also admits all the siblings along the route. -/
inductive Route (K : Matrix X Y 𝕜) (y : Y) (L : ℕ → Finset X → Finset Y → Prop)
    (A : Finset X) (B : Finset Y) : ℕ → Finset X → Finset Y → Prop where
  | stop (r : ℕ) (h : L r A B) : Route K y L A B r A B
  | step (r : ℕ) (U : Finset X) (V W : Finset Y) (n : ℕ) (hn : n ≠ 0)
      (d : X → Fin n) (hs : V ⊆ W) (hp : Phase K y U V W d)
      (h : L (r + 1) U V) (hc : ∀ i, L r (U.filter fun x ↦ d x = i) W)
      (i : Fin n) (tail : Route K y L A B r (U.filter fun x ↦ d x = i) W) :
      Route K y L A B (r + 1) U V

variable {L : ℕ → Finset X → Finset Y → Prop} {r : ℕ}

theorem Progress.build (hg : Progress K y L) (h : L r U V) :
    Nonempty (Node K y U V) := by
  induction r generalizing U V with
  | zero =>
    obtain ⟨x, rfl, rfl⟩ := hg.terminal U V h
    exact ⟨.leaf x⟩
  | succ r ih =>
    obtain ⟨n, d, W, hn, hs, hp, hc⟩ := hg.advance r U V h
    exact ⟨.split U V W n hn d hs hp (fun i ↦ Classical.choice (ih (hc i)))⟩

theorem Node.visits_self (t : Node K y U V) : t.visits U V := by
  cases t with
  | leaf => exact ⟨rfl, rfl⟩
  | split => exact Or.inl ⟨rfl, rfl⟩

/-- Graft the chosen branch back into all the sibling trees. -/
theorem Route.build {A : Finset X} {B : Finset Y} (path : Route K y L A B r U V)
    (hg : Progress K y L) : ∃ t : Node K y U V, t.visits A B := by
  induction path with
  | stop r h =>
    obtain ⟨t⟩ := hg.build h
    exact ⟨t, t.visits_self⟩
  | step r U V W n hn d hs hp h hc i _ ih =>
    obtain ⟨t, ht⟩ := ih
    let old : ∀ j, Node K y (U.filter fun x ↦ d x = j) W :=
      fun j ↦ Classical.choice (hg.build (hc j))
    let child := Function.update old i t
    have hi : child i = t := Function.update_self _ _ _
    refine ⟨.split U V W n hn d hs hp child, ?_⟩
    rw [Node.visits]
    exact Or.inr ⟨i, by rw [hi]; exact ht⟩

/-- Product of the arities on the path chosen by x. -/
def Node.denom : {U : Finset X} → {V : Finset Y} → Node K y U V → X → ℕ
  | _, _, .leaf _, _ => 1
  | _, _, .split _ _ _ n _ digit _ _ child, x => n * (child (digit x)).denom x

def Node.weight (t : Node K y U V) (x : X) : 𝕜 := (t.denom x : 𝕜)⁻¹

theorem Node.denom_ne (t : Node K y U V) (x : X) : t.denom x ≠ 0 := by
  induction t with
  | leaf => exact one_ne_zero
  | split U V W n hn d _ _ _ ih => exact mul_ne_zero hn (ih (d x))

theorem Node.weight_split (U : Finset X) (V W : Finset Y) (n : ℕ) (hn : n ≠ 0)
    (d : X → Fin n) (hs : V ⊆ W) (hp : Phase K y U V W d)
    (ch : ∀ i, Node K y (U.filter fun x ↦ d x = i) W)
    {x : X} {i : Fin n} (hi : d x = i) :
    (Node.split U V W n hn d hs hp ch).weight x = (n : 𝕜)⁻¹ * (ch i).weight x := by
  subst i
  simp only [weight, denom, Nat.cast_mul, mul_inv]

private theorem geometric {n : ℕ} {ω : 𝕜} (h : ω ≠ 1) (hpow : ω ^ n = 1) :
    (∑ i : Fin n, ω ^ i.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ω ^ i)]
  have hmul := geom_sum_mul ω n
  rw [hpow, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h)

/-- After the trace congruence. Work directly in any commutative
semiring, for example a quotient modulo a power of two. The area of each
child is the same unit m, so the shared column size is cancellable. -/
theorem Node.denom_eq_card_of_areas {S : Type*} [CommSemiring S] {m : S}
    (t : Node K y U V) (hm : IsUnit m)
    (ha : ∀ A B, t.visits A B → (A.card : S) * B.card = m)
    (x : X) (hx : x ∈ U) : (t.denom x : S) = U.card := by
  induction t with
  | leaf => simp [denom]
  | split U V W n hn d hs hp ch ih =>
    let C := fun i ↦ U.filter fun a ↦ d a = i
    have hac : ∀ i A B, (ch i).visits A B → (A.card : S) * B.card = m := by
      intro i A B h
      apply ha
      rw [visits]
      exact Or.inr ⟨i, h⟩
    have hc (i : Fin n) : ((C i).card : S) * W.card = m :=
      hac i _ _ (ch i).visits_self
    have hw : IsUnit (W.card : S) :=
      isUnit_of_mul_isUnit_right (show IsUnit (((C (d x)).card : S) * W.card) by
        rw [hc]; exact hm)
    have he (i : Fin n) : ((C i).card : S) = (C (d x)).card :=
      hw.mul_left_inj.mp ((hc i).trans (hc (d x)).symm)
    have hcard : U.card = ∑ i, (C i).card :=
      Finset.card_eq_sum_card_fiberwise (f := d) (s := U) (t := univ) fun _ _ ↦ mem_univ _
    have hrec : ((ch (d x)).denom x : S) = (C (d x)).card :=
      ih (d x) (hac (d x)) (mem_filter.mpr ⟨hx, rfl⟩)
    rw [denom, Nat.cast_mul, hrec, hcard, Nat.cast_sum]
    calc
      _ = ∑ _i : Fin n, ((C (d x)).card : S) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := sum_congr rfl fun i _ ↦ (he i).symm

variable [CharZero 𝕜]

theorem Node.weight_ne (t : Node K y U V) (x : X) : t.weight x ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (t.denom_ne x))

/-- Each child has equal total mass, even when the numbers of leaves differ. -/
theorem Node.mass (t : Node K y U V) : ∑ x ∈ U, t.weight x = 1 := by
  induction t with
  | leaf => simp [weight, denom]
  | split U V W n hn d hs hp ch ih =>
    rw [← Finset.sum_fiberwise U d]
    calc
      _ = ∑ _i : Fin n, (n : 𝕜)⁻¹ := by
        refine sum_congr rfl fun i _ ↦ ?_
        calc
          _ = (n : 𝕜)⁻¹ * ∑ x ∈ U.filter (fun x ↦ d x = i), (ch i).weight x := by
            rw [Finset.mul_sum]
            exact sum_congr rfl fun x hx ↦ weight_split U V W n hn d hs hp ch (mem_filter.mp hx).2
          _ = _ := by rw [ih i, mul_one]
      _ = 1 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]

/-- Induction at first entrance. If z is still outside the larger column
piece, recurse in every child. Otherwise use all n roots with equal mass. -/
theorem Node.cancel (t : Node K y U V) (hK : ∀ x, K x y ≠ 0)
    (z : Y) (hz : z ∉ V) : ∑ x ∈ U, t.weight x / K x y * K x z = 0 := by
  induction t with
  | leaf => exact (hz (mem_univ _)).elim
  | split U V W n hn d hs hp ch ih =>
    rw [← Finset.sum_fiberwise U d]
    by_cases hw : z ∈ W
    · obtain ⟨c, ω, hω, hpow, hf⟩ := hp z hw hz
      calc
        _ = ∑ i : Fin n, ((n : 𝕜)⁻¹ * c) * ω ^ i.val := by
          refine sum_congr rfl fun i _ ↦ ?_
          calc
            _ = ((n : 𝕜)⁻¹ * c * ω ^ i.val) *
                ∑ x ∈ U.filter (fun x ↦ d x = i), (ch i).weight x := by
              rw [Finset.mul_sum]
              refine sum_congr rfl fun x hx ↦ ?_
              obtain ⟨hu, hi⟩ := mem_filter.mp hx
              rw [hf x hu, ← mul_assoc, div_mul_cancel₀ _ (hK x),
                weight_split U V W n hn d hs hp ch hi, hi]
              ac_rfl
            _ = _ := by rw [(ch i).mass, mul_one]
        _ = 0 := by rw [← Finset.mul_sum, geometric hω hpow, mul_zero]
    · refine sum_eq_zero fun i _ ↦ ?_
      calc
        _ = (n : 𝕜)⁻¹ *
            ∑ x ∈ U.filter (fun x ↦ d x = i), (ch i).weight x / K x y * K x z := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun x hx ↦ ?_
          rw [weight_split U V W n hn d hs hp ch (mem_filter.mp hx).2, div_eq_mul_inv,
            div_eq_mul_inv]
          ac_rfl
        _ = 0 := by rw [ih i hw, mul_zero]

omit [CharZero 𝕜] in
theorem Node.visit_subset {A : Finset X} {B : Finset Y} (t : Node K y U V)
    (h : t.visits A B) : A ⊆ U := by
  induction t with
  | leaf x =>
    rw [visits] at h
    exact h.1 ▸ Subset.rfl
  | split U V W n hn d hs hp ch ih =>
    rw [visits] at h
    rcases h with ⟨ha, _⟩ | ⟨i, hi⟩
    · exact ha ▸ Subset.rfl
    · exact (ih i hi).trans (filter_subset _ _)

/-- Descending to a marked subtree rescales every one of its weights by
the same factor. Thus the cancellation also holds with the root weights. -/
theorem Node.cancel_at {A : Finset X} {B : Finset Y} (t : Node K y U V)
    (hK : ∀ x, K x y ≠ 0) (h : t.visits A B) (z : Y) (hz : z ∉ B) :
    ∑ x ∈ A, t.weight x / K x y * K x z = 0 := by
  induction t with
  | leaf x =>
    rw [visits] at h
    exact (hz (h.2.symm ▸ mem_univ z)).elim
  | split U V W n hn d hs hp ch ih =>
    rw [visits] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨i, hi⟩
    · exact (Node.split _ _ _ _ hn d hs hp ch).cancel hK z hz
    · calc
        _ = (n : 𝕜)⁻¹ * ∑ x ∈ A, (ch i).weight x / K x y * K x z := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun x hx ↦ ?_
          have hd := (mem_filter.mp ((ch i).visit_subset hi hx)).2
          rw [weight_split U V W n hn d hs hp ch hd, div_eq_mul_inv, div_eq_mul_inv]
          ac_rfl
        _ = 0 := by rw [ih i hi, mul_zero]

variable [Fintype X] [DecidableEq Y]

/-- A whole tree gives one row of the left inverse. -/
theorem Node.dual_row (t : Node K y univ {y}) (hK : ∀ x, K x y ≠ 0) :
    (fun x ↦ t.weight x / K x y) ᵥ* K = Pi.single y 1 := by
  funext z
  rw [vecMul_apply_eq_sum]
  by_cases hz : z = y
  · subst z
    simp only [div_mul_cancel₀ _ (hK _), Pi.single_eq_same]
    exact t.mass
  · rw [Pi.single_eq_of_ne hz]
    exact t.cancel hK z (by simpa using hz)

/-- Each column may have its own tree. -/
def dual (trees : ∀ y, Node K y univ {y}) : Matrix Y X 𝕜 :=
  Matrix.of fun y x ↦ (trees y).weight x / K x y

variable [DecidableEq X]

theorem dual_inverse (trees : ∀ y, Node K y univ {y})
    (hK : ∀ x y, K x y ≠ 0) (hcard : Fintype.card X = Fintype.card Y) :
    dual trees * K = 1 ∧ K * dual trees = 1 := by
  have hl : dual trees * K = 1 := by
    ext y z
    change ((fun x ↦ (trees y).weight x / K x y) ᵥ* K) z = _
    rw [(trees y).dual_row (fun x ↦ hK x y), Matrix.one_apply]
    by_cases h : z = y
    · simp [h]
    · rw [Pi.single_eq_of_ne h, ite_eq_right (Ne.symm h)]
  exact ⟨hl, (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).mpr hl⟩

variable {R : Matrix Y X 𝕜}

/-- Any tree for y, including one prescribed to pass through a given
rectangle, has the same weights. K x y need not be a unit complex phase. -/
theorem Node.entry (t : Node K y univ {y}) (hK : ∀ x, K x y ≠ 0)
    (hKR : K * R = 1) (x : X) : R y x = t.weight x / K x y := by
  have h := congrArg (fun v : Y → 𝕜 ↦ v ᵥ* R) (t.dual_row hK)
  simp only [vecMul_vecMul, hKR, vecMul_one, single_vecMul, one_smul] at h
  exact (congrFun h x).symm

theorem Node.weight_eq (t : Node K y univ {y}) (hK : ∀ x, K x y ≠ 0)
    (hKR : K * R = 1) (x : X) : t.weight x = R y x * K x y := by
  rw [t.entry hK hKR, div_mul_cancel₀ _ (hK x)]

/-- A tree through the marked rectangle can depend on y. -/
def Through (K : Matrix X Y 𝕜) (U : Finset X) (V : Finset Y) : Prop :=
  ∀ y ∈ V, ∃ t : Node K y univ {y}, t.visits U V

def cut (k : Type*) [Field k] {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    Matrix ι ι k := diagonal fun i ↦ if i ∈ A then 1 else 0

omit [Fintype Y] [DecidableEq Y] [CharZero 𝕜] in
theorem cut_mul (U : Finset X) (K : Matrix X Y 𝕜) (x : X) (y : Y) :
    (cut 𝕜 U * K) x y = if x ∈ U then K x y else 0 := by
  rw [cut, Matrix.diagonal_mul]
  by_cases h : x ∈ U <;> simp [h]

omit [Fintype X] [DecidableEq X] [CharZero 𝕜] in
theorem mul_cut (K : Matrix X Y 𝕜) (V : Finset Y) (x : X) (y : Y) :
    (K * cut 𝕜 V) x y = if y ∈ V then K x y else 0 := by
  rw [cut, Matrix.mul_diagonal]
  by_cases h : y ∈ V <;> simp [h]

omit [Fintype Y] [DecidableEq Y] [CharZero 𝕜] in
theorem cut_sum (R : Matrix Y X 𝕜) (U : Finset X) (K : Matrix X Y 𝕜) (y z : Y) :
    (R * cut 𝕜 U * K) y z = ∑ x ∈ U, R y x * K x z := by
  rw [Matrix.mul_apply]
  simp only [mul_cut, ite_mul, zero_mul, ← Finset.sum_filter]
  simp

/-- The exterior columns disappear, even before K is known to be orthogonal. -/
theorem Through.block (ht : Through K U V) (hK : ∀ x y, K x y ≠ 0)
    (hKR : K * R = 1) :
    cut 𝕜 V * (R * cut 𝕜 U * K) * cut 𝕜 V = cut 𝕜 V * (R * cut 𝕜 U * K) := by
  ext y z
  rw [mul_cut, cut_mul]
  by_cases hz : z ∈ V
  · rw [ite_eq_left hz]
  rw [ite_eq_right hz]
  by_cases hy : y ∈ V
  · rw [ite_eq_left hy, cut_sum]
    obtain ⟨t, h⟩ := ht y hy
    simp_rw [t.entry (fun x ↦ hK x y) hKR]
    exact (t.cancel_at (fun x ↦ hK x y) h z hz).symm
  · rw [ite_eq_right hy]

omit [CharZero 𝕜] [DecidableEq X] in
/-- Algebraic step independent of the tree and of the characteristic.
From the two one-sided vanishings, (EF)^2 = FE. For an outer product,
(EF)^2 = tr(EF) • EF. Cyclicity of trace and FE ≠ 0 finish. -/
theorem rank_one_commute (E F : Matrix X X 𝕜) (h₁ : F * E * F = F * E)
    (h₂ : E * F * E = F * E) (h₀ : F * E ≠ 0)
    (hr : ∃ a b, E * F = vecMulVec a b) :
    E * F = F * E ∧ (E * F).trace = 1 := by
  have hs : (E * F).trace • (E * F) = F * E := by
    calc
      _ = E * F * (E * F) := by
        obtain ⟨a, b, h⟩ := hr
        rw [h, trace_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_comm a b]
      _ = F * E := by rw [← Matrix.mul_assoc, h₂, h₁]
  have hn : (E * F).trace ≠ 0 := by
    intro h
    rw [h, zero_smul] at hs
    exact h₀ hs.symm
  have ht : (E * F).trace = 1 := by
    have he := congrArg Matrix.trace hs
    rw [trace_smul, smul_eq_mul, trace_mul_comm F E] at he
    exact mul_left_cancel₀ hn (he.trans (mul_one _).symm)
  rw [ht, one_smul] at hs
  exact ⟨hs, ht⟩

/-- The rectangle factors on the row and column pieces alone. -/
def Factors (K : Matrix X Y 𝕜) (U : Finset X) (V : Finset Y) : Prop :=
  ∃ a : X → 𝕜, ∃ b : Y → 𝕜, ∀ x ∈ U, ∀ y ∈ V, K x y = a x * b y

omit [CharZero 𝕜] in
theorem Factors.outer (hf : Factors K U V) (R : Matrix Y X 𝕜) :
    ∃ a b, cut 𝕜 U * (K * cut 𝕜 V * R) = vecMulVec a b := by
  obtain ⟨a, b, h⟩ := hf
  let u := fun x ↦ if x ∈ U then a x else 0
  let v := fun y ↦ if y ∈ V then b y else 0
  have hm : cut 𝕜 U * K * cut 𝕜 V = vecMulVec u v := by
    ext x y
    rw [mul_cut, cut_mul, vecMulVec_apply]
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ V
      · simp [u, v, hx, hy, h x hx y hy]
      · simp [u, v, hx, hy]
    · simp [u, v, hx]
  exact ⟨u, v ᵥ* R, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, vecMulVec_mul]⟩

/-- Characteristic-zero commutation at a nonempty factorizable rectangle
visited by trees in both directions. No conjugate-transpose identity is used. -/
theorem commute_trace (hK : ∀ x y, K x y ≠ 0) (hKR : K * R = 1) (hRK : R * K = 1)
    (hu : U.Nonempty) (hv : V.Nonempty) (hf : Factors K U V)
    (ht : Through K U V) (ht' : Through Kᵀ V U) :
    let E := cut 𝕜 U
    let F := K * cut 𝕜 V * R
    E * F = F * E ∧ (E * F).trace = 1 := by
  let E := cut 𝕜 U
  let F := K * cut 𝕜 V * R
  have h₁ : F * E * F = F * E := by
    have h := congrArg (fun M : Matrix Y Y 𝕜 ↦ K * M * R) (ht.block hK hKR)
    simpa only [E, F, Matrix.mul_assoc, hKR, Matrix.mul_one] using h
  have h₂ : E * F * E = F * E := by
    have htK : Kᵀ * Rᵀ = 1 := by rw [← transpose_mul, hRK, transpose_one]
    have h := congrArg Matrix.transpose (ht'.block (fun y x ↦ hK x y) htK)
    simpa only [E, F, cut, transpose_mul, diagonal_transpose,
      transpose_transpose, Matrix.mul_assoc] using h
  have h₀ : F * E ≠ 0 := by
    intro h
    have hz : cut 𝕜 V * R * cut 𝕜 U = 0 := by
      have hh := congrArg (fun M : Matrix X X 𝕜 ↦ R * M) h
      simpa only [E, F, ← Matrix.mul_assoc, hRK, Matrix.one_mul, Matrix.mul_zero] using hh
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    obtain ⟨t, _⟩ := ht y hy
    have hxy := congrArg (fun M : Matrix Y X 𝕜 ↦ M y x) hz
    simp only [mul_cut, cut_mul, ite_eq_left hx, ite_eq_left hy, Matrix.zero_apply] at hxy
    rw [t.entry (fun x ↦ hK x y) hKR] at hxy
    exact div_ne_zero (t.weight_ne x) (hK x y) hxy
  exact rank_one_commute E F h₁ h₂ h₀ (hf.outer R)

/-- Combined interface: build the inverse and use it at every certified
rectangle, without requiring a single tree to visit every rectangle. -/
theorem inverse_and_rectangles (K : Matrix X Y 𝕜) (hK : ∀ x y, K x y ≠ 0)
    (hcard : Fintype.card X = Fintype.card Y)
    (trees : ∀ y, Node K y univ {y}) :
    ∃ R : Matrix Y X 𝕜, R * K = 1 ∧ K * R = 1 ∧
      (∀ y (t : Node K y univ {y}) x, t.weight x = R y x * K x y) ∧
      ∀ (U : Finset X) (V : Finset Y), U.Nonempty → V.Nonempty →
        Factors K U V → Through K U V → Through Kᵀ V U →
        let E := cut 𝕜 U
        let F := K * cut 𝕜 V * R
        E * F = F * E ∧ (E * F).trace = 1 := by
  obtain ⟨hRK, hKR⟩ := dual_inverse trees hK hcard
  exact ⟨dual trees, hRK, hKR, fun y t x ↦ t.weight_eq (fun i ↦ hK i y) hKR x,
    fun _ _ ↦ commute_trace hK hKR hRK⟩

end A11.Tree
