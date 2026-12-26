module

public import MusicConjectures.Chords.BCITwoQP
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Uniform symmetries of a web on a squarefree note clock

The setting of `notes/problems/bci-2m-squarefree-proof.md`, sections 1 and 4, for a finite family
`p 0, …, p (n - 1)` of pairwise coprime numbers (`Coprimes p`), the *levels*. Each is a prime,
except that `p 0` may be 4 (`LevelSizes p`): this covers the squarefree numbers of notes, and
`4 m` notes with `m` odd and squarefree (`notes/problems/bci-4m.md`). By the Chinese remainder
theorem the notes (and the blocks) of the note clock with `∏ p i` notes are the points
`x : ∀ i, ZMod (p i)` (`Pt p`), and adding 1 is adding the constant function `1`.

* `Agree m x y` : the points have the same coordinates before level `m` (one *`m`-fibre*).
* `Uniform f` : the `i`-th coordinate of `f x` is an affine function of `x i`, with an invertible
  multiplier `mu f i x` and a shift that depend only on the coordinates before `i`. These are the
  *normal form* of the paper proof: such a map keeps every system of fibres.
* `uniformWeb A` : the group of pairs (map of the notes, map of the blocks) of uniform bijections
  that keep the web of `A`, the relation `z - y ∈ A` (`TwoQP.KeepsWeb`).
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ}

/-- The points: one residue for each level of the family. -/
abbrev Pt (p : Fin n → ℕ) : Type := ∀ i, ZMod (p i)

/-- The levels are pairwise coprime. -/
abbrev Coprimes (p : Fin n → ℕ) : Prop := ∀ ⦃i j⦄, i ≠ j → (p i).Coprime (p j)

/-- Each level is a prime, except that the first may be 4. -/
class LevelSizes (p : Fin n → ℕ) : Prop where
  prime_or : ∀ i, (p i).Prime ∨ p i = 4 ∧ i.val = 0

instance {p : Fin n → ℕ} [h : ∀ i, Fact (p i).Prime] : LevelSizes p := ⟨fun i => .inl (h i).out⟩

/-- Distinct primes are coprime. -/
theorem coprimes_of_injective {p : Fin n → ℕ} [h : ∀ i, Fact (p i).Prime]
    (hp : Function.Injective p) : Coprimes p := fun _ _ hij =>
  (Nat.coprime_primes (h _).out (h _).out).2 fun h => hij (hp h)

section Levels

variable {p : Fin n → ℕ} [h : LevelSizes p]

theorem one_lt_level (i : Fin n) : 1 < p i := by
  rcases h.prime_or i with h | h
  · exact h.one_lt
  · omega

instance (i : Fin n) : Fact (1 < p i) := ⟨one_lt_level i⟩

instance (i : Fin n) : NeZero (p i) := ⟨(zero_lt_one.trans (one_lt_level i)).ne'⟩

/-- The levels after the first are primes. -/
theorem prime_of_pos {i : Fin n} (hi : 0 < i.val) : Fact (p i).Prime :=
  ⟨(h.prime_or i).resolve_right fun h => hi.ne' h.2⟩

theorem prime_of_lt {i j : Fin n} (hij : i < j) : Fact (p j).Prime :=
  prime_of_pos ((Nat.zero_le _).trans_lt hij)

end Levels

variable {p : Fin n → ℕ}

/-- Two points **agree** before level `m`: they lie in one `m`-fibre. -/
def Agree (m : ℕ) (x y : Pt p) : Prop := ∀ j : Fin n, j.val < m → x j = y j

namespace Agree

variable {m m' : ℕ} {x y z x' y' : Pt p}

theorem refl (m : ℕ) (x : Pt p) : Agree m x x := fun _ _ => rfl

theorem symm (h : Agree m x y) : Agree m y x := fun j hj => (h j hj).symm

theorem trans (h : Agree m x y) (h' : Agree m y z) : Agree m x z :=
  fun j hj => (h j hj).trans (h' j hj)

theorem mono (h : Agree m x y) (hm : m' ≤ m) : Agree m' x y := fun j hj => h j (hj.trans_le hm)

theorem add (h : Agree m x y) (h' : Agree m x' y') : Agree m (x + x') (y + y') :=
  fun j hj => by simp [h j hj, h' j hj]

theorem sub (h : Agree m x y) (h' : Agree m x' y') : Agree m (x - x') (y - y') :=
  fun j hj => by simp [h j hj, h' j hj]

theorem succ {i : Fin n} (h : Agree i x y) (hi : x i = y i) : Agree (i + 1) x y := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | h'
  · exact h j h'
  · obtain rfl := Fin.ext h'; exact hi

theorem eq (h : Agree n x y) : x = y := funext fun j => h j j.2

end Agree

theorem agree_zero (x y : Pt p) : Agree 0 x y := fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem agree_add_single {m : ℕ} {l : Fin n} (hl : m ≤ l) (x : Pt p) (c : ZMod (p l)) :
    Agree m x (x + Pi.single l c) := fun j hj => by
  have : j ≠ l := fun h => absurd (h ▸ hj) (not_lt.2 hl)
  simp [Pi.single_eq_of_ne this]

theorem agree_zero_single {m : ℕ} {l : Fin n} (hl : m ≤ l) (c : ZMod (p l)) :
    Agree m (0 : Pt p) (Pi.single l c) := by simpa using agree_add_single hl (0 : Pt p) c

/-! ### Uniform maps -/

/-- The **multiplier** of `f` at level `i`, at the point `x`: how much the `i`-th coordinate moves
when that of `x` moves by 1. -/
def mu (f : Pt p → Pt p) (i : Fin n) (x : Pt p) : ZMod (p i) := f (x + Pi.single i 1) i - f x i

/-- A **uniform** map: at each level, affine in the coordinate of that level, with an
invertible multiplier, the coefficients depending on the coordinates before that level only. -/
def Uniform (f : Pt p → Pt p) : Prop :=
  ∀ (i : Fin n) (x x' : Pt p), Agree i x x' →
    f x' i - f x i = mu f i x * (x' i - x i) ∧ IsUnit (mu f i x)

/-- A map affine at each level is uniform, with the multipliers given. -/
theorem uniform_of {f : Pt p → Pt p} (m : ∀ i, Pt p → ZMod (p i))
    (h : ∀ (i : Fin n) (x x' : Pt p), Agree i x x' → f x' i - f x i = m i x * (x' i - x i))
    (hm : ∀ i x, IsUnit (m i x)) :
    Uniform f ∧ ∀ i x, mu f i x = m i x := by
  have e : ∀ i x, mu f i x = m i x := fun i x => by
    rw [mu, h i x _ (agree_add_single le_rfl x 1)]; simp
  exact ⟨fun i x x' hx => ⟨by rw [e, h i x x' hx], by rw [e]; exact hm i x⟩, e⟩

namespace Uniform

variable {f g : Pt p → Pt p} {i : Fin n} {m : ℕ} {x x' : Pt p}

theorem sub_eq (hf : Uniform f) (h : Agree i x x') : f x' i - f x i = mu f i x * (x' i - x i) :=
  (hf i x x' h).1

theorem isUnit_mu (hf : Uniform f) (i : Fin n) (x : Pt p) : IsUnit (mu f i x) :=
  (hf i x x (.refl _ _)).2

/-- The multiplier depends on the coordinates before its level only. -/
theorem mu_congr (hf : Uniform f) (h : Agree i x x') : mu f i x = mu f i x' := by
  have h1 := hf.sub_eq h
  have h2 := hf.sub_eq (h.trans (agree_add_single le_rfl x' 1))
  rw [mu.eq_def f i x']
  simp only [Pi.add_apply, Pi.single_eq_same] at h2
  linear_combination h1 - h2

/-- Uniform maps keep the fibres. -/
theorem agree (hf : Uniform f) (h : Agree m x x') : Agree m (f x) (f x') := fun j hj => by
  have := hf.sub_eq (h.mono hj.le)
  rw [h j hj, sub_self, mul_zero, sub_eq_zero] at this
  exact this.symm

theorem agree_iff (hf : Uniform f) : Agree m (f x) (f x') ↔ Agree m x x' := by
  refine ⟨fun h => ?_, hf.agree⟩
  have : ∀ k : ℕ, ∀ j : Fin n, j.val = k → j.val < m → x j = x' j := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro j rfl hj
      have hx : Agree j x x' := fun j' hj' => ih j' hj' j' rfl (hj'.trans hj)
      have := hf.sub_eq hx
      rw [h j hj, sub_self] at this
      exact (sub_eq_zero.1 ((hf.isUnit_mu _ _).mul_right_eq_zero.1 this.symm)).symm
  exact fun j hj => this j j rfl hj

theorem injective (hf : Uniform f) : Function.Injective f := fun _ _ h =>
  (hf.agree_iff.1 (h ▸ Agree.refl n _)).eq

theorem mu_comp (hf : Uniform f) (hg : Uniform g) (i : Fin n) (x : Pt p) :
    mu (f ∘ g) i x = mu f i (g x) * mu g i x :=
  hf.sub_eq (hg.agree (agree_add_single le_rfl x 1))

theorem comp (hf : Uniform f) (hg : Uniform g) : Uniform (f ∘ g) := fun i _ _ h => by
  refine ⟨?_, by rw [mu_comp hf hg]; exact (hf.isUnit_mu _ _).mul (hg.isUnit_mu _ _)⟩
  rw [mu_comp hf hg, Function.comp_apply, Function.comp_apply, hf.sub_eq (hg.agree h),
    hg.sub_eq h, mul_assoc]

end Uniform

theorem uniform_add (t : Pt p) :
    Uniform (fun x => x + t) ∧ ∀ i x, mu (fun x => x + t) i x = 1 :=
  uniform_of (fun _ _ => 1) (fun i x x' _ => by simp) fun _ _ => isUnit_one

theorem uniform_id : Uniform (id : Pt p → Pt p) ∧ ∀ i x, mu (id : Pt p → Pt p) i x = 1 :=
  uniform_of (fun _ _ => 1) (fun i x x' _ => by simp) fun _ _ => isUnit_one

theorem Uniform.symm {σ : Equiv.Perm (Pt p)} (h : Uniform σ) : Uniform ⇑(σ⁻¹) := by
  refine (uniform_of (fun i x => ↑(h.isUnit_mu i (σ⁻¹ x)).unit⁻¹) (fun i x x' hx => ?_)
    fun i x => Units.isUnit _).1
  have h1 : Agree i (σ⁻¹ x) (σ⁻¹ x') := h.agree_iff.1 (by simpa using hx)
  have h2 := h.sub_eq h1
  have e : ∀ y, σ (σ⁻¹ y) = y := fun y => by simp
  rw [e, e] at h2
  rw [h2, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

/-- The permutation given by a uniform map (the set of points is finite). -/
noncomputable def Uniform.toPerm [LevelSizes p] {f : Pt p → Pt p} (h : Uniform f) :
    Equiv.Perm (Pt p) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.1 h.injective)

@[simp]
theorem Uniform.coe_toPerm [LevelSizes p] {f : Pt p → Pt p} (h : Uniform f) : ⇑h.toPerm = f := rfl

/-! ### The group of uniform symmetries of a web -/

/-- The group of the pairs (notes, blocks) of uniform bijections that keep the web of `A`. -/
def uniformWeb (A : Set (Pt p)) : Subgroup (Equiv.Perm (Pt p) × Equiv.Perm (Pt p)) where
  carrier := {g | Uniform g.1 ∧ Uniform g.2 ∧ KeepsWeb A g.1 g.2}
  one_mem' := ⟨uniform_id.1, uniform_id.1, fun _ _ => Iff.rfl⟩
  mul_mem' := fun ha hb =>
    ⟨ha.1.comp hb.1, ha.2.1.comp hb.2.1, fun y z => (hb.2.2 y z).trans (ha.2.2 _ _)⟩
  inv_mem' := fun {a} ha => ⟨ha.1.symm, ha.2.1.symm, fun y z => by
    have := ha.2.2 (a.1⁻¹ y) (a.2⁻¹ z)
    simpa using this.symm⟩

/-- Adding `t` on both sides. -/
def shift (t : Pt p) : Equiv.Perm (Pt p) × Equiv.Perm (Pt p) := (Equiv.addRight t, Equiv.addRight t)

theorem shift_mem (A : Set (Pt p)) (t : Pt p) : shift t ∈ uniformWeb A :=
  ⟨(uniform_add t).1, (uniform_add t).1, fun y z => by simp [shift]⟩

/-! ### Chinese remainders -/

/-- Every point is a multiple of the constant point `1`: the group is cyclic. -/
theorem exists_nat [LevelSizes p] (hp : Coprimes p) (w : Pt p) :
    ∃ N : ℕ, ∀ i, (N : ZMod (p i)) = w i := by
  let e := ZMod.prodEquivPi p fun _ _ => @hp _ _
  have : NeZero (∏ i, p i) :=
    ⟨Finset.prod_ne_zero_iff.2 fun i _ => NeZero.ne _⟩
  refine ⟨(e.symm w).val, fun i => ?_⟩
  have h1 : e ((e.symm w).val : ZMod (∏ i, p i)) = w := by simp
  rw [map_natCast] at h1
  simpa using congrFun h1 i

theorem nsmul_one_apply (N : ℕ) (i : Fin n) : (N • (1 : Pt p)) i = N := by simp

/-- A subgroup of the points is closed under multiplication by any point: it is a product of
coordinate groups. -/
theorem mul_mem_of_mem [LevelSizes p] (hp : Coprimes p) (H : AddSubgroup (Pt p)) {v : Pt p}
    (hv : v ∈ H)
    (w : Pt p) : w * v ∈ H := by
  obtain ⟨N, hN⟩ := exists_nat hp w
  have : w * v = N • v := by ext i; simp [hN]
  exact this ▸ H.nsmul_mem hv N

theorem single_mem_of_mem [LevelSizes p] (hp : Coprimes p) (H : AddSubgroup (Pt p)) {v : Pt p}
    (hv : v ∈ H) {i : Fin n} (hi : IsUnit (v i)) (c : ZMod (p i)) : Pi.single i c ∈ H := by
  have : (Pi.single i c : Pt p) = Pi.single i (c * ↑hi.unit⁻¹) * v := by
    ext j
    rcases eq_or_ne j i with rfl | h
    · simp [mul_assoc]
    · simp [Pi.single_eq_of_ne h]
  exact this ▸ mul_mem_of_mem hp H hv _

theorem mem_of_forall_single (H : AddSubgroup (Pt p)) {v : Pt p}
    (h : ∀ i, Pi.single i (v i) ∈ H) : v ∈ H := by
  rw [← Finset.univ_sum_single v]
  exact H.sum_mem fun i _ => h i

end OrbitCover.Squarefree
