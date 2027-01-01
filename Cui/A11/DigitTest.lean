module

public import Cui.A11.Transport
public import Cui.A11.PrefixUniform
public import Cui.A11.Trichotomy
public import Cui.A11.Gate
public import Cui.Triple.Projection

/-! Weighted digit tests at an actual first difference. -/

@[expose] public section

namespace A11.Sync
open Prefix Classical TriplePriority
variable {K I J : Type*} [Field K] {p q h t u v r s : ℕ}
  {X : I → ℕ} {Y : J → ℕ} {x w : I} {y z : J} {a : K}

def dig (X : I → ℕ) (p h : ℕ) (x : I) := X x / p^h % p
def part (X : I → ℕ) (x : I) (p h k : ℕ) :=
  {i ∈ piece X p h x | dig X p h i = k}

theorem next_iff (hp : p.Prime) :
    w ∈ piece X p (h+1) x ↔ w ∈ piece X p h x ∧ dig X p h w = dig X p h x := by
  let k : Fin p := ⟨dig X p h x,Nat.mod_lt _ hp.pos⟩
  have f := child_residue_iff hp.pos (Nat.mod_lt (X x) (pow_pos hp.pos h))
  have he := (f (X x) k).mpr ⟨rfl,rfl⟩
  rw [mem_piece,he,f]
  rfl

theorem piece_eq (hw : w ∈ piece X p h x) : piece X p h w = piece X p h x := by
  ext i
  rw [mem_piece,mem_piece,(mem_piece ..).mp hw]

theorem part_ne {i : ℕ} (hp : p.Prime) (hi : i ≠ dig X p h x)
    (hw : w ∈ part X x p h i) : w ∉ piece X p (h+1) x :=
  fun e => hi (hw.2.symm.trans ((next_iff hp).mp e).2)

variable [Fintype I] [Fintype J]

omit [Fintype I] in
theorem gate_test (hp : p.Prime) (hn : (p : K) ≠ 0) (ha : IsPrimitiveRoot a (p^r))
    (hr : h+1+t=r) (hw : w ∈ piece X p h x) (nw : w ∉ piece X p (h+1) x)
    (y : J) (Y : J → ℕ) (V : Set J) (f : J → K) :
    (∀ b : K, IsPrimitiveRoot b (p^r) →
      total (piece Y p t y ∩ V) (fun j => pure X Y x y b w j * f j) = 0) ↔
    ∀ i : ℕ, i < p → ∀ k : ℕ, k < p →
      total (part Y y p t i ∩ V) f = total (part Y y p t k ∩ V) f := by
  have e := uniform_iff (X := X) (Y := Y) (x := x) (w := w) (y := y)
    hp hn ha hr hw nw (V.indicator f)
  have A (b : K) :
      total (piece Y p t y ∩ V) (fun j => pure X Y x y b w j * f j) =
      total (piece Y p t y) (fun j => pure X Y x y b w j * V.indicator f j) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ V <;> simp [hj]
  have B (i : ℕ) : total (part Y y p t i ∩ V) f =
      total (part Y y p t i) (V.indicator f) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ V <;> simp [hj]
  simp_rw [A,B]
  exact e

def Uniform (K : Type*) [Field K] (Y : J → ℕ) (y : J) (p q t v : ℕ) :=
  ∀ i : ℕ, i < p → ∀ k : ℕ, k < p →
    size K (part Y y p t i ∩ piece Y q v y) = size K (part Y y p t k ∩ piece Y q v y)

theorem Data.uniform (d : Data K X Y p r q s) (ht : h+t+1=r)
    (hw : w ∈ piece X p h x) (nw : w ∉ piece X p (h+1) x) (y : J) (v : ℕ) :
    (∀ b : K, IsPrimitiveRoot b (p^r) →
      total (piece Y p t y ∩ piece Y q v y) (pure X Y x y b w) = 0) ↔
    Uniform K Y y p q t v := by
  obtain ⟨a,ha⟩ := d.rp
  simpa only [mul_one,Uniform,size] using
    (gate_test d.hp d.np ha (show h+1+t=r by omega) hw nw y Y (piece Y q v y)
      (fun _ => (1:K)))

theorem Data.force (d : Data K X Y p r q s) (ht : h+t+1=r)
    (hw : w ∈ piece X p h x) (nw : w ∉ piece X p (h+1) x) (qw : w ∈ piece X q u x)
    (bad : ¬Uniform K Y y p q t v) :
    Edge K X Y x y p r q (h+1) u t v := by
  refine ⟨w,qw,nw,?_⟩
  by_contra hn
  apply bad
  apply (d.uniform ht hw nw y v).mp
  exact fun a ha => Classical.byContradiction fun ne => hn ⟨a,ha,ne⟩

theorem Boundary.varies (d : Data K X Y p r q s) (ht : h+t+1=r)
    (e : Boundary K X Y x y p r q h u t v) :
    ¬ Uniform K Y y p q t v := by
  obtain ⟨w,hw,nw,a,ha,ne⟩ := e
  exact fun f => ne ((d.uniform ht hw.2 nw y v).mpr f a ha)

theorem Boundary.branch (d : Data K X Y p r q s)
    (e : Boundary K X Y x y p r q h u t v) :
    ∃ w ∈ piece X p h x ∩ piece X q u x, dig X p h w ≠ dig X p h x := by
  obtain ⟨w,hw,nw,_⟩ := e
  exact ⟨w,hw.symm,fun eq => nw ((next_iff d.hp).mpr ⟨hw.2,eq⟩)⟩

end A11.Sync
