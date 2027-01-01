module

public import Cui.A11.States

/-! Absence of edges on one side suffices. The area identity is in
the ground field. In particular it gives parity, not integer area,
when the characteristic is two. -/

@[expose] public section

namespace A11.Sync
open Prefix Classical
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  {X : I → ℕ} {Y : J → ℕ} {p q h t u v r s : ℕ}
  {a b : K} {x : I} {y : J}

def Clear (K : Type*) [Field K] (X : I → ℕ) (Y : J → ℕ)
    (x : I) (y : J) (p r q s h u t v : ℕ) : Prop :=
  ¬ Edge K X Y x y p r q h u t v ∧ ¬ Edge K X Y x y q s p u h v t

omit [Fintype I] in
theorem Clear.swap (c : Clear K X Y x y p r q s h u t v) :
    Clear K X Y x y q s p r u h v t := c.symm

noncomputable def size (K : Type*) [Field K] (S : Set I) : K :=
  total S (fun _ => (1:K))

theorem Data.test (d : Data K X Y p r q s) (ht : h+t=r) (uv : u+v=s)
    (c : Clear K X Y x y p r q s h u t v) (ha : IsPrimitiveRoot a (p^r))
    (hb : IsPrimitiveRoot b (q^s)) (z : J) :
    size K (piece Y p t y ∩ piece Y q v y) *
      total (piece X p h x ∩ piece X q u x) (kernel Y X y x a b z) =
        if z ∈ piece Y p t y ∩ piece Y q v y then (Fintype.card I : K) else 0 := by
  have z0 := reverse (kernel X Y x y a⁻¹ b⁻¹) (Fintype.card I : K)
    (U := piece X p h x ∩ piece X q u x) (V := piece Y p t y ∩ piece Y q v y)
    (by
      intro i hi j hj
      rw [kernel,flat ht ha.inv hi.1 hj.1,flat uv hb.inv hi.2 hj.2,one_mul])
    (by
      intro j k
      simp_rw [flip X Y]
      exact normGram d.cols d.hp d.hq ha.inv hb.inv y x j k)
    (d.outside ht uv c.1 c.2 ha.inv hb.inv) z
  rw [Subsingleton.elim (Classical.propDecidable (z ∈ piece Y p t y ∩ piece Y q v y))
    (inferInstanceAs (Decidable (z ∈ piece Y p t y ∩ piece Y q v y)))] at z0
  refine Eq.trans ?_ z0
  unfold size
  congr 1
  apply agree
  intro i _
  rw [flip X Y]
  simp [kernel,pure,mul_comm]

theorem Data.area (d : Data K X Y p r q s) (ht : h+t=r) (uv : u+v=s)
    (c : Clear K X Y x y p r q s h u t v) :
    size K (piece Y p t y ∩ piece Y q v y) * size K (piece X p h x ∩ piece X q u x)
      = (Fintype.card I : K) := by
  obtain ⟨a,ha⟩ := d.rp
  obtain ⟨b,hb⟩ := d.rq
  have eq := d.test ht uv c ha hb y
  rw [ite_eq_left (show y ∈ piece Y p t y ∩ piece Y q v y from ⟨rfl,rfl⟩)] at eq
  refine Eq.trans ?_ eq
  unfold size
  congr 1
  apply agree
  intro i _
  simp [kernel,pure,delta]

theorem Data.blocked (d : Data K X Y p r q s) (ht : h+t=r) (uv : u+v=s)
    (nz : (Fintype.card I : K) ≠ 0)
    (c : Clear K X Y x y p r q s h u t v) : ¬ Edge K Y X y x p r q t v h u := by
  rintro ⟨z,hz,nz',a,ha,ne⟩
  obtain ⟨b,hb⟩ := d.rq
  have eq := d.test ht uv c ha hb z
  rw [ite_eq_right (fun h => nz' h.1)] at eq
  have nonzero := left_ne_zero_of_mul (show _ ≠ (0:K) from (d.area ht uv c).symm ▸ nz)
  apply ne
  refine Eq.trans (agree ?_) ((mul_eq_zero.mp eq).resolve_left nonzero)
  intro i hi
  rw [kernel,flat (show v+u=s by omega) hb hz hi.2,mul_one]

theorem Data.back (d : Data K X Y p r q s) (ht : h+t=r) (uv : u+v=s)
    (nz : (Fintype.card I : K) ≠ 0) (c : Clear K X Y x y p r q s h u t v) :
    Clear K Y X y x p r q s t v h u :=
  ⟨d.blocked ht uv nz c, d.swap.blocked uv ht nz c.swap⟩

theorem Data.states (d : Data K X Y p r q s) (ht : h+t=r) (uv : u+v=s)
    (nz : (Fintype.card I : K) ≠ 0) (sz : Fintype.card I = Fintype.card J) :
    let rp := Edge K X Y x y p r q h u t v
    let rq := Edge K X Y x y q s p u h v t
    let cp := Edge K Y X y x p r q t v h u
    let cq := Edge K Y X y x q s p v t u h
    (¬rp ∧ ¬rq ∧ ¬cp ∧ ¬cq) ∨ (cp ∧ rq ∧ ¬rp ∧ ¬cq) ∨ (rp ∧ cq ∧ ¬cp ∧ ¬rq) := by
  apply Axes.classify (d.exclude ht uv) (d.swap.exclude uv ht)
  exact ⟨d.back ht uv nz, d.dual.back (by omega) (by omega) (sz ▸ nz)⟩

end A11.Sync
