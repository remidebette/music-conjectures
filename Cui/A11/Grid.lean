module

public import Cui.A11.Jump

/-! The actual edge grid. All adjacent exclusions are simultaneous
over the original endpoints. The vertical proof interchanges the axes. -/

@[expose] public section

namespace A11.Sync
open Prefix Axes
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {p q h t u v r s : ℕ}
  {X : I → ℕ} {Y : J → ℕ} {x : I} {y : J}

structure System (K : Type*) [Field K] [Fintype I] [Fintype J]
    (X : I → ℕ) (Y : J → ℕ) (p r q s : ℕ) : Prop extends Data K X Y p r q s where
  nz : (Fintype.card I : K) ≠ 0
  sz : Fintype.card I = Fintype.card J
  gp : Gates K X Y p r q s
  gq : Gates K X Y q s p r

theorem System.swap (d : System K X Y p r q s) : System K X Y q s p r :=
  ⟨d.toData.swap,d.nz,d.sz,d.gq,d.gp⟩

theorem Gates.dual (g : Gates K X Y p r q s) : Gates K Y X p r q s := by
  intro x y h t u v ht uv e f
  exact g (by omega) (by omega) f e

theorem System.dual (d : System K X Y p r q s) : System K Y X p r q s :=
  ⟨d.toData.dual,d.sz ▸ d.nz,d.sz.symm,Gates.dual d.gp,Gates.dual d.gq⟩

theorem System.turn (d : System K X Y p r q s) (ht : h+t=r) (uv : u+v=s) :
    Edge K X Y x y p r q h u t v ↔ Edge K Y X y x q s p v t u h := by
  rcases d.toData.states (x:=x) (y:=y) ht uv d.nz d.sz with
    ⟨a,_,_,b⟩ | ⟨_,_,a,b⟩ | ⟨a,b,_⟩
  · exact iff_of_false a b
  · exact iff_of_false a b
  exact iff_of_true a b

theorem System.line (d : System K X Y p r q s) (x : I) (y : J) (uv : u+v=s) :
    Line r (fun h => Edge K Y X y x p r q (r-h) v h u)
      (fun h => Edge K X Y x y p r q h u (r-h) v) := by
  constructor
  · intro i hi l e
    exact d.toData.exclude (by omega) uv e l
  · intro i j le hj l
    exact l.right d.toData.dual (by omega) (by omega) (by omega)
  · intro i j le hj e
    exact e.right d.toData (by omega) (by omega) le
  · rintro ⟨w,_,nw,_⟩
    exact nw (by simp [mem_piece,Nat.mod_one])
  · rw [Nat.sub_self]
    rintro ⟨w,_,nw,_⟩
    exact nw (by simp [mem_piece,Nat.mod_one])
  intro i hi l e
  rw [show r-i=r-(i+1)+1 by omega] at l
  exact d.toData.adjacent d.gp (by omega) uv e l

theorem System.grid (d : System K X Y p r q s) (x : I) (y : J) :
    Grid r s (fun h u => Edge K Y X y x p r q (r-h) (s-u) h u)
      (fun h u => Edge K X Y x y p r q h u (r-h) (s-u)) := by
  refine ⟨fun u hu => d.line x y (by omega),?_⟩
  intro h hh
  have l := d.swap.line x y (show h+(r-h)=r by omega)
  have e (i : ℕ) (hi : i ≤ s) :=
    d.turn (x:=x) (y:=y) (show h+(r-h)=r by omega) (show i+(s-i)=s by omega)
  have f (i : ℕ) (hi : i ≤ s) :=
    d.dual.turn (x:=y) (y:=x) (show r-h+h=r by omega) (show s-i+i=s by omega)
  exact ⟨fun i hi a b => l.disjoint i hi ((e i hi).mp a) ((f i hi).mp b),
    fun {i j} ij hj a => (e i (ij.trans hj)).mpr (l.left ij hj ((e j hj).mp a)),
    fun {i j} ij hj a => (f j hj).mpr (l.right ij hj ((f i (ij.trans hj)).mp a)),
    fun a => l.start ((f 0 (Nat.zero_le s)).mp a),
    fun a => l.finish ((e s le_rfl).mp a),
    fun i hi a b => l.adjacent i hi ((e i hi.le).mp a) ((f (i+1) hi).mp b)⟩

/-- An earlier p witness could be refined to an actual column child.
After moving the column endpoint the opposite p edge survives, even
when its old witness was in that very child. This would give a forbidden
adjacent pair in the q direction. -/
theorem System.boundary (d : System K X Y p r q s) (ht : h+t+1=r) (uv : u+v+1=s)
    (e : Edge K X Y x y p r q (h+1) u t (v+1))
    (f : Edge K Y X y x p r q (t+1) v h (u+1)) :
    Boundary K X Y x y p r q h u t (v+1) := by
  obtain ⟨w,hw,nw,a,ha,ne⟩ := e
  by_cases pw : w ∈ piece X p h x
  · exact ⟨w,⟨hw,pw⟩,nw,a,ha,ne⟩
  obtain ⟨z,hz,ez⟩ := split_nonzero d.hp (ha.ne_zero (pow_pos d.hp.pos r).ne') ne
  have fq := (d.dual.turn (show t+1+h=r by omega) (show v+(u+1)=s by omega)).mp
    (f.move d.toData.dual (by omega) hz.1 (lower (by omega) hz.2))
  have eq := (d.turn (x:=x) (y:=z) (show h+(t+1)=r by omega) (show u+(v+1)=s by omega)).mp
    ⟨w,hw,pw,a,ha,ez⟩
  exact False.elim (d.toData.swap.adjacent d.gq uv (by omega) fq eq)

end A11.Sync
