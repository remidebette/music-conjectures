module

public import Cui.A11.OddGate
public import Cui.A11.TwoGateBoundary
public import Cui.A11.PrefixEdge

/-! Adjacent jumps are impossible for the two coefficient regimes. -/

@[expose] public section

namespace A11.Sync
open Prefix Classical
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {p q h t u v r s : ℕ}
  {X : I → ℕ} {Y : J → ℕ} {x w : I} {y z : J}

omit [Fintype J] in
theorem chooseAnchor (hp : 2 < p) (bad : ¬ Uniform K X x p q h u)
    (branch : ∃ w ∈ piece X p h x ∩ piece X q u x, dig X p h w ≠ dig X p h x) :
    ∃ x', OffCenter K X x' p q h u := by
  let d (w : I) : Fin p := ⟨dig X p h w, Nat.mod_lt _ (by omega)⟩
  let S (i : Fin p) := ∃ w ∈ piece X p h x ∩ piece X q u x, d w = i
  let n (i : Fin p) := size K (part X x p h i.val ∩ piece X q u x)
  have spare (a b : Fin p) (_ : a ≠ b) : ∃ t : Fin p, t ≠ a ∧ t ≠ b := by
    by_cases e : a.val = 0 ∨ b.val = 0
    · by_cases f : a.val = 1 ∨ b.val = 1
      · exact ⟨⟨2,hp⟩,Fin.ne_of_val_ne (show 2 ≠ a.val by omega),Fin.ne_of_val_ne (show 2 ≠ b.val by omega)⟩
      exact ⟨⟨1,by omega⟩,Fin.ne_of_val_ne (show 1 ≠ a.val by omega),Fin.ne_of_val_ne (show 1 ≠ b.val by omega)⟩
    exact ⟨⟨0,by omega⟩,Fin.ne_of_val_ne (show 0 ≠ a.val by omega),Fin.ne_of_val_ne (show 0 ≠ b.val by omega)⟩
  obtain ⟨w,hw,nw⟩ := branch
  have actual : ∃ a b : Fin p, a ≠ b ∧ S a ∧ S b :=
    ⟨d w,d x,fun e => nw (congrArg Fin.val e),⟨w,hw,rfl⟩,⟨x,⟨rfl,rfl⟩,rfl⟩⟩
  have varies : ∃ i k, n i ≠ n k := by
    by_contra he
    exact bad (fun i hi k hk => Classical.byContradiction fun ne => he ⟨⟨i,hi⟩,⟨k,hk⟩,ne⟩)
  obtain ⟨_,⟨z,hz,rfl⟩,i,k,hi,hk,hne⟩ := Gate.anchor spare actual varies
  refine ⟨z,i.val,k.val,i.isLt,k.isLt,fun e => hi (Fin.ext e),fun e => hk (Fin.ext e),?_⟩
  unfold part
  rw [piece_eq hz.1,piece_eq hz.2]
  exact hne

theorem Data.oddBoundary (d : Data K X Y p r q s) (hp : 2 < p)
    (ht : h+t+1=r) (uv : u+v=s)
    (e : Boundary K X Y x y p r q h u t v)
    (f : Boundary K Y X y x p r q t v h u) : False := by
  obtain ⟨x',hx'⟩ := chooseAnchor hp (f.varies d.dual (by omega)) (e.branch d)
  obtain ⟨y',hy'⟩ := chooseAnchor hp (e.varies d ht) (f.branch d.dual)
  exact d.incompatible ht uv hx' hy'

def Gates (K : Type*) [Field K] (X : I → ℕ) (Y : J → ℕ) (p r q s : ℕ) :=
  ∀ {x : I} {y : J} {h t u v : ℕ}, h+t+1=r → u+v=s →
    Boundary K X Y x y p r q h u t v → ¬ Boundary K Y X y x p r q t v h u

theorem Data.gates (d : Data ℂ X Y p r q s) : Gates ℂ X Y p r q s := by
  intro x y h t u v ht uv
  by_cases ep : p = 2
  · subst p
    exact d.binaryBoundary ht uv
  exact d.oddBoundary (lt_of_le_of_ne d.hp.two_le (Ne.symm ep)) ht uv

theorem Data.mustBoundary (d : Data K X Y p r q s) (ht : h+t+1=r) (uv : u+v=s)
    (e : Edge K X Y x y p r q (h+1) u t v)
    (f : Edge K Y X y x p r q (t+1) v h u) :
    Boundary K X Y x y p r q h u t v := by
  obtain ⟨w,hw,nw,a,ha,ne⟩ := e
  by_cases pw : w ∈ piece X p h x
  · exact ⟨w,⟨hw,pw⟩,nw,a,ha,ne⟩
  obtain ⟨z,hz,ez⟩ := split_nonzero d.hp (ha.ne_zero (pow_pos d.hp.pos r).ne') ne
  have q := f.move d.dual (by omega) hz.1 hz.2
  exact False.elim (d.exclude (show h+(t+1)=r by omega) uv ⟨w,hw,pw,a,ha,ez⟩ q)

theorem Data.adjacent (d : Data K X Y p r q s) (g : Gates K X Y p r q s)
    (ht : h+t+1=r) (uv : u+v=s)
    (e : Edge K X Y x y p r q (h+1) u t v)
    (f : Edge K Y X y x p r q (t+1) v h u) : False :=
  g ht uv (d.mustBoundary ht uv e f) (d.dual.mustBoundary (by omega) (by omega) f e)

end A11.Sync
