module

public import Cui.A11.GrowFull

/-! All children reached in an active step are themselves legal. The
incoming endpoint may vary inside a mother. The outgoing obstruction on
the same side moves by exact order, and one on the other side persists
back to the incoming site. -/

@[expose] public section

namespace A11.Grow
open Prefix Sync Finset

variable {K : Type*} [Field K] {N p q h u t v r s : ℕ}
    {A B : Finset (ZMod N)} {x : A} {y : B}

variable (d : Data K (Prefix.label A) (Prefix.label B) p r q s)
    (nz : (Fintype.card A : K) ≠ 0) (sz : Fintype.card A = Fintype.card B)
include d nz sz

theorem moved (ht : h+t+1=r) (uv : u+v=s)
    (c : Clear K (Prefix.label A) (Prefix.label B) x y p r q s h u (t+1) v)
    (c' : Clear K (Prefix.label A) (Prefix.label B) x y p r q s (h+1) u t v)
    {z : A} (hz : z ∈ box x p q h u) :
    Clear K (Prefix.label A) (Prefix.label B) z y p r q s (h+1) u t v := by
  have em := (valid_iff d (by omega) uv).mpr c
  rw [← box_eq hz] at em
  have cm := (valid_iff d (by omega) uv).mp em
  rcases d.states (x:=z) (y:=y) (h:=h+1) (t:=t) (by omega) uv nz sz with
    ⟨a,b,_⟩ | ⟨a,_⟩ | ⟨a,_⟩
  · exact ⟨a,b⟩
  · exact (d.blocked (by omega) uv nz cm
      (a.right d.dual (by omega) (by omega) (by omega))).elim
  · have e := mem_box.mp hz
    exact (c'.1 (a.move d ht e.1.symm e.2.symm)).elim

theorem valid_step (ht : h+t+1=r) (uv : u+v=s) :
    Step (Valid K p r q s) x y p q h u t v := by
  intro e e'
  have c := (valid_iff d (by omega) uv).mp e
  have c' := (valid_iff d (by omega) uv).mp e'
  have f := d.back (by omega) uv nz c
  have f' := d.back (by omega) uv nz c'
  have ny : (Fintype.card B : K) ≠ 0 := sz ▸ nz
  have row := opposite_full d.dual ny (by omega) (by omega) f' f
  have col := opposite_full d nz ht uv c c'
  by_cases inactive : box x p q h u = box x p q (h+1) u ∧ box y p q t v = box y p q (t+1) v
  · exact .inl inactive
  have both : Full (box x p q h u) p h ∧ Full (box y p q t v) p t := by
    by_cases hr : box x p q h u = box x p q (h+1) u
    · have a := row (fun hc ↦ inactive ⟨hr,hc⟩)
      exact (a.changes d.hp hr).elim
    have b := col hr
    exact ⟨row (b.changes d.hp), b⟩
  refine .inr ⟨fun i ↦ ⟨both.1 i,?_⟩, fun i ↦ ⟨both.2 i,?_⟩⟩
  · obtain ⟨z,hz⟩ := both.1 i
    obtain ⟨hz,hi⟩ := mem_filter.mp hz
    rw [← hi, ← box_eq hz, slice_center d.hp]
    exact (valid_iff d (by omega) uv).mpr (moved d nz sz ht uv c c' hz)
  · obtain ⟨z,hz⟩ := both.2 i
    obtain ⟨hz,hi⟩ := mem_filter.mp hz
    rw [← hi, ← box_eq hz, slice_center d.hp]
    have cm := moved d.dual ny sz.symm (by omega) (by omega) f' f hz
    exact (valid_iff d (by omega) uv).mpr (d.dual.back (by omega) (by omega) ny cm)

end A11.Grow
