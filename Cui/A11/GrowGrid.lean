module

public import Cui.A11.GrowStep
public import Cui.A11.Grow

/-! All remaining grid data refer to the original edge predicates. -/

@[expose] public section

namespace A11.Grow
open Prefix Sync Finset

variable {K : Type*} [Field K] {N p q h u t v r s : ℕ}
    {A B : Finset (ZMod N)} {x : A} {y : B}

theorem arena_of_grid (d : Data K (Prefix.label A) (Prefix.label B) p r q s)
    (nz : (Fintype.card A : K) ≠ 0) (sz : Fintype.card A = Fintype.card B)
    (gr : ∀ (x : A) (y : B),
      Axes.Grid r s
        (fun h u ↦ Edge K (Prefix.label B) (Prefix.label A) y x p r q (r-h) (s-u) h u)
        (fun h u ↦ Edge K (Prefix.label A) (Prefix.label B) x y p r q h u (r-h) (s-u)) ∧
      Axes.NoSkip r s
        (fun h u ↦ Edge K (Prefix.label B) (Prefix.label A) y x p r q (r-h) (s-u) h u)
        (fun h u ↦ Edge K (Prefix.label A) (Prefix.label B) x y p r q h u (r-h) (s-u))) :
    ∃ P, Arena (A:=A) (B:=B) P p q r s := by
  refine ⟨Valid K p r q s,?_,?_,?_⟩
  · intro x y
    refine ⟨_,_,(gr x y).1,(gr x y).2,?_⟩
    intro h u hr us
    rw [valid_iff d (by omega) (by omega)]
    constructor
    · rintro ⟨l,f⟩
      rcases d.states (x:=x) (y:=y) (h:=h) (t:=r-h) (u:=u) (v:=s-u)
        (by omega) (by omega) nz sz with ⟨a,b,_⟩ | ⟨a,_⟩ | ⟨a,_⟩
      · exact ⟨a,b⟩
      · exact (l a).elim
      · exact (f a).elim
    · intro c
      exact ⟨d.blocked (by omega) (by omega) nz c, c.1⟩
  · intro x y h u t v ht uv
    exact valid_step d nz sz ht uv
  · intro x y h u t v ht uv
    rw [valid_swap]
    exact valid_step d.swap nz sz uv ht

end A11.Grow
