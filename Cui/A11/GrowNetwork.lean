module

public import Cui.A11.GrowTrees

/-!
# Through-trees and the complete two-axis network

The two-axis geometry counts digits of B, whereas forward trees read A.
The complementary grid constructed by Arena.flip handles this orientation
change. The sibling clauses are derived for all digits, not just the
original endpoint.
-/

@[expose] public section

namespace A11.Grow
open Finset TriplePriority Family Routes Binary Matrix

variable {N p q a b h u t v i j : ℕ} {A B : Finset (ZMod N)}
    {P : Finset A → Finset B → Prop} {x : A} {y : B}

theorem children_eq (hp : p.Prime) {z : B} (hz : z ∈ box y p q i j) :
    children B y.val p q i j (digit p i z.val) = cell B z.val p q (i+1) j := by
  have he := refine_box hp hz
  ext w
  by_cases hw : w ∈ B
  · have h := congrArg (fun S : Finset B ↦ (⟨w,hw⟩ : B) ∈ S) he
    simp only [box,piece,mem_subtype,mem_filter,label,Fin.ext_iff] at h
    simpa only [children,mem_filter] using (iff_of_eq h).symm
  · simp [children,cell,hw]

theorem inactive {y : B} (e : box y p q i j = box y p q (i+1) j) :
    mark B y.val p q i j ≠ 1 := by
  classical
  intro h
  unfold mark at h
  split at h
  · next h' =>
      obtain ⟨w, hw, hd⟩ := h'
      obtain ⟨hb,hp,hq⟩ := mem_filter.mp hw
      have hmem : (⟨w,hb⟩ : B) ∈ box y p q i j := mem_box.mpr ⟨hp,hq⟩
      rw [e] at hmem
      exact hd (mem_box.mp hmem).1
  · contradiction

variable [NeZero N]

private theorem raw_eq (A B : Finset (ZMod N)) : rawL A B = oddMatrix A B 0 := by
  ext w z
  simp [rawL, oddMatrix, mul_comm]

theorem Arena.covered (g : Arena P p q a b)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hN : N = p^a*q^b)
    (hi : i ≤ a) (hj : j ≤ b) (e : P (box x p q (a-i) (b-j)) (box y p q i j)) :
    Covered A B (cell A x.val p q (a-i) (b-j)) (cell B y.val p q i j) := by
  have hn : N = 2^0 * (p^a*q^b) := by simpa using hN
  have both := g.flip.both hp hq ne hn (complete_plain hp hq ne hN)
    (complete_plain hp hq ne hN) (x := y) (y := x) hi hj e
  rw [odd_transpose] at both
  refine ⟨filter_subset _ _,filter_subset _ _,⟨x.val,mem_filter.mpr ⟨x.property,rfl,rfl⟩⟩,
    ⟨y.val,mem_filter.mpr ⟨y.property,rfl,rfl⟩⟩,?_,?_⟩
  · rw [raw_eq]
    exact both.2
  · rw [raw_eq, odd_transpose]
    exact both.1

theorem Step.siblings (s : Step (Flip P) y x p q i j h u) (hp : p.Prime)
    (e : P (box x p q (h+1) u) (box y p q i j))
    (e' : P (box x p q h u) (box y p q (i+1) j))
    (cover : ∀ z : B, P (box x p q h u) (box z p q (i+1) j) →
      Covered A B (cell A x.val p q h u) (cell B z.val p q (i+1) j)) :
    Siblings A B (cell A x.val p q h u) y.val p q i j := by
  intro active k
  rcases s e e' with ⟨no,_⟩ | ⟨fan,_⟩
  · exact (inactive no active).elim
  obtain ⟨⟨z,hz⟩,ok⟩ := fan k
  obtain ⟨hz,hd⟩ := mem_filter.mp hz
  have he : slice (box y p q i j) p i k.val = box z p q (i+1) j := by
    rw [← hd,← box_eq hz]
    exact slice_center hp z q i j
  rw [he] at ok
  rw [← hd,children_eq hp hz]
  exact cover z ok

theorem Arena.network (g : Arena P p q a b)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hN : N = p^a*q^b) (x : A) (y : B) :
    ∃ L R, Network A B x.val y.val p q a b L R := by
  obtain ⟨L,R,grid,skip,eq⟩ := g.flip.grids y x
  have ok (i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) (e : Axes.Legal L R i j) :
      P (box x p q (a-i) (b-j)) (box y p q i j) := (eq i j hi hj).mp e
  refine ⟨L,R,grid,skip,?_,?_,?_⟩
  · intro i j hi hj e
    exact g.covered hp hq ne hN hi hj (ok i j hi hj e)
  · intro i j hi hj e e'
    have step := g.flip.east y x i j (a-(i+1)) (b-j) (by omega) (by omega)
    have h := ok i j hi.le hj e
    rw [show a-i = a-(i+1)+1 by omega] at h
    exact step.siblings hp h (ok _ _ hi hj e') fun _ f ↦ g.covered hp hq ne hN hi hj f
  · intro i j hi hj e e'
    have step := g.flip.north y x i j (a-i) (b-(j+1)) (by omega) (by omega)
    have h := ok i j hi hj.le e
    have h' := ok (i) (j+1) hi hj e'
    rw [show b-j = b-(j+1)+1 by omega] at h
    rw [← box_swap x p q (a-i) (b-(j+1)+1),← box_swap y p q i j] at h
    rw [← box_swap x p q (a-i) (b-(j+1)),← box_swap y p q i (j+1)] at h'
    rw [← swap_cell A x.val p q (a-i) (b-(j+1))]
    apply step.siblings hq h h'
    intro z f
    rw [box_swap x p q,box_swap z p q] at f
    rw [swap_cell A x.val p q,swap_cell B z.val p q]
    exact g.covered hp hq ne hN hi hj f

end A11.Grow
