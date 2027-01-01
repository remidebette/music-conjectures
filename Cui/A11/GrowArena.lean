module

public import Cui.A11.GrowCore
public import Cui.A11.GrowPhase

/-!
# Local geometric obligations

Legality is a predicate on actual pairs of pieces. It can be tested
at different endpoints by different grids. A step needs legal siblings
and the alternative "both unchanged or both full", but no population,
phase, inverse, tree or global path data.
-/

@[expose] public section

namespace A11.Grow

open Finset TriplePriority Binary Axes

variable {N p q a b h u t v D : ℕ} {A B : Finset (ZMod N)}

def slice (U : Finset A) (p h k : ℕ) : Finset A :=
  U.filter fun z ↦ digit p h z.val = k

def Flip (P : Finset A → Finset B → Prop) (V : Finset B) (U : Finset A) := P U V

def Fan (P : Finset A → Finset B → Prop) (U : Finset A) (V : Finset B)
    (p h : ℕ) : Prop :=
  ∀ i : Fin p, (slice U p h i.val).Nonempty ∧ P (slice U p h i.val) V

/-- A local paired move. U and V are the two mother pieces.
Only the two adjacent child-mother corners are tested. -/
def Step (P : Finset A → Finset B → Prop) (x : A) (y : B) (p q h u t v : ℕ) : Prop :=
  let U := box x p q h u
  let V := box y p q t v
  let U' := box x p q (h+1) u
  let V' := box y p q (t+1) v
  P U V' → P U' V →
    (U = U' ∧ V = V') ∨ (Fan P U V p h ∧ Fan (Flip P) V U p t)

structure Arena (P : Finset A → Finset B → Prop) (p q a b : ℕ) : Prop where
  grids : ∀ x : A, ∀ y : B, ∃ L R, Grid a b L R ∧ NoSkip a b L R ∧
    ∀ i j, i ≤ a → j ≤ b →
      (Legal L R i j ↔ P (box x p q i j) (box y p q (a-i) (b-j)))
  east : ∀ (x : A) (y : B) h u t v, h+t+1 = a → u+v = b → Step P x y p q h u t v
  north : ∀ (x : A) (y : B) h u t v, h+t = a → u+v+1 = b → Step P x y q p u h v t

variable {P : Finset A → Finset B → Prop} {x : A} {y : B}

theorem Step.flip (s : Step P x y p q h u t v) : Step (Flip P) y x p q t v h u := by
  intro e e'
  exact (s e' e).imp And.symm And.symm

private theorem reflect_line {n : ℕ} {L R : ℕ → Prop} (g : Line n L R) :
    Line n (fun i ↦ R (n-i)) (fun i ↦ L (n-i)) := by
  refine ⟨fun i hi r l ↦ g.disjoint _ (by omega) l r,?_,?_,?_,?_,?_⟩
  · intro i j ij jn hj
    exact g.right (by omega) (by omega) hj
  · intro i j ij jn hi
    exact g.left (by omega) (by omega) hi
  · simpa using g.finish
  · simpa using g.start
  · intro i hi r l
    exact g.adjacent (n-(i+1)) (by omega) l (by rwa [show n-(i+1)+1 = n-i by omega])

theorem Arena.flip (g : Arena P p q a b) : Arena (Flip P) p q a b := by
  constructor
  · intro y x
    obtain ⟨L,R,grid,skip,eq⟩ := g.grids x y
    refine ⟨fun i j ↦ R (a-i) (b-j), fun i j ↦ L (a-i) (b-j), ⟨?_,?_⟩,?_,?_⟩
    · intro j hj
      exact reflect_line (grid.horiz (b-j) (by omega))
    · intro i hi
      exact reflect_line (grid.vert (a-i) (by omega))
    · intro i j hi hj e e'
      apply skip (a-(i+1)) (b-(j+1)) (by omega) (by omega)
      · rwa [show a-(i+1)+1 = a-i by omega]
      · rwa [show b-(j+1)+1 = b-j by omega]
    · intro i j hi hj
      have he := eq (a-i) (b-j) (by omega) (by omega)
      rw [Nat.sub_sub_self hi, Nat.sub_sub_self hj] at he
      exact and_comm.trans he
  · intro y x h u t v e f
    exact (g.east x y t v h u (by omega) (by omega)).flip
  · intro y x h u t v e f
    exact (g.north x y t v h u (by omega) (by omega)).flip

theorem slice_label (hp : p.Prime) (U : Finset A) (h : ℕ) (i : Fin p) :
    slice U p h i.val = U.filter (fun z ↦ label hp h z = i) := by
  ext z
  simp only [slice, mem_filter, Fin.ext_iff, label]

theorem slice_center (hp : p.Prime) (x : A) (q h u : ℕ) :
    slice (box x p q h u) p h (digit p h x.val) = box x p q (h+1) u := by
  rw [refine_box hp (center x p q h u)]
  exact slice_label hp _ _ (label hp h x)

variable [NeZero N]

/-- Convert an adjacent legal pair into a whole, usable branching move.
The target predicate T allows the caller to remember the remaining depth. -/
theorem Step.move (s : Step P x y p q h u t v)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hN : N = 2^D * (p^(h+t+1) * q^(u+v))) {odd : Prop} (hodd : odd → Odd p)
    (e : P (box x p q h u) (box y p q (t+1) v))
    (e' : P (box x p q (h+1) u) (box y p q t v))
    {T : Finset A → Finset B → Prop}
    (tag : ∀ z ∈ box x p q h u, P (box z p q (h+1) u) (box y p q t v) →
      T (box z p q (h+1) u) (box y p q t v)) :
    Nonempty (Move (oddMatrix A B D) y odd T (box x p q h u) (box y p q (t+1) v)
      (box x p q (h+1) u) (box y p q t v)) := by
  rcases s e e' with ⟨he,hv⟩ | ⟨fan,_⟩
  · let d : A → Fin 1 := fun _ ↦ 0
    have hfilter (i : Fin 1) :
        (box x p q h u).filter (fun z ↦ d z = i) = box x p q (h+1) u := by
      rw [filter_true_of_mem (fun _ _ ↦ Subsingleton.elim _ _)]
      exact he
    refine ⟨⟨1,one_ne_zero,fun _ ↦ odd_one,d,box_sub hp y q t v,?_,?_,⟨0,hfilter 0⟩⟩⟩
    · rw [← hv]
      exact Tree.Phase.same _ _ _ _ _
    · intro i
      rw [hfilter]
      exact tag x (center _ _ _ _ _) e'
  · refine ⟨⟨p,hp.ne_zero,hodd,label hp h,box_sub hp y q t v,
        phase hp hq ne hN x y,?_,⟨label hp h x,(refine_box hp (center x p q h u)).symm⟩⟩⟩
    intro i
    obtain ⟨hn,hp'⟩ := fan i
    rw [slice_label hp] at hn hp'
    obtain ⟨z,hz⟩ := hn
    obtain ⟨hu,hi⟩ := mem_filter.mp hz
    have hz' := refine_box hp hu
    rw [hi] at hz'
    rw [← hz'] at hp' ⊢
    exact tag z hu hp'

/-- A matched pair of depths for each actual state. -/
def Track (P : Finset A → Finset B → Prop) (y : B) (p q a b r : ℕ)
    (U : Finset A) (V : Finset B) : Prop :=
  ∃ (x : A) (i j : ℕ), i ≤ a ∧ j ≤ b ∧ r+i+j = a+b ∧
    U = box x p q i j ∧ V = box y p q (a-i) (b-j) ∧ P U V

theorem Arena.eastMove (g : Arena P p q a b)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hN : N = 2^D * (p^a*q^b))
    {i j r : ℕ} (hi : i < a) (hj : j ≤ b) (hr : r+(i+1)+j = a+b)
    (e : P (box x p q i j) (box y p q (a-i) (b-j)))
    (e' : P (box x p q (i+1) j) (box y p q (a-(i+1)) (b-j))) :
    Nonempty (Move (oddMatrix A B D) y (Odd p ∧ Odd q) (Track P y p q a b r)
      (box x p q i j) (box y p q (a-i) (b-j))
      (box x p q (i+1) j) (box y p q (a-(i+1)) (b-j))) := by
  have h : i+(a-(i+1))+1 = a := by omega
  have u : j+(b-j) = b := by omega
  rw [show a-i = a-(i+1)+1 by omega] at e ⊢
  apply (g.east x y _ _ _ _ h u).move hp hq ne (by rw [h,u]; exact hN) And.left e e'
  intro z _ hz
  exact ⟨z,i+1,j,hi,hj,hr,rfl,rfl,hz⟩

theorem Arena.northMove (g : Arena P p q a b)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hN : N = 2^D * (p^a*q^b))
    {i j r : ℕ} (hi : i ≤ a) (hj : j < b) (hr : r+i+(j+1) = a+b)
    (e : P (box x p q i j) (box y p q (a-i) (b-j)))
    (e' : P (box x p q i (j+1)) (box y p q (a-i) (b-(j+1)))) :
    Nonempty (Move (oddMatrix A B D) y (Odd p ∧ Odd q) (Track P y p q a b r)
      (box x p q i j) (box y p q (a-i) (b-j))
      (box x p q i (j+1)) (box y p q (a-i) (b-(j+1)))) := by
  have h : i+(a-i) = a := by omega
  have u : j+(b-(j+1))+1 = b := by omega
  rw [show b-j = b-(j+1)+1 by omega] at e ⊢
  rw [← box_swap x p q i j, ← box_swap x p q i (j+1),
    ← box_swap y p q (a-i) (b-(j+1)+1), ← box_swap y p q (a-i) (b-(j+1))] at *
  apply (g.north x y _ _ _ _ h u).move hq hp ne.symm (by rw [u,h,Nat.mul_comm (q^b)]; exact hN)
    And.right e e'
  intro z _ hz
  rw [box_swap z p q,box_swap y p q] at hz
  rw [box_swap z p q,box_swap y p q]
  exact ⟨z,i,j+1,hi,hj,hr,rfl,rfl,hz⟩

end A11.Grow
