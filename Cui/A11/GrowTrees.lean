module

public import Cui.A11.GrowArena

/-!
# Two-sided coverage and odd-part certificates

The grid is used separately at every pair of endpoints. The tree is
rooted at a single column y; the row selected to choose a direction is
free to change after every child. A different y in a marked rectangle
can be used because it gives the same column piece.
-/

@[expose] public section

namespace A11.Grow
open Matrix Finset TriplePriority Binary Axes

variable {N p q a b D i j : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    {P : Finset A → Finset B → Prop} {x : A} {y : B}

def Complete (A : Finset (ZMod N)) (p q a b : ℕ) : Prop :=
  ∀ x : A, box x p q a b = {x}

theorem complete_plain (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hN : N = p^a*q^b) : Complete A p q a b := by
  subst N
  apply box_full hp hq ne (dvd_refl _)
  have e (z : ZMod (p^a*q^b)) :
      ZMod.castHom (dvd_refl (p^a*q^b)) (ZMod (p^a*q^b)) z = z := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_zmod_val]
  intro x _ z _ he
  rwa [e,e] at he

theorem complete_odd (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hN : N = 2^D * (p^a*q^b)) (hs : SpectralPair A B) (hm : Odd A.card) :
    Complete A p q a b := by
  let _ : NeZero (p^a*q^b) := ⟨(Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne'⟩
  have hn : ¬ 2 ∣ A.card := fun d ↦ Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr d)
  exact box_full hp hq ne _ (spectral_inj Nat.prime_two hN hn hs)

theorem Arena.machine (g : Arena P p q a b)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hN : N = 2^D * (p^a*q^b))
    (ha : Complete A p q a b) (hb : Complete B p q a b) (x₀ : A) (y : B) :
    Machine (oddMatrix A B D) y (Odd p ∧ Odd q) (a+b) (Track P y p q a b) := by
  constructor
  · obtain ⟨L,R,grid,_,eq⟩ := g.grids x₀ y
    have e : Legal L R 0 0 :=
      ⟨(grid.vert 0 (Nat.zero_le _)).start, (grid.horiz 0 (Nat.zero_le _)).start⟩
    have h := (eq 0 0 (Nat.zero_le _) (Nat.zero_le _)).mp e
    simp only [box_zero, Nat.sub_zero, hb y] at h
    exact ⟨x₀,0,0,Nat.zero_le _,Nat.zero_le _,rfl,(box_zero x₀ p q).symm,(hb y).symm,h⟩
  · rintro U V ⟨x,i,j,_,_,he,rfl,rfl,_⟩
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i j
    exact ⟨box_zero _ _ _,hb y⟩
  · rintro r U V ⟨x,i,j,_,_,he,_⟩
    omega
  · rintro U V ⟨x,i,j,hi,hj,he,rfl,rfl,_⟩
    have ei : i = a := by omega
    have ej : j = b := by omega
    subst i j
    rw [Nat.sub_self,Nat.sub_self]
    exact ⟨x,ha x,box_zero y p q⟩
  · rintro r U V ⟨x,i,j,hi,hj,he,rfl,rfl,h⟩
    obtain ⟨L,R,grid,skip,eq⟩ := g.grids x y
    rcases grid.next skip hi hj ((eq i j hi hj).mpr h) (by omega) with
      ⟨hi',e⟩ | ⟨hj',e⟩
    · exact ⟨_,_,g.eastMove hp hq ne hN hi' hj (by omega) h ((eq _ _ hi' hj).mp e)⟩
    · exact ⟨_,_,g.northMove hp hq ne hN hi hj' (by omega) h ((eq _ _ hi hj').mp e)⟩
  · rintro r U V hr ⟨x,i,j,hi,hj,he,rfl,rfl,h⟩
    obtain ⟨L,R,grid,skip,eq⟩ := g.grids x y
    rcases grid.prev skip hi hj ((eq i j hi hj).mpr h) (by omega) with
      ⟨k,rfl,e⟩ | ⟨k,rfl,e⟩
    · have hprev := (eq k j (by omega) hj).mp e
      exact ⟨_,_,⟨x,k,j,by omega,hj,by omega,rfl,rfl,hprev⟩,
        g.eastMove hp hq ne hN hi hj he hprev h⟩
    · have hprev := (eq i k hi (by omega)).mp e
      exact ⟨_,_,⟨x,i,k,hi,by omega,by omega,rfl,rfl,hprev⟩,
        g.northMove hp hq ne hN hi hj he hprev h⟩

theorem Arena.through (g : Arena P p q a b)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hN : N = 2^D * (p^a*q^b))
    (ha : Complete A p q a b) (hb : Complete B p q a b)
    (hi : i ≤ a) (hj : j ≤ b)
    (legal : P (box x p q i j) (box y p q (a-i) (b-j))) :
    Tree.Through (oddMatrix A B D) (box x p q i j) (box y p q (a-i) (b-j)) := by
  intro z hz
  apply (g.machine hp hq ne hN ha hb x z).through (r := (a-i)+(b-j))
  exact ⟨x,i,j,hi,hj,by omega,rfl,(box_eq hz).symm,legal⟩

theorem odd_transpose (A B : Finset (ZMod N)) (D : ℕ) :
    (oddMatrix A B D)ᵀ = oddMatrix B A D := by
  ext x y
  simp only [Matrix.transpose_apply, oddMatrix, Matrix.of_apply]
  congr 1
  ac_rfl

theorem Arena.both (g : Arena P p q a b)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hN : N = 2^D * (p^a*q^b))
    (ha : Complete A p q a b) (hb : Complete B p q a b)
    (hi : i ≤ a) (hj : j ≤ b) (legal : P (box x p q i j) (box y p q (a-i) (b-j))) :
    Tree.Through (oddMatrix A B D) (box x p q i j) (box y p q (a-i) (b-j)) ∧
    Tree.Through (oddMatrix A B D)ᵀ (box y p q (a-i) (b-j)) (box x p q i j) := by
  refine ⟨g.through hp hq ne hN ha hb hi hj legal,?_⟩
  rw [odd_transpose]
  have h : Flip P (box y p q (a-i) (b-j)) (box x p q (a-(a-i)) (b-(b-j))) := by
    rw [Nat.sub_sub_self hi,Nat.sub_sub_self hj]
    exact legal
  have t := g.flip.through hp hq ne hN hb ha (by omega) (by omega) h
  rwa [Nat.sub_sub_self hi,Nat.sub_sub_self hj] at t

/-- Actual root trees with only odd arities, and fresh forward and
reverse trees through every node of every one of those root trees. -/
theorem Arena.certificate (g : Arena P p q a b)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (op : Odd p) (oq : Odd q)
    (hN : N = 2^D * (p^a*q^b)) (hs : SpectralPair A B) (hm : Odd A.card) :
    Certificate A B D := by
  obtain ⟨x,hx⟩ := card_pos.mp hm.pos
  have ha := complete_odd hp hq ne hN hs hm
  have hb := complete_odd hp hq ne hN hs.symm (by rwa [← hs.1])
  have machines := g.machine hp hq ne hN ha hb ⟨x,hx⟩
  choose trees ht using fun y ↦ (machines y).build (machines y).root
  refine ⟨trees,fun y ↦ (ht y).1 ⟨op,oq⟩,?_⟩
  intro y U V hv
  obtain ⟨r,z,i,j,hi,hj,_,rfl,rfl,h⟩ := (ht y).2 U V hv
  exact g.both hp hq ne hN ha hb hi hj h

end A11.Grow

