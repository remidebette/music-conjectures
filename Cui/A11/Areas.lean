module

public import Cui.A11.Family

/-!
A bridge from legal rectangles to a common complement. The grid may
depend on the *individual* point x of the partner. Only the spectrum
and its chosen point y need to stay fixed.
-/

@[expose] public section

namespace A11.Family
open TriplePriority Finset Axes
variable {N p q b a m : ℕ} {A B : Finset (ZMod N)} {x y z : ZMod N}
  {L R : ℕ → ℕ → Prop}

theorem swap_cell (B : Finset (ZMod N)) (y : ZMod N) (p q i j : ℕ) :
    cell B y q p j i = cell B y p q i j := by
  ext t
  simp only [cell,mem_filter,and_comm]

/-- Coordinates run in the order in which B is read. -/
structure Geometry (A B : Finset (ZMod N)) (x y : ZMod N)
    (p q b a : ℕ) (L R : ℕ → ℕ → Prop) : Prop where
  grid : Grid b a L R
  skip : NoSkip b a L R
  counts : Counts B y p q b a (Legal L R)
  area : ∀ i j, i ≤ b → j ≤ a → Legal L R i j →
    (cell B y p q i j).card * (cell A x p q (b-i) (a-j)).card = B.card

theorem Geometry.swap (g : Geometry A B x y p q b a L R) :
    Geometry A B x y q p a b (fun j i => R i j) (fun j i => L i j) := by
  refine ⟨⟨g.grid.vert,g.grid.horiz⟩,?_,⟨?_,?_,?_⟩,?_⟩
  · intro j i ja ib hl hr
    exact g.skip i j ib ja hr hl
  · intro j i ja ib h
    rw [swap_cell B y p q i j]
    exact g.counts.divides i j ib ja ⟨h.2,h.1⟩
  · intro j i ja ib h h'
    rw [swap_cell B y p q i j,swap_cell B y p q (i+1) j]
    exact g.counts.east i j ib ja ⟨h.2,h.1⟩ ⟨h'.2,h'.1⟩
  · intro j i ja ib h h'
    rw [swap_cell B y p q i j,swap_cell B y p q i (j+1)]
    exact g.counts.north i j ib ja ⟨h.2,h.1⟩ ⟨h'.2,h'.1⟩
  · intro j i ja ib h
    rw [swap_cell B y p q i j,swap_cell A x p q (b-i) (a-j)]
    exact g.area i j ib ja ⟨h.2,h.1⟩

/-- If the partner cell strictly grows, the spectrum cell must shrink.
This detects a true branch without positing synchronized marks. -/
theorem Geometry.crossing (g : Geometry A B x y p q b a L R)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hy : y ∈ B)
    {i j : ℕ} (ib : i < b) (ja : j ≤ a)
    (e : Legal L R i j) (e' : Legal L R (i+1) j)
    (out : z ∉ cell A x p q (b-i) (a-j))
    (inside : z ∈ cell A x p q (b-(i+1)) (a-j)) :
    Witness B y p q b a x z := by
  obtain ⟨P,ph,_⟩ := g.grid.scheduleThrough g.skip (law hp hq ne hy g.counts) ib ja e e'
  have act : mark B y p q i j = 1 := by
    by_contra h
    have zero : mark B y p q i j = 0 := by unfold mark at *; split at h <;> simp_all
    have cnt := g.counts.east i j ib ja e e'
    rw [zero,pow_zero,one_mul] at cnt
    have hpos : 0 < (cell B y p q i j).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl,rfl⟩⟩
    have eq := (g.area i j ib.le ja e).trans (g.area (i+1) j ib ja e').symm
    rw [← cnt] at eq
    have same := Nat.eq_of_mul_eq_mul_left hpos eq
    have sub : cell A x p q (b-i) (a-j) ⊆ cell A x p q (b-(i+1)) (a-j) := by
      intro t ht
      obtain ⟨ht,he,hq'⟩ := mem_filter.mp ht
      have hd := pow_dvd_pow p (show b-(i+1) ≤ b-i by omega)
      exact mem_filter.mpr ⟨ht,by rw [← Nat.mod_mod_of_dvd t.val hd,he,
        Nat.mod_mod_of_dvd _ hd],hq'⟩
    exact out ((eq_of_subset_of_card_le sub same.ge).symm ▸ inside)
  obtain ⟨hz,low,other⟩ := mem_filter.mp inside
  refine ⟨P,i,ib,by rw [ph,act],?_,?_⟩
  · rw [show b-1-i = b-(i+1) by omega]
    exact low.symm
  · rw [show b-1-i+1 = b-i by omega]
    exact fun high => out (mem_filter.mpr ⟨hz,high.symm,other⟩)

theorem path_step {ok : ℕ → ℕ → Prop} {i j k l : ℕ}
    (path : Path ok i j k l) (C : ℕ → ℕ → Prop) (no : ¬ C i j) (yes : C k l) :
    (∃ u v, u < k ∧ v ≤ l ∧ ok u v ∧ ok (u+1) v ∧ ¬ C u v ∧ C (u+1) v) ∨
    (∃ u v, u ≤ k ∧ v < l ∧ ok u v ∧ ok u (v+1) ∧ ¬ C u v ∧ C u (v+1)) := by
  have first {r s t w} (p : Path ok r s t w) : ok r s := by
    cases p <;> assumption
  induction path with
  | same => exact (no yes).elim
  | @east i j k l e rest ih =>
    by_cases h : C (i+1) j
    · exact .inl ⟨i,j,rest.bounds.1,rest.bounds.2,e,first rest,no,h⟩
    exact ih h yes
  | @north i j k l e rest ih =>
    by_cases h : C i (j+1)
    · exact .inr ⟨i,j,rest.bounds.1,rest.bounds.2,e,first rest,no,h⟩
    exact ih h yes

theorem Geometry.separates (g : Geometry A B x y p q b a L R)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hy : y ∈ B)
    (hx : x ∈ A) (hz : z ∈ A) (diff : x ≠ z) :
    Witness B y p q b a x z ∨ Witness B y q p a b x z := by
  have root : Legal L R 0 0 := ⟨(g.grid.vert 0 (Nat.zero_le _)).start,
    (g.grid.horiz 0 (Nat.zero_le _)).start⟩
  have area := g.area 0 0 (Nat.zero_le _) (Nat.zero_le _) root
  have zero (S : Finset (ZMod N)) (t : ZMod N) : cell S t p q 0 0 = S := by
    simp [cell,Nat.mod_one]
  rw [zero,Nat.sub_zero,Nat.sub_zero] at area
  have card := Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨y,hy⟩) (area.trans (Nat.mul_one _).symm)
  have no : z ∉ cell A x p q (b-0) (a-0) := by
    rw [Nat.sub_zero,Nat.sub_zero]
    exact fun h => diff ((card_le_one_iff.mp card.le)
      (mem_filter.mpr ⟨hx,rfl,rfl⟩) h)
  have yes : z ∈ cell A x p q (b-b) (a-a) := by rw [Nat.sub_self,Nat.sub_self,zero]; exact hz
  rcases path_step (g.grid.path g.skip) (fun i j => z ∈ cell A x p q (b-i) (a-j)) no yes with
    ⟨i,j,ib,ja,e,e',out,inside⟩ | ⟨i,j,ib,ja,e,e',out,inside⟩
  · exact .inl (g.crossing hp hq ne hy ib ja e e' out inside)
  right
  apply g.swap.crossing hq hp ne.symm hy ja ib ⟨e.2,e.1⟩ ⟨e'.2,e'.1⟩
  · rw [swap_cell A x p q]; exact out
  · rw [swap_cell A x p q]; exact inside

/-- From local hypotheses for each partner separately to one T per B.
The legal grids themselves can change with A and with x. -/
theorem common_of_geometry [NeZero N] (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hd : p^b ∣ N) (he : q^a ∣ N) (hm : 0 < m)
    (h : ∀ B : Finset (ZMod N), B.card = m → ∀ y ∈ B, ∀ A : Finset (ZMod N),
      SpectralPair A B → ∀ x ∈ A, ∃ L R, Geometry A B x y p q b a L R) :
    CommonAt N m := by
  apply common hp hq ne hd he hm
  intro B hB
  obtain ⟨y,hy⟩ := card_pos.mp (hB.symm ▸ hm : 0 < B.card)
  refine ⟨y,hy,?_⟩
  intro A hs x z ne'
  obtain ⟨L,R,g⟩ := h B hB y hy A hs x.val x.property
  exact g.separates hp hq ne hy x.property z.property (fun e => ne' (Subtype.ext e))

end A11.Family
