module

public import MusicConjectures.Chords.BCISliceShift
public import MusicConjectures.Chords.BCIUniform
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Rows of a chord on a squarefree note clock, and Lemma S

Notation of `BCIUniform.lean`. For a chord `A` and a point `d`, the *row* of `d` at level `m` is
the part of `A` in the `m`-fibre of `d`: it says how a note `m`-fibre is joined to a block
`m`-fibre at distance `d`.

* `Nstar A l` : the positions whose row at level `l` is not constant in the coordinate `l`.
* `Sees A m d l` : the row of `d` at level `m` sees the coordinate `l`.
* `rowPer A m d` : the periods of the row of `d` at level `m`, a product of coordinate groups.
* `sees_map_iff`, `nstar_map_iff` : **Lemma T** (the twin criterion). A uniform symmetry of the web
  carries rows that see `l` to rows that see `l`.
* `eq_of_row_shift` : **Lemma S (b)**. A uniform symmetry that shifts by `a` and `a'` the coordinate
  `j` of a note fibre and of a block fibre joined by a row of `Nstar A j`, and has multiplier 1 at
  the later levels which that row sees, has `a = a'`.

Paper proof: `notes/problems/bci-2m-k4-rest.md`, section 0 (Lemma T), and
`notes/problems/bci-2m-k5.md`, section 2 (Lemma S). The descent to the seen coordinates of the
paper is not needed: the unseen coordinates are left in place and the maps act on them as the
identity.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open TwoQP

variable {n : ℕ} {p : Fin n → ℕ}

/-- The positions whose row at level `l` is not constant in the coordinate `l`. -/
def Nstar (A : Set (Pt p)) (l : Fin n) : Set (Pt p) :=
  {d | ∃ a c, Agree l d a ∧ ¬(a ∈ A ↔ a + Pi.single l c ∈ A)}

/-- The row of `d` at level `m` **sees** the coordinate `l`. -/
def Sees (A : Set (Pt p)) (m : ℕ) (d : Pt p) (l : Fin n) : Prop := ∃ a, Agree m d a ∧ a ∈ Nstar A l

variable {A : Set (Pt p)} {m : ℕ} {d d' x y : Pt p} {l : Fin n}

theorem nstar_congr (h : Agree l d d') : d ∈ Nstar A l ↔ d' ∈ Nstar A l :=
  ⟨fun ⟨a, c, h1, h2⟩ => ⟨a, c, h.symm.trans h1, h2⟩, fun ⟨a, c, h1, h2⟩ => ⟨a, c, h.trans h1, h2⟩⟩

theorem sees_congr (h : Agree m d d') : Sees A m d l ↔ Sees A m d' l :=
  ⟨fun ⟨a, h1, h2⟩ => ⟨a, h.symm.trans h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h.trans h1, h2⟩⟩

theorem sees_self_iff : Sees A l d l ↔ d ∈ Nstar A l :=
  ⟨fun ⟨_, h1, h2⟩ => (nstar_congr h1).2 h2, fun h => ⟨d, .refl _ _, h⟩⟩

/-- The **periods** of the row of `d` at level `m`. -/
def rowPer (A : Set (Pt p)) (m : ℕ) (d : Pt p) : AddSubgroup (Pt p) where
  carrier := {v | Agree m 0 v ∧ ∀ a, Agree m d a → (a ∈ A ↔ a + v ∈ A)}
  zero_mem' := ⟨.refl _ _, fun a _ => by simp⟩
  add_mem' := fun {v w} hv hw => ⟨by simpa using hv.1.add hw.1, fun a ha => by
    rw [hv.2 a ha, hw.2 (a + v) (ha.trans (by simpa using (Agree.refl m a).add hv.1)), add_assoc]⟩
  neg_mem' := fun {v} hv => ⟨by simpa using (Agree.refl m 0).sub hv.1, fun a ha => by
    rw [hv.2 (a + -v) (ha.trans (by simpa [sub_eq_add_neg] using (Agree.refl m a).sub hv.1)),
      neg_add_cancel_right]⟩

theorem rowPer_congr (h : Agree m d d') : rowPer A m d = rowPer A m d' := by
  ext v
  exact ⟨fun hv => ⟨hv.1, fun a ha => hv.2 a (h.trans ha)⟩,
    fun hv => ⟨hv.1, fun a ha => hv.2 a (h.symm.trans ha)⟩⟩

theorem not_sees_iff (hl : m ≤ l) : ¬ Sees A m d l ↔ ∀ c, Pi.single l c ∈ rowPer A m d := by
  constructor
  · refine fun h c => ⟨agree_zero_single hl c, fun a ha => ?_⟩
    by_contra hn
    exact h ⟨a, ha, a, c, .refl _ _, hn⟩
  · rintro h ⟨a, ha, b, c, hab, hn⟩
    exact hn ((h c).2 b (ha.trans (hab.mono hl)))

/-- A row with a period whose coordinate `l` is invertible does not see the coordinate `l`. -/
theorem not_sees_of_isUnit [LevelSizes p] (hp : Coprimes p) {v : Pt p} (hl : m ≤ l)
    (hv : v ∈ rowPer A m d) (hu : IsUnit (v l)) : ¬ Sees A m d l :=
  (not_sees_iff hl).2 (single_mem_of_mem hp _ hv hu)

/-- A period of a row does not move a coordinate the row sees, at a prime level. -/
theorem apply_eq_zero_of_mem_rowPer [LevelSizes p] (hp : Coprimes p) {v : Pt p} (hl : m ≤ l)
    [Fact (p l).Prime] (hv : v ∈ rowPer A m d) (hs : Sees A m d l) : v l = 0 := by
  by_contra h
  exact not_sees_of_isUnit hp hl hv (isUnit_iff_ne_zero.2 h) hs

/-- Moving only coordinates that a row does not see gives a period of the row. -/
theorem mem_rowPer_of {v : Pt p} (h0 : Agree m 0 v)
    (h : ∀ l : Fin n, m ≤ l → v l ≠ 0 → ¬ Sees A m d l) : v ∈ rowPer A m d := by
  refine mem_of_forall_single _ fun l => ?_
  by_cases hv : v l = 0
  · rw [hv, Pi.single_zero]; exact zero_mem _
  · rcases lt_or_ge l.val m with hl | hl
    · exact absurd (h0 l hl).symm hv
    · exact (not_sees_iff hl).1 (h l hl hv) _

/-- Whether a point lies in the chord depends only on its fibre and on the seen coordinates. -/
theorem mem_iff_of_agree {a b : Pt p} (h : Agree m a b)
    (hs : ∀ l : Fin n, m ≤ l → Sees A m a l → a l = b l) : a ∈ A ↔ b ∈ A := by
  have hv : b - a ∈ rowPer A m a := mem_rowPer_of (by simpa using h.sub (.refl m a))
    fun l hl hne hs' => hne (by simp [hs l hl hs'])
  simpa using hv.2 a (.refl _ _)

/-! ### Lemma T: twins go to twins -/

section Twins

variable {g : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}

/-- Two notes with the same neighbours in a block fibre go to two notes with the same neighbours
in the image fibre. -/
theorem note_twin (hg : g ∈ uniformWeb A) {v : Pt p} (hv : v ∈ rowPer A m (y - x)) :
    g.1 (x + v) - g.1 x ∈ rowPer A m (g.2 y - g.1 x) := by
  have hxv : Agree m x (x + v) := by simpa using (Agree.refl m x).add hv.1
  rw [← neg_mem_iff]
  refine ⟨by simpa using ((hg.1.agree hxv).sub (.refl m (g.1 (x + v)))).symm, fun a ha => ?_⟩
  obtain ⟨y', hy'⟩ := g.2.surjective (a + g.1 x)
  have h1 : Agree m y y' := hg.2.1.agree_iff.1 (by
    rw [hy']; simpa using ha.add (.refl m (g.1 x)))
  have h2 := hg.2.2 x y'
  have h3 := hg.2.2 (x + v) y'
  have h4 := (neg_mem hv).2 (y' - x) (h1.sub (.refl m x))
  rw [hy'] at h2 h3
  rw [add_sub_cancel_right] at h2
  rw [show a + -(g.1 (x + v) - g.1 x) = a + g.1 x - g.1 (x + v) by abel, ← h3, ← h2, h4]
  rw [show y' - x + -v = y' - (x + v) by abel]

/-- The same for two blocks. -/
theorem block_twin (hg : g ∈ uniformWeb A) {v : Pt p} (hv : v ∈ rowPer A m (y - x)) :
    g.2 (y + v) - g.2 y ∈ rowPer A m (g.2 y - g.1 x) := by
  have hyv : Agree m y (y + v) := by simpa using (Agree.refl m y).add hv.1
  refine ⟨by simpa using ((hg.2.1.agree hyv).sub (.refl m (g.2 y))), fun a ha => ?_⟩
  obtain ⟨x', hx'⟩ := g.1.surjective (g.2 y - a)
  have h1 : Agree m x x' := hg.1.agree_iff.1 (by
    rw [hx']; simpa using (Agree.refl m (g.2 y)).sub ha)
  have h2 := hg.2.2 x' y
  have h3 := hg.2.2 x' (y + v)
  have h4 := hv.2 (y - x') ((Agree.refl m y).sub h1)
  rw [hx'] at h2 h3
  rw [sub_sub_cancel] at h2
  rw [show a + (g.2 (y + v) - g.2 y) = g.2 (y + v) - (g.2 y - a) by abel, ← h3, ← h2, h4]
  rw [show y - x' + v = y + v - x' by abel]

private theorem sees_of_map [LevelSizes p] (hp : Coprimes p) (hg : g ∈ uniformWeb A) (hl : m ≤ l)
    (h : Sees A m (g.2 y - g.1 x) l) : Sees A m (y - x) l := by
  by_contra hn
  have h1 := note_twin hg ((not_sees_iff hl).1 hn 1)
  exact not_sees_of_isUnit hp hl h1 (hg.1.isUnit_mu l x) h

/-- **Lemma T**: a uniform symmetry of the web keeps "the row sees the coordinate `l`". -/
theorem sees_map_iff [LevelSizes p] (hp : Coprimes p) (hg : g ∈ uniformWeb A) (hl : m ≤ l) :
    Sees A m (g.2 y - g.1 x) l ↔ Sees A m (y - x) l := by
  refine ⟨sees_of_map hp hg hl, fun h => ?_⟩
  refine sees_of_map (x := g.1 x) (y := g.2 y) hp (inv_mem hg) hl ?_
  simpa using h

/-- A uniform symmetry of the web keeps the rows that are not constant in their coordinate. -/
theorem nstar_map_iff [LevelSizes p] (hp : Coprimes p) (hg : g ∈ uniformWeb A) :
    g.2 y - g.1 x ∈ Nstar A l ↔ y - x ∈ Nstar A l := by
  rw [← sees_self_iff, ← sees_self_iff, sees_map_iff hp hg le_rfl]

end Twins

/-! ### Unitriangular maps -/

/-- A map with multiplier 1 at the levels of `S`, each of these coordinates depending only on the
earlier ones of `S` and on coordinates (those of `F`) that the map fixes, is the identity on `S`
if some power of it, of exponent prime to the levels of `S`, is the identity. -/
theorem apply_eq_of_iterate {f : Pt p → Pt p} {S F : Set (Fin n)}
    (h : ∀ l ∈ S, ∀ x x', (∀ j ∈ F, x j = x' j) → (∀ j ∈ S, j < l → x j = x' j) →
      f x' l - f x l = x' l - x l)
    (hF : ∀ x, ∀ j ∈ F, f x j = x j) {N : ℕ} (hN : ∀ x, f^[N] x = x)
    (hNp : ∀ l ∈ S, IsUnit (N : ZMod (p l))) : ∀ l ∈ S, ∀ x, f x l = x l := by
  intro l
  induction l using WellFoundedLT.induction with
  | _ l ih =>
    intro hl x
    have hfix : ∀ k, (∀ j ∈ F, x j = f^[k] x j) ∧ (∀ j ∈ S, j < l → x j = f^[k] x j) ∧
        f^[k] x l = x l + k * (f x l - x l) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        obtain ⟨h1, h2, h3⟩ := ihk
        rw [Function.iterate_succ_apply']
        refine ⟨fun j hj => (h1 j hj).trans (hF _ j hj).symm,
          fun j hj hjl => (h2 j hj hjl).trans (ih j hjl hj _).symm, ?_⟩
        have := h l hl x _ h1 h2
        push_cast
        linear_combination this + h3
    have := (hfix N).2.2
    rw [hN] at this
    have h0 : (N : ZMod (p l)) * (f x l - x l) = 0 := by linear_combination -this
    exact sub_eq_zero.1 ((hNp l hl).mul_right_eq_zero.1 h0)

/-- The unitriangular permutations of the points that fix the coordinate `j`. -/
def unip (p : Fin n → ℕ) (j : Fin n) : Subgroup (Equiv.Perm (Pt p)) where
  carrier := {u | Uniform u ∧ (∀ i x, mu u i x = 1) ∧ ∀ x, u x j = x j}
  one_mem' := ⟨uniform_id.1, uniform_id.2, fun _ => rfl⟩
  mul_mem' := fun {u v} hu hv => ⟨hu.1.comp hv.1, fun i x => by
    have := hu.1.mu_comp hv.1 i x
    rw [hu.2.1, hv.2.1, one_mul] at this
    exact this, fun x => (hu.2.2 _).trans (hv.2.2 _)⟩
  inv_mem' := fun {u} hu => ⟨hu.1.symm, fun i x => by
    have := hu.1.mu_comp hu.1.symm i x
    rw [hu.2.1, one_mul] at this
    rw [← this]
    have e : (⇑u ∘ ⇑(u⁻¹) : Pt p → Pt p) = id := by ext x; simp
    rw [e, uniform_id.2], fun x => by simpa using (hu.2.2 (u⁻¹ x)).symm⟩

/-- The order of the group of unitriangular permutations that fix the coordinate `j` is prime to
`p j`, for `p j` prime. -/
theorem card_unip_coprime [LevelSizes p] (hp : Coprimes p) (j : Fin n) [Fact (p j).Prime] :
    (Nat.card (unip p j)).Coprime (p j) := by
  refine ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hd => ?_).symm
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (p j) hd
  have h1 : ∀ x, (u.1)^[p j] x = x := fun x => by
    have := congrArg (fun w : unip p j => w.1 x) (hu ▸ pow_orderOf_eq_one u)
    simpa [← Equiv.Perm.iterate_eq_pow] using this
  have h2 := apply_eq_of_iterate (S := {l | l ≠ j}) (F := {j}) (f := u.1) (N := p j)
    (fun l _ x x' hj hx => ?_) (fun x i hi => by rw [Set.mem_singleton_iff.1 hi]; exact u.2.2.2 x)
    h1 fun l hl => ?_
  · have : u = 1 := by
      refine Subtype.ext (Equiv.ext fun x => funext fun l => ?_)
      by_cases hl : l = j
      · subst hl; exact u.2.2.2 x
      · exact h2 l hl x
    rw [this, orderOf_one] at hu
    exact (Fact.out : (p j).Prime).one_lt.ne hu
  · have ha : Agree l x x' := fun i hi => by
      by_cases hij : i = j
      · subst hij; exact hj i rfl
      · exact hx i hij hi
    rw [u.2.1.sub_eq ha, u.2.2.1, one_mul]
  · exact (ZMod.isUnit_iff_coprime _ _).2 (hp (Ne.symm hl))

/-! ### Lemma S -/

/-- The point with the coordinates of `d` before `j`, of `w` after `j`, and `e` at `j`. -/
def glue (j : Fin n) (d : Pt p) (e : ZMod (p j)) (w : Pt p) : Pt p :=
  Function.update (fun i => if i < j then d i else w i) j e

theorem glue_self (j : Fin n) (d : Pt p) (e : ZMod (p j)) (w : Pt p) : glue j d e w j = e := by
  simp [glue]

theorem glue_lt {j i : Fin n} (h : i < j) (d : Pt p) (e : ZMod (p j)) (w : Pt p) :
    glue j d e w i = d i := by simp [glue, h.ne, h]

theorem glue_gt {j i : Fin n} (h : j < i) (d : Pt p) (e : ZMod (p j)) (w : Pt p) :
    glue j d e w i = w i := by simp [glue, h.ne', h.le]

theorem glue_sub (j : Fin n) (d d' : Pt p) (e e' : ZMod (p j)) (w w' : Pt p) :
    glue j d e w - glue j d' e' w' = glue j (d - d') (e - e') (w - w') := by
  ext i
  rcases lt_trichotomy i j with h | rfl | h
  · simp [glue_lt h]
  · simp [glue_self]
  · simp [glue_gt h]

theorem agree_glue (j : Fin n) (d : Pt p) (e : ZMod (p j)) (w : Pt p) : Agree j d (glue j d e w) :=
  fun _ hi => (glue_lt hi _ _ _).symm

open scoped Classical in
/-- The map that a symmetry induces inside a layer: the coordinates of `L` after `j` move as the
symmetry moves them, the others stay. -/
noncomputable def layerFun (f : Pt p → Pt p) (j : Fin n) (L : Set (Fin n)) (x : Pt p)
    (s : ZMod (p j)) (v : Pt p) : Pt p :=
  fun l => if j < l ∧ l ∈ L then f (glue j x s v) l else v l

theorem layerFun_uniform {f : Pt p → Pt p} (hf : Uniform f) {j : Fin n} {L : Set (Fin n)} {x : Pt p}
    (h1 : ∀ l ∈ L, j < l → ∀ x', Agree j x x' → mu f l x' = 1) (s : ZMod (p j)) :
    Uniform (layerFun f j L x s) ∧ ∀ i v, mu (layerFun f j L x s) i v = 1 := by
  refine uniform_of (fun _ _ => 1) (fun l v v' h => ?_) fun _ _ => isUnit_one
  by_cases hl : j < l ∧ l ∈ L
  · have ha : Agree l (glue j x s v) (glue j x s v') := fun i hi => by
      rcases lt_trichotomy i j with h' | rfl | h'
      · simp [glue_lt h']
      · simp [glue_self]
      · simp [glue_gt h', h i hi]
    simp only [layerFun, ite_eq_left hl]
    rw [hf.sub_eq ha, h1 l hl.2 hl.1 _ (agree_glue _ _ _ _), glue_gt hl.1, glue_gt hl.1]
  · simp [layerFun, ite_eq_right hl]

theorem layerFun_mem [LevelSizes p] {f : Pt p → Pt p} (hf : Uniform f) {j : Fin n}
    {L : Set (Fin n)} {x : Pt p}
    (h1 : ∀ l ∈ L, j < l → ∀ x', Agree j x x' → mu f l x' = 1) (s : ZMod (p j)) :
    (layerFun_uniform hf h1 s).1.toPerm ∈ unip p j :=
  ⟨(layerFun_uniform hf h1 s).1, (layerFun_uniform hf h1 s).2, fun x => by simp [layerFun]⟩

/-- **Lemma S (b).** Let a uniform symmetry of the web keep the `j`-fibres of the note `x` and of
the block `y`, joined by a row not constant in the coordinate `j`, and add `a` to the coordinate
`j` of the first, `a'` to that of the second. If it has multiplier 1 on these fibres at every
later level that the row sees, then `a = a'`. The level `j` is a prime. -/
theorem eq_of_row_shift [LevelSizes p] (hp : Coprimes p) {g : Equiv.Perm (Pt p) × Equiv.Perm (Pt p)}
    (hg : g ∈ uniformWeb A) {j : Fin n} [Fact (p j).Prime] (hD : y - x ∈ Nstar A j)
    {a a' : ZMod (p j)}
    (hx : ∀ x', Agree j x x' → Agree j x (g.1 x') ∧ g.1 x' j = x' j + a)
    (hy : ∀ y', Agree j y y' → Agree j y (g.2 y') ∧ g.2 y' j = y' j + a')
    (h1 : ∀ l, j < l → Sees A j (y - x) l →
      (∀ x', Agree j x x' → mu g.1 l x' = 1) ∧ ∀ y', Agree j y y' → mu g.2 l y' = 1) :
    a = a' := by
  let L : Set (Fin n) := {l | Sees A j (y - x) l}
  have hα := fun s => layerFun_mem (L := L) hg.1 (fun l hl hjl => (h1 l hjl hl).1) s
  have hβ := fun s => layerFun_mem (L := L) hg.2.1 (fun l hl hjl => (h1 l hjl hl).2) s
  have hQ : IsPGroup (p j) (Multiplicative (ZMod (p j))) :=
    IsPGroup.of_card (n := 1) (by simp)
  have key := slice_add_eq hQ (card_unip_coprime hp j)
    (E := fun e v v' => glue j (y - x) e (v' - v) ∈ A) hα hβ (a := a) (a' := a') ?_
  · -- the row is unchanged by the shift `a' - a`
    have hper : (Pi.single j (a' - a) : Pt p) ∈ rowPer A j (y - x) := by
      refine ⟨agree_zero_single le_rfl _, fun b hb => ?_⟩
      have := key (b j) 0 b
      have e1 : glue j (y - x) (b j) (b - 0) = b := by
        ext i
        rcases lt_trichotomy i j with h | rfl | h
        · rw [glue_lt h, hb i h]
        · rw [glue_self]
        · rw [glue_gt h, sub_zero]
      have e2 : glue j (y - x) (b j + (a' - a)) (b - 0) = b + Pi.single j (a' - a) := by
        ext i
        rcases lt_trichotomy i j with h | rfl | h
        · rw [glue_lt h, hb i h]; simp [Pi.single_eq_of_ne h.ne]
        · rw [glue_self]; simp
        · rw [glue_gt h]; simp [Pi.single_eq_of_ne h.ne']
      rw [e1, e2] at this
      exact this
    have := apply_eq_zero_of_mem_rowPer hp le_rfl hper (sees_self_iff.2 hD)
    rw [Pi.single_eq_same, sub_eq_zero] at this
    exact this.symm
  · -- the maps inside the layers keep the edges
    intro s s' v v'
    rw [← glue_sub, hg.2.2]
    have ax := hx _ (agree_glue j x s v)
    have ay := hy _ (agree_glue j y s' v')
    refine mem_iff_of_agree (m := j) ?_ fun l hl hs => ?_
    · exact (ay.1.symm.sub ax.1.symm).trans (agree_glue _ _ _ _)
    · rcases hl.eq_or_lt with h | h
      · obtain rfl := Fin.ext h
        rw [glue_self, Pi.sub_apply, ax.2, ay.2, glue_self, glue_self]
      · have hL : l ∈ L := (sees_congr (ay.1.symm.sub ax.1.symm)).1 hs
        have h' : j < l := h
        rw [glue_gt h']
        simp [layerFun, h', hL]

end OrbitCover.Squarefree
