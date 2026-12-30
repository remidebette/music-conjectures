module

public import MusicConjectures.Paths.BundleHeights
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# A tree in three Hamilton cycles

Three permutations of the classes modulo a step, each going all round, are three Hamilton cycles.
The bundles over them have `g 0 ≥ g 1 ≥ g 2` tours. Here every class but the root `o` gets a parent,
so that `BundleHeights.lean` can choose the heights.

* `Round.exists_grow`: from a set of classes one can always go on along a cycle.
* `Round.exists_start`: outside a set `R` of `k` classes among `3 k - 2` or more, a cycle has two
  classes, not next to `R`, that can be reached by four new classes at most.
* `Skeleton`: a path `R` of `g 1` classes in the cycle 1, and `g 2 - 1` classes `N` reached from it
  along the cycle 2. The other classes are arcs of the cycle 0. Each arc hangs on one of its ends:
  between the classes `z` and `y` on the next one, between `y` and `z` on the last one. So at most
  one arc hangs on each class of `R` and `N`, but two on `y`, and none on `z`.
* **`exists_tree`**: the parents, with all that `Frame.exists_heights` asks for.
-/

@[expose] public section

namespace LiftedTours

/-! ### One cycle -/

section round

variable {X : Type*} {f : Equiv.Perm X}

/-- `f` goes all round. -/
def Round (f : Equiv.Perm X) : Prop := ∀ a b, ∃ i : ℕ, f^[i] a = b

/-- The places are numbered from `z` along `f`. -/
structure Numbered [Fintype X] (f : Equiv.Perm X) (z : X) (idx : X → ℕ) : Prop where
  lt : ∀ q, idx q < Fintype.card X
  zero : idx z = 0
  succ : ∀ q, idx q + 1 < Fintype.card X → idx (f q) = idx q + 1
  last : ∀ q, idx q + 1 = Fintype.card X → f q = z
  inj : Function.Injective idx

theorem Round.exists_numbered [Fintype X] (h : Round f) (z : X) : ∃ idx, Numbered f z idx := by
  classical
  have per : z ∈ Function.periodicPts f := f.injective.mem_periodicPts z
  have pos := Function.minimalPeriod_pos_of_mem_periodicPts per
  set N := Function.minimalPeriod f z with hN
  have ex : ∀ q, ∃ i, i < N ∧ f^[i] z = q := fun q => by
    obtain ⟨i, hi⟩ := h z q
    exact ⟨i % N, Nat.mod_lt _ pos, by rw [Function.iterate_mod_minimalPeriod_eq, hi]⟩
  choose idx lt it using ex
  have inj : Function.Injective idx := fun q q' e => by rw [← it q, ← it q', e]
  have uniq : ∀ i < N, idx (f^[i] z) = i := fun i hi =>
    Function.iterate_injOn_Iio_minimalPeriod (lt _) hi (it _)
  have card : Fintype.card X = N := by
    have : Finset.univ.image idx = Finset.range N := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨q, e⟩ => e ▸ lt q, fun hi => ⟨_, uniq i hi⟩⟩
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ inj, this, Finset.card_range]
  refine ⟨idx, by rw [card]; exact lt, uniq 0 pos, fun q hq => ?_, fun q hq => ?_, inj⟩
  · have := uniq (idx q + 1) (by omega)
    rwa [Function.iterate_succ_apply', it] at this
  · have : f^[idx q + 1] z = z := by
      rw [hq, card, hN]; exact Function.iterate_minimalPeriod
    rwa [Function.iterate_succ_apply', it] at this

theorem Numbered.pred [Fintype X] {z : X} {idx : X → ℕ} (h : Numbered f z idx) {q : X}
    (hq : q ≠ z) : idx (f.symm q) + 1 = idx q := by
  have h1 := h.lt (f.symm q)
  rcases Nat.lt_or_ge (idx (f.symm q) + 1) (Fintype.card X) with h2 | h2
  · have := h.succ _ h2
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · have := h.last (f.symm q) (by omega)
    rw [Equiv.apply_symm_apply] at this
    exact absurd this hq

theorem Numbered.card_lt [Fintype X] [DecidableEq X] {z : X} {idx : X → ℕ}
    (h : Numbered f z idx) {k : ℕ} (hk : k ≤ Fintype.card X) :
    (Finset.univ.filter fun q => idx q < k).card = k := by
  have e : Finset.univ.image idx = Finset.range (Fintype.card X) :=
    Finset.eq_of_subset_of_card_le (fun i hi => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hi; exact Finset.mem_range.2 (h.lt q))
      (by rw [Finset.card_image_of_injective _ h.inj, Finset.card_range, Finset.card_univ])
  have e' : (Finset.univ.filter fun q => idx q < k).image idx = Finset.range k := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨q, h1, h2⟩ => h2 ▸ h1, fun hi => ?_⟩
    have : i ∈ Finset.univ.image idx := by rw [e]; exact Finset.mem_range.2 (by omega)
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 this
    exact ⟨q, hi, rfl⟩
  rw [← Finset.card_image_of_injective _ h.inj, e', Finset.card_range]

variable [Fintype X] [DecidableEq X]

/-- **Going on along a cycle.** `N` holds with each place the one before, unless this is in `R`.
Such a set can be made larger. -/
theorem Round.exists_grow (h : Round f) {R N : Finset X} (hR : R.Nonempty) (dis : Disjoint R N)
    (cl : ∀ q ∈ N, f.symm q ∈ R ∪ N) {k : ℕ} (hk : N.card ≤ k)
    (hn : R.card + k ≤ Fintype.card X) :
    ∃ N', N ⊆ N' ∧ N'.card = k ∧ Disjoint R N' ∧ ∀ q ∈ N', f.symm q ∈ R ∪ N' := by
  induction k with
  | zero => exact ⟨N, subset_rfl, by omega, dis, cl⟩
  | succ k ih =>
    rcases Nat.lt_or_ge k N.card with h1 | h1
    · exact ⟨N, subset_rfl, by omega, dis, cl⟩
    obtain ⟨N', h2, h3, h4, h5⟩ := ih h1 (by omega)
    obtain ⟨q, q1, q2⟩ : ∃ q ∈ R ∪ N', f q ∉ R ∪ N' := by
      by_contra hh
      push Not at hh
      obtain ⟨a, ha⟩ := hR
      have it : ∀ i : ℕ, f^[i] a ∈ R ∪ N' := by
        intro i
        induction i with
        | zero => exact Finset.mem_union_left _ ha
        | succ i ih => rw [Function.iterate_succ_apply']; exact hh _ ih
      have : R ∪ N' = Finset.univ := Finset.eq_univ_iff_forall.2 fun b => by
        obtain ⟨i, rfl⟩ := h a b; exact it i
      have h6 := Finset.card_union_of_disjoint h4
      rw [this, Finset.card_univ] at h6
      omega
    rw [Finset.mem_union, not_or] at q2
    refine ⟨insert (f q) N', h2.trans (Finset.subset_insert _ _),
      by rw [Finset.card_insert_of_notMem q2.2, h3], Finset.disjoint_insert_right.2 ⟨q2.1, h4⟩,
      fun b hb => ?_⟩
    rw [Finset.union_insert]
    refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rwa [Equiv.symm_apply_apply]
    · exact h5 b hb

/-- **A start with two places away from `R`**, `w` and `u`. The place before `w` is `v`, next to
`R`. -/
theorem Round.exists_start (h : Round f) {R : Finset X} {k : ℕ} (cR : R.card = k) (hk : 5 ≤ k)
    (hn : 3 * k ≤ Fintype.card X + 2) : ∃ v w u N, N.card ≤ 4 ∧ Disjoint R N ∧
      (∀ q ∈ N, f.symm q ∈ R ∪ N) ∧ v ∈ N ∧ w ∈ N ∧ u ∈ N ∧ f.symm u ∈ N ∧ f.symm v ∈ R ∧
      f.symm w = v ∧ v ≠ w ∧ v ≠ u ∧ w ≠ u := by
  by_cases long : ∃ p ∈ R, f p ∉ R ∧ f (f p) ∉ R ∧ f (f (f p)) ∉ R
  · obtain ⟨p, p0, p1, p2, p3⟩ := long
    have n1 : f p ≠ f (f p) := fun e => p1 (by rw [← f.injective e]; exact p0)
    have n2 : f p ≠ f (f (f p)) := fun e => p2 (by rw [← f.injective e]; exact p0)
    refine ⟨f p, f (f p), f (f (f p)), {f p, f (f p), f (f (f p))},
      Finset.card_le_three.trans (by omega), ?_, ?_, by simp, by simp, by simp, by simp,
      by simpa using p0, by simp, n1, n2, fun e => n1 (f.injective e)⟩
    · simp [Finset.disjoint_insert_right, p1, p2, p3]
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> simp [p0]
  · -- the places outside `R` are one or two steps after `R`
    push Not at long
    let R₂ := R.filter fun p => f p ∉ R ∧ f (f p) ∉ R
    have cover : Rᶜ ⊆ R.image f ∪ R₂.image fun p => f (f p) := by
      intro q hq
      rw [Finset.mem_compl] at hq
      have ex : ∃ i : ℕ, ∃ p ∈ R, f^[i] p = q := by
        obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < R.card by omega)
        obtain ⟨i, hi⟩ := h a q
        exact ⟨i, a, ha, hi⟩
      classical
      obtain ⟨p, hp, e⟩ := Nat.find_spec ex
      have least : ∀ j, 0 < j → j ≤ Nat.find ex → f^[j] p ∉ R := fun j j0 hj hh =>
        Nat.find_min ex (show Nat.find ex - j < Nat.find ex by omega) ⟨_, hh, by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, e]⟩
      obtain ⟨i, hi⟩ : ∃ i, i = Nat.find ex := ⟨_, rfl⟩
      rw [← hi] at e least
      rcases i with _ | _ | _ | i
      · exact absurd (by simpa using e ▸ hp) hq
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, hp, e⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, ?_, ?_⟩,
          e⟩)
        exacts [least 1 (by omega) (by omega), least 2 (by omega) (by omega)]
      · exact absurd (least 3 (by omega) (by omega)) (not_not.2 (long p hp
          (least 1 (by omega) (by omega)) (least 2 (by omega) (by omega))))
    have c1 := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have c2 : (R.image f).card ≤ R.card := Finset.card_image_le
    have c3 : (R₂.image fun p => f (f p)).card ≤ R₂.card := Finset.card_image_le
    rw [Finset.card_compl] at c1
    obtain ⟨p, hp, p', hp', ne⟩ := Finset.one_lt_card.1 (show 1 < R₂.card by omega)
    simp only [R₂, Finset.mem_filter] at hp hp'
    obtain ⟨p0, p1, p2⟩ := hp
    obtain ⟨p0', p1', p2'⟩ := hp'
    refine ⟨f p, f (f p), f (f p'), {f p, f (f p), f p', f (f p')}, Finset.card_le_four, ?_, ?_,
      by simp, by simp, by simp, by simp, by simpa using p0, by simp, ?_, ?_, ?_⟩
    · simp [Finset.disjoint_insert_right, p1, p2, p1', p2']
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [p0, p0']
    · exact fun e => p1 (by rw [← f.injective e]; exact p0)
    · exact fun e => p1' (by rw [← f.injective e]; exact p0)
    · exact fun e => ne (f.injective (f.injective e))

end round

/-! ### The tree -/

section tree

variable {A : Type*} [AddCommGroup A] {s : A}
  [Fintype (A ⧸ AddSubgroup.zmultiples s)] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]

/-- The bundle of the square of each class. -/
def treeCol (R N : Finset (A ⧸ AddSubgroup.zmultiples s)) (q : A ⧸ AddSubgroup.zmultiples s) :
    Fin 3 := if q ∈ R then 1 else if q ∈ N then 2 else 0

/-- The parent is the next class only for the bundle 0, between `z` and the place `j`. -/
def treeUp (R N : Finset (A ⧸ AddSubgroup.zmultiples s)) (idx : A ⧸ AddSubgroup.zmultiples s → ℕ)
    (j : ℕ) (q : A ⧸ AddSubgroup.zmultiples s) : Bool := decide (q ∉ R ∧ q ∉ N ∧ idx q < j)

/-- The classes of the bundle `r`. -/
def treeSet (R N : Finset (A ⧸ AddSubgroup.zmultiples s)) (o : A ⧸ AddSubgroup.zmultiples s)
    (r : Fin 3) : Finset (A ⧸ AddSubgroup.zmultiples s) :=
  Finset.univ.filter fun q => q ≠ o ∧ treeCol R N q = r

theorem mem_treeSet {R N : Finset (A ⧸ AddSubgroup.zmultiples s)}
    {o q : A ⧸ AddSubgroup.zmultiples s} {r : Fin 3} :
    q ∈ treeSet R N o r ↔ q ≠ o ∧ treeCol R N q = r := by
  rw [treeSet, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ q)

/-- A path `R` from `o` along the cycle 1, classes `N` reached from it along the cycle 2, and two
classes `z` and `y` of `R` or `N`, from which the arcs of the cycle 0 are given their direction. -/
structure Skeleton (μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s))
    (R N : Finset (A ⧸ AddSubgroup.zmultiples s)) (o z y : A ⧸ AddSubgroup.zmultiples s)
    (idx idx' : A ⧸ AddSubgroup.zmultiples s → ℕ) (k : ℕ) : Prop where
  round : Round (μ 2)
  num : Numbered (μ 0) z idx
  num' : Numbered (μ 1) o idx'
  k0 : 0 < k
  mR : ∀ q, q ∈ R ↔ idx' q < k
  dis : Disjoint R N
  cl : ∀ q ∈ N, (μ 2).symm q ∈ R ∪ N
  hz : z ∈ R ∪ N
  hy : y ∈ R ∪ N
  two : 2 ≤ Fintype.card (A ⧸ AddSubgroup.zmultiples s)

namespace Skeleton

variable {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
  {R N : Finset (A ⧸ AddSubgroup.zmultiples s)} {o z y : A ⧸ AddSubgroup.zmultiples s}
  {idx idx' : A ⧸ AddSubgroup.zmultiples s → ℕ} {k : ℕ} (S : Skeleton μ R N o z y idx idx' k)
include S

theorem mem_o : o ∈ R := (S.mR o).2 (by rw [S.num'.zero]; exact S.k0)

omit S in
theorem mem_one {q : A ⧸ AddSubgroup.zmultiples s} : q ∈ treeSet R N o 1 ↔ q ∈ R ∧ q ≠ o := by
  by_cases h : q ∈ R <;> by_cases h' : q ∈ N <;> simp [mem_treeSet, treeCol, h, h']

theorem mem_two {q : A ⧸ AddSubgroup.zmultiples s} : q ∈ treeSet R N o 2 ↔ q ∈ N := by
  have h1 := S.mem_o
  by_cases h : q ∈ R
  · have := Finset.disjoint_left.1 S.dis h
    simp [mem_treeSet, treeCol, h, this]
  · have : q ≠ o := fun e => h (e ▸ h1)
    by_cases h' : q ∈ N <;> simp [mem_treeSet, treeCol, h, h', this]

theorem mem_zero {q : A ⧸ AddSubgroup.zmultiples s} :
    q ∈ treeSet R N o 0 ↔ q ∉ R ∧ q ∉ N := by
  have h1 := S.mem_o
  by_cases h : q ∈ R
  · simp [mem_treeSet, treeCol, h]
  · have : q ≠ o := fun e => h (e ▸ h1)
    by_cases h' : q ∈ N <;> simp [mem_treeSet, treeCol, h, h', this]

omit S [Fintype (A ⧸ AddSubgroup.zmultiples s)] in
theorem par_one {q : A ⧸ AddSubgroup.zmultiples s} (h : q ∈ R) :
    par μ (treeCol R N) (treeUp R N idx (idx y)) q = (μ 1).symm q := by
  simp [par, step, treeUp, treeCol, h]

theorem par_two {q : A ⧸ AddSubgroup.zmultiples s} (h : q ∈ N) :
    par μ (treeCol R N) (treeUp R N idx (idx y)) q = (μ 2).symm q := by
  have := Finset.disjoint_right.1 S.dis h
  simp [par, step, treeUp, treeCol, h, this]

omit S [Fintype (A ⧸ AddSubgroup.zmultiples s)] in
theorem par_zero {q : A ⧸ AddSubgroup.zmultiples s} (h : q ∉ R ∧ q ∉ N) :
    par μ (treeCol R N) (treeUp R N idx (idx y)) q =
      if idx q < idx y then μ 0 q else (μ 0).symm q := by
  simp [par, step, treeUp, treeCol, h.1, h.2]

theorem symm_mem {q : A ⧸ AddSubgroup.zmultiples s} (h : q ∈ R) (h' : q ≠ o) :
    (μ 1).symm q ∈ R := by
  have := S.num'.pred h'
  rw [S.mR] at h ⊢; omega

/-- The rank goes down from a class to its parent. -/
theorem exists_rank : ∃ ρ : A ⧸ AddSubgroup.zmultiples s → ℕ, ∀ q, q ≠ o →
    ρ (par μ (treeCol R N) (treeUp R N idx (idx y)) q) < ρ q := by
  classical
  set n := Fintype.card (A ⧸ AddSubgroup.zmultiples s) with hn
  have ex : ∀ q, ∃ i : ℕ, ∃ p ∈ R, (μ 2)^[i] p = q := fun q => by
    obtain ⟨i, hi⟩ := S.round o q; exact ⟨i, o, S.mem_o, hi⟩
  let dN := fun q => Nat.find (ex q)
  have hdN : ∀ q, q ∉ R → dN ((μ 2).symm q) < dN q := fun q hq => by
    obtain ⟨p, hp, e⟩ := Nat.find_spec (ex q)
    obtain ⟨i, hi⟩ : ∃ i, i = Nat.find (ex q) := ⟨_, rfl⟩
    rw [← hi] at e
    rcases i with _ | i
    · exact absurd (by simpa using e ▸ hp) hq
    · rw [Function.iterate_succ_apply'] at e
      have : Nat.find (ex ((μ 2).symm q)) ≤ i := Nat.find_min' _ ⟨p, hp, by rw [← e]; simp⟩
      simp only [dN]; omega
  let M := Finset.univ.sup dN
  have hM : ∀ q, dN q ≤ M := fun q => Finset.le_sup (f := dN) (Finset.mem_univ q)
  let ρ : A ⧸ AddSubgroup.zmultiples s → ℕ := fun q => if q ∈ R then idx' q else
    if q ∈ N then n + dN q else n + M + 1 + if idx q < idx y then n - idx q else idx q
  have r1 : ∀ {q}, q ∈ R → ρ q = idx' q := fun h => by simp [ρ, h]
  have r2 : ∀ {q}, q ∈ N → ρ q = n + dN q := fun h => by
    simp [ρ, h, Finset.disjoint_right.1 S.dis h]
  have r3 : ∀ {q}, q ∉ R ∧ q ∉ N → ρ q = n + M + 1 + if idx q < idx y then n - idx q else idx q :=
    fun h => by simp [ρ, h.1, h.2]
  have low : ∀ {q}, q ∈ R ∪ N → ρ q < n + M + 1 := fun {q} h => by
    have a1 := S.num'.lt q
    have a2 := hM q
    rcases Finset.mem_union.1 h with h | h
    · rw [r1 h]; omega
    · rw [r2 h]; omega
  refine ⟨ρ, fun q hq => ?_⟩
  by_cases h : q ∈ R
  · have := S.num'.pred hq
    rw [par_one h, r1 h, r1 (S.symm_mem h hq)]; omega
  by_cases h' : q ∈ N
  · rw [S.par_two h', r2 h']
    by_cases h1 : (μ 2).symm q ∈ R
    · have := S.num'.lt ((μ 2).symm q)
      rw [r1 h1]; omega
    · rw [r2 ((Finset.mem_union.1 (S.cl q h')).resolve_left h1)]
      have := hdN q h; omega
  have nS : ∀ {p}, p ∈ R ∪ N → q ≠ p := fun hp e => by
    rw [← e, Finset.mem_union] at hp; exact hp.elim h h'
  rw [par_zero ⟨h, h'⟩, r3 ⟨h, h'⟩]
  have y1 := S.num.lt y
  have q1 := S.num.lt q
  have qy : idx q ≠ idx y := fun e => nS S.hy (S.num.inj e)
  by_cases hj : idx q < idx y
  · simp only [hj, ite_true]
    by_cases hp : μ 0 q ∈ R ∪ N
    · have := low hp; omega
    · have e := S.num.succ q (by omega)
      have ne : idx (μ 0 q) ≠ idx y := fun e' => hp (by rw [S.num.inj e']; exact S.hy)
      rw [Finset.mem_union, not_or] at hp
      rw [r3 hp, ite_eq_left (by omega)]; omega
  · simp only [hj, ite_false]
    by_cases hp : (μ 0).symm q ∈ R ∪ N
    · have := low hp; omega
    · have e := S.num.pred (nS S.hz)
      rw [Finset.mem_union, not_or] at hp
      rw [r3 hp, ite_eq_right (by omega)]; omega

/-- The arcs that hang on a class: two at most, one if it is not `y`, none if it is `z`. -/
theorem arcs (p : A ⧸ AddSubgroup.zmultiples s) :
    ((treeSet R N o 0).filter fun q =>
        par μ (treeCol R N) (treeUp R N idx (idx y)) q = p).card ≤ 2 ∧
      (p ≠ y → ((treeSet R N o 0).filter fun q =>
        par μ (treeCol R N) (treeUp R N idx (idx y)) q = p).card ≤ 1) ∧
      (p = z → z ≠ y → ((treeSet R N o 0).filter fun q =>
        par μ (treeCol R N) (treeUp R N idx (idx y)) q = p).card = 0) := by
  set K := (treeSet R N o 0).filter fun q =>
    par μ (treeCol R N) (treeUp R N idx (idx y)) q = p with hK
  have mK : ∀ {q}, q ∈ K → (q ∉ R ∧ q ∉ N) ∧ (idx q < idx y ∧ q = (μ 0).symm p ∨
      ¬ idx q < idx y ∧ q = μ 0 p) := fun {q} hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    rw [S.mem_zero] at h1
    rw [par_zero h1] at h2
    refine ⟨h1, ?_⟩
    split_ifs at h2 with h
    · exact Or.inl ⟨h, by rw [← h2, Equiv.symm_apply_apply]⟩
    · exact Or.inr ⟨h, by rw [← h2, Equiv.apply_symm_apply]⟩
  have nS : ∀ {q p}, q ∈ K → p ∈ R ∪ N → q ≠ p := fun hq hp e => by
    rw [← e, Finset.mem_union] at hp; exact hp.elim (mK hq).1.1 (mK hq).1.2
  have y1 := S.num.lt y
  have two := S.two
  -- what each side says of the place of `p`
  have left : ∀ {q}, q ∈ K → idx q < idx y → idx p = idx q + 1 := fun {q} hq h => by
    have h1 := (mK hq).2.resolve_right fun h' => h'.1 h
    have := S.num.succ q (by omega)
    rwa [h1.2, Equiv.apply_symm_apply, ← h1.2] at this
  have right : ∀ {q}, q ∈ K → ¬ idx q < idx y → idx y < idx q ∧ idx q = idx p + 1 :=
    fun {q} hq h => by
      have h1 := (mK hq).2.resolve_left fun h' => h h'.1
      have ne : idx q ≠ idx y := fun e => nS hq S.hy (S.num.inj e)
      have := S.num.pred (nS hq S.hz)
      rw [h1.2, Equiv.symm_apply_apply, ← h1.2] at this
      exact ⟨by omega, this.symm⟩
  refine ⟨?_, fun hy => ?_, fun h1 h2 => ?_⟩
  · refine (Finset.card_le_card (t := {(μ 0).symm p, μ 0 p}) fun q hq => ?_).trans
      Finset.card_le_two
    rcases (mK hq).2 with h | h <;> simp [h.2]
  · rw [Finset.card_le_one]
    intro a ha b hb
    have key : ∀ {a b}, a ∈ K → b ∈ K → idx a < idx y → ¬ idx b < idx y → False :=
      fun ha hb h h' => by
        have := left ha h
        have := right hb h'
        exact hy (S.num.inj (by omega))
    by_cases h : idx a < idx y <;> by_cases h' : idx b < idx y
    · exact S.num.inj (by have := left ha h; have := left hb h'; omega)
    · exact (key ha hb h h').elim
    · exact (key hb ha h' h).elim
    · exact S.num.inj (by have := right ha h; have := right hb h'; omega)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have z0 := S.num.zero
    rw [← h1] at z0
    have yp : idx y ≠ 0 := fun e => h2 (by rw [← h1]; exact S.num.inj (z0.trans e.symm))
    by_cases h : idx q < idx y
    · have := left hq h; omega
    · have := right hq h; omega

/-- On a class of `R` or `N` only arcs hang, for the bundle 0. -/
theorem meet_zero {p : A ⧸ AddSubgroup.zmultiples s} (hp : p ∈ R ∪ N) :
    meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) p =
      ((treeSet R N o 0).filter fun q =>
        par μ (treeCol R N) (treeUp R N idx (idx y)) q = p).card := by
  rw [meet, Finset.filter_eq_empty_iff.2, Finset.card_empty, zero_add]
  rintro q hq rfl
  rw [S.mem_zero] at hq
  exact (Finset.mem_union.1 hp).elim hq.1 hq.2

/-- Squares of the bundle 1 meet in the classes of `R` only, two at most. -/
theorem meet_one (p : A ⧸ AddSubgroup.zmultiples s) :
    meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 1) p ≤ 2 ∧
      (p ∈ N → meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 1) p = 0) := by
  constructor
  · refine add_le_add (b := 1) (d := 1) (Finset.card_le_one.2 fun a ha b hb => ?_)
      (Finset.card_le_one.2 fun a ha b hb => ?_)
    · rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
    · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      rw [par_one (mem_one.1 a1).1] at a2
      rw [par_one (mem_one.1 b1).1] at b2
      exact (μ 1).symm.injective (a2.trans b2.symm)
  · intro hp
    have hp' := Finset.disjoint_right.1 S.dis hp
    rw [meet, Finset.filter_eq_empty_iff.2, Finset.filter_eq_empty_iff.2]
    · rfl
    · intro q hq e
      obtain ⟨h1, h2⟩ := mem_one.1 hq
      rw [par_one h1] at e
      exact hp' (e ▸ S.symm_mem h1 h2)
    · rintro q hq rfl
      exact hp' (mem_one.1 hq).1

omit S [Fintype (A ⧸ AddSubgroup.zmultiples s)] in
theorem load_union {col : A ⧸ AddSubgroup.zmultiples s → Fin 3}
    {up : A ⧸ AddSubgroup.zmultiples s → Bool} (E E' : Finset (A ⧸ AddSubgroup.zmultiples s))
    (q : A ⧸ AddSubgroup.zmultiples s) :
    load μ col up (E ∪ E') q ≤ load μ col up E q + load μ col up E' q := by
  simp only [load, meet, Finset.filter_union]
  have := fun P Q : Finset (A ⧸ AddSubgroup.zmultiples s) => Finset.card_union_le P Q
  have h1 := this (E.filter fun q' => q' = q) (E'.filter fun q' => q' = q)
  have h2 := this (E.filter fun q' => par μ col up q' = q) (E'.filter fun q' => par μ col up q' = q)
  have h3 := this (E.filter fun q' => q' = par μ col up q) (E'.filter fun q' => q' = par μ col up q)
  have h4 := this (E.filter fun q' => par μ col up q' = par μ col up q)
    (E'.filter fun q' => par μ col up q' = par μ col up q)
  omega

/-- The squares of the bundle 0 that meet in a class of `R` or `N`. -/
theorem meet_arcs {p : A ⧸ AddSubgroup.zmultiples s} (hp : p ∈ R ∪ N) :
    meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) p ≤ 2 ∧
      (p ≠ y → meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) p ≤ 1) ∧
      (p = z → z ≠ y →
        meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) p = 0) := by
  rw [S.meet_zero hp]; exact S.arcs p

theorem two_ends {p q : A ⧸ AddSubgroup.zmultiples s} (hp : p ∈ R ∪ N) (hq : q ∈ R ∪ N)
    (ne : p ≠ q) : meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) p +
      meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) q ≤ 3 := by
  obtain ⟨p1, p2, -⟩ := S.meet_arcs hp
  obtain ⟨q1, q2, -⟩ := S.meet_arcs hq
  by_cases h : p = y
  · have := q2 fun h' => ne (h.trans h'.symm); omega
  · have := p2 h; omega

theorem par_ne {q : A ⧸ AddSubgroup.zmultiples s} (hq : q ≠ o) :
    q ≠ par μ (treeCol R N) (treeUp R N idx (idx y)) q := fun h => by
  obtain ⟨ρ, hρ⟩ := S.exists_rank
  have := hρ q hq
  rw [← h] at this; omega

theorem load_one {q : A ⧸ AddSubgroup.zmultiples s} (hq : q ∈ treeSet R N o 1) :
    load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) q ≤ 3 := by
  obtain ⟨h1, h2⟩ := mem_one.1 hq
  refine S.two_ends (Finset.mem_union_left _ h1) ?_ (S.par_ne h2)
  rw [par_one h1]; exact Finset.mem_union_left _ (S.symm_mem h1 h2)

/-- The load of a class of the bundle 2. -/
theorem load_two {q : A ⧸ AddSubgroup.zmultiples s} (hq : q ∈ N) :
    load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0 ∪ treeSet R N o 1) q ≤
      meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) q +
        meet μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) ((μ 2).symm q) + 2 := by
  refine (load_union _ _ q).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [load, S.par_two hq]
  · rw [load, (S.meet_one q).2 hq, zero_add]; exact (S.meet_one _).1

/-- The path `R` with the class `z`, on which nothing hangs, away from `y`. -/
theorem tight (zy : z ≠ y) {e e' : A ⧸ AddSubgroup.zmultiples s} (he : e ∈ R) (eo : e ≠ o)
    (hz' : e = z ∧ (μ 1).symm e = e' ∨ e = e' ∧ (μ 1).symm e = z) (ye : y ≠ e') :
    ∃ Y z', Y ⊆ treeSet R N o 1 ∧ Y.card ≤ 2 ∧ z' ∈ treeSet R N o 1 ∧ z' ∉ Y ∧
      load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) z' ≤ 1 ∧
      (∀ q ∈ Y, load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) q ≤ 3) ∧
      ∀ q ∈ treeSet R N o 1, q ∉ Y →
        load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0) q ≤ 2 := by
  have he' := S.symm_mem he eo
  refine ⟨(treeSet R N o 1).filter fun q => q = y ∨ (μ 1).symm q = y, e, Finset.filter_subset _ _,
    (Finset.card_le_card (t := {y, μ 1 y}) fun q hq => ?_).trans Finset.card_le_two,
    mem_one.2 ⟨he, eo⟩, fun h => ?_, ?_, fun q hq => S.load_one (Finset.mem_filter.1 hq).1,
    fun q hq hq' => ?_⟩
  · rcases (Finset.mem_filter.1 hq).2 with h | h
    · simp [h]
    · simp [← h]
  · rcases (Finset.mem_filter.1 h).2 with h | h <;> rcases hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact zy (h1.symm.trans h)
    · exact ye (h.symm.trans h1)
    · exact ye (h.symm.trans h2)
    · exact zy (h2.symm.trans h)
  · obtain ⟨-, a2, a3⟩ := S.meet_arcs (Finset.mem_union_left _ he)
    obtain ⟨-, b2, b3⟩ := S.meet_arcs (Finset.mem_union_left _ he')
    rw [load, par_one he]
    rcases hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := a3 h1 zy
      have := b2 (by rw [h2]; exact ye.symm)
      omega
    · have := b3 h2 zy
      have := a2 (by rw [h1]; exact ye.symm)
      omega
  · obtain ⟨h1, h2⟩ := mem_one.1 hq
    have h3 : ¬ (q = y ∨ (μ 1).symm q = y) := fun h => hq' (Finset.mem_filter.2 ⟨hq, h⟩)
    rw [not_or] at h3
    rw [load, par_one h1]
    exact add_le_add ((S.meet_arcs (Finset.mem_union_left _ h1)).2.1 h3.1)
      ((S.meet_arcs (Finset.mem_union_left _ (S.symm_mem h1 h2))).2.1 h3.2)

end Skeleton

open Skeleton

/-- **The parents.** Three permutations of the classes, each going all round, and three numbers of
tours, the largest first, each `m` or a third of `m` at most, with at least `3 m - 2` classes. -/
theorem exists_tree {μ : Fin 3 → Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)}
    (round : ∀ r, Round (μ r)) {m : ℕ} {g : Fin 3 → ℕ} (h5 : 5 ≤ m)
    (hn : 3 * m ≤ Fintype.card (A ⧸ AddSubgroup.zmultiples s) + 2) (pos : ∀ r, 0 < g r)
    (g0 : g 0 ≤ m) (g1 : g 1 ≤ g 0) (g2 : g 2 ≤ g 1) (dich : ∀ r, g r = m ∨ 3 * g r ≤ m) :
    ∃ (o : A ⧸ AddSubgroup.zmultiples s) (col : A ⧸ AddSubgroup.zmultiples s → Fin 3)
      (up : A ⧸ AddSubgroup.zmultiples s → Bool) (ρ : A ⧸ AddSubgroup.zmultiples s → ℕ)
      (E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s)),
      (∀ q, q ≠ o → ρ (par μ col up q) < ρ q) ∧ (∀ r q, q ∈ E r ↔ q ≠ o ∧ col q = r) ∧
      g 0 ≤ (E 0).card + 1 ∧ (E 1).card + 1 = g 1 ∧ (E 2).card + 1 = g 2 ∧
      ((3 * g 1 ≤ m ∧ ∀ q ∈ E 1, load μ col up (E 0) q ≤ 5) ∨
        5 ≤ g 1 ∧ ∃ Y z, Y ⊆ E 1 ∧ Y.card ≤ 2 ∧ z ∈ E 1 ∧ z ∉ Y ∧ load μ col up (E 0) z ≤ 1 ∧
          (∀ q ∈ Y, load μ col up (E 0) q ≤ 3) ∧ ∀ q ∈ E 1, q ∉ Y → load μ col up (E 0) q ≤ 2) ∧
      ((3 * g 2 ≤ m ∧ ∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 5) ∨
        g 0 = m ∧ g 2 = m ∧ (∀ q ∈ E 2, load μ col up (E 0 ∪ E 1) q ≤ 4) ∧
          ∃ v w u, v ∈ E 2 ∧ w ∈ E 2 ∧ u ∈ E 2 ∧ v ≠ w ∧ v ≠ u ∧ w ≠ u ∧ u ≠ par μ col up w ∧
            load μ col up (E 0 ∪ E 1) v ≤ 3 ∧
            ∀ p, p = w ∨ p = par μ col up w ∨ p = u ∨ p = par μ col up u → p ∈ E 2 ∧
              (∀ q ∈ E 1, par μ col up q ≠ p) ∧
              ((E 0).filter fun q => par μ col up q = p).card ≤ 1) := by
  set n := Fintype.card (A ⧸ AddSubgroup.zmultiples s) with hn'
  obtain ⟨o⟩ : Nonempty (A ⧸ AddSubgroup.zmultiples s) := ⟨0⟩
  obtain ⟨idx', num'⟩ := (round 1).exists_numbered o
  let R := Finset.univ.filter fun q => idx' q < g 1
  have cR : R.card = g 1 := num'.card_lt (by omega)
  have mR : ∀ q, q ∈ R ↔ idx' q < g 1 := fun q => by simp [R]
  have oR : o ∈ R := (mR o).2 (by rw [num'.zero]; exact pos 1)
  have p2 := pos 2
  -- what does not depend on the choice of `z` and `y`
  have core : ∀ {N z y idx}, Skeleton μ R N o z y idx idx' (g 1) → N.card + 1 = g 2 →
      g 0 ≤ (treeSet R N o 0).card + 1 ∧ (treeSet R N o 1).card + 1 = g 1 ∧
        (treeSet R N o 2).card + 1 = g 2 := by
    intro N z y idx S cN
    have e1 : treeSet R N o 1 = R.erase o := by ext q; rw [mem_one, Finset.mem_erase, and_comm]
    have e2 : treeSet R N o 2 = N := by ext q; exact S.mem_two
    have e0 : treeSet R N o 0 = (R ∪ N)ᶜ := by
      ext q; rw [S.mem_zero, Finset.mem_compl, Finset.mem_union, not_or]
    rw [e0, e1, e2, Finset.card_compl, Finset.card_union_of_disjoint S.dis,
      Finset.card_erase_of_mem oR, cR, ← hn']
    omega
  have five : ∀ {N z y idx}, Skeleton μ R N o z y idx idx' (g 1) → ∀ q ∈ treeSet R N o 2,
      load μ (treeCol R N) (treeUp R N idx (idx y)) (treeSet R N o 0 ∪ treeSet R N o 1) q ≤ 5 := by
    intro N z y idx S q hq
    have hq := S.mem_two.1 hq
    have ne : q ≠ (μ 2).symm q := by
      rw [← S.par_two hq]
      exact S.par_ne fun e => Finset.disjoint_left.1 S.dis oR (e ▸ hq)
    have := S.two_ends (Finset.mem_union_right _ hq) (S.cl q hq) ne
    exact (S.load_two hq).trans (by omega)
  -- next to a class of `R`
  have side : ∀ z ∈ R, 2 ≤ g 1 → ∃ e ∈ R, ∃ e', e ≠ o ∧
      (e = z ∧ (μ 1).symm e = e' ∨ e = e' ∧ (μ 1).symm e = z) := by
    intro z hz h2
    by_cases h : z = o
    · have := num'.succ o (by rw [num'.zero]; omega)
      rw [num'.zero] at this
      refine ⟨μ 1 o, (mR _).2 (by omega), μ 1 o, fun e => ?_, Or.inr ⟨rfl, by simp [h]⟩⟩
      rw [e, num'.zero] at this; omega
    · exact ⟨z, hz, _, h, Or.inl ⟨rfl, rfl⟩⟩
  by_cases h1 : 3 * g 1 ≤ m
  · obtain ⟨N, -, cN, dis, cl⟩ := (round 2).exists_grow ⟨o, oR⟩ (Finset.disjoint_empty_right R)
      (by simp) (k := g 2 - 1) (by simp) (by omega)
    obtain ⟨idx, num⟩ := (round 0).exists_numbered o
    have S : Skeleton μ R N o o o idx idx' (g 1) := ⟨round 2, num, num', pos 1, mR, dis, cl,
      Finset.mem_union_left _ oR, Finset.mem_union_left _ oR, by omega⟩
    obtain ⟨ρ, hρ⟩ := S.exists_rank
    obtain ⟨c0, c1, c2⟩ := core S (by omega)
    exact ⟨o, _, _, ρ, treeSet R N o, hρ, fun r q => mem_treeSet, c0, c1, c2,
      Or.inl ⟨h1, fun q hq => (S.load_one hq).trans (by omega)⟩, Or.inl ⟨by omega, five S⟩⟩
  have e1 : g 1 = m := (dich 1).resolve_right h1
  by_cases h2 : 3 * g 2 ≤ m
  · obtain ⟨N, -, cN, dis, cl⟩ := (round 2).exists_grow ⟨o, oR⟩ (Finset.disjoint_empty_right R)
      (by simp) (k := g 2 - 1) (by simp) (by omega)
    obtain ⟨e, he, e', eo, hz⟩ := side o oR (by omega)
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < ((R.erase o).erase e').card by
      have := Finset.pred_card_le_card_erase (s := R.erase o) (a := e')
      have := Finset.pred_card_le_card_erase (s := R) (a := o)
      omega)
    simp only [Finset.mem_erase] at hy
    obtain ⟨idx, num⟩ := (round 0).exists_numbered o
    have S : Skeleton μ R N o o y idx idx' (g 1) := ⟨round 2, num, num', pos 1, mR, dis, cl,
      Finset.mem_union_left _ oR, Finset.mem_union_left _ hy.2.2, by omega⟩
    obtain ⟨ρ, hρ⟩ := S.exists_rank
    obtain ⟨c0, c1, c2⟩ := core S (by omega)
    exact ⟨o, _, _, ρ, treeSet R N o, hρ, fun r q => mem_treeSet, c0, c1, c2,
      Or.inr ⟨by omega, S.tight hy.2.1.symm he eo hz hy.1⟩, Or.inl ⟨h2, five S⟩⟩
  have e2 : g 2 = m := (dich 2).resolve_right h2
  obtain ⟨v, w, u, N₀, c4, d0, l0, vN, wN, uN, uN', vR, wv, n1, n2, n3⟩ :=
    (round 2).exists_start cR (by omega) (by rw [e1]; exact hn)
  obtain ⟨N, sN, cN, dis, cl⟩ := (round 2).exists_grow ⟨o, oR⟩ d0 l0 (k := g 2 - 1) (by omega)
    (by omega)
  obtain ⟨z, hz'⟩ : ∃ z, z = (μ 2).symm v := ⟨_, rfl⟩
  have zR : z ∈ R := hz' ▸ vR
  obtain ⟨e, he, e', eo, hz⟩ := side z zR (by omega)
  let T := R.filter fun p => μ 2 p ∈ N
  have cT : T.card ≤ m - 3 := by
    have sub : T.image (μ 2) ⊆ (N.erase w).erase u := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_erase.2 ⟨fun h => ?_, h4⟩⟩
      · rw [← h, Equiv.symm_apply_apply] at uN'
        exact Finset.disjoint_left.1 d0 h3 uN'
      · rw [← h, Equiv.symm_apply_apply] at wv
        exact Finset.disjoint_left.1 d0 h3 (wv ▸ vN)
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (μ 2).injective, Finset.card_erase_of_mem
      (Finset.mem_erase.2 ⟨n3.symm, sN uN⟩), Finset.card_erase_of_mem (sN wN)] at this
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < ((R \ T).erase e').card by
    have := Finset.pred_card_le_card_erase (s := R \ T) (a := e')
    have := Finset.le_card_sdiff T R
    omega)
  simp only [Finset.mem_erase, Finset.mem_sdiff] at hy
  obtain ⟨ye, yR, yT⟩ := hy
  have yT' : μ 2 y ∉ N := fun h => yT (Finset.mem_filter.2 ⟨yR, h⟩)
  have zy : z ≠ y := by rintro rfl; exact yT' (by rw [hz', Equiv.apply_symm_apply]; exact sN vN)
  obtain ⟨idx, num⟩ := (round 0).exists_numbered z
  have S : Skeleton μ R N o z y idx idx' (g 1) := ⟨round 2, num, num', pos 1, mR, dis, cl,
    Finset.mem_union_left _ zR, Finset.mem_union_left _ yR, by omega⟩
  obtain ⟨ρ, hρ⟩ := S.exists_rank
  obtain ⟨c0, c1, c2⟩ := core S (by omega)
  have Ny : ∀ {p}, p ∈ N → p ≠ y := fun h h' => Finset.disjoint_left.1 dis yR (h' ▸ h)
  have Ny' : ∀ {p}, p ∈ N → (μ 2).symm p ≠ y := fun h h' => yT' (by
    rw [← h', Equiv.apply_symm_apply]; exact h)
  refine ⟨o, _, _, ρ, treeSet R N o, hρ, fun r q => mem_treeSet, c0, c1, c2,
    Or.inr ⟨by omega, S.tight zy he eo hz ye⟩, Or.inr ⟨by omega, e2, fun q hq => ?_, v, w, u,
      S.mem_two.2 (sN vN), S.mem_two.2 (sN wN), S.mem_two.2 (sN uN), n1, n2, n3, ?_, ?_, ?_⟩⟩
  · have hq := S.mem_two.1 hq
    have a1 := (S.meet_arcs (Finset.mem_union_right _ hq)).2.1 (Ny hq)
    have a2 := (S.meet_arcs (cl q hq)).2.1 (Ny' hq)
    exact (S.load_two hq).trans (by omega)
  · rw [S.par_two (sN wN), wv]; exact n2.symm
  · have a1 := (S.meet_arcs (Finset.mem_union_right _ (sN vN))).2.1 (Ny (sN vN))
    have a2 := (S.meet_arcs (cl v (sN vN))).2.2 hz'.symm zy
    exact (S.load_two (sN vN)).trans (by omega)
  · rw [S.par_two (sN wN), S.par_two (sN uN), wv]
    intro p hp
    have pN : p ∈ N := by
      rcases hp with rfl | rfl | rfl | rfl
      exacts [sN wN, sN vN, sN uN, sN uN']
    refine ⟨S.mem_two.2 pN, fun q hq h => ?_, (S.arcs p).2.1 (Ny pN)⟩
    obtain ⟨h3, h4⟩ := mem_one.1 hq
    rw [par_one h3] at h
    exact Finset.disjoint_left.1 dis (S.symm_mem h3 h4) (h ▸ pN)

end tree

end LiftedTours
