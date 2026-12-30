module

public import MusicConjectures.Paths.BundleStrands
public import MusicConjectures.Paths.TripleTours

/-!
# Bundles of tours joined along a tree, for a step of any order

The Hamilton cycles of the quotient by a step `s` lift to bundles of closed tours
(`LiftedTours.lean`). Every class modulo `s` but one, the root, has a parent: the next or the last
class in one of the bundles. Between a class and its parent there is one square, which exchanges two
edges of the bundle for two edges of `s`.

* `Along.exists_bundle`: the tours of a bundle, numbered modulo `gcd c m`, as strands.
* `Along.connected_of_one`: one tour of strands is one cycle.
* **`isHamiltonDecomposableInto_of_squares`**: if no two squares share an edge of `s`, each bundle
  becomes one tour and so does `s`, there are four Hamilton cycles.
* **`isHamiltonDecomposableInto_of_parents`**: the same for squares along the tree, where `s` always
  becomes one tour.

Squares that exchange edges between the lifted tours and the step are those of C. Fan, D. R. Lick
and J. Liu, *Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian
groups*, Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61, for one bundle.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph Layers Strands

variable {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ} {c : ℤ} {p : ℤ → A}

/-- `ν` goes along the tours of a bundle to the next place. -/
def Along (s : A) (p : ℤ → A) (ν : Equiv.Perm A) : Prop := ∀ i y, ν (pt s p i y) = pt s p (i + 1) y

theorem Tour.exists_along (T : Tour s m d p c) : ∃ ν, Along s p ν := by
  choose i y h using T.surj
  refine ⟨⟨fun x => pt s p (i x + 1) (y x), fun x => pt s p (i x - 1) (y x), fun x => ?_,
    fun x => ?_⟩, fun j z => (T.pt_move (h (pt s p j z)) 1).symm⟩
  · have := T.pt_move (h (pt s p (i x + 1) (y x))) (-1)
    rw [add_neg_cancel_right] at this
    exact this.symm.trans (h x).symm
  · have := T.pt_move (h (pt s p (i x - 1) (y x))) 1
    rw [sub_add_cancel] at this
    exact this.symm.trans (h x).symm

section

variable {ν : Equiv.Perm A} (hν : Along s p ν)
include hν

theorem Along.symm (i y : ℤ) : ν.symm (pt s p i y) = pt s p (i - 1) y := by
  rw [Equiv.symm_apply_eq, hν, sub_add_cancel]

theorem Along.comm (T : Tour s m d p c) (x : A) : ν (x + s) = ν x + s := by
  obtain ⟨i, y, rfl⟩ := T.surj x
  rw [pt_add, hν, hν, pt_add]

/-- The tours of a bundle, numbered modulo `gcd c m`. -/
theorem Along.exists_bundle (T : Tour s m d p c) :
    ∃ L : A → ZMod (Int.gcd c m), Bundle s ν (Int.gcd c m) L := by
  choose i y h using T.surj
  have key : ∀ j z, ((y (pt s p j z) : ℤ) : ZMod (Int.gcd c m)) = (z : ZMod (Int.gcd c m)) := by
    intro j z
    have h1 := h (pt s p j z)
    obtain ⟨n, hn⟩ := T.inj h1
    obtain ⟨i', hi'⟩ : ∃ i', i' = i (pt s p j z) := ⟨_, rfl⟩
    obtain ⟨y', hy'⟩ : ∃ y', y' = y (pt s p j z) := ⟨_, rfl⟩
    rw [← hi', ← hy'] at h1
    rw [← hi'] at hn
    rw [← hy']
    obtain rfl : j = i' + n * d := by linarith
    rw [T.pt_shift, T.pt_eq] at h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have a1 : ((Int.gcd c m : ℕ) : ℤ) ∣ z + n * c - y' := (Int.gcd_dvd_right c (m : ℤ)).trans h1
    have a2 : ((Int.gcd c m : ℕ) : ℤ) ∣ n * c := Dvd.dvd.mul_left (Int.gcd_dvd_left c (m : ℤ)) n
    have := dvd_sub a1 a2
    rwa [show z + n * c - y' - n * c = z - y' by ring] at this
  refine ⟨fun x => (y x : ZMod _), hν.comm T, fun x => ?_, fun x => ?_, fun P hP x x' e => ?_⟩
  · obtain ⟨j, z, rfl⟩ := T.surj x
    rw [hν, key, key]
  · obtain ⟨j, z, rfl⟩ := T.surj x
    rw [pt_add, key, key]; push_cast; ring
  · have go : ∀ (n : ℕ) j z, P (pt s p (j + n) z) = P (pt s p j z) := by
      intro n j z
      induction n with
      | zero => simp
      | succ n ih => rw [← ih, ← hP (pt s p (j + n) z), hν]; congr 2; push_cast; ring
    have go' : ∀ (n j z : ℤ), P (pt s p (j + n) z) = P (pt s p j z) := by
      intro n j z
      obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact go k j z
      · rw [← go k (j + -k) z, neg_add_cancel_right]
    obtain ⟨j, z, rfl⟩ := T.surj x
    obtain ⟨j', z', rfl⟩ := T.surj x'
    rw [key, key, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    obtain ⟨w, hw⟩ := e
    have bez := Int.gcd_eq_gcd_ab c m
    set u := Int.gcdA c m
    set v := Int.gcdB c m
    have e1 : pt s p (j + (w * u) * d) z = pt s p j z' := by
      rw [T.pt_shift, T.pt_eq]
      refine ⟨-(w * v), ?_⟩
      linear_combination -hw - w * bez
    rw [← go' (w * u * d) j z, e1, ← go' (j' - j) j z', add_sub_cancel]

/-- One tour of strands is one cycle. -/
theorem Along.connected_of_one [DecidableEq A] (T : Tour s m d p c) (hd : 3 ≤ d) (hm : 3 ≤ m)
    {B : Finset A} (H : Cut s p fun i y => pt s p i y ∈ B) (h1 : One ν (sw s B)) :
    (graph s p \ rungs s p (fun i y => pt s p i y ∈ B) ⊔
      posts s p fun i y => pt s p i y ∈ B).Connected := by
  classical
  set K := graph s p \ rungs s p (fun i y => pt s p i y ∈ B) ⊔
    posts s p fun i y => pt s p i y ∈ B with hK
  -- the place of an end
  let f : A × Bool → A := fun e => if e.2 then ν e.1 else e.1
  have f1 : ∀ e, f (tie ν e) = f e := by rintro ⟨x, _ | _⟩ <;> simp [f, tie]
  have po : ∀ x, x ∈ B → K.Adj x (x + s) ∧ K.Adj (ν x) (ν x + s) := by
    intro x hx
    obtain ⟨i, y, rfl⟩ := T.surj x
    rw [hν, pt_add, pt_add]
    exact ⟨Or.inr ((posts_adj T hm H).2 (Or.inl ⟨Or.inl hx, rfl⟩)),
      Or.inr ((posts_adj T hm H).2 (Or.inl ⟨Or.inr (by simpa using hx), rfl⟩))⟩
  have ru : ∀ x, x ∉ B → x - s ∉ B → K.Adj x (ν x) := by
    intro x h2 h3
    obtain ⟨i, y, rfl⟩ := T.surj x
    rw [pt_sub] at h3
    rw [hν]
    refine Or.inl ⟨(graph_adj T hd).2 (Or.inl rfl), ?_⟩
    rw [rungs_adj T hd H]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h.elim h2 h3
    · have := T.pt_ne hd (i - 1) y y (k := 2) (by omega) (by omega) (by omega)
      rw [show i - 1 + 2 = i + 1 by ring] at this
      exact this h
  have f2 : ∀ e, K.Reachable (f (sw s B e)) (f e) := by
    rintro ⟨x, β⟩
    by_cases a : x ∈ B
    · have := po x a
      cases β
      · simpa [f, sw, a] using this.1.symm.reachable
      · simpa [f, sw, a, hν.comm T] using this.2.symm.reachable
    by_cases b : x - s ∈ B
    · have := po _ b
      have e : ν x = ν (x - s) + s := by rw [← hν.comm T, sub_add_cancel]
      cases β
      · simpa [f, sw, a, b] using this.1.reachable
      · simpa [f, sw, a, b, e] using this.2.reachable
    · have := ru x a b
      cases β
      · simpa [f, sw, a, b] using this.symm.reachable
      · simpa [f, sw, a, b] using this.reachable
  refine (connected_iff _).2 ⟨fun v w => ?_, ⟨p 0⟩⟩
  have := h1 (fun e => decide (K.Reachable v (f e))) ⟨fun e => by simp only [f1],
    fun e => decide_eq_decide.2 ⟨fun h => h.trans (f2 e), fun h => h.trans (f2 e).symm⟩⟩
    (v, false) (w, false)
  have h2 := decide_eq_decide.1 this
  exact h2.1 (by simp [f])

end

/-! ### Squares that share no edge of the step -/

section squares

variable (s) (ν : Fin 3 → Equiv.Perm A) (B : Fin 3 → Finset A)

/-- The edges of `s` left by the squares, and the edges the squares give to `s`, make one tour.
The squares of the bundle `r` start at `B r`. -/
def StepOne : Prop :=
  ∀ β : A → Bool, (∀ r, ∀ a ∈ B r, β a = β (ν r a) ∧ β (a + s) = β (ν r a + s)) →
    (∀ a, (∀ r, a ∉ B r ∧ (ν r).symm a ∉ B r) → β (a + s) = β a) → ∀ a b, β a = β b

omit [AddCommGroup A] in
/-- No edge of `s` is in two squares. -/
def NoShared : Prop :=
  ∀ r r', ∀ a ∈ B r, ∀ b ∈ B r', (a = b → r = r') ∧ a ≠ ν r' b ∧ (ν r a = ν r' b → r = r')

end squares

/-- **Three bundles joined by squares.** The step `s` has any order `m ≥ 3`. No two squares share an
edge, the squares of each bundle make it one tour, and all squares make `s` one tour. Then there are
four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_squares [Finite A] [DecidableEq A]
    {G : SimpleGraph A} (hd : 3 ≤ d) (hm : 3 ≤ m)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s m d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    {ν : Fin 3 → Equiv.Perm A} (hν : ∀ r, Along s (p r) (ν r)) {B : Fin 3 → Finset A}
    (free : ∀ r, Free s (B r)) (ns : NoShared ν B) (one : ∀ r, One (ν r) (sw s (B r)))
    (all : StepOne s ν B) : PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  let S : Fin 3 → ℤ → ℤ → Prop := fun r i y => pt s (p r) i y ∈ B r
  have s0 := (T 0).step_ne hm
  have H : ∀ r, Cut s (p r) (S r) := fun r =>
    { sat := fun {i y i' y'} e h => by simp only [S] at h ⊢; rwa [← e]
      up := fun i y h1 h2 => by
        simp only [S] at h1 h2
        rw [← pt_add] at h2
        exact free r _ h1 h2
      side := fun i y h1 h2 => by
        simp only [S] at h1 h2
        rw [← hν] at h2
        exact (ns r r _ h2 _ h1).2.1 rfl }
  -- the edges of `s` that a bundle takes
  have post : ∀ {r v w}, (posts s (p r) (S r)).Adj v w → ∃ a ∈ B r,
      ∃ g, (g = a ∨ g = ν r a) ∧ (v = g ∧ w = g + s ∨ w = g ∧ v = g + s) := by
    intro r v w hh
    rw [posts, fromRel_adj] at hh
    have go : ∀ {v w}, (∃ i y, (S r i y ∨ S r (i - 1) y) ∧ v = pt s (p r) i y ∧
        w = pt s (p r) i (y + 1)) → ∃ a ∈ B r, (v = a ∨ v = ν r a) ∧ w = v + s := by
      rintro v w ⟨i, y, hS, rfl, rfl⟩
      rcases hS with hS | hS
      · exact ⟨_, hS, Or.inl rfl, (pt_add _ _).symm⟩
      · exact ⟨_, hS, Or.inr (by rw [hν, sub_add_cancel]), (pt_add _ _).symm⟩
    rcases hh.2 with hh | hh
    · obtain ⟨a, h1, h2, h3⟩ := go hh
      exact ⟨a, h1, v, h2, Or.inl ⟨rfl, h3⟩⟩
    · obtain ⟨a, h1, h2, h3⟩ := go hh
      exact ⟨a, h1, w, h2, Or.inr ⟨rfl, h3⟩⟩
  -- the edges of the bundles that `s` takes
  have rung : ∀ {r a}, a ∈ B r → (rungs s (p r) (S r)).Adj a (ν r a) ∧
      (rungs s (p r) (S r)).Adj (a + s) (ν r a + s) := by
    intro r a ha
    obtain ⟨i, y, rfl⟩ := (T r).surj a
    rw [hν, pt_add, pt_add]
    exact ⟨(rungs_adj (T _) hd (H _)).2 (Or.inl ⟨Or.inl ha, rfl⟩),
      (rungs_adj (T _) hd (H _)).2 (Or.inl ⟨Or.inr (by simpa using ha), rfl⟩)⟩
  have twice : ∀ g : A, g + s + s ≠ g := fun g hg => by
    have := ((T 0).order 2).1 (by
      rw [add_assoc] at hg
      rw [two_smul]; simpa using hg)
    have := Int.le_of_dvd (by omega) this
    omega
  refine LayerStages.isHamiltonDecomposableInto_of_exchange (S := circulantGraph {s})
    (A := fun r => graph s (p r)) (g := fun r => rungs s (p r) (S r))
    (t := fun r => posts s (p r) (S r)) (encard_step (T 0) hm) (fun r => encard_graph (T r) hd)
    dis (fun r => disjoint_step (T r) hd hm) (fun r => rungs_le)
    (fun r => posts_le (T r) hm) (fun r r' hr => ?_)
    (fun r => (H r).encard_eq (T r) hd hm) hG
    (fun r => (hν r).connected_of_one (T r) hd hm (H r) (one r)) ?_
  · rw [disjoint_left]
    intro v w h1 h2
    obtain ⟨a, ha, g, hg, h3⟩ := post h1
    obtain ⟨b, hb, g', hg', h4⟩ := post h2
    have ab : g ≠ g' := by
      rintro rfl
      have n1 := ns r r' a ha b hb
      have n2 := ns r' r b hb a ha
      rcases hg with rfl | rfl <;> rcases hg' with h | h
      exacts [hr (n1.1 h), n1.2.1 h, n2.2.1 h.symm, hr (n1.2.2 h)]
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact ab h5
    · exact twice g' (by rw [← h6, h5])
    · exact twice g' (by rw [← h6, h5])
    · exact ab h5
  · classical
    refine (connected_iff _).2 ⟨fun v w => ?_, ⟨0⟩⟩
    set K := (circulantGraph {s} \ ⨆ r, posts s (p r) (S r)) ⊔ ⨆ r, rungs s (p r) (S r)
    have eq : ∀ {a b : A}, K.Adj a b → decide (K.Reachable v a) = decide (K.Reachable v b) :=
      fun h => decide_eq_decide.2 ⟨fun h' => h'.trans h.reachable,
        fun h' => h'.trans h.symm.reachable⟩
    have := all (fun a => decide (K.Reachable v a)) (fun r a ha =>
      ⟨eq (Or.inr (iSup_adj.2 ⟨r, (rung ha).1⟩)), eq (Or.inr (iSup_adj.2 ⟨r, (rung ha).2⟩))⟩)
      (fun a ha => (eq (Or.inl ⟨(step_adj s0).2 (Or.inl rfl), ?_⟩)).symm) v w
    · exact (decide_eq_decide.1 this).1 (Reachable.refl v)
    · rw [iSup_adj]
      rintro ⟨r, hh⟩
      obtain ⟨b, hb, g, hg, h3⟩ := post hh
      have : g = a := by
        rcases h3 with ⟨h, -⟩ | ⟨h3, h4⟩
        · exact h.symm
        · exact absurd (by rw [← h4, h3]) (twice g)
      subst this
      rcases hg with rfl | rfl
      · exact (ha r).1 hb
      · exact (ha r).2 (by simpa using hb)

/-! ### Squares between a class and its parent -/

section parents

variable (ν : Fin 3 → Equiv.Perm A) {Q : Type*} (col : Q → Fin 3) (up : Q → Bool) (x : Q → A)

/-- One step along the bundle of `q`, in the direction of `q`. -/
def step (q : Q) (a : A) : A := if up q then ν (col q) a else (ν (col q)).symm a

/-- The square of `q` is between the place `x q` and the next one in the direction of `q`: this is
where its base starts. -/
def base (q : Q) : A := if up q then x q else (ν (col q)).symm (x q)

omit [AddCommGroup A] in
theorem base_or (q : Q) : base ν col up x q = x q ∧ ν (col q) (base ν col up x q) =
    step ν col up q (x q) ∨ base ν col up x q = step ν col up q (x q) ∧
      ν (col q) (base ν col up x q) = x q := by
  cases h : up q <;> simp [base, step, h]

/-- The bases of the squares of the colour `r`, but for the root `o`. -/
noncomputable def bases [Fintype Q] [DecidableEq Q] [DecidableEq A] (o : Q) (r : Fin 3) :
    Finset A := (Finset.univ.filter fun q => q ≠ o ∧ col q = r).image (base ν col up x)

omit [AddCommGroup A] in
theorem mem_bases [Fintype Q] [DecidableEq Q] [DecidableEq A] {o : Q} {r : Fin 3} {a : A} :
    a ∈ bases ν col up x o r ↔ ∃ q, q ≠ o ∧ col q = r ∧ base ν col up x q = a := by
  simp [bases, and_assoc]

end parents

/-- **Three bundles joined along a tree.** The step `s` has any order `m ≥ 3`. Each class `q` but
the root `o` has a square at the place `x q`, towards its parent in the bundle `col q`. No two
squares share an edge of `s`, and the squares of each bundle make it one tour. Then there are four
Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_parents [Finite A] [DecidableEq A]
    [Fintype (A ⧸ AddSubgroup.zmultiples s)] [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
    {G : SimpleGraph A} (hd : 3 ≤ d) (hm : 3 ≤ m)
    {p : Fin 3 → ℤ → A} {c : Fin 3 → ℤ} (T : ∀ r, Tour s m d (p r) (c r))
    (dis : ∀ r r', r ≠ r' → Disjoint (graph s (p r)) (graph s (p r')))
    (hG : ∀ v w, G.Adj v w ↔ (∃ r, (graph s (p r)).Adj v w) ∨ (circulantGraph {s}).Adj v w)
    {ν : Fin 3 → Equiv.Perm A} (hν : ∀ r, Along s (p r) (ν r))
    {o : A ⧸ AddSubgroup.zmultiples s} {col : A ⧸ AddSubgroup.zmultiples s → Fin 3}
    {up : A ⧸ AddSubgroup.zmultiples s → Bool} {ρ : A ⧸ AddSubgroup.zmultiples s → ℕ}
    {x : A ⧸ AddSubgroup.zmultiples s → A} (hx : ∀ q, cls s (x q) = q)
    (dec : ∀ q, q ≠ o → ρ (cls s (step ν col up q (x q))) < ρ q)
    (apart : ∀ q q', q ≠ o → q' ≠ o → q ≠ q' → x q ≠ step ν col up q' (x q') ∧
      step ν col up q (x q) ≠ step ν col up q' (x q'))
    (one : ∀ r, One (ν r) (sw s (bases ν col up x o r))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 4 := by
  let B := bases ν col up x o
  have s0 := (T 0).step_ne hm
  have cs : ∀ (a : A) (y : ℤ), cls s (a + y • s) = cls s a := fun a y => (cls_eq.2 ⟨y, rfl⟩).symm
  have cs1 : ∀ a : A, cls s (a + s) = cls s a := fun a => by simp
  have cn : ∀ r {a b : A}, cls s a = cls s b → cls s (ν r a) = cls s (ν r b) := by
    intro r a b h
    obtain ⟨z, rfl⟩ := cls_eq.1 h
    obtain ⟨i, y, rfl⟩ := (T r).surj a
    have : pt s (p r) i y + z • s = pt s (p r) i (y + z) := by simp only [pt]; module
    rw [this, hν, hν]
    exact cls_eq.2 ⟨z, by simp only [pt]; module⟩
  have nn : ∀ r (a : A), cls s (ν r a) ≠ cls s a := by
    intro r a h
    obtain ⟨z, hz⟩ := cls_eq.1 h
    obtain ⟨i, y, rfl⟩ := (T r).surj a
    rw [hν] at hz
    refine (T r).pt_ne hd i (y + z) y one_ne_zero (by omega) (by omega) (Eq.trans ?_ hz.symm)
    simp only [pt]
    module
  let b := base ν col up x
  let n := fun q => step ν col up q (x q)
  have bo : ∀ q, b q = x q ∧ ν (col q) (b q) = n q ∨ b q = n q ∧ ν (col q) (b q) = x q :=
    fun q => base_or ν col up x q
  have sep : ∀ {q q' a}, q ≠ o → q' ≠ o → (a = x q ∨ a = n q) → (a = x q' ∨ a = n q') →
      q = q' := by
    intro q q' a h1 h2 h3 h4
    by_contra h
    have a1 := apart q q' h1 h2 h
    have a2 := apart q' q h2 h1 (Ne.symm h)
    rcases h3 with rfl | rfl <;> rcases h4 with h4 | h4
    · exact h (by rw [← hx q, h4, hx])
    · exact a1.1 h4
    · exact a2.1 h4.symm
    · exact a1.2 h4
  have single : ∀ {q q'}, q ≠ o → q' ≠ o → col q = col q' → cls s (b q) = cls s (b q') →
      q = q' := by
    intro q q' h1 h2 h3 h4
    have h5 := cn (col q) h4
    have d1 := dec q h1
    have d2 := dec q' h2
    change ρ (cls s (n q)) < _ at d1
    change ρ (cls s (n q')) < _ at d2
    rcases bo q with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases bo q' with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
      rw [← h3] at e4 <;> rw [e1, e3] at h4 <;> rw [e2, e4] at h5 <;> simp only [hx] at h4 h5
    · exact h4
    · rw [← h4] at d2; rw [h5] at d1; omega
    · rw [← h5] at d2; rw [h4] at d1; omega
    · exact h5
  have mem : ∀ {r a}, a ∈ B r ↔ ∃ q, q ≠ o ∧ col q = r ∧ b q = a := mem_bases ν col up x
  have rx : ∀ q, ρ (cls s (x q)) = ρ q := fun q => by rw [hx]
  refine isHamiltonDecomposableInto_of_squares hd hm T dis hG hν (B := B) (fun r a h1 h2 => ?_)
    (fun r r' a ha b' hb => ?_) one fun β sq hgap => ?_
  · obtain ⟨q, q1, q2, q3⟩ := mem.1 h1
    obtain ⟨q', q4, q5, q6⟩ := mem.1 h2
    obtain rfl := single q1 q4 (q2.trans q5.symm) (by rw [q3, q6, cs1])
    rw [q3] at q6
    exact s0 (by simpa using q6.symm)
  · obtain ⟨q, q1, q2, rfl⟩ := mem.1 ha
    obtain ⟨q', q4, q5, rfl⟩ := mem.1 hb
    subst q2 q5
    have e1 : b q = x q ∨ b q = n q := (bo q).imp And.left And.left
    have e2 : b q' = x q' ∨ b q' = n q' := (bo q').imp And.left And.left
    have e3 : ν (col q) (b q) = x q ∨ ν (col q) (b q) = n q :=
      (bo q).symm.imp And.right And.right
    have e4 : ν (col q') (b q') = x q' ∨ ν (col q') (b q') = n q' :=
      (bo q').symm.imp And.right And.right
    refine ⟨fun h => congrArg col (sep q1 q4 e1 (h ▸ e2)), fun h => ?_,
      fun h => congrArg col (sep q1 q4 e3 (h ▸ e4))⟩
    have := sep q1 q4 e1 (h ▸ e4)
    rw [← this] at h
    exact nn _ _ (congrArg (cls s) h.symm)
  · obtain ⟨M, hM⟩ := (Set.finite_range fun g => ρ (cls s g)).bddAbove
    have ru : ∀ {q}, q ≠ o → β (x q) = β (n q) ∧ β (x q + s) = β (n q + s) := fun {q} hq => by
      have h := sq _ (b q) (mem.2 ⟨q, hq, rfl, rfl⟩)
      rcases bo q with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4, h3] at h
      exacts [h, ⟨h.1.symm, h.2.symm⟩]
    have go := eq_add_of_rank (β := β) (ρ := fun g => ρ (cls s g)) (B := M) (m := m) (s := s)
      (E := fun g g' => ∃ q, q ≠ o ∧ (g = x q ∧ g' = n q ∨ g = n q ∧ g' = x q)) (by omega)
      (by rw [← natCast_zsmul]; exact ((T 0).order _).2 (dvd_refl _))
      (fun {g g'} ⟨q, h1, h2⟩ => ⟨q, h1, by tauto⟩)
      (fun {g g'} ⟨q, h1, h2⟩ => by
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [ru h1, ⟨(ru h1).1.symm, (ru h1).2.symm⟩])
      (fun g hg => (hgap g fun r => by
        have no : ∀ q, q ≠ o → g ≠ x q ∧ g ≠ n q := fun q hq =>
          ⟨fun h => hg _ ⟨q, hq, Or.inl ⟨h, rfl⟩⟩, fun h => hg _ ⟨q, hq, Or.inr ⟨h, rfl⟩⟩⟩
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨q, hq, rfl, h2⟩ := mem.1 h
        · rcases bo q with ⟨h3, -⟩ | ⟨h3, -⟩
          exacts [(no q hq).1 (h2.symm.trans h3), (no q hq).2 (h2.symm.trans h3)]
        · rw [Equiv.eq_symm_apply] at h2
          rcases bo q with ⟨-, h3⟩ | ⟨-, h3⟩
          exacts [(no q hq).2 (h2.symm.trans h3), (no q hq).1 (h2.symm.trans h3)]).symm)
      (fun g => by simp only [cs1]) (fun g => hM ⟨g, rfl⟩)
      (fun {g g'} ⟨q, h1, h2⟩ => by
        have := dec q h1
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hx, n] <;> omega)
      (fun {g g' z z'} k ⟨q, h1, h2⟩ ⟨q', h3, h4⟩ hz l l' => by
        have d1 := dec q h1
        have d2 := dec q' h3
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := cs (x q) k
            rw [natCast_zsmul, ← hz, hx, hx] at this
            rw [this]
          · simp only [hx, n] at l'; omega
        · simp only [hx, n] at l; omega)
    have upz : ∀ (g : A) (y : ℤ), β (g + y • s) = β g := by
      intro g y
      induction y with
      | zero => simp
      | succ y ih => rw [add_smul, one_smul, ← add_assoc, ← go, ih]
      | pred y ih =>
        rw [go (g + (-(y : ℤ) - 1) • s), ← ih, sub_smul, one_smul]; congr 1; abel
    have cl : ∀ {g g' : A}, cls s g = cls s g' → β g = β g' := fun hh => by
      obtain ⟨y, rfl⟩ := cls_eq.1 hh
      rw [upz]
    have desc : ∀ (k : ℕ) q, ρ q ≤ k → β (x q) = β (x o) := by
      intro k
      induction k with
      | zero =>
        intro q hq
        by_cases h : q = o
        · rw [h]
        · have := dec q h; omega
      | succ k ih =>
        intro q hq
        by_cases h : q = o
        · rw [h]
        · have := dec q h
          rw [(ru h).1, ← ih _ (show ρ (cls s (n q)) ≤ k by simp only [n]; omega)]
          exact cl (by rw [hx])
    have all : ∀ g, β g = β (x o) := fun g =>
      (cl (by rw [hx])).trans (desc _ (cls s g) le_rfl)
    exact fun a b => (all a).trans (all b).symm

end LiftedTours
