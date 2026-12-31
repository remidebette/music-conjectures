module

public import MusicConjectures.Paths.TowerBundles
public import MusicConjectures.Paths.ManyClasses

/-!
# Squares that leave two quiet classes

A step `s` of a finite commutative group and a bundle of closed tours, numbered modulo an even `g`,
through 9 classes or more. A square exchanges two edges of the bundle for two edges of `s`.

* `Strands.One.zigzag`: **one square for three**. A square from `x` to the next class may be
  replaced by three in a row, one above the other in turn: the bundle stays one tour if it was one.
* `LiftedTours.isTree_cols`: along one round of the classes, all squares but one are a tree.
* `LiftedTours.stepOne_image`: with one square in each class but one, or in each class if they are
  an odd number, the step `s` makes one tour.
* **`LiftedTours.exists_quiet`**: squares that leave one tour of the bundle and one tour of `s`, and
  two classes in which the tour of `s` is whole, but for two edges, one above the other. In such a
  class one more exchange can be made (`TwoHalves.lean`).

The exchanges of edges along such squares are those of C. Fan, D. R. Lick and J. Liu,
*Pseudo-cartesian product and hamiltonian decompositions of Cayley graphs on abelian groups*,
Discrete Math. 158 (1996) 49–62, Section 3 pp. 55–61.
-/

@[expose] public section

namespace LiftedTours
open SimpleGraph Layers Strands

/-- All squares but one, along one round, are a tree. -/
theorem isTree_cols {Q : Type*} [Fintype Q] [DecidableEq Q] {f : Equiv.Perm Q} (round : Round f)
    (move : ∀ q, f q ≠ q) (o : Q) : (cols f (Finset.univ.erase o)).IsTree := by
  classical
  obtain ⟨idx, N⟩ := round.exists_numbered (f o)
  have adj : ∀ q, q ≠ o → (cols f (Finset.univ.erase o)).Adj q (f q) := fun q hq =>
    (fromRel_adj _ _ _).2 ⟨(move q).symm, Or.inl ⟨by simpa using hq, rfl⟩⟩
  have reach : ∀ n, ∀ q, idx q = n → (cols f (Finset.univ.erase o)).Reachable (f o) q := by
    intro n
    induction n with
    | zero => intro q h; rw [N.inj (h.trans N.zero.symm)]
    | succ n ih =>
      intro q h
      obtain ⟨q', rfl⟩ := f.surjective q
      have e : idx q' = n := by
        have h1 := N.lt q'
        by_cases l : idx q' + 1 = Fintype.card Q
        · rw [N.last q' l, N.zero] at h; omega
        · rw [N.succ q' (by omega)] at h; omega
      refine (ih q' e).trans (adj q' fun h' => ?_).reachable
      rw [h', N.zero] at h; omega
  have conn : (cols f (Finset.univ.erase o)).Connected :=
    (connected_iff _).2 ⟨fun a b => (reach _ a rfl).symm.trans (reach _ b rfl), ⟨o⟩⟩
  refine isTree_iff_connected_and_card.2 ⟨conn, ?_⟩
  refine le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one
  have sub : (cols f (Finset.univ.erase o)).edgeSet ⊆
      ((Finset.univ.erase o).image fun q => s(q, f q) : Finset (Sym2 Q)) := by
    intro e he
    induction e with | _ a b
    rw [mem_edgeSet, cols, fromRel_adj] at he
    rw [Finset.mem_coe, Finset.mem_image]
    rcases he.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    exacts [⟨a, h1, rfl⟩, ⟨b, h1, Sym2.eq_swap⟩]
  have h1 := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := h1.trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h2
  have := Fintype.card_pos_iff.2 ⟨o⟩
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  omega

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {s : A} {ν : Equiv.Perm A} {B : Finset A}

/-- **One square for three**: a square at `x` may be replaced by squares at `x`, `ν x + s` and
`ν (ν x)`, when the next two classes have no other square. -/
theorem _root_.Strands.One.zigzag {x : A} (one : One ν (sw s B)) (hx : x ∈ B)
    (comm : ∀ x, ν (x + s) = ν x + s)
    (n1 : ∀ y, cls s y = cls s (ν x) → y ∉ B) (n2 : ∀ y, cls s y = cls s (ν (ν x)) → y ∉ B)
    (d1 : cls s (ν x) ≠ cls s x) (d2 : cls s (ν (ν x)) ≠ cls s x)
    (d3 : cls s (ν (ν x)) ≠ cls s (ν x))
    (s1 : s ≠ 0) (s2 : s + s ≠ 0) (xB : x + s ∉ B) (xB' : x - s ∉ B) :
    One ν (sw s (insert (ν x + s) (insert (ν (ν x)) B))) := by
  set B₂ := insert (ν x + s) (insert (ν (ν x)) B) with hB₂
  have mem : ∀ y, y ∈ B₂ ↔ y = ν x + s ∨ y = ν (ν x) ∨ y ∈ B := fun y => by
    simp only [hB₂, Finset.mem_insert]
  have up : ∀ y, cls s (y + s) = cls s y := cls_add_self
  have down : ∀ y, cls s (y - s) = cls s y := fun y => by rw [← up (y - s), sub_add_cancel]
  generalize ha : ν x = a at *
  generalize hb : ν a = b at *
  have hc1 : ν (x + s) = a + s := by rw [comm, ha]
  have ha1 : ν (a + s) = b + s := by rw [comm, hb]
  have ne : ∀ {u v : A}, cls s u ≠ cls s v → u ≠ v := fun h e => h (congrArg _ e)
  have ss : ∀ y : A, y + s ≠ y := fun y h => s1 (add_eq_left.1 h)
  have ss2 : ∀ y : A, y + s + s ≠ y := fun y h => s2 (by rwa [add_assoc, add_eq_left] at h)
  -- the switches
  have w0 : ∀ y ∉ B₂, y - s ∉ B₂ → ∀ β, sw s B₂ (y, β) = (y, !β) := fun y h h' β => by
    simp [sw, h, h']
  have u0 : ∀ y ∉ B, y - s ∉ B → ∀ β, sw s B (y, β) = (y, !β) := fun y h h' β => by
    simp [sw, h, h']
  have same : ∀ y, cls s y ≠ cls s a → cls s y ≠ cls s b → ∀ β, sw s B₂ (y, β) = sw s B (y, β) :=
    fun y h h' β => by
      have h1 : y ∈ B₂ ↔ y ∈ B := by
        rw [mem, or_iff_right (ne (by rwa [up])), or_iff_right (ne h')]
      have h2 : y - s ∈ B₂ ↔ y - s ∈ B := by
        rw [mem, or_iff_right (ne (by rwa [up, down])), or_iff_right (ne (by rwa [down]))]
      simp only [sw, h1, h2]
  intro P ⟨pt, pw⟩
  have tb : ∀ y, P (ν y, false) = P (y, true) := fun y => by simpa [tie] using pt (y, true)
  have a1B : a + s ∈ B₂ := (mem _).2 (Or.inl rfl)
  have bB : b ∈ B₂ := (mem _).2 (Or.inr (Or.inl rfl))
  have xB₂ : x ∈ B₂ := (mem _).2 (Or.inr (Or.inr hx))
  have aB : a ∉ B₂ := by
    rw [mem]; rintro (h | h | h)
    exacts [ss a h.symm, d3 (by rw [h]), n1 a rfl h]
  have aB' : a - s ∉ B₂ := by
    rw [mem]; rintro (h | h | h)
    exacts [ss2 a (by rw [← h, sub_add_cancel]), d3 (by rw [← h, down]), n1 _ (down a) h]
  have sq : ∀ {y}, y ∈ B₂ → ∀ β, P (y + s, β) = P (y, β) := fun {y} h β => by
    simpa [sw, h] using pw (y, β)
  have h1 : P (a, false) = P (x, true) := by rw [← tb x, ha]
  have h2 : P (a + s, false) = P (x, true) := by rw [← sq xB₂, ← tb (x + s), hc1]
  have h3 : P (a, true) = P (x, true) := by
    rw [← h1, ← pw (a, false), w0 a aB aB']; rfl
  have h4 : P (b, false) = P (x, true) := by rw [← h3, ← tb a, hb]
  have h5 : P (b + s, false) = P (x, true) := by rw [sq bB, h4]
  have h6 : P (a + s, true) = P (x, true) := by rw [← tb, ha1, h5]
  have h7 : ∀ β, P (a + s + s, β) = P (x, true) := by
    rintro (_ | _) <;> rw [sq a1B] <;> assumption
  have h8 : P (b + s, true) = P (b, true) := sq bB _
  let Z : A × Bool → Prop := fun e => e.2 = true ∧ (e.1 = x ∨ e.1 = x + s) ∨
    (e.1 = a ∨ e.1 = a + s) ∨ e.2 = false ∧ (e.1 = b ∨ e.1 = b + s)
  have inZ : ∀ e, Z e → P e = P (x, true) := by
    rintro ⟨y, β⟩ (⟨h, h' | h'⟩ | (h | h) | ⟨h, h' | h'⟩) <;> simp only at h
    · simp only at h'; rw [h, h']
    · simp only at h'; rw [h, h', sq xB₂]
    · rw [h]; cases β <;> assumption
    · rw [h]; cases β <;> assumption
    · simp only at h'; rw [h, h', h4]
    · simp only at h'; rw [h, h', h5]
  classical
  let P' : A × Bool → Bool := fun e => if Z e then P (b, true) else P e
  have p1 : ∀ {e}, Z e → P' e = P (b, true) := fun h => ite_eq_left h
  have p0 : ∀ {e}, ¬ Z e → P' e = P e := fun h => ite_eq_right h
  have nZ : ∀ {y β}, cls s y ≠ cls s x → cls s y ≠ cls s a → cls s y ≠ cls s b → ¬ Z (y, β) := by
    rintro y β k1 k2 k3 (⟨-, h | h⟩ | (h | h) | ⟨-, h | h⟩) <;> simp only at h <;> subst h <;>
      simp [up] at k1 k2 k3
  have nZx : ∀ {y β}, cls s y = cls s x → y ≠ x → y ≠ x + s → ¬ Z (y, β) := by
    rintro y β k k1 k2 (⟨-, h | h⟩ | (h | h) | ⟨-, h | h⟩) <;> simp only at h
    exacts [k1 h, k2 h, d1 (by rw [← h, k]), d1 (by rw [← up a, ← h, k]), d2 (by rw [← h, k]),
      d2 (by rw [← up b, ← h, k])]
  have con := one P' ⟨fun e => ?_, fun e => ?_⟩
  · have bt : ¬ Z (b, true) := by
      rintro (⟨-, h | h⟩ | (h | h) | ⟨h, -⟩) <;> simp only at h
      exacts [d2 (by rw [h]), d2 (by rw [h, up]), d3 (by rw [h]), d3 (by rw [h, up]),
        absurd h (by decide)]
    have a2 : ¬ Z (a + s + s, true) := by
      rintro (⟨-, h | h⟩ | (h | h) | ⟨h, -⟩) <;> simp only at h
      exacts [d1 (by rw [← h, up, up]), d1 (by rw [← up a, ← up (a + s), h, up]), ss2 a h,
        ss _ h, absurd h (by decide)]
    have k : P (x, true) = P (b, true) := by
      rw [← h7 true, ← p0 a2, ← p0 bt]; exact con _ _
    have all : ∀ e, P e = P (b, true) := fun e => by
      by_cases he : Z e
      · rw [inZ e he, k]
      · rw [← p0 he, ← p0 bt]; exact con _ _
    intro e e'; rw [all e, all e']
  · -- the ties
    have tZ : ∀ y, Z (ν y, false) ↔ Z (y, true) := fun y => by
      have i1 : ν y = a ↔ y = x := by rw [← ha, ν.injective.eq_iff]
      have i2 : ν y = a + s ↔ y = x + s := by rw [← hc1, ν.injective.eq_iff]
      have i3 : ν y = b ↔ y = a := by rw [← hb, ν.injective.eq_iff]
      have i4 : ν y = b + s ↔ y = a + s := by rw [← ha1, ν.injective.eq_iff]
      simp only [Z, i1, i2, i3, i4]; simp
    have key : ∀ y, P' (ν y, false) = P' (y, true) := fun y => by
      simp only [P', tZ, tb]
    obtain ⟨y, _ | _⟩ := e
    · have := key (ν.symm y); simp only [Equiv.apply_symm_apply] at this
      simpa [tie] using this.symm
    · simpa [tie] using key y
  · -- the joints
    obtain ⟨y, β⟩ := e
    by_cases ca : cls s y = cls s a
    · rw [u0 y (n1 y ca) (n1 _ (by rw [down, ca]))]
      by_cases y0 : y = a ∨ y = a + s
      · rw [p1 (Or.inr (Or.inl y0)), p1 (Or.inr (Or.inl y0))]
      push Not at y0
      have z : ∀ β, ¬ Z (y, β) := by
        rintro β (⟨-, h | h⟩ | h | ⟨-, h | h⟩) <;> simp only at h
        exacts [d1 (by rw [← ca, h]), d1 (by rw [← ca, h, up]), h.elim y0.1 y0.2,
          d3 (by rw [← ca, h]), d3 (by rw [← ca, h, up])]
      rw [p0 (z _), p0 (z _)]
      by_cases y2 : y = a + s + s
      · rw [y2, h7, h7]
      rw [← pw (y, β), w0]
      · rw [mem]; rintro (h | h | h)
        exacts [y0.2 h, d3 (by rw [← ca, h]), n1 y ca h]
      · rw [mem]; rintro (h | h | h)
        exacts [y2 (by rw [← h, sub_add_cancel]), d3 (by rw [← ca, ← h, down]),
          n1 _ (by rw [down, ca]) h]
    by_cases cb : cls s y = cls s b
    · rw [u0 y (n2 y cb) (n2 _ (by rw [down, cb]))]
      have zt : ¬ Z (y, true) := by
        rintro (⟨-, h | h⟩ | (h | h) | ⟨h, -⟩) <;> simp only at h
        exacts [d2 (by rw [← cb, h]), d2 (by rw [← cb, h, up]), ca (by rw [h]),
          ca (by rw [h, up]), absurd h (by decide)]
      have flip : P' (y, false) = P' (y, true) := by
        rw [p0 zt]
        by_cases y0 : y = b ∨ y = b + s
        · rw [p1 (Or.inr (Or.inr ⟨rfl, y0⟩))]
          rcases y0 with h | h
          · rw [h]
          · rw [h, h8]
        push Not at y0
        have zf : ¬ Z (y, false) := by
          rintro (⟨h, -⟩ | (h | h) | ⟨-, h⟩) <;> simp only at h
          exacts [absurd h (by decide), ca (by rw [h]), ca (by rw [h, up]), h.elim y0.1 y0.2]
        rw [p0 zf, ← pw (y, false), w0]
        · rfl
        · rw [mem]; rintro (h | h | h)
          exacts [ca (by rw [h, up]), y0.1 h, n2 y cb h]
        · rw [mem]; rintro (h | h | h)
          exacts [ca (by rw [← down, h, up]), y0.2 (by rw [← h, sub_add_cancel]),
            n2 _ (by rw [down, cb]) h]
      cases β
      · exact flip.symm
      · exact flip
    -- the other classes
    have pw' : P (sw s B (y, β)) = P (y, β) := by rw [← same y ca cb, pw]
    by_cases cx : cls s y = cls s x
    · by_cases y0 : y = x
      · subst y0
        have e : sw s B (y, β) = (y + s, β) := by simp [sw, hx]
        rw [e] at pw' ⊢
        have : Z (y + s, β) ↔ Z (y, β) := by
          simp only [Z]
          have q1 : y ≠ a := ne ca
          have q2 : y ≠ b := ne cb
          have q3 : y + s ≠ a := ne (by rwa [up])
          have q4 : y + s ≠ b := ne (by rwa [up])
          have q5 : y ≠ a + s := ne (by rwa [up])
          have q6 : y ≠ b + s := ne (by rwa [up])
          have q7 : y + s ≠ a + s := ne (by rwa [up, up])
          have q8 : y + s ≠ b + s := ne (by rwa [up, up])
          simp [q1, q2, q3, q4, q5, q6, q7, q8]
        simp only [P', this, pw']
      by_cases y1 : y = x + s
      · subst y1
        have e : sw s B (x + s, β) = (x, β) := by simp [sw, hx, xB]
        rw [e] at pw' ⊢
        have : Z (x, β) ↔ Z (x + s, β) := by
          have q1 : x ≠ a := ne d1.symm
          have q2 : x ≠ b := ne d2.symm
          have q3 : x + s ≠ a := ne (by rw [up]; exact d1.symm)
          have q4 : x + s ≠ b := ne (by rw [up]; exact d2.symm)
          have q5 : x ≠ a + s := ne (by rw [up]; exact d1.symm)
          have q6 : x ≠ b + s := ne (by rw [up]; exact d2.symm)
          have q7 : x + s ≠ a + s := ne (by rw [up, up]; exact d1.symm)
          have q8 : x + s ≠ b + s := ne (by rw [up, up]; exact d2.symm)
          simp only [Z]
          simp [q1, q2, q3, q4, q5, q6, q7, q8]
        simp only [P', this, pw']
      · have h : ¬ Z (sw s B (y, β)) := by
          by_cases m1 : y ∈ B
          · rw [show sw s B (y, β) = (y + s, β) by simp [sw, m1]]
            refine nZx (by rw [up, cx]) (fun h => xB' ?_) (fun h => y0 (add_right_cancel h))
            rwa [← h, add_sub_cancel_right]
          by_cases m2 : y - s ∈ B
          · rw [show sw s B (y, β) = (y - s, β) by simp [sw, m1, m2]]
            exact nZx (by rw [down, cx]) (fun h => y1 (by rw [← h, sub_add_cancel]))
              fun h => xB (h ▸ m2)
          · rw [u0 y m1 m2]; exact nZx cx y0 y1
        rw [p0 h, p0 (nZx cx y0 y1), pw']
    · have h : ¬ Z (sw s B (y, β)) := by
        by_cases m1 : y ∈ B
        · rw [show sw s B (y, β) = (y + s, β) by simp [sw, m1]]
          exact nZ (by rwa [up]) (by rwa [up]) (by rwa [up])
        by_cases m2 : y - s ∈ B
        · rw [show sw s B (y, β) = (y - s, β) by simp [sw, m1, m2]]
          exact nZ (by rwa [down]) (by rwa [down]) (by rwa [down])
        · rw [u0 y m1 m2]; exact nZ cx ca cb
      rw [p0 h, p0 (nZ cx ca cb), pw']

omit [AddCommGroup A] [DecidableEq A] in
/-- The squares of one bundle, in the form for three bundles. -/
theorem noShared_image {E : Finset A} (t : ∀ b ∈ E, ν b ∉ E) :
    NoShared (fun _ => ν) ![E, ∅, ∅] := by
  intro r r' b hb b' hb'
  have r0 : ∀ {r : Fin 3} {b}, b ∈ (![E, ∅, ∅] : Fin 3 → Finset A) r → r = 0 ∧ b ∈ E := by
    intro r b hb
    fin_cases r
    · exact ⟨rfl, hb⟩
    · simp at hb
    · simp at hb
  obtain ⟨rfl, hb⟩ := r0 hb
  obtain ⟨rfl, hb'⟩ := r0 hb'
  exact ⟨fun _ => rfl, fun h => t _ hb' (h ▸ hb), fun _ => rfl⟩

/-- **One square in each class but one**, or in each class if they are an odd number, along one
round of the classes: one tour of `s` is left. -/
theorem stepOne_image [Finite A] [Fintype (A ⧸ AddSubgroup.zmultiples s)]
    [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
    {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} (hμ : ∀ a, cls s (ν a) = μ (cls s a))
    (round : Round μ) (move : ∀ q, μ q ≠ q) {o : A ⧸ AddSubgroup.zmultiples s}
    {x : A ⧸ AddSubgroup.zmultiples s → A} (hx : ∀ q, cls s (x q) = q)
    {K : Finset (A ⧸ AddSubgroup.zmultiples s)}
    (hK : K = Finset.univ.erase o ∨
      K = Finset.univ ∧ Odd (Fintype.card (A ⧸ AddSubgroup.zmultiples s)))
    (touch : ∀ b ∈ K.image x, ν b ∉ K.image x) :
    StepOne s (fun _ => ν) ![K.image x, ∅, ∅] := by
  classical
  let E : Fin 3 → Finset (A ⧸ AddSubgroup.zmultiples s) := ![Finset.univ.erase o, ∅, ∅]
  have im : ∀ M : Finset (A ⧸ AddSubgroup.zmultiples s),
      (fun r => ((![M, ∅, ∅] : Fin 3 → Finset _) r).image x) = ![M.image x, ∅, ∅] :=
    fun M => by funext r; fin_cases r <;> simp
  have sub' : (Finset.univ.erase o).image x ⊆ K.image x :=
    Finset.image_subset_image (by rcases hK with rfl | ⟨rfl, -⟩ <;> simp)
  have base : StepOne s (fun _ => ν) ![(Finset.univ.erase o).image x, ∅, ∅] := by
    have := stepOne_of_tree (ν := fun _ => ν) (μ := fun _ => μ) (E := E) (x := fun _ => x)
      (fun _ => hμ) (fun _ => hx) (by
        have : (⨆ r, cols μ (E r)) = cols μ (Finset.univ.erase o) := by
          refine le_antisymm (iSup_le (forall_fin_three.2 ⟨le_rfl, ?_, ?_⟩))
            (le_iSup (fun r => cols μ (E r)) 0) <;>
          · intro u v h
            rw [cols, fromRel_adj] at h
            simp [E] at h
        rw [this]; exact isTree_cols round move _) (by
        rw [Fin.sum_univ_three]
        change (Finset.univ.erase o).card + 0 + 0 + 1 = _
        rw [add_zero, add_zero, Finset.card_erase_add_one (Finset.mem_univ _),
          Finset.card_univ]) (by
        rw [im]; exact noShared_image fun b hb hb' => touch b (sub' hb) (sub' hb'))
    rwa [im] at this
  rcases hK with rfl | ⟨rfl, odd⟩
  · exact base
  obtain ⟨num, N'⟩ := round.exists_numbered (μ o)
  have last : num o + 1 = Fintype.card (A ⧸ AddSubgroup.zmultiples s) := by
    by_contra h
    have h1 := N'.lt o
    have := N'.succ o (by omega)
    rw [N'.zero] at this; omega
  refine StepOne.insert (B := ![(Finset.univ.erase o).image x, ∅, ∅])
    (B' := ![Finset.univ.image x, ∅, ∅]) (κ := fun q => decide (Even (num q))) (r₀ := 0)
    (a₀ := x o)
    (forall_fin_three.2 ⟨sub', subset_rfl, subset_rfl⟩)
    (forall_fin_three.2 ⟨fun b hb => ?_, fun b hb => Or.inl hb, fun b hb => Or.inl hb⟩)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun h => ?_)
    (forall_fin_three.2 ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩) ?_
    (noShared_image touch) base
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hb
    by_cases h : q = o
    · exact Or.inr ⟨rfl, by rw [h]⟩
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩))
  · obtain ⟨q, h1, h2⟩ := Finset.mem_image.1 h
    exact Finset.ne_of_mem_erase h1 (by rw [← hx q, h2, hx])
  · obtain ⟨q, h1, rfl⟩ := Finset.mem_image.1 hb
    have h1 := Finset.ne_of_mem_erase h1
    have : num q + 1 ≠ Fintype.card (A ⧸ AddSubgroup.zmultiples s) :=
      fun h => h1 (μ.injective (N'.last q h))
    have h2 := N'.lt q
    simp only [hμ, hx]
    rw [N'.succ q (by omega), ne_eq, decide_eq_decide, Nat.even_add_one]; tauto
  · simp at hb
  · simp at hb
  · simp only [hμ, hx]
    rw [N'.zero, decide_eq_decide]
    rw [Nat.odd_iff] at odd
    have : num o % 2 = 0 := by omega
    exact ⟨fun _ => Even.zero, fun _ => Nat.even_iff.2 this⟩

/-- **Two quiet classes.** A bundle with an even number `g` of tours through nine classes or more.
There are squares that leave one tour of the bundle and one of `s`, and in the classes of `a` and
`a'` no edge of `s` is in a square, but for those that end at `a + s`. -/
theorem exists_quiet [Finite A] [Fintype (A ⧸ AddSubgroup.zmultiples s)]
    [DecidableEq (A ⧸ AddSubgroup.zmultiples s)]
    {μ : Equiv.Perm (A ⧸ AddSubgroup.zmultiples s)} {g : ℕ} [NeZero g] {L : A → ZMod g}
    (H : Bundle s ν g L) (hm : 3 ≤ addOrderOf s) (gm : g ≤ addOrderOf s) (even : Even g)
    (hμ : ∀ a, cls s (ν a) = μ (cls s a)) (round : Round μ) (move : ∀ q, μ q ≠ q)
    (nine : 9 ≤ Fintype.card (A ⧸ AddSubgroup.zmultiples s)) :
    ∃ (B : Finset A) (a a' : A), cls s a ≠ cls s a' ∧ Free s B ∧ One ν (sw s B) ∧
      NoShared (fun _ => ν) ![B, ∅, ∅] ∧ StepOne s (fun _ => ν) ![B, ∅, ∅] ∧
      (∀ y, cls s y = cls s a → y ≠ a → y ≠ a + s → y ∉ B ∧ ν.symm y ∉ B) ∧
      ∀ y, cls s y = cls s a' → y ≠ a' → y ≠ a' + s → y ∉ B ∧ ν.symm y ∉ B := by
  classical
  have g0 := NeZero.pos g
  have g2 : 2 ≤ g := by obtain ⟨u, rfl⟩ := even; omega
  set D := Fintype.card (A ⧸ AddSubgroup.zmultiples s) with hD
  have q0 : A ⧸ AddSubgroup.zmultiples s := 0
  obtain ⟨idx, N⟩ := round.exists_numbered q0
  let e : ℕ → A ⧸ AddSubgroup.zmultiples s := fun j => μ^[j] q0
  have e1 : ∀ j, e (j + 1) = μ (e j) := fun j => Function.iterate_succ_apply' _ _ _
  have ie : ∀ j < D, idx (e j) = j := fun j => by
    induction j with
    | zero => exact fun _ => N.zero
    | succ j ih => intro h; rw [e1, N.succ _ (by rw [ih (by omega)]; exact h), ih (by omega)]
  have ne : ∀ {i j : ℕ}, i < 9 → j < 9 → i ≠ j → e i ≠ e j := fun {i j} h1 h2 h3 h => h3 (by
    rw [← ie i (by omega), h, ie j (by omega)])
  -- the classes with a square
  let K : Finset (A ⧸ AddSubgroup.zmultiples s) :=
    if Even D then Finset.univ.erase (e 3) else Finset.univ
  have mK : ∀ {q}, q ≠ e 3 → q ∈ K := fun {q} h => by simp only [K]; split_ifs <;> simp [h]
  let K' := (K.erase (e 1)).erase (e 2)
  have cK' : K'.card + 2 = K.card := by
    change ((K.erase (e 1)).erase (e 2)).card + 2 = K.card
    have h1 := Finset.card_erase_add_one (mK (ne (i := 1) (by omega) (by omega) (by omega)))
    have h2 := Finset.card_erase_add_one (a := e 2) (s := K.erase (e 1))
      (Finset.mem_erase.2 ⟨ne (by omega) (by omega) (by omega),
        mK (ne (by omega) (by omega) (by omega))⟩)
    omega
  have cK : Odd K.card ∧ 8 ≤ K.card := by
    simp only [K]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      exact ⟨Nat.Even.sub_odd (by omega) h odd_one, by omega⟩
    · rw [Finset.card_univ]; exact ⟨Nat.not_even_iff_odd.1 h, by omega⟩
  have mK' : ∀ {q}, q ∈ K' ↔ q ≠ e 2 ∧ q ≠ e 1 ∧ q ∈ K := by simp [K']
  obtain ⟨x, a, k, ha, lt, hx, new, all⟩ := exists_first_tower H hm gm hμ round move (K := K')
    (by omega) (Or.inl ⟨g2, by
      obtain ⟨h, -⟩ := cK
      rw [← cK'] at h
      rw [Nat.odd_iff] at h ⊢; rw [Nat.even_iff] at even; omega⟩) (e 5)
  -- the three squares
  let x₀ := x (e 0)
  have c0 : cls s x₀ = e 0 := hx _
  have c1 : cls s (ν x₀) = e 1 := by rw [hμ, c0, ← e1]
  have c2 : cls s (ν (ν x₀)) = e 2 := by rw [hμ, c1, ← e1]
  let x' : A ⧸ AddSubgroup.zmultiples s → A := fun q =>
    if q = e 1 then ν x₀ + s else if q = e 2 then ν (ν x₀) else x q
  have x0 : x' (e 0) = x₀ := by
    simp only [x']
    rw [ite_eq_right (ne (by omega) (by omega) (by omega)),
      ite_eq_right (ne (by omega) (by omega) (by omega))]
  have x1 : x' (e 1) = ν x₀ + s := by simp [x']
  have x2 : x' (e 2) = ν (ν x₀) := by
    simp only [x']
    rw [ite_eq_right (ne (by omega) (by omega) (by omega))]; simp
  have xq : ∀ {q}, q ≠ e 1 → q ≠ e 2 → x' q = x q := fun h1 h2 => by
    simp only [x']; rw [ite_eq_right h1, ite_eq_right h2]
  have hx' : ∀ q, cls s (x' q) = q := fun q => by
    by_cases h1 : q = e 1
    · rw [h1, x1, cls_add_self, c1]
    by_cases h2 : q = e 2
    · rw [h2, x2, c2]
    · rw [xq h1 h2, hx]
  have K1 : e 1 ∈ K := mK (ne (by omega) (by omega) (by omega))
  have K2 : e 2 ∈ K := mK (ne (by omega) (by omega) (by omega))
  have base : K.image x' = insert (ν x₀ + s) (insert (ν (ν x₀)) (K'.image x)) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases h1 : q = e 1
      · exact Or.inl (h1 ▸ x1)
      by_cases h2 : q = e 2
      · exact Or.inr (Or.inl (h2 ▸ x2))
      · exact Or.inr (Or.inr ⟨q, mK'.2 ⟨h2, h1, hq⟩, (xq h1 h2).symm⟩)
    · rintro (rfl | rfl | ⟨q, hq, rfl⟩)
      · exact ⟨_, K1, x1⟩
      · exact ⟨_, K2, x2⟩
      · obtain ⟨h2, h1, hq⟩ := mK'.1 hq
        exact ⟨q, hq, xq h1 h2⟩
  let I := twoByTwo 0 (fun _ => true) k
  let W : (ℕ → Bool) → Finset A := tower s a (ν a) I
  have cW : ∀ {h y}, y ∈ W h → cls s y = e 5 ∨ cls s y = e 6 := fun {h y} hy => by
    obtain ⟨i, -, rfl⟩ := mem_tower.1 hy
    rw [cls_height]
    split_ifs
    · exact Or.inl ha
    · right; rw [hμ, ha, ← e1]
  have s0 : s ≠ 0 := by rintro rfl; simp at hm
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_dvd_of_nsmul_eq_zero (x := s) (n := 2) (by rw [two_nsmul, h])
    have := Nat.le_of_dvd (by omega) this
    omega
  have far : ∀ y, ∀ z : ℤ, ν y ≠ y + z • s := fun y z h =>
    move (cls s y) (by rw [← hμ, h, cls_shift])
  -- one tour of the bundle, for every such stack
  have one : ∀ h : ℕ → Bool, (∀ i, i + 1 < 2 * k → h i ≠ h (i + 1)) →
      Free s (K.image x' ∪ W h) ∧ One ν (sw s (K.image x' ∪ W h)) := by
    intro h alt
    obtain ⟨f, o⟩ := all h alt
    have cl : ∀ {y}, y ∈ K'.image x ∪ W h → cls s y ≠ e 1 ∧ cls s y ≠ e 2 := fun {y} hy => by
      rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        rw [hx]; exact ⟨(mK'.1 hq).2.1, (mK'.1 hq).1⟩
      · rcases cW hy with h | h <;> rw [h] <;>
          exact ⟨ne (by omega) (by omega) (by omega), ne (by omega) (by omega) (by omega)⟩
    have hx₀ : x₀ ∈ K'.image x ∪ W h := Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (mK'.2 ⟨ne (by omega) (by omega) (by omega), ne (by omega) (by omega) (by omega),
        mK (ne (by omega) (by omega) (by omega))⟩))
    have eq : K.image x' ∪ W h =
        insert (ν x₀ + s) (insert (ν (ν x₀)) (K'.image x ∪ W h)) := by
      rw [base, Finset.insert_union, Finset.insert_union]
    rw [eq]
    refine ⟨?_, One.zigzag o hx₀ H.comm (fun y hy h' => (cl h').1 (hy.trans c1))
      (fun y hy h' => (cl h').2 (hy.trans c2)) ?_ ?_ ?_ s0 s2 (f _ hx₀)
      (fun h' => f _ h' (by rwa [sub_add_cancel]))⟩
    · have ss : ∀ y : A, y + s ≠ y := fun y h => s0 (add_eq_left.1 h)
      intro y hy hy'
      have cy := cls_add_self (s := s) y
      simp only [Finset.mem_insert] at hy hy'
      rcases hy with rfl | rfl | hy <;> rcases hy' with h' | h' | h'
      · exact ss _ h'
      · refine ne (i := 1) (j := 2) (by omega) (by omega) (by omega) ?_
        rw [← c2, ← h', cls_add_self, cls_add_self, c1]
      · exact (cl h').1 (by rw [cls_add_self, cls_add_self, c1])
      · refine ne (i := 2) (j := 1) (by omega) (by omega) (by omega) ?_
        rw [← c1, ← cls_add_self (ν x₀), ← h', cls_add_self, c2]
      · exact ss _ h'
      · exact (cl h').2 (by rw [cls_add_self, c2])
      · exact (cl hy).1 (by rw [← cy, h', cls_add_self, c1])
      · exact (cl hy).2 (by rw [← cy, h', c2])
      · exact f y hy h'
    · rw [c1, c0]; exact ne (by omega) (by omega) (by omega)
    · rw [c2, c0]; exact ne (by omega) (by omega) (by omega)
    · rw [c2, c1]; exact ne (by omega) (by omega) (by omega)
  have touch : ∀ b ∈ K.image x', ν b ∉ K.image x' := fun b hb hb' => by
    obtain ⟨f, o⟩ := one (fun i => decide (Even i)) fun i _ => by
      rw [ne_eq, decide_eq_decide, Nat.even_add_one]; tauto
    exact o.no_touch H.comm f far (Finset.mem_union_left _ hb) (Finset.mem_union_left _ hb')
  -- one tour of `s`, before the stack
  have step : StepOne s (fun _ => ν) ![K.image x', ∅, ∅] :=
    stepOne_image hμ round move (o := e 3) hx' (by
      by_cases ev : Even D
      · exact Or.inl (by simp only [K, ite_eq_left ev])
      · exact Or.inr ⟨by simp only [K, ite_eq_right ev], Nat.not_even_iff_odd.1 ev⟩) touch
  -- the stack is away from the other squares
  have off : ∀ {y i j}, cls s y = e j → 5 ≤ j → j < 8 → i < 2 * k → L y = L a + (i : ℕ) →
      Off (fun _ => ν) ![K.image x', ∅, ∅] y := by
    intro y i j hy h5 h8 hi hL
    have main : ∀ {z}, L z = L a + (i : ℕ) → ∀ l, cls s z = e l → 3 < l → l < 8 →
        z ∉ K.image x' := by
      intro z hz l hl l3 l8 h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      rw [hx'] at hl
      have q1 : q ≠ e 1 := hl ▸ ne (by omega) (by omega) (by omega)
      have q2 : q ≠ e 2 := hl ▸ ne (by omega) (by omega) (by omega)
      rw [xq q1 q2] at hz
      exact new i hi q (mK'.2 ⟨q2, q1, hq⟩) hz
    refine forall_fin_three.2 ⟨⟨main hL j hy (by omega) h8, ?_⟩, by simp, by simp⟩
    refine main (by rw [← H.next, Equiv.apply_symm_apply, hL]) (j - 1)
      (μ.injective ?_) (by omega) (by omega)
    rw [← hμ, Equiv.apply_symm_apply, hy, ← e1]
    congr 1; omega
  have a6 : cls s (ν a) = e 6 := by rw [hμ, ha, ← e1]
  have a7 : cls s (ν (ν a)) = e 7 := by rw [hμ, a6, ← e1]
  obtain ⟨h, z, alt⟩ := step.exists_tower (r := 0) (a := a) (b := ν a) (c := ν (ν a)) (δ := 0)
    (n := k) (φ := fun _ => true) (noShared_image touch) lt
    { comm := H.comm
      ab := rfl
      bc := rfl
      nab := by rw [ha, a6]; exact ne (by omega) (by omega) (by omega)
      nac := by rw [ha, a7]; exact ne (by omega) (by omega) (by omega)
      nbc := by rw [a6, a7]; exact ne (by omega) (by omega) (by omega)
      lt := fun i hi => (mem_all.1 hi).trans lt
      off := fun i hi => ⟨
        off (j := 5) (by rw [cls_height, ha]) (by omega) (by omega) (mem_all.1 hi)
          (H.add_nsmul _ _),
        off (j := 6) (by rw [cls_height, a6]) (by omega) (by omega) (mem_all.1 hi)
          (by rw [H.add_nsmul, H.next]),
        off (j := 7) (by rw [cls_height, a7]) (by omega) (by omega) (mem_all.1 hi)
          (by rw [H.add_nsmul, H.next, H.next])⟩ }
  have alt' : ∀ i, i + 1 < 2 * k → h i ≠ h (i + 1) := fun i hi =>
    alt i (mem_all.2 (Nat.lt_of_succ_lt hi)) (mem_all.2 hi)
  obtain ⟨free, o⟩ := one h alt'
  have pe : put ![K.image x', ∅, ∅] 0 (W h) = ![K.image x' ∪ W h, ∅, ∅] := by
    funext r; fin_cases r <;> simp [put]
  -- where the squares are
  have wh : ∀ {y j}, cls s y = e j → j < 3 → y ∈ K.image x' ∪ W h → y = x' (e j) := by
    intro y j hy hj hm
    rcases Finset.mem_union.1 hm with hm | hm
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hm
      rw [hx'] at hy; rw [hy]
    · rcases cW hm with h' | h' <;> rw [hy] at h' <;>
        exact absurd h' (ne (by omega) (by omega) (by omega))
  refine ⟨K.image x' ∪ W h, ν x₀, ν (ν x₀), ?_, free, o, ?_, pe ▸ z, ?_, ?_⟩
  · rw [c1, c2]; exact ne (by omega) (by omega) (by omega)
  · exact noShared_image fun b hb hb' => o.no_touch H.comm free far hb hb'
  · intro y hy y0 y1
    rw [c1] at hy
    refine ⟨fun hm => y1 ((wh hy (by omega) hm).trans x1), fun hm => y0 ?_⟩
    have := wh (j := 0) (μ.injective (by rw [← hμ, Equiv.apply_symm_apply, hy, ← e1])) (by omega) hm
    rw [← ν.apply_symm_apply y, this, x0]
  · intro y hy y0 y1
    rw [c2] at hy
    refine ⟨fun hm => y0 ((wh hy (by omega) hm).trans x2), fun hm => y1 ?_⟩
    have := wh (j := 1) (μ.injective (by rw [← hμ, Equiv.apply_symm_apply, hy, ← e1])) (by omega) hm
    rw [← ν.apply_symm_apply y, this, x1, H.comm]

end LiftedTours
