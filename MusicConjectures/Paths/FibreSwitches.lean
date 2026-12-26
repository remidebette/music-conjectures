module

public import MusicConjectures.Paths.OwnOppositeSteps

/-!
# Two tours of a quotient, lifted, with switches along the fibres

`a` and `b` are two elements of order 2 of a finite commutative group `A`. Two tours of the
quotient by `0`, `a`, `b`, `a + b` lift to two permutations `P 0`, `P 1` of `A`; the cycles `0`,
`a`, `a + b`, `b` give the third colour. A *switch* takes the edges `z — P z` and `z + a — P z +
a` away from the colour of the tour and gives it `z — z + a` and `P z — P z + a`; the third
colour takes the two others. The same with `b`.

**`isHamiltonDecomposableInto_of_switches`**: when no two switches use the same edge, and each
colour is in one piece, there are three Hamilton cycles.
-/

@[expose] public section

namespace FibreSwitches

open SimpleGraph TurnBlocks

universe v

variable {A : Type v} [AddCommGroup A] {a b : A}

/-- `a` or `b`. -/
def along (a b : A) (t : Bool) : A := bif t then b else a

/-- Switches along `t` of the edges that leave `z` on the tour `c`, as a table `e c t z`. -/
structure Fits (a b : A) (P : Fin 2 → Equiv.Perm A) (e : Fin 2 → Bool → A → Bool) : Prop where
  comm : ∀ c t z, P c (z + along a b t) = P c z + along a b t
  symm : ∀ c t z, e c t (z + along a b t) = e c t z
  out : ∀ c z, (e c false z && e c true z) = false
  first : ∀ t z, (e 0 t z && e 0 t ((P 0).symm z)) = false
  second : ∀ t z, (e 1 t z && e 1 t ((P 1).symm z)) = false
  apart : ∀ t z, ((e 0 t z || e 0 t ((P 0).symm z)) && (e 1 t z || e 1 t ((P 1).symm z))) = false

/-- The colour of the edge from `z` along a tour. -/
def tourColour (c : Fin 2) (x y : Bool) : Fin 3 := bif x || y then 2 else c.castSucc

/-- The colour of the edge from `z` to `z + a` or to `z + b`. -/
def fibreColour (x y x' y' : Bool) : Fin 3 := bif x || y then 0 else bif x' || y' then 1 else 2

/-- The colour of the edge from `z` along a tour; `s` tells that it goes to the other tour. -/
def edgeColour (c : Fin 2) (s x y : Bool) : Fin 3 := bif s then c.rev.castSucc else tourColour c x y

set_option synthInstance.maxSize 1024 in
/-- Two edges of each colour at each place. -/
theorem two_table : ∀ (s s' r r' x y x' y' p q p' q' : Bool) (c : Fin 3),
    s.toNat + s'.toNat = r.toNat + r'.toNat → (s && (x || y)) = false →
    (s' && (x' || y')) = false → (r && (p || q)) = false → (r' && (p' || q')) = false →
    (x && y) = false → (x' && y') = false → (p && q) = false → (p' && q') = false →
    (x && x') = false → (y && y') = false → (p && p') = false → (q && q') = false →
    ((x || x') && (p || p')) = false → ((y || y') && (q || q')) = false →
    (if edgeColour 0 s x y = c then 1 else 0) + (if edgeColour 0 s' x' y' = c then 1 else 0) +
      ((if edgeColour 1 r p q = c then 1 else 0) + (if edgeColour 1 r' p' q' = c then 1 else 0)) +
      ((if fibreColour x x' p p' = c then 1 else 0) +
        (if fibreColour y y' q q' = c then 1 else 0)) = 2 := by
  decide +kernel

variable {P : Fin 2 → Equiv.Perm A} {e : Fin 2 → Bool → A → Bool}

/-- **Switches that fit, and edges exchanged between the two tours**: `s c` marks the edges that the
tour `c` gives to the other one, as many at each place in one direction as in the other. `F` stands
for a property that is constant along the edges of a colour. -/
theorem isHamiltonDecomposableInto_of_exchange [Finite A] {G : SimpleGraph A}
    {Q : Equiv.Perm A} {s : Fin 2 → A → Bool} (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P 0, P 1, Q] x m)
    (inj : ∀ x, Function.Injective (move ![P 0, P 1, Q] x)) (fit : Fits a b P e)
    (free : ∀ c z, s c z = true → (e c false z || e c true z) = false)
    (even : ∀ z, (s 0 z).toNat + (s 0 ((P 0).symm z)).toNat =
      (s 1 z).toNat + (s 1 ((P 1).symm z)).toNat)
    (tour : ∀ (c : Fin 2) (F : A → Bool),
      (∀ z, s c z = false → e c false z = false → e c true z = false → F (P c z) = F z) →
      (∀ z, s c.rev z = true → F (P c.rev z) = F z) →
      (∀ t z, e c t z = true → F (z + along a b t) = F z) →
      (∀ t z, e c t z = true → F (P c (z + along a b t)) = F (P c z)) → ∀ z z', F z = F z')
    (fibre : ∀ F : A → Bool, (∀ c t z, e c t z = true → F (P c z) = F z) →
      (∀ t z, (∀ c, e c t z = false ∧ e c t ((P c).symm z) = false) →
        F (z + along a b t) = F z) → ∀ z z', F z = F z') :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 := by
  classical
  let fc : Bool → A → Fin 3 := fun t z =>
    fibreColour (e 0 t z) (e 0 t ((P 0).symm z)) (e 1 t z) (e 1 t ((P 1).symm z))
  have two : ∀ t, along a b t + along a b t = 0 := fun t => by cases t; exacts [ha, hb]
  have back : ∀ c t z, (P c).symm (z + along a b t) = (P c).symm z + along a b t := fun c t z => by
    rw [Equiv.symm_apply_eq, fit.comm, Equiv.apply_symm_apply]
  have fcs : ∀ t z, fc t (z + along a b t) = fc t z := fun t z => by
    simp only [fc, back, fit.symm]
  have full : ∀ k t z, (e k t z || e k t ((P k).symm z)) = true → fc t z = k.castSucc := by
    refine Fin.forall_fin_two.2 ⟨fun t z h => ?_, fun t z h => ?_⟩
    · simp only [fc, fibreColour, h, Bool.cond_true]
      rfl
    · have a1 := fit.apart t z
      rw [h, Bool.and_true] at a1
      simp only [fc, fibreColour, h, a1, Bool.cond_true, Bool.cond_false]
      rfl
  let col : Fin 3 → A → Fin 3 := ![fun z => edgeColour 0 (s 0 z) (e 0 false z) (e 0 true z),
    fun z => edgeColour 1 (s 1 z) (e 1 false z) (e 1 true z),
    fun z => if Q z = z + a then fc false z else fc true z]
  let R : Fin 3 → Equiv.Perm A := ![P 0, P 1, Q]
  have c2 : ∀ z, col 2 z = if Q z = z + a then fc false z else fc true z := fun _ => rfl
  -- the two moves round the fibre
  have round_ : ∀ z, (move R z (2, true) = z + a ∧ hue R col z (2, true) = fc false z ∧
      move R z (2, false) = z + b ∧ hue R col z (2, false) = fc true z) ∨
      (move R z (2, true) = z + b ∧ hue R col z (2, true) = fc true z ∧
      move R z (2, false) = z + a ∧ hue R col z (2, false) = fc false z) := by
    intro z
    change (Q z = z + a ∧ col 2 z = _ ∧ Q.symm z = z + b ∧ col 2 (Q.symm z) = _) ∨
      (Q z = z + b ∧ col 2 z = _ ∧ Q.symm z = z + a ∧ col 2 (Q.symm z) = _)
    rcases turn z with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, by rw [c2, ite_eq_left h1], h2, ?_⟩
      have h3 : Q (z + b) = z := by rw [← h2, Equiv.apply_symm_apply]
      rw [h2, c2, ite_eq_right, ← fcs true z]
      · rfl
      · rw [h3]
        intro h
        apply ab
        have : z + (b + a) = z + (b + b) := by rw [← add_assoc, ← h, hb, add_zero]
        exact add_left_cancel (add_left_cancel this)
    · refine Or.inr ⟨h1, ?_, h2, ?_⟩
      · rw [c2, ite_eq_right]
        rw [h1]
        exact fun h => ab (add_left_cancel h).symm
      · have h3 : Q (z + a) = z := by rw [← h2, Equiv.apply_symm_apply]
        rw [h2, c2, ite_eq_left, ← fcs false z]
        · rfl
        · rw [h3, add_assoc, ha, add_zero]
  have ne : ∀ x m, move R x m ≠ x := fun x m h => (G.ne_of_adj ((hG x _).2 ⟨m, rfl⟩)) h.symm
  have edge : ∀ c t z, fc t z = c → (graph R col c).Adj z (z + along a b t) := by
    intro c t z h
    rw [graph_adj ne]
    rcases round_ z with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> cases t
    exacts [⟨_, h1.symm, h2.trans h⟩, ⟨_, h3.symm, h4.trans h⟩, ⟨_, h3.symm, h4.trans h⟩,
      ⟨_, h1.symm, h2.trans h⟩]
  have out : ∀ (c : Fin 2) (k : Fin 3) z, edgeColour c (s c z) (e c false z) (e c true z) = k →
      (graph R col k).Adj z (P c z) := by
    intro c k z h
    rw [graph_adj ne]
    fin_cases c
    exacts [⟨(0, true), rfl, h⟩, ⟨(1, true), rfl, h⟩]
  -- a property that is constant along the edges of a colour
  have con : ∀ c : Fin 3, (∀ F : A → Bool, (∀ x y, (graph R col c).Adj x y → F y = F x) →
      ∀ z z', F z = F z') → (graph R col c).Connected := by
    intro c h
    refine (connected_iff _).2 ⟨fun x y => ?_, ⟨0⟩⟩
    have := h (fun z => decide ((graph R col c).Reachable x z)) (fun z z' h => by
      simp only [decide_eq_decide]
      exact ⟨fun h1 => h1.trans h.symm.reachable, fun h1 => h1.trans h.reachable⟩) x y
    simpa using this
  refine isHamiltonDecomposableInto_of_colours (col := col) hG inj (fun x c => ?_) fun c => con c ?_
  · rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool]
    have fr : ∀ k z, (s k z && (e k false z || e k true z)) = false := fun k z => by
      cases h : s k z
      · rfl
      · rw [free k z h, Bool.true_and]
    have t := two_table (s 0 x) (s 0 ((P 0).symm x)) (s 1 x) (s 1 ((P 1).symm x)) (e 0 false x) (e
        0 true x) (e 0 false ((P 0).symm x))
      (e 0 true ((P 0).symm x)) (e 1 false x) (e 1 true x) (e 1 false ((P 1).symm x))
      (e 1 true ((P 1).symm x)) c (even x) (fr 0 _) (fr 0 _) (fr 1 _) (fr 1 _) (fit.out 0 x)
          (fit.out 0 _) (fit.out 1 x) (fit.out 1 _)
      (fit.first false x) (fit.first true x) (fit.second false x) (fit.second true x)
      (fit.apart false x) (fit.apart true x)
    have last : (if hue R col x (2, true) = c then 1 else 0) +
        (if hue R col x (2, false) = c then 1 else 0) =
        (if fc false x = c then 1 else 0) + (if fc true x = c then 1 else 0) := by
      rcases round_ x with ⟨-, h2, -, h4⟩ | ⟨-, h2, -, h4⟩ <;> rw [h2, h4]
      exact add_comm _ _
    change _ + _ + ((if hue R col x (2, true) = c then 1 else 0) +
        (if hue R col x (2, false) = c then 1 else 0)) = 2
    rw [last]
    exact t
  · intro F hF
    have tours : ∀ k : Fin 2, k.castSucc = c → ∀ z z', F z = F z' := by
      intro k hk
      refine tour k F (fun z h0 h1 h2 => ?_) (fun z h => ?_) (fun t z h => ?_) fun t z h => ?_
      · exact hF _ _ (out k c z (by rw [h0, h1, h2]; exact hk))
      · refine hF _ _ (out k.rev c z ?_)
        rw [h, ← hk]
        change k.rev.rev.castSucc = _
        rw [Fin.rev_rev]
      · refine hF _ _ (edge c t z ?_)
        rw [← hk]
        exact full k t z (by rw [h, Bool.true_or])
      · rw [fit.comm]
        refine hF _ _ (edge c t _ ?_)
        rw [← hk]
        exact full k t _ (by rw [Equiv.symm_apply_apply, h, Bool.or_true])
    fin_cases c
    · exact tours 0 rfl
    · exact tours 1 rfl
    · refine fibre F (fun k t z h => hF _ _ (out k 2 z ?_)) fun t z h => hF _ _ (edge 2 t z ?_)
      · have h1 : s k z = false := by
          by_contra h1
          have h2 := free k z (by simpa using h1)
          cases t <;> simp [h] at h2
        cases t <;> simp [edgeColour, tourColour, h, h1]
      · simp [fc, fibreColour, h 0, h 1]

/-- **Switches that fit**, with no edge exchanged between the tours. -/
theorem isHamiltonDecomposableInto_of_switches [Finite A] {G : SimpleGraph A}
    {Q : Equiv.Perm A} (ha : a + a = 0) (hb : b + b = 0) (ab : a ≠ b)
    (turn : ∀ y, (Q y = y + a ∧ Q.symm y = y + b) ∨ (Q y = y + b ∧ Q.symm y = y + a))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move ![P 0, P 1, Q] x m)
    (inj : ∀ x, Function.Injective (move ![P 0, P 1, Q] x)) (fit : Fits a b P e)
    (tour : ∀ (c : Fin 2) (F : A → Bool),
      (∀ z, e c false z = false → e c true z = false → F (P c z) = F z) →
      (∀ t z, e c t z = true → F (z + along a b t) = F z) →
      (∀ t z, e c t z = true → F (P c (z + along a b t)) = F (P c z)) → ∀ z z', F z = F z')
    (fibre : ∀ F : A → Bool, (∀ c t z, e c t z = true → F (P c z) = F z) →
      (∀ t z, (∀ c, e c t z = false ∧ e c t ((P c).symm z) = false) →
        F (z + along a b t) = F z) → ∀ z z', F z = F z') :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G 3 :=
  isHamiltonDecomposableInto_of_exchange (s := fun _ _ => false) ha hb ab turn hG inj fit
    (fun _ _ h => absurd h (by decide)) (fun _ => rfl)
    (fun c F h1 _ h2 h3 => tour c F (fun z => h1 z rfl) h2 h3) fibre

end FibreSwitches
