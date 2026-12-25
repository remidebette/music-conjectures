module

public import MusicConjectures.Paths.BackbiteCrossing

/-!
# A path over two rings

`Rings G S₁ S₂ T₁ T₂`: the Hamiltonian path that reads `S₂`, `S₁`, then `T₁` and `T₂` backwards,
where `S₁ S₂` and `T₁ T₂` are paths with joined ends, two rings, and where a Hamiltonian cycle (a
**loop**) goes round the first ring, crosses to the second one and goes round it. This is the shape
in which a path with three edges out of a loop can be stuck (`BackbiteNear`): no backbite along the
edges of the path and of the loop brings it closer to the loop, for blocks of three vertices.

* `Rings.linked`: if every path linked to it has a crossing (`BackbiteCrossing`), the path is
  linked to the loop. A crossing leads to the loop at once, or to a path over the same two rings
  whose blocks `S₂` and `T₂` are shorter in total (`Rings.step`); when one of them is empty a few
  backbites lead to the loop (`Rings.finish`).
* `linked_rings_cross`: the chain of moves for a cut inside `S₁`. It was found by a breadth-first
  search on small blocks and is proved here for blocks of any length.
* `linked_front`, `linked_back`, `linked_rot`: backbites and rotations written on blocks.

The question whether backbites link all Hamiltonian paths of a graph with the crossing property is
asked in the folder `kazazi-backbite-conjecture` of https://github.com/Estereg/math-results, after
A. Kazazi, "Connectivity of the reconfiguration graph of Hamiltonian paths", arXiv:2610.05068
(2026), Conjecture 7.8, p. 9. This module and its use in `BackbiteNear` are ours.
-/

@[expose] public section

namespace Backbite

open List

variable {V : Type*} {G : SimpleGraph V}

/-! ### Moves on blocks -/

/-- A backbite at the first vertex, on blocks: the first block is turned when its first vertex is
joined to the first of the second block. -/
theorem linked_front {U W : List V} {u w : V} (hu : U.head? = some u) (hw : W.head? = some w)
    (h : G.Adj u w) : Linked G (U ++ W) (U.reverse ++ W) := by
  obtain ⟨U, rfl⟩ : ∃ U', U = u :: U' := by
    cases U <;> simp_all
  obtain ⟨W, rfl⟩ : ∃ W', W = w :: W' := by
    cases W <;> simp_all
  rcases U with _ | ⟨x, U⟩
  · exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single (Or.inl ⟨(u :: x :: U).length, by simp, by simp, ?_, ?_⟩)
    · simpa [getElem_append_right] using h
    · rw [take_left' rfl, drop_left' rfl]

/-- The same at the last vertex. -/
theorem linked_back {U W : List V} {u w : V} (hu : U.getLast? = some u)
    (hw : W.getLast? = some w) (h : G.Adj w u) : Linked G (U ++ W) (U ++ W.reverse) := by
  have h1 := linked_front (G := G) (U := W.reverse) (W := U.reverse) (u := w) (w := u)
    (by simpa using hw) (by simpa using hu) h
  have h2 := ((Linked.reverse (G := G) (U ++ W)).trans (by simpa using h1)).trans
    (Linked.reverse _)
  simpa using h2

/-- Two blocks change places when the ends of the path are joined. -/
theorem linked_rot {U W : List V} {x y : V} (hl : IsHamPath G (U ++ W))
    (hx : (U ++ W).head? = some x) (hy : (U ++ W).getLast? = some y) (h : G.Adj x y) :
    Linked G (U ++ W) (W ++ U) :=
  linked_of_isRotated hl ⟨x, y, hx, hy, h⟩ ⟨U.length, by simp⟩

/-- A crossing cuts the path in two blocks. -/
theorem HasCrossing.exists_blocks {l : List V} (h : HasCrossing G l) :
    ∃ X Y x x' y y', l = X ++ Y ∧ X.head? = some x ∧ X.getLast? = some x' ∧ Y.head? = some y ∧
      Y.getLast? = some y' ∧ G.Adj x y ∧ G.Adj y' x' := by
  obtain ⟨i, hi, h1, h2⟩ := h
  refine ⟨l.take (i + 1), l.drop (i + 1), l[0], l[i], l[i + 1], l[l.length - 1],
    (take_append_drop _ _).symm, ?_, ?_, ?_, ?_, h1, h2⟩
  · rw [head?_take]; simp [head?_eq_getElem?, getElem?_eq_getElem (show 0 < l.length by omega)]
  · rw [getLast?_eq_getElem?, length_take, getElem?_take]
    have : min (i + 1) l.length - 1 = i := by omega
    simp [this, getElem?_eq_getElem (show i < l.length by omega)]
  · simp [head?_drop, getElem?_eq_getElem hi]
  · rw [getLast?_drop, ite_eq_right (by omega), getLast?_eq_getElem?, getElem?_eq_getElem]

/-! ### Two rings -/

/-- **Ten moves on blocks (a rotation or a reversal counts as one) turn a path over two rings into
the loop.** The loop reads
`A B C F⁻¹ E⁻¹` (`⁻¹`: read backwards); the path reads `C A B E⁻¹ F⁻¹` and has a crossing at the cut
between `A` and `B` (`hcb`, `haf`). -/
theorem linked_rings_cross {A B C E F : List V} {a a' b b' c c' e e' f f' : V}
    (hA : A.head? = some a) (hA' : A.getLast? = some a')
    (hB : B.head? = some b) (hB' : B.getLast? = some b')
    (hC : C.head? = some c) (hC' : C.getLast? = some c')
    (hE : E.head? = some e) (hE' : E.getLast? = some e')
    (hF : F.head? = some f) (hF' : F.getLast? = some f')
    (hl : IsHamPath G (C ++ (A ++ (B ++ (E.reverse ++ F.reverse)))))
    (hbc : G.Adj b' c) (hef : G.Adj e' f) (hcf : G.Adj c' f') (hae : G.Adj a e)
    (hcb : G.Adj c b) (haf : G.Adj f a') :
    Linked G (C ++ (A ++ (B ++ (E.reverse ++ F.reverse))))
      (A ++ (B ++ (C ++ (F.reverse ++ E.reverse)))) := by
  have s1 : Linked G (C ++ (A ++ (B ++ (E.reverse ++ F.reverse))))
      (A.reverse ++ (C.reverse ++ (B ++ (E.reverse ++ F.reverse)))) := by
    simpa using linked_front (G := G) (U := C ++ A) (W := B ++ (E.reverse ++ F.reverse))
      (u := c) (w := b) (by simp [hC]) (by simp [hB]) hcb
  have h1 := s1.isHamPath hl
  -- turn round and rotate
  have s2 : Linked G (A.reverse ++ (C.reverse ++ (B ++ (E.reverse ++ F.reverse))))
      (F ++ (E ++ (B.reverse ++ (C ++ A)))) := by
    simpa using Linked.reverse (G := G)
      (A.reverse ++ (C.reverse ++ (B ++ (E.reverse ++ F.reverse))))
  have h2 := s2.isHamPath h1
  have s3 := linked_rot (x := f) (y := a') h2 (by simp [hF]) (by simp [hA', getLast?_append]) haf
  have h3 := s3.isHamPath h2
  have s4 : Linked G ((E ++ (B.reverse ++ (C ++ A))) ++ F)
      (C.reverse ++ (B ++ (E.reverse ++ (A ++ F)))) := by
    simpa using linked_front (G := G) (U := E ++ (B.reverse ++ C)) (W := A ++ F) (u := e) (w := a)
      (by simp [hE]) (by simp [hA]) hae.symm
  have h4 := s4.isHamPath h3
  have s5 : Linked G (C.reverse ++ (B ++ (E.reverse ++ (A ++ F))))
      (F.reverse ++ (A.reverse ++ (E ++ (B.reverse ++ C)))) := by
    simpa using Linked.reverse (G := G) (C.reverse ++ (B ++ (E.reverse ++ (A ++ F))))
  have h5 := s5.isHamPath h4
  have s6 := linked_rot (x := f') (y := c') h5 (by simp [hF']) (by simp [hC', getLast?_append])
    hcf.symm
  have h6 := s6.isHamPath h5
  have s7 : Linked G ((A.reverse ++ (E ++ (B.reverse ++ C))) ++ F.reverse)
      (A.reverse ++ (E ++ (F ++ (C.reverse ++ B)))) := by
    simpa using linked_back (G := G) (U := A.reverse ++ E) (W := B.reverse ++ (C ++ F.reverse))
      (u := e') (w := f) (by simp [hE', getLast?_append]) (by simp [hF, getLast?_append]) hef.symm
  have h7 := s7.isHamPath h6
  have s8 : Linked G (A.reverse ++ (E ++ (F ++ (C.reverse ++ B))))
      (B.reverse ++ (C ++ (F.reverse ++ (E.reverse ++ A)))) := by
    simpa using Linked.reverse (G := G) (A.reverse ++ (E ++ (F ++ (C.reverse ++ B))))
  have s9 : Linked G (B.reverse ++ (C ++ (F.reverse ++ (E.reverse ++ A))))
      (B ++ (C ++ (F.reverse ++ (E.reverse ++ A)))) := by
    simpa using linked_front (G := G) (U := B.reverse) (W := C ++ (F.reverse ++ (E.reverse ++ A)))
      (u := b') (w := c) (by simp [hB']) (by simp [hC]) hbc
  have hAB : G.Adj a' b := by
    have := hl.2.2
    simp only [isChain_append] at this
    exact this.2.1.2.2 a' (by simp [hA']) b (by simp [hB])
  have h9 := s9.isHamPath (s8.isHamPath h7)
  have s10 := linked_rot (U := B ++ (C ++ (F.reverse ++ E.reverse))) (W := A) (x := b) (y := a')
    (by simpa using h9) (by simp [hB]) (by simp [hA', getLast?_append]) hAB.symm
  have := (((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9
  exact this.trans (by simpa using s10)

/-- A nonempty list has a first element. -/
theorem exists_head {l : List V} (h : l ≠ []) : ∃ a, l.head? = some a := by
  cases l <;> simp_all

/-- A nonempty list has a last element. -/
theorem exists_last {l : List V} (h : l ≠ []) : ∃ a, l.getLast? = some a :=
  ⟨l.getLast h, getLast?_eq_some_getLast h⟩

/-- A list is empty or ends with an element. -/
theorem nil_or_snoc (l : List V) : l = [] ∨ ∃ l' a, l = l' ++ [a] := by
  rcases eq_nil_or_concat l with h | ⟨l', a, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', a, by simpa using h⟩

/-- Two optional vertices (the ends of lists) are there and joined. -/
def EndsAdj (G : SimpleGraph V) (a b : Option V) : Prop :=
  ∃ x y, a = some x ∧ b = some y ∧ G.Adj x y

theorem EndsAdj.symm {a b : Option V} (h : EndsAdj G a b) : EndsAdj G b a :=
  let ⟨x, y, hx, hy, h⟩ := h; ⟨y, x, hy, hx, h.symm⟩

/-- **A path over two rings.** The path reads `S₂ S₁ T₁⁻¹ T₂⁻¹`; `S₁ S₂` and `T₁ T₂` are paths whose
ends are joined (the rings), and the first vertices of the two rings are joined, and the last
ones. So `S₁ S₂ T₂⁻¹ T₁⁻¹` is a Hamiltonian cycle. -/
structure Rings (G : SimpleGraph V) (S₁ S₂ T₁ T₂ : List V) : Prop where
  ham : IsHamPath G (S₂ ++ (S₁ ++ (T₁.reverse ++ T₂.reverse)))
  chS : (S₁ ++ S₂).IsChain G.Adj
  chT : (T₁ ++ T₂).IsChain G.Adj
  ringS : EndsAdj G (S₁ ++ S₂).head? (S₁ ++ S₂).getLast?
  ringT : EndsAdj G (T₁ ++ T₂).head? (T₁ ++ T₂).getLast?
  heads : EndsAdj G (S₁ ++ S₂).head? (T₁ ++ T₂).head?
  lasts : EndsAdj G (S₁ ++ S₂).getLast? (T₁ ++ T₂).getLast?
  link : EndsAdj G S₁.getLast? T₁.getLast?

namespace Rings

variable {S₁ S₂ T₁ T₂ : List V}

/-- The path read backwards: the two rings change roles. -/
theorem swap (R : Rings G S₁ S₂ T₁ T₂) : Rings G T₁ T₂ S₁ S₂ :=
  ⟨by simpa using R.ham.reverse, R.chT, R.chS, R.ringT, R.ringS, R.heads.symm, R.lasts.symm,
    R.link.symm⟩

/-- When `S₂` is empty, a few moves on blocks lead to the loop. -/
theorem finish (R : Rings G S₁ [] T₁ T₂) :
    Linked G (S₁ ++ (T₁.reverse ++ T₂.reverse)) (S₁ ++ (T₁ ++ T₂).reverse) := by
  obtain ⟨ham, -, chT, -, -, ⟨s, e, hs, he, hse⟩, ⟨u, v, hu, hv, huv⟩, -⟩ := R
  simp only [nil_append, append_nil] at ham hs hu
  rcases nil_or_snoc T₂ with rfl | ⟨T₂', v', rfl⟩
  · have h : Linked G (S₁ ++ (T₁.reverse ++ ([] : List V).reverse)) _ := .refl
    simpa using h
  obtain rfl : v' = v := by simpa [getLast?_append] using hv
  rcases nil_or_snoc T₁ with rfl | ⟨E, b, rfl⟩
  · have h : Linked G (S₁ ++ (([] : List V).reverse ++ (T₂' ++ [v']).reverse)) _ := .refl
    simpa using h
  obtain ⟨t, ht⟩ : ∃ t, (T₂' ++ [v']).head? = some t := by cases T₂' <;> simp
  have hbt : G.Adj b t := (isChain_append.mp chT).2.2 b (by simp) t (by simpa using ht)
  generalize hF : T₂' ++ [v'] = F at *
  have hF' : F.getLast? = some v' := by simp [← hF]
  have s1 : Linked G (S₁ ++ ((E ++ [b]).reverse ++ F.reverse)) (S₁ ++ ([b] ++ (F ++ E))) := by
    simpa using linked_back (G := G) (U := S₁ ++ [b]) (W := E.reverse ++ F.reverse) (u := b)
      (w := t) (by simp) (by simp [ht, getLast?_append]) hbt.symm
  have h1 := s1.isHamPath ham
  rcases nil_or_snoc E with rfl | ⟨E', d, hE⟩
  · refine s1.trans ?_
    simpa using linked_back (G := G) (U := S₁) (W := [b] ++ F) (u := u) (w := v')
      hu (by simp [hF', getLast?_cons]) huv.symm
  have hE' : E.getLast? = some d := by simp [hE]
  have he' : E.head? = some e := by
    subst hE; cases E' <;> simp_all
  have s2 : Linked G (S₁ ++ ([b] ++ (F ++ E))) (F.reverse ++ ([b] ++ (S₁.reverse ++ E))) := by
    simpa using linked_front (G := G) (U := S₁ ++ ([b] ++ F)) (W := E) (u := s) (w := e)
      (by simp [hs]) he' hse
  have s3 : Linked G (F.reverse ++ ([b] ++ (S₁.reverse ++ E)))
      ([b] ++ (F ++ (S₁.reverse ++ E))) := by
    simpa using linked_front (G := G) (U := F.reverse ++ [b]) (W := S₁.reverse ++ E) (u := v')
      (w := u) (by simp [hF']) (by simp [hu]) huv.symm
  have h3 := s3.isHamPath (s2.isHamPath h1)
  have hdb : G.Adj b d := by
    have := (isChain_append.mp (isChain_append.mp chT).1).2.2 d hE' b (by simp)
    exact this.symm
  have s4 := linked_rot (U := [b] ++ (F ++ S₁.reverse)) (W := E) (x := b) (y := d)
    (by simpa using h3) (by simp) (by simp [hE', getLast?_append, getLast?_cons]) hdb
  have s5 := Linked.reverse (G := G) (E ++ ([b] ++ (F ++ S₁.reverse)))
  exact (((s1.trans s2).trans s3).trans (by simpa using s4)).trans (by simpa using s5)

/-- A crossing whose cut is in `S₂`, after its prefix `X` (perhaps all of `S₂`): `X` goes to the end
of `S₁` and the first vertex of `T₂` to the end of `T₁`. -/
theorem step_prefix {X : List V} {t x x' y : V}
    (R : Rings G S₁ (X ++ S₂) T₁ (t :: T₂)) (hx : X.head? = some x) (hx' : X.getLast? = some x')
    (hy : (S₂ ++ (S₁ ++ (T₁.reverse ++ (t :: T₂).reverse))).head? = some y) (hxy : G.Adj x y)
    (hyx : G.Adj t x') :
    Rings G (S₁ ++ X) S₂ (T₁ ++ [t]) T₂ ∧
      Linked G (X ++ S₂ ++ (S₁ ++ (T₁.reverse ++ (t :: T₂).reverse)))
        (S₂ ++ (S₁ ++ X ++ ((T₁ ++ [t]).reverse ++ T₂.reverse))) := by
  obtain ⟨a, b, ha, hb, hab⟩ := R.link
  have hbt : G.Adj b t := (isChain_append.mp R.chT).2.2 b hb t (by simp)
  have hax : G.Adj a x := (isChain_append.mp R.chS).2.2 a ha x (by simp [hx])
  have s1 : Linked G (X ++ S₂ ++ (S₁ ++ (T₁.reverse ++ (t :: T₂).reverse)))
      (X.reverse ++ (S₂ ++ (S₁ ++ (T₁.reverse ++ (t :: T₂).reverse)))) := by
    simpa using linked_front (G := G) (U := X)
      (W := S₂ ++ (S₁ ++ (T₁.reverse ++ (t :: T₂).reverse))) hx hy hxy
  have h1 := s1.isHamPath R.ham
  have s2 := linked_rot (U := X.reverse ++ (S₂ ++ S₁)) (W := T₁.reverse ++ (t :: T₂).reverse)
    (x := x') (y := t) (by simpa using h1) (by simp [hx']) (by simp [getLast?_append]) hyx.symm
  have s3 : Linked G ((T₁.reverse ++ (t :: T₂).reverse) ++ (X.reverse ++ (S₂ ++ S₁)))
      (S₁.reverse ++ (S₂.reverse ++ (X ++ (t :: T₂ ++ T₁)))) := by
    simpa using Linked.reverse (G := G)
      ((T₁.reverse ++ (t :: T₂).reverse) ++ (X.reverse ++ (S₂ ++ S₁)))
  have s4 : Linked G (S₁.reverse ++ (S₂.reverse ++ (X ++ (t :: T₂ ++ T₁))))
      (S₂ ++ (S₁ ++ (X ++ (t :: T₂ ++ T₁)))) := by
    simpa using linked_front (G := G) (U := S₁.reverse ++ S₂.reverse) (W := X ++ (t :: T₂ ++ T₁))
      (u := a) (w := x) (by simp [ha]) (by simp [hx]) hax
  have s5 : Linked G (S₂ ++ (S₁ ++ (X ++ (t :: T₂ ++ T₁))))
      (S₂ ++ (S₁ ++ X ++ ((T₁ ++ [t]).reverse ++ T₂.reverse))) := by
    simpa using linked_back (G := G) (U := S₂ ++ (S₁ ++ (X ++ [t]))) (W := T₂ ++ T₁)
      (u := t) (w := b) (by simp [getLast?_append]) (by simp [hb, getLast?_append]) hbt
  have key := (((s1.trans (by simpa using s2)).trans s3).trans s4).trans s5
  refine ⟨⟨key.isHamPath R.ham, by simpa using R.chS, by simpa using R.chT, by simpa using R.ringS,
    by simpa using R.ringT, by simpa using R.heads, by simpa using R.lasts,
    x', t, by simp [hx', getLast?_append], by simp, hyx.symm⟩, key⟩

/-- **One step of the walk**: a crossing whose cut is in the first ring, or between the rings, leads
to the loop or to a path over the same rings with shorter `S₂` and `T₂`. -/
theorem step (R : Rings G S₁ S₂ T₁ T₂) (hS₂ : S₂ ≠ []) (hT₂ : T₂ ≠ []) {X Y Z : List V}
    {x x' y y' : V} (hXY : S₂ ++ (S₁ ++ (T₁.reverse ++ T₂.reverse)) = X ++ Y)
    (hZ : S₂ ++ S₁ = X ++ Z) (hx : X.head? = some x) (hx' : X.getLast? = some x')
    (hy : Y.head? = some y) (hy' : Y.getLast? = some y') (hxy : G.Adj x y) (hyx : G.Adj y' x') :
    Linked G (S₂ ++ (S₁ ++ (T₁.reverse ++ T₂.reverse))) (S₁ ++ S₂ ++ (T₁ ++ T₂).reverse) ∨
      ∃ S₁' S₂' T₁' T₂', Rings G S₁' S₂' T₁' T₂' ∧ S₁' ++ S₂' = S₁ ++ S₂ ∧
        T₁' ++ T₂' = T₁ ++ T₂ ∧ S₂'.length + T₂'.length < S₂.length + T₂.length ∧
        Linked G (S₂ ++ (S₁ ++ (T₁.reverse ++ T₂.reverse)))
          (S₂' ++ (S₁' ++ (T₁'.reverse ++ T₂'.reverse))) := by
  obtain ⟨a, b, ha, hb, hab⟩ := R.link
  obtain rfl : Y = Z ++ (T₁.reverse ++ T₂.reverse) := by
    have : X ++ Y = X ++ (Z ++ (T₁.reverse ++ T₂.reverse)) := by
      rw [← hXY, ← append_assoc, ← append_assoc X, ← hZ, append_assoc]
    exact append_cancel_left this
  obtain ⟨t, T₂', rfl⟩ := exists_cons_of_ne_nil hT₂
  obtain rfl : t = y' := by simpa [getLast?_append] using hy'
  have hbt : G.Adj b t := (isChain_append.mp R.chT).2.2 b hb t (by simp)
  rcases append_eq_append_iff.mp hZ with ⟨A, rfl, hS₁⟩ | ⟨S₂', rfl, rfl⟩
  · -- the cut is in `S₁` or at its ends
    obtain ⟨s, S₂', rfl⟩ := exists_cons_of_ne_nil hS₂
    obtain rfl : s = x := by simpa using hx
    have has : G.Adj a s := (isChain_append.mp R.chS).2.2 a ha s (by simp)
    rcases eq_or_ne Z [] with rfl | hZ0
    · -- at the junction of the two rings
      obtain rfl : S₁ = A := by simpa using hS₁
      obtain rfl : b = y := by simpa [hb] using hy
      refine Or.inr ⟨S₁ ++ [s], S₂', T₁, t :: T₂', ?_, by simp, rfl, by simp, ?_⟩
      all_goals
        have s1 : Linked G (s :: S₂' ++ (S₁ ++ (T₁.reverse ++ (t :: T₂').reverse)))
            (S₁.reverse ++ (S₂'.reverse ++ ([s] ++ (T₁.reverse ++ (t :: T₂').reverse)))) := by
          simpa using linked_front (G := G) (U := s :: S₂' ++ S₁)
            (W := T₁.reverse ++ (t :: T₂').reverse) (u := s) (w := b) (by simp) (by simp [hb]) hxy
        have s2 : Linked G
            (S₁.reverse ++ (S₂'.reverse ++ ([s] ++ (T₁.reverse ++ (t :: T₂').reverse))))
            (S₂' ++ (S₁ ++ [s] ++ (T₁.reverse ++ (t :: T₂').reverse))) := by
          simpa using linked_front (G := G) (U := S₁.reverse ++ S₂'.reverse)
            (W := [s] ++ (T₁.reverse ++ (t :: T₂').reverse)) (u := a) (w := s) (by simp [ha])
            (by simp) has
      · exact ⟨(s1.trans s2).isHamPath R.ham, by simpa using R.chS, R.chT, by simpa using R.ringS,
          R.ringT, by simpa using R.heads, by simpa using R.lasts, s, b, by simp, hb, hxy⟩
      · exact s1.trans s2
    rcases eq_or_ne A [] with rfl | hA0
    · -- just before `S₁`: the last case, with nothing left of `S₂`
      obtain rfl : S₁ = Z := by simpa using hS₁
      obtain ⟨R', h'⟩ := step_prefix (X := s :: S₂') (S₂ := []) (by simpa using R) hx
        (by simpa using hx') (by simpa using hy) hxy hyx
      exact Or.inr ⟨_, _, _, _, R', by simp, by simp, by simp; omega, by simpa using h'⟩
    · refine Or.inl ?_
      subst hS₁
      obtain ⟨a₀, ha₀⟩ := exists_head hA0
      obtain ⟨a₁, ha₁⟩ := exists_last hA0
      obtain ⟨b₀, hb₀⟩ := exists_head hZ0
      obtain ⟨b₁, hb₁⟩ := exists_last hZ0
      obtain ⟨c₁, hc₁⟩ := exists_last (cons_ne_nil s S₂')
      obtain ⟨e₀, he₀⟩ := exists_head (l := T₁) (by rintro rfl; simp at hb)
      obtain ⟨f₁, hf₁⟩ := exists_last (cons_ne_nil t T₂')
      obtain ⟨p, q, hp, hq, hpq⟩ := R.heads
      obtain ⟨p', q', hp', hq', hpq'⟩ := R.lasts
      obtain rfl : a₀ = p := by simpa [ha₀] using hp
      obtain rfl : e₀ = q := by simpa [he₀] using hq
      obtain rfl : c₁ = p' := by simpa [hc₁, getLast?_append] using hp'
      obtain rfl : f₁ = q' := by simpa [hf₁, getLast?_append] using hq'
      obtain rfl : b₁ = a := by simpa [hb₁, getLast?_append] using ha
      obtain rfl : b₀ = y := by simpa [hb₀] using hy
      obtain rfl : a₁ = x' := by
        rw [getLast?_append, ha₁] at hx'
        simpa using hx'
      have := linked_rings_cross (G := G) ha₀ ha₁ hb₀ hb₁ (C := s :: S₂') (c := s) (by simp) hc₁
        he₀ hb (F := t :: T₂') (f := t) (by simp) hf₁ (by simpa using R.ham) has hbt hpq' hpq hxy
        hyx
      simpa using this
  · obtain ⟨R', h'⟩ := step_prefix (X := X) (S₂ := S₂') R hx hx' (by simpa using hy) hxy hyx
    have : X ≠ [] := by rintro rfl; simp at hx
    have := length_pos_iff.mpr this
    exact Or.inr ⟨_, _, _, _, R', by simp, by simp, by simp; omega, by simpa using h'⟩

/-- **The walk ends on the loop**: when every path linked to a path over two rings has a crossing,
that path is linked to the loop. -/
theorem linked (R : Rings G S₁ S₂ T₁ T₂)
    (hc : ∀ l, Linked G (S₂ ++ (S₁ ++ (T₁.reverse ++ T₂.reverse))) l → HasCrossing G l) :
    Linked G (S₂ ++ (S₁ ++ (T₁.reverse ++ T₂.reverse))) (S₁ ++ S₂ ++ (T₁ ++ T₂).reverse) := by
  induction hn : S₂.length + T₂.length using Nat.strong_induction_on generalizing S₁ S₂ T₁ T₂ with
  | _ n ih =>
  subst hn
  rcases eq_or_ne S₂ [] with rfl | hS₂
  · simpa using R.finish
  have flip : ∀ {A B C D : List V}, Linked G (B ++ (A ++ (C.reverse ++ D.reverse)))
      (D ++ (C ++ (A.reverse ++ B.reverse))) := fun {A B C D} => by
    simpa using Linked.reverse (G := G) (B ++ (A ++ (C.reverse ++ D.reverse)))
  have flip' : Linked G (T₁ ++ T₂ ++ (S₁ ++ S₂).reverse) (S₁ ++ S₂ ++ (T₁ ++ T₂).reverse) := by
    simpa using Linked.reverse (G := G) (T₁ ++ T₂ ++ (S₁ ++ S₂).reverse)
  rcases eq_or_ne T₂ [] with rfl | hT₂
  · exact (flip.trans (by simpa using R.swap.finish)).trans flip'
  obtain ⟨X, Y, x, x', y, y', hXY, hx, hx', hy, hy', hxy, hyx⟩ :=
    (hc _ Relation.ReflTransGen.refl).exists_blocks
  have hXY' : S₂ ++ S₁ ++ (T₁.reverse ++ T₂.reverse) = X ++ Y := by simpa using hXY
  rcases append_eq_append_iff.mp hXY' with ⟨Z, hZ, hZY⟩ | ⟨Z, hZ, -⟩
  · -- the cut is in the second ring
    have hrev : T₂ ++ (T₁ ++ (S₁.reverse ++ S₂.reverse)) = Y.reverse ++ X.reverse := by
      simpa using congrArg List.reverse hXY
    have hZ' : T₂ ++ T₁ = Y.reverse ++ Z.reverse := by
      simpa using congrArg List.reverse hZY
    rcases R.swap.step hT₂ hS₂ hrev hZ' (by simpa using hy') (by simpa using hy)
      (by simpa using hx') (by simpa using hx) hyx hxy with h | ⟨A, B, C, D, R', e1, e2, hlt, h⟩
    · exact (flip.trans h).trans flip'
    · have h2 := ih _ (by omega) R' (fun l hl => hc l ((flip.trans h).trans hl)) rfl
      rw [e1, e2] at h2
      exact ((flip.trans h).trans h2).trans flip'
  · rcases R.step hS₂ hT₂ hXY hZ hx hx' hy hy' hxy hyx with h | ⟨A, B, C, D, R', e1, e2, hlt, h⟩
    · exact h
    · have h2 := ih _ (by omega) R' (fun l hl => hc l (h.trans hl)) rfl
      rw [e1, e2] at h2
      exact h.trans h2

end Rings

end Backbite
