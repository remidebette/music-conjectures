module

public import MusicConjectures.Paths.BundleSquares
public import MusicConjectures.Paths.BundleTree

/-!
# Six edges with twelve ends, and a tree through them

`f`, `g` and `h` go round the same classes, as three Hamilton cycles without a common edge.

* **`exists_spread`**: on 16 classes or more, three edges of `f` and three of `g` have twelve
  different ends.
* **`Spread.exists_tree`**: such edges, `t` of them, are part of a spanning tree whose other edges
  are on `h`. At most `t - 1` of these have both ends among the ends of the given edges: a forest
  is grown first with the other edges of `h`, and each of its parts meets a given edge.
-/

@[expose] public section

namespace LiftedTours

open SimpleGraph

variable {Q : Type*} [DecidableEq Q] {f g h : Equiv.Perm Q} {E E₁ E₂ : Finset Q}

/-- Both ends of the edges of `E` along `f`. -/
def ends (f : Equiv.Perm Q) (E : Finset Q) : Finset Q := E ∪ E.image f

/-- The edges of `E₁` along `f` and those of `E₂` along `g` have all their ends different. -/
structure Spread (f g : Equiv.Perm Q) (E₁ E₂ : Finset Q) : Prop where
  left : Disjoint E₁ (E₁.image f)
  right : Disjoint E₂ (E₂.image g)
  both : Disjoint (ends f E₁) (ends g E₂)

/-- The columns of `K` along `h` with both ends in `V`. -/
def conf (h : Equiv.Perm Q) (V K : Finset Q) : Finset Q := K.filter fun q => q ∈ V ∧ h q ∈ V

omit [DecidableEq Q] in
/-- `h` and `f` have no common edge. -/
def NoCommon (h f : Equiv.Perm Q) : Prop := ∀ q, h q ≠ f q ∧ h (f q) ≠ q

theorem mem_ends {q : Q} : q ∈ ends f E ↔ q ∈ E ∨ ∃ e ∈ E, f e = q := by simp [ends]

theorem ends_mono {E' : Finset Q} (h : E ⊆ E') : ends f E ⊆ ends f E' :=
  Finset.union_subset_union h (Finset.image_subset_image h)

theorem Spread.mono {E₁' E₂' : Finset Q} (h : Spread f g E₁' E₂') (h1 : E₁ ⊆ E₁') (h2 : E₂ ⊆ E₂') :
    Spread f g E₁ E₂ :=
  ⟨h.left.mono h1 (Finset.image_subset_image h1), h.right.mono h2 (Finset.image_subset_image h2),
    h.both.mono (ends_mono h1) (ends_mono h2)⟩

/-! ### Edges with different ends -/

omit [DecidableEq Q] in
/-- A set of classes that is not all of them has a first one. -/
theorem Round.exists_first (hg : Round g) {L : Finset Q} {a q : Q} (ha : a ∉ L) (hq : q ∈ L) :
    ∃ q ∈ L, g.symm q ∉ L := by
  by_contra H
  push Not at H
  obtain ⟨i, hi⟩ := hg a q
  have : ∀ i : ℕ, g^[i] a ∉ L := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact fun h => ih (by simpa using H _ h)
  exact this i (hi ▸ hq)

/-- Among `2 k - 1` edges of a cycle, `k` have different ends. -/
theorem Round.exists_apart (hg : Round g) {a : Q} (k : ℕ) : ∀ {L : Finset Q}, a ∉ L →
    2 * k ≤ L.card + 1 → ∃ E ⊆ L, E.card = k ∧ Disjoint E (E.image g) := by
  induction k with
  | zero => exact fun _ _ => ⟨∅, by simp, rfl, by simp⟩
  | succ k ih =>
    intro L ha hL
    obtain ⟨q', hq'⟩ : L.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨q, hq, h1⟩ := hg.exists_first ha hq'
    have c1 := Finset.pred_card_le_card_erase (s := L) (a := q)
    have c2 := Finset.pred_card_le_card_erase (s := L.erase q) (a := g q)
    obtain ⟨E, sub, card, dis⟩ := ih (L := (L.erase q).erase (g q))
      (fun h => ha (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))) (by omega)
    have sub' : E ⊆ L := sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have nq : q ∉ E := fun h => by simpa using sub h
    refine ⟨insert q E, Finset.insert_subset hq sub', by rw [Finset.card_insert_of_notMem nq, card],
      Finset.disjoint_left.2 fun x hx hy => ?_⟩
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_insert.1 hx with e | hE
    · refine h1 ?_
      rw [← e, Equiv.symm_apply_apply]
      exact Finset.insert_subset hq sub' hy'
    · rcases Finset.mem_insert.1 hy' with e | hy'
      · rw [e] at hE; simpa using sub hE
      · exact Finset.disjoint_left.1 dis hE (Finset.mem_image_of_mem _ hy')

/-- **Six edges with twelve ends**, three on each of two cycles without a common edge. -/
theorem exists_spread [Fintype Q] (hf : Round f) (hg : Round g) (nc : NoCommon f g)
    (hn : 16 ≤ Fintype.card Q) :
    ∃ E₁ E₂ : Finset Q, E₁.card = 3 ∧ E₂.card = 3 ∧ Spread f g E₁ E₂ := by
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u⟩ := this
  have fix : ∀ {k : Equiv.Perm Q}, Round k → ∀ q, k q ≠ q := fun {k} hk q h => by
    have : ∀ b, b = q := fun b => by
      obtain ⟨i, rfl⟩ := hk q b
      exact Function.iterate_fixed h i
    have := Fintype.card_le_one_iff.2 fun a b => (this a).trans (this b).symm
    omega
  -- two edges of `f` at neighbours along `g`, and any third one
  let S : Finset Q := {u, g u, f u, f (g u)}
  have cS : S.card ≤ 4 := Finset.card_le_four
  obtain ⟨w, hw⟩ : ∃ w, w ∉ S ∪ S.image f.symm := by
    by_contra H
    push Not at H
    have := Finset.eq_univ_iff_forall.2 H
    have := (Finset.card_union_le S (S.image f.symm)).trans
      (Nat.add_le_add_left Finset.card_image_le _)
    rw [‹S ∪ S.image f.symm = _›, Finset.card_univ] at this
    omega
  have w1 : ∀ q ∈ S, w ≠ q ∧ f w ≠ q := fun q hq =>
    ⟨fun h => hw (Finset.mem_union_left _ (h ▸ hq)), fun h => hw (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨q, hq, by rw [← h, Equiv.symm_apply_apply]⟩))⟩
  simp only [S, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at w1
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := w1
  let E₁ : Finset Q := {u, g u, w}
  have c1 : E₁.card = 3 := Finset.card_eq_three.2
    ⟨u, g u, w, (fix hg u).symm, a1.symm, a3.symm, rfl⟩
  have d1 : Disjoint E₁ (E₁.image f) := by
    have h1 := nc u
    simp only [E₁, Finset.image_insert, Finset.image_singleton, Finset.disjoint_left,
      Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl) (h | h | h)
    exacts [fix hf _ h.symm, h1.2 h.symm, a2 h.symm, h1.1 h.symm, fix hf _ h.symm, a4 h.symm,
      a5 h, a7 h, fix hf _ h.symm]
  -- the edges of `g` that are left
  set V := ends f E₁ with hV
  have cV : V.card ≤ 6 := by
    have := Finset.card_union_le E₁ (E₁.image f)
    have := Finset.card_image_le (s := E₁) (f := f)
    simp only [hV, ends]; omega
  have uV : u ∈ V := Finset.mem_union_left _ (by simp [E₁])
  have vV : g u ∈ V := Finset.mem_union_left _ (by simp [E₁])
  have cL : (V ∪ V.image g.symm).card ≤ 11 := by
    have h1 := Finset.card_union_add_card_inter V (V.image g.symm)
    have h2 := Finset.card_image_le (s := V) (f := g.symm)
    have h3 : 0 < (V ∩ V.image g.symm).card := Finset.card_pos.2 ⟨u, Finset.mem_inter.2
      ⟨uV, Finset.mem_image.2 ⟨g u, vV, by simp⟩⟩⟩
    omega
  obtain ⟨E₂, sub, c2, d2⟩ := hg.exists_apart (a := u) 3 (L := (V ∪ V.image g.symm)ᶜ)
    (by simp [uV]) (by rw [Finset.card_compl]; omega)
  refine ⟨E₁, E₂, c1, c2, d1, d2, Finset.disjoint_left.2 fun x hx hy => ?_⟩
  rcases mem_ends.1 hy with hy | ⟨e, he, rfl⟩
  · exact Finset.mem_compl.1 (sub hy) (Finset.mem_union_left _ hx)
  · exact Finset.mem_compl.1 (sub he) (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨g e, hx, by simp⟩))

/-! ### The tree -/

omit [DecidableEq Q] in
theorem cols_adj {K : Finset Q} {a b : Q} :
    (cols h K).Adj a b ↔ a ≠ b ∧ (a ∈ K ∧ b = h a ∨ b ∈ K ∧ a = h b) := by
  rw [cols, fromRel_adj]

omit [DecidableEq Q] in
theorem cols_mono {K K' : Finset Q} (hK : K ⊆ K') : cols h K ≤ cols h K' := fun a b h => by
  rw [cols_adj] at h ⊢
  exact ⟨h.1, h.2.imp (And.imp_left (@hK _)) (And.imp_left (@hK _))⟩

omit [DecidableEq Q] in
/-- On three classes or more, a cycle has no loop and no double edge. -/
theorem Round.simple [Fintype Q] (hh : Round h) (hn : 3 ≤ Fintype.card Q) (q : Q) :
    h q ≠ q ∧ h (h q) ≠ q := by
  classical
  have key : h (h q) ≠ q := fun e => by
    have : ∀ i : ℕ, h^[i] q = q ∨ h^[i] q = h q := by
      intro i
      induction i with
      | zero => exact Or.inl rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with ih | ih <;> rw [ih]
        exacts [Or.inr rfl, Or.inl e]
    have sub : (Finset.univ : Finset Q) ⊆ {q, h q} := fun b _ => by
      obtain ⟨i, rfl⟩ := hh q b
      simpa using this i
    have := (Finset.card_le_card sub).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  exact ⟨fun e => key (by rw [e, e]), key⟩

/-- Edges with different ends make no cycle. -/
theorem Spread.isAcyclic (sp : Spread f g E₁ E₂) : (cols f E₁ ⊔ cols g E₂).IsAcyclic := by
  have no : ∀ {k : Equiv.Perm Q} {E : Finset Q}, Disjoint E (E.image k) → ∀ {a b},
      a ∈ E → b ∈ E → a ≠ k b := fun h _ _ ha hb e =>
    Finset.disjoint_left.1 h ha (Finset.mem_image.2 ⟨_, hb, e.symm⟩)
  have one : ∀ {k : Equiv.Perm Q} {E : Finset Q}, Disjoint E (E.image k) → ∀ {a b c},
      (cols k E).Adj a b → (cols k E).Adj a c → b = c := by
    intro k E hE a b c h1 h2
    rw [cols_adj] at h1 h2
    rcases h1.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h4, h6]
    · exact absurd h6 (no hE h3 h5)
    · exact absurd h4 (no hE h5 h3)
    · exact k.injective (h4.symm.trans h6)
  have en : ∀ {k : Equiv.Perm Q} {E : Finset Q} {a b}, (cols k E).Adj a b → a ∈ ends k E := by
    intro k E a b h1
    rw [cols_adj] at h1
    exact mem_ends.2 (h1.2.imp And.left fun h => ⟨b, h.1, h.2.symm⟩)
  have uni : ∀ {a b c}, (cols f E₁ ⊔ cols g E₂).Adj a b → (cols f E₁ ⊔ cols g E₂).Adj a c →
      b = c := by
    rintro a b c (h1 | h1) (h2 | h2)
    · exact one sp.left h1 h2
    · exact absurd (en h2) (Finset.disjoint_left.1 sp.both (en h1))
    · exact absurd (en h1) (Finset.disjoint_left.1 sp.both (en h2))
    · exact one sp.right h1 h2
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [isBridge_iff]
  rintro ⟨w⟩
  cases w with
  | nil => exact hab.ne rfl
  | cons h1 _ =>
    rw [deleteEdges_adj] at h1
    exact h1.2 (by rw [uni h1.1 hab]; rfl)

/-- **A tree through edges with different ends**, on the cycle `h`. -/
theorem Spread.exists_tree [Fintype Q] (sp : Spread f g E₁ E₂) (hh : Round h)
    (hn : 3 ≤ Fintype.card Q) (nf : NoCommon h f) (ng : NoCommon h g) :
    ∃ K : Finset Q, (cols h K ⊔ cols f E₁ ⊔ cols g E₂).IsTree ∧
      K.card + E₁.card + E₂.card + 1 = Fintype.card Q ∧
      (conf h (ends f E₁ ∪ ends g E₂) K).card ≤ E₁.card + E₂.card - 1 := by
  classical
  have sim := hh.simple hn
  set F := cols f E₁ ⊔ cols g E₂ with hF
  set V := ends f E₁ ∪ ends g E₂ with hV
  let N : Finset Q := Finset.univ.filter fun q => ¬ (q ∈ V ∧ h q ∈ V)
  -- the forest, first without the columns that have both ends in `V`
  obtain ⟨H, FH, HM, acH, reH⟩ := (F ⊔ cols h N).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
    le_sup_left sp.isAcyclic
  have ha : ∀ q, (cols h Finset.univ).Adj q (h q) := fun q =>
    cols_adj.2 ⟨(sim q).1.symm, Or.inl ⟨Finset.mem_univ _, rfl⟩⟩
  have con : (F ⊔ cols h Finset.univ).Connected := by
    have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
    refine (connected_iff _).2 ⟨fun a b => ?_, this⟩
    obtain ⟨i, rfl⟩ := hh a b
    induction i with
    | zero => exact Reachable.refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Adj.reachable (Or.inr (ha _)))
  obtain ⟨T, HT, TM, tree⟩ := con.exists_isTree_le_of_le_of_isAcyclic
    (HM.trans (sup_le_sup_left (cols_mono (Finset.subset_univ _)) _)) acH
  let K : Finset Q := Finset.univ.filter fun q => T.Adj q (h q)
  have eT : cols h K ⊔ cols f E₁ ⊔ cols g E₂ = T := by
    rw [sup_assoc, ← hF]
    refine le_antisymm (sup_le (fun a b hab => ?_) (FH.trans HT)) fun a b hab => ?_
    · rcases (cols_adj.1 hab).2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact (Finset.mem_filter.1 h1).2
      · exact (Finset.mem_filter.1 h1).2.symm
    · rcases TM hab with h1 | h1
      · exact Or.inr h1
      · refine Or.inl (cols_adj.2 ⟨hab.ne, ?_⟩)
        rcases (cols_adj.1 h1).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact Or.inl ⟨by simpa [K] using hab, rfl⟩
        · exact Or.inr ⟨by simpa [K] using hab.symm, rfl⟩
  -- the edges, one by one
  let ed : Equiv.Perm Q → Q → Sym2 Q := fun k q => s(q, k q)
  have edh : Function.Injective (ed h) := fun a b e => by
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · exact absurd (by rw [← h1, h2]) (sim b).2
  have dif : ∀ {k : Equiv.Perm Q}, NoCommon h k → ∀ a b, ed h a ≠ ed k b := fun nk a b e => by
    rcases Sym2.eq_iff.1 e with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact (nk a).1 h2
    · exact (nk b).2 h2
  have inj : ∀ {k : Equiv.Perm Q} {E : Finset Q}, Disjoint E (E.image k) →
      Set.InjOn (ed k) E := fun {k E} hE a ha b hb e => by
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd (Finset.mem_image.2 ⟨b, hb, h1.symm⟩) (Finset.disjoint_left.1 hE ha)
  have set : ∀ {k : Equiv.Perm Q} {E : Finset Q}, (∀ q ∈ E, k q ≠ q) →
      (cols k E).edgeSet = (E.image (ed k) : Finset (Sym2 Q)) := fun {k E} hk => by
    ext e
    induction e with | _ a b
    rw [mem_edgeSet, cols_adj, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨-, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
      exacts [⟨a, h1, rfl⟩, ⟨b, h1, Sym2.eq_swap⟩]
    · rintro ⟨q, h1, h2⟩
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨(hk _ h1).symm, Or.inl ⟨h1, rfl⟩⟩, ⟨hk _ h1, Or.inr ⟨h1, rfl⟩⟩]
  have fixE : ∀ {k : Equiv.Perm Q} {E : Finset Q}, Disjoint E (E.image k) → ∀ q ∈ E, k q ≠ q :=
    fun hE q hq e => Finset.disjoint_left.1 hE hq (Finset.mem_image.2 ⟨q, hq, e⟩)
  have d12 : Disjoint (E₁.image (ed f)) (E₂.image (ed g)) := by
    refine Finset.disjoint_left.2 fun e h1 h2 => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h2
    refine Finset.disjoint_left.1 sp.both (mem_ends.2 (Or.inl ha)) (mem_ends.2 ?_)
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨-, h1⟩
    exacts [Or.inl (h1 ▸ hb), Or.inr ⟨b, hb, h1⟩]
  have d3 : ∀ K' : Finset Q, Disjoint (K'.image (ed h)) (E₁.image (ed f) ∪ E₂.image (ed g)) :=
    fun K' => Finset.disjoint_left.2 fun e h1 h2 => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h1
      rcases Finset.mem_union.1 h2 with h2 | h2 <;> obtain ⟨b, -, e⟩ := Finset.mem_image.1 h2
      exacts [dif nf _ _ e.symm, dif ng _ _ e.symm]
  have eF : F.edgeSet = (E₁.image (ed f) ∪ E₂.image (ed g) : Finset (Sym2 Q)) := by
    rw [hF, edgeSet_sup, set (fixE sp.left), set (fixE sp.right), Finset.coe_union]
  have eK : T.edgeSet = (K.image (ed h) ∪ (E₁.image (ed f) ∪ E₂.image (ed g)) :
      Finset (Sym2 Q)) := by
    rw [← eT, sup_assoc, ← hF, edgeSet_sup, eF, set fun q _ => (sim q).1]
    simp only [Finset.coe_union]
  have nT := tree.isAcyclic.ncard_edgeSet_add_card_connectedComponent
  have one : Nat.card T.ConnectedComponent = 1 :=
    card_connectedComponent_eq_one_iff.2 tree.connected
  have cT : T.edgeSet.ncard = K.card + (E₁.card + E₂.card) := by
    rw [eK, Set.ncard_coe_finset, Finset.card_union_of_disjoint (d3 K),
      Finset.card_union_of_disjoint d12, Finset.card_image_of_injective _ edh,
      Finset.card_image_of_injOn (inj sp.left), Finset.card_image_of_injOn (inj sp.right)]
  rw [one, cT, Nat.card_eq_fintype_card] at nT
  refine ⟨K, eT ▸ tree, by omega, ?_⟩
  rcases Finset.eq_empty_or_nonempty V with hV0 | ⟨v₀, hv₀⟩
  · rw [hV0]; simp [conf]
  -- each part of the forest `H` meets a given edge
  have nH := acH.ncard_edgeSet_add_card_connectedComponent
  have reach : ∀ q, ∃ v ∈ V, H.Reachable q v := by
    intro q
    obtain ⟨i, hi⟩ := hh q v₀
    induction i generalizing q with
    | zero => exact ⟨v₀, hv₀, by rw [← hi]; exact Reachable.refl _⟩
    | succ i ih =>
      by_cases hq : q ∈ V
      · exact ⟨q, hq, Reachable.refl _⟩
      · obtain ⟨v, hv, h1⟩ := ih (h q) (by rwa [Function.iterate_succ_apply] at hi)
        refine ⟨v, hv, Reachable.trans ?_ h1⟩
        rw [reH]
        exact Adj.reachable (Or.inr (cols_adj.2 ⟨(sim q).1.symm,
          Or.inl ⟨by simp [N, hq], rfl⟩⟩))
  have cc : Nat.card H.ConnectedComponent ≤ E₁.card + E₂.card := by
    have : Finset.univ ⊆ (E₁ ∪ E₂).image H.connectedComponentMk := fun c _ => by
      induction c using ConnectedComponent.ind with | _ q
      obtain ⟨v, hv, h1⟩ := reach q
      have go : ∀ {k : Equiv.Perm Q} {E : Finset Q}, (∀ q ∈ E, k q ≠ q) → cols k E ≤ F →
          v ∈ ends k E → ∃ e ∈ E, H.Reachable e v := by
        intro k E hk le hv
        rcases mem_ends.1 hv with h2 | ⟨e, he, rfl⟩
        · exact ⟨v, h2, Reachable.refl _⟩
        · exact ⟨e, he, Adj.reachable (FH (le (cols_adj.2 ⟨(hk e he).symm, Or.inl ⟨he, rfl⟩⟩)))⟩
      obtain ⟨e, he, h2⟩ : ∃ e ∈ E₁ ∪ E₂, H.Reachable e v := by
        rcases Finset.mem_union.1 hv with hv | hv
        · obtain ⟨e, he, h2⟩ := go (fixE sp.left) le_sup_left hv
          exact ⟨e, Finset.mem_union_left _ he, h2⟩
        · obtain ⟨e, he, h2⟩ := go (fixE sp.right) le_sup_right hv
          exact ⟨e, Finset.mem_union_right _ he, h2⟩
      exact Finset.mem_image.2 ⟨e, he, ConnectedComponent.sound (h2.trans h1.symm)⟩
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (Finset.card_union_le _ _))
  -- the columns with both ends in `V` came after
  have late : H.edgeSet ∪ ((conf h V K).image (ed h) : Finset (Sym2 Q)) ⊆ T.edgeSet := by
    refine Set.union_subset (edgeSet_mono HT) fun e he => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2
  have dl : Disjoint H.edgeSet ((conf h V K).image (ed h) : Finset (Sym2 Q)) := by
    refine Set.disjoint_left.2 fun e h1 h2 => ?_
    have h3 := edgeSet_mono HM h1
    rw [edgeSet_sup, eF, set fun q _ => (sim q).1] at h3
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h2)
    rcases h3 with h3 | h3
    · exact Finset.disjoint_left.1 (d3 {q}) (by simp) (Finset.mem_coe.1 h3)
    · obtain ⟨q', hq', e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h3)
      rw [edh e] at hq'
      exact (Finset.mem_filter.1 hq').2 (Finset.mem_filter.1 hq).2
  have := Set.ncard_le_ncard late
  rw [Set.ncard_union_eq dl, Set.ncard_coe_finset, Finset.card_image_of_injective _ edh, cT] at this
  rw [Nat.card_eq_fintype_card (α := Q)] at nH
  omega

end LiftedTours
