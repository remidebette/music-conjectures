module

public import MusicConjectures.Regions.StepsOneTwoGrid

/-!
# Joining one more vertex to a set

Paths inside a set `S` of vertices of a graph (`SStep`, `StepsOneTwoGrid`): they can be reversed
and widened, and adding one vertex `c` to `S` joins exactly what was joined to a neighbour of `c`
(`rtg_insert`). The window machines of `SweepTrack` use this at each new value; the sweep proof
of `HexOneTwoTrack` goes through it.

Ours (no source).
-/

@[expose] public section

namespace HexOneTwo

open StepsOneTwo

/-! ### Joining one more value -/

section Join

variable {V : Type*} {G : SimpleGraph V}

theorem sstep_symm {S : Set V} {a b : V} (h : SStep G S a b) : SStep G S b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem rtg_symm {S : Set V} {a b : V} (h : Relation.ReflTransGen (SStep G S) a b) :
    Relation.ReflTransGen (SStep G S) b a :=
  by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ st ih => exact Relation.ReflTransGen.head (sstep_symm st) ih

theorem rtg_mono {S T : Set V} (hST : S ⊆ T) {a b : V}
    (h : Relation.ReflTransGen (SStep G S) a b) : Relation.ReflTransGen (SStep G T) a b :=
  by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ st ih => exact ih.tail ⟨hST st.1, hST st.2.1, st.2.2⟩

theorem rtg_mem {S : Set V} {a b : V} (h : Relation.ReflTransGen (SStep G S) a b) (ha : a ∈ S) :
    b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ h _ => exact h.2.1

/-- What a new vertex `c` joins: `a` is joined in `S` to a neighbour of `c`. -/
def JoinsTo (G : SimpleGraph V) (S : Set V) (c a : V) : Prop :=
  ∃ t ∈ S, G.Adj t c ∧ Relation.ReflTransGen (SStep G S) a t

/-- **Adding one vertex.** In `S` with a new vertex `c`, two vertices of `S` are joined when they
were, or when both are joined to neighbours of `c`; a vertex of `S` is joined to `c` when it is
joined to a neighbour of `c`. -/
theorem rtg_insert {S : Set V} {c a : V} (ha : a ∈ S) {y : V}
    (h : Relation.ReflTransGen (SStep G (insert c S)) a y) :
    (y ∈ S ∧ (Relation.ReflTransGen (SStep G S) a y ∨ (JoinsTo G S c a ∧ JoinsTo G S c y))) ∨
      (y = c ∧ JoinsTo G S c a) := by
  induction h with
  | refl => exact Or.inl ⟨ha, Or.inl Relation.ReflTransGen.refl⟩
  | @tail y y' _ hst ih =>
    obtain ⟨hy, hy', hadj⟩ := hst
    rcases ih with ⟨hyS, hr | ⟨ja, jy⟩⟩ | ⟨rfl, ja⟩
    · rcases Set.mem_insert_iff.1 hy' with rfl | hy'S
      · exact Or.inr ⟨rfl, y, hyS, hadj, hr⟩
      · exact Or.inl ⟨hy'S, Or.inl (hr.tail ⟨hyS, hy'S, hadj⟩)⟩
    · rcases Set.mem_insert_iff.1 hy' with rfl | hy'S
      · exact Or.inr ⟨rfl, ja⟩
      · obtain ⟨t, ht, htc, hyt⟩ := jy
        exact Or.inl ⟨hy'S, Or.inr ⟨ja, t, ht, htc,
          Relation.ReflTransGen.head (sstep_symm ⟨hyS, hy'S, hadj⟩) hyt⟩⟩
    · rcases Set.mem_insert_iff.1 hy' with rfl | hy'S
      · exact Or.inr ⟨rfl, ja⟩
      · exact Or.inl ⟨hy'S, Or.inr ⟨ja, y', hy'S, hadj.symm, Relation.ReflTransGen.refl⟩⟩

theorem rtg_insert_of_joins {S : Set V} {c a : V} (h : JoinsTo G S c a) :
    Relation.ReflTransGen (SStep G (insert c S)) a c := by
  obtain ⟨t, ht, htc, hat⟩ := h
  exact (rtg_mono (Set.subset_insert c S) hat).tail
    ⟨Set.mem_insert_of_mem c ht, Set.mem_insert c S, htc⟩

end Join

theorem rtg_of_connected {V : Type*} {G : SimpleGraph V} {S : Set V} (h : (G.induce S).Connected)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) : Relation.ReflTransGen (SStep G S) a b := by
  have hr := h.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ y : S, Relation.ReflTransGen (G.induce S).Adj ⟨a, ha⟩ y →
      Relation.ReflTransGen (SStep G S) a y.1 := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact ih.tail ⟨Subtype.prop _, Subtype.prop _, hst⟩
  exact key ⟨b, hb⟩ hr

end HexOneTwo
