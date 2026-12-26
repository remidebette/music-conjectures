module

public import MusicConjectures.Chords.BCIWeb
public import MusicConjectures.Chords.BCICyclicStep
public import CFSG.Permutation.BurnsideSchur.Main
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet

/-!
# Primitive groups with a full cycle, and difference sets

* `two_pretransitive_of_isFullCycle`: a primitive group of permutations of `N` points, `N` not
  prime, that holds a full cycle is 2-transitive. This is the Burnside–Schur theorem (H. Wielandt,
  *Finite Permutation Groups*, Academic Press, 1964, Theorem 25.3, p. 65), used as formalised by
  Axiom Math (`CFSG.burnside_schur`, copied unchanged into `CFSG/`).
* `exists_isDifferenceSet`: if the symmetries of the web of a chord `A` move any two distinct notes
  to any two distinct notes, then `A` is a **difference set**: every nonzero interval occurs the
  same number of times as a difference of two of its notes. Indeed that number, for the interval
  from `x` to `y`, is the number of blocks through `x` and `y`. The notion is PaperLib's
  `Finset.IsDifferenceSet` (AI-written and agent-reviewed).

Together they are the primitive case of the proof of P. P. Pálfy ("Isomorphism problem for
relational structures with a cyclic automorphism", European J. Combin. 8 (1987), 35–43, p. 37), seen
through the web of a chord. The 2-transitive groups of difference sets are listed by W. M. Kantor
("Classification of 2-transitive symmetric designs", Graphs Combin. 1 (1985), 165–166), a list that
rests on the classification of finite simple groups; it is not used here.
-/

@[expose] public section

namespace OrbitCover

open Finset

/-- **A primitive group with a full cycle of `N` points, `N` not prime, is 2-transitive.** -/
theorem Squarefree.two_pretransitive_of_isFullCycle {X : Type*} [Finite X] [Nonempty X] {N : ℕ}
    {H : Subgroup (Equiv.Perm X)} [MulAction.IsPreprimitive H X] {c : Equiv.Perm X}
    (h : IsFullCycle N c) (hc : c ∈ H) (h1 : 1 < N) (hN : ¬ N.Prime) :
    MulAction.IsMultiplyPretransitive H X 2 := by
  have : MulAction.IsPretransitive (Subgroup.zpowers c) X := ⟨fun x y => by
    obtain ⟨k, hk⟩ := h.trans x y
    exact ⟨⟨c ^ k, k, rfl⟩, hk⟩⟩
  have hst : ∀ x : X, MulAction.stabilizer (Subgroup.zpowers c) x = ⊥ := by
    refine fun x => (Subgroup.eq_bot_iff_forall _).2 ?_
    rintro ⟨_, k, rfl⟩ hk
    obtain ⟨m, rfl⟩ := (zpow_apply_eq_iff h.free x k).1 hk
    exact Subtype.ext (Equiv.ext fun y => (zpow_apply_eq_iff h.free y _).2 ⟨m, rfl⟩)
  rcases CFSG.burnside_schur H (Subgroup.zpowers c) (by rw [h.card_eq]; exact h1)
    (Subgroup.zpowers_le.2 hc) hst with h2 | ⟨p, hp, hp', -⟩
  · exact h2
  · exact absurd (hp'.symm.trans h.card_eq ▸ hp) hN

/-- **A chord whose web has a 2-transitive group on the notes is a difference set.** -/
theorem exists_isDifferenceSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {K : Subgroup (Equiv.Perm G)}
    (hK : K ≤ (webGroup (A : Set G)).map (MonoidHom.fst _ _))
    (h2 : MulAction.IsMultiplyPretransitive K G 2) :
    ∃ l, A.IsDifferenceSet (Fintype.card G) A.card l := by
  rw [MulAction.is_two_pretransitive_iff] at h2
  let f : G → G → ℕ := fun x y => #{z | z - x ∈ A ∧ z - y ∈ A}
  have hf : ∀ g ∈ K, ∀ x y, f x y = f (g x) (g y) := by
    intro g hg x y
    obtain ⟨w, hw, rfl⟩ := hK hg
    refine card_equiv w.2 fun z => ?_
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr (hw x z) (hw y z)
  have hd : ∀ d, #{p ∈ A ×ˢ A | p.1 - p.2 = d} = f 0 d := fun d => by
    refine (card_bij (fun z _ => (z, z - d)) (fun z hz => ?_)
      (fun z _ z' _ h => congrArg Prod.fst h) fun p hp => ?_).symm
    · simpa using hz
    · simp only [mem_filter, mem_product] at hp
      obtain ⟨hp, rfl⟩ := hp
      exact ⟨p.1, by simpa using hp, by simp⟩
  by_cases hn : ∃ d₀ : G, d₀ ≠ 0
  · obtain ⟨d₀, hd₀⟩ := hn
    refine ⟨f 0 d₀, rfl, rfl, fun d h => ?_⟩
    obtain ⟨g, hg0, hgd⟩ := h2 (a := 0) (b := d) (c := 0) (d := d₀) h.symm hd₀.symm
    rw [hd, hf g g.2 0 d]
    exact congrArg₂ f hg0 hgd
  · exact ⟨0, rfl, rfl, fun d h => absurd ⟨d, h⟩ hn⟩

end OrbitCover
