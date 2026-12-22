module

public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The minimal deterministic automaton is unique up to renaming its states

A deterministic finite automaton (`DFA α σ`, letters `α`, states `σ`) reads a word letter by
letter from its start state and accepts it when it stops in an accepting state. The **future
language** of a state `s` (`DFA.acceptsFrom M s`) is the set of words accepted when reading
starts at `s`.

* `DFA.IsReachable M` (cslib-frontier): every state is reached from the start state by some word.
* `DFA.IsReduced M` (cslib-frontier): distinct states have distinct future languages.
* `DFA.IsMinimal M`: `M` has finitely many states and no automaton for the same language has
  fewer.

The results:

* `DFA.exists_reindex_eq_toDFA`: a reachable reduced automaton for `L` is the automaton of
  left quotients of `L` (Mathlib's `Language.toDFA`) after a renaming of its states. No
  finiteness is needed.
* `DFA.exists_reindex_eq_of_accepts_eq`: two reachable reduced automata for the same language
  are the same automaton up to a renaming of states: an equivalence of states that carries start
  state, transitions and accepting states (`DFA.reindex`).
* `DFA.card_range_leftQuotient_le`: an automaton with finitely many states for `L` has at least
  as many states as `L` has left quotients.
* `DFA.isMinimal_iff`: a finite automaton is minimal exactly when it is reachable and reduced;
  `DFA.IsMinimal.card_eq` gives its number of states, `Nat.card (Set.range L.leftQuotient)`;
  `Language.isMinimal_toDFA` and `Language.exists_isMinimal` give one for each regular language;
  `DFA.IsMinimal.exists_reindex_eq`: two minimal automata for one language are isomorphic.

Musically: if the letters are chord symbols and an automaton reads chord progressions, the
language is the set of progressions a harmonic model allows. The minimal automaton is a
canonical form for finite-state chord automata: two automata of one chord language with no
unreachable state and no two states of the same future are the same automaton up to the names
of their states, and each state can be named by the progressions that may still follow it.

**Sources.** J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and
Computation* (Addison-Wesley, 1979), Theorem 3.9 (the Myhill–Nerode theorem), p. 65, and
Theorem 3.10 (the minimum-state automaton of a regular set is unique up to renaming of states),
p. 67. The originals are A. Nerode, "Linear automaton transformations", Proc. AMS 9 (1958), and
J. Myhill, "Finite automata and the representation of events", WADD TR-57-624 (1957).
The Lean builds on Mathlib's `Mathlib/Computability/MyhillNerode.lean` (`Language.leftQuotient`,
`Language.toDFA`) and `DFA.reindex`, and on cslib-frontier's
`CslibFrontier/Foundations/Computability/MyhillNerodeMinimalDFAAndSyntacticMonoid.lean`
(AI-written): `DFA.IsReachable`, `DFA.IsReduced`, `DFA.Iso`, `DFA.existsUnique_iso_toDFA`,
`DFA.existsUnique_iso_of_accepts_eq`, `DFA.card_le_of_isReachable_isReduced`,
`Language.isReachable_toDFA` and `Language.isReduced_toDFA`. What is ours: the statements as a
renaming of states (`DFA.reindex`), the count of states by left quotients, and `DFA.IsMinimal`
with its characterisation.
-/

@[expose] public section

universe u v w

namespace DFA

variable {α : Type u} {σ : Type v} {τ : Type w}

private theorem eq_of_step_start_accept {M N : DFA α τ} (h₁ : M.step = N.step)
    (h₂ : M.start = N.start) (h₃ : M.accept = N.accept) : M = N := by
  cases M; cases N; cases h₁; cases h₂; cases h₃; rfl

/-- An isomorphism of automata is a renaming of states: `DFA.reindex` along its bijection gives
the other automaton. -/
theorem Iso.reindex_eq {M : DFA α σ} {N : DFA α τ} (e : Iso M N) : reindex e.toEquiv M = N := by
  refine eq_of_step_start_accept ?_ ?_ ?_
  · funext t a
    obtain ⟨s, rfl⟩ := e.toEquiv.surjective t
    rw [reindex_apply_step, Equiv.symm_apply_apply, e.map_step]
  · rw [reindex_apply_start, e.map_start]
  · ext t
    obtain ⟨s, rfl⟩ := e.toEquiv.surjective t
    rw [reindex_apply_accept, Set.mem_preimage, Equiv.symm_apply_apply, e.map_accept]

/-- A reachable reduced automaton is the automaton of left quotients of its language after a
renaming of states (Hopcroft–Ullman 1979, Theorem 3.10, p. 67). No finiteness is assumed. -/
theorem exists_reindex_eq_toDFA (M : DFA α σ) (hA : M.IsReachable) (hR : M.IsReduced) :
    ∃ e : σ ≃ Set.range M.accepts.leftQuotient, reindex e M = M.accepts.toDFA :=
  let ⟨e, _⟩ := (existsUnique_iso_toDFA hA hR rfl).exists
  ⟨e.toEquiv, e.reindex_eq⟩

/-- `exists_reindex_eq_toDFA` for a language named in advance. -/
theorem exists_reindex_eq_toDFA_of_accepts_eq {L : Language α} (M : DFA α σ)
    (hA : M.IsReachable) (hR : M.IsReduced) (hL : M.accepts = L) :
    ∃ e : σ ≃ Set.range L.leftQuotient, reindex e M = L.toDFA := by
  subst hL
  exact M.exists_reindex_eq_toDFA hA hR

/-- Two reachable reduced automata for the same language are the same automaton up to a
renaming of states: some bijection of states carries start state, transitions and accepting
states of one onto the other (Hopcroft–Ullman 1979, Theorem 3.10, p. 67). No finiteness is
assumed. -/
theorem exists_reindex_eq_of_accepts_eq {M : DFA α σ} {N : DFA α τ} (hMA : M.IsReachable)
    (hMR : M.IsReduced) (hNA : N.IsReachable) (hNR : N.IsReduced)
    (h : M.accepts = N.accepts) : ∃ e : σ ≃ τ, reindex e M = N :=
  let ⟨e, _⟩ := (existsUnique_iso_of_accepts_eq M N hMA hMR hNA hNR h).exists
  ⟨e.toEquiv, e.reindex_eq⟩

/-! ### Counting states -/

theorem range_leftQuotient_accepts (M : DFA α σ) :
    Set.range M.accepts.leftQuotient = M.acceptsFrom '' Set.range M.eval := by
  rw [Language.leftQuotient_accepts, Set.range_comp]

/-- An automaton with finitely many states has at least as many states as its language has left
quotients. -/
theorem card_range_leftQuotient_le [Finite σ] (M : DFA α σ) :
    Nat.card (Set.range M.accepts.leftQuotient) ≤ Nat.card σ := by
  rw [Nat.card_coe_set_eq, range_leftQuotient_accepts, ← Set.ncard_univ]
  exact (Set.ncard_image_le).trans (Set.ncard_le_ncard (Set.subset_univ _))

/-- A finite automaton with as many states as its language has left quotients is reachable and
reduced. -/
theorem isReachable_isReduced_of_card_eq [Finite σ] (M : DFA α σ)
    (h : Nat.card σ = Nat.card (Set.range M.accepts.leftQuotient)) :
    M.IsReachable ∧ M.IsReduced := by
  rw [Nat.card_coe_set_eq, range_leftQuotient_accepts, ← Set.ncard_univ] at h
  have h₁ : (Set.range M.eval).ncard ≤ (Set.univ : Set σ).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  have h₂ := Set.ncard_image_le (f := M.acceptsFrom) (s := Set.range M.eval)
  have hrange : Set.range M.eval = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by omega)
  refine ⟨Set.range_eq_univ.mp hrange, ?_⟩
  rw [hrange] at h
  exact Set.injOn_univ.mp ((Set.ncard_image_iff).mp h.symm)

/-! ### Minimal automata -/

/-- A finite automaton is minimal when every automaton on `Fin n` accepting the same language
has at least as many states. -/
def IsMinimal [Finite σ] (M : DFA α σ) : Prop :=
  ∀ (n : ℕ) (N : DFA α (Fin n)), N.accepts = M.accepts → Nat.card σ ≤ n

/-- A minimal automaton has at most as many states as any finite automaton, in any universe,
for the same language. -/
theorem IsMinimal.card_le [Finite σ] [Finite τ] {M : DFA α σ} (hM : M.IsMinimal) (N : DFA α τ)
    (h : N.accepts = M.accepts) : Nat.card σ ≤ Nat.card τ :=
  hM _ (reindex (Finite.equivFin τ) N) (by rw [accepts_reindex, h])

theorem finite_range_leftQuotient [Finite σ] (M : DFA α σ) :
    (Set.range M.accepts.leftQuotient).Finite := by
  rw [range_leftQuotient_accepts]
  exact (Set.finite_range M.acceptsFrom).subset (Set.image_subset_range _ _)

/-- A minimal automaton has exactly as many states as its language has left quotients. -/
theorem IsMinimal.card_eq [Finite σ] {M : DFA α σ} (hM : M.IsMinimal) :
    Nat.card σ = Nat.card (Set.range M.accepts.leftQuotient) := by
  have := M.finite_range_leftQuotient.to_subtype
  exact le_antisymm (hM.card_le _ (Language.accepts_toDFA _)) M.card_range_leftQuotient_le

/-- A finite automaton is minimal exactly when it is reachable and reduced. -/
theorem isMinimal_iff [Finite σ] (M : DFA α σ) :
    M.IsMinimal ↔ M.IsReachable ∧ M.IsReduced := by
  refine ⟨fun hM ↦ M.isReachable_isReduced_of_card_eq hM.card_eq,
    fun ⟨hA, hR⟩ n N h ↦ ?_⟩
  have := Fintype.ofFinite σ
  rw [Nat.card_eq_fintype_card, ← Fintype.card_fin n]
  exact card_le_of_isReachable_isReduced M N hA hR h.symm

/-- Uniqueness of the minimal automaton: two minimal automata for the same language are the same
automaton up to a renaming of states (Hopcroft–Ullman 1979, Theorem 3.10, p. 67). -/
theorem IsMinimal.exists_reindex_eq [Finite σ] [Finite τ] {M : DFA α σ} {N : DFA α τ}
    (hM : M.IsMinimal) (hN : N.IsMinimal) (h : M.accepts = N.accepts) :
    ∃ e : σ ≃ τ, reindex e M = N := by
  rw [isMinimal_iff] at hM hN
  exact exists_reindex_eq_of_accepts_eq hM.1 hM.2 hN.1 hN.2 h

end DFA

namespace Language

variable {α : Type u} {L : Language α}

/-- The automaton of left quotients of a regular language is minimal. -/
theorem isMinimal_toDFA [Finite (Set.range L.leftQuotient)] : L.toDFA.IsMinimal :=
  (DFA.isMinimal_iff _).mpr ⟨L.isReachable_toDFA, L.isReduced_toDFA⟩

/-- Every regular language is accepted by a minimal automaton. -/
theorem exists_isMinimal (h : L.IsRegular) :
    ∃ (σ : Type u) (_ : Finite σ) (M : DFA α σ), M.accepts = L ∧ M.IsMinimal :=
  have := h.finite_range_leftQuotient.to_subtype
  ⟨_, inferInstance, L.toDFA, accepts_toDFA L, isMinimal_toDFA⟩

end Language
