module

public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The minimal deterministic automaton is unique up to renaming its states

A deterministic finite automaton (`DFA α σ`, letters `α`, states `σ`) reads a word letter by
letter from its start state and accepts it when it stops in an accepting state. The **future
language** of a state `s` (`DFA.acceptsFrom M s`) is the set of words accepted when reading
starts at `s`.

* `DFA.IsAccessible M`: every state is reached from the start state by some word.
* `DFA.IsReduced M`: distinct states have distinct future languages.
* `DFA.IsMinimal M`: `M` has finitely many states and no automaton for the same language has
  fewer.

The results:

* `DFA.exists_reindex_eq_toDFA`: an accessible reduced automaton for `L` is the automaton of
  left quotients of `L` (Mathlib's `Language.toDFA`) after a renaming of its states. No
  finiteness is needed.
* `DFA.exists_reindex_eq_of_accepts_eq`: two accessible reduced automata for the same language
  are the same automaton up to a renaming of states: an equivalence of states that carries start
  state, transitions and accepting states (`DFA.reindex`).
* `DFA.card_range_leftQuotient_le`: an automaton with finitely many states for `L` has at least
  as many states as `L` has left quotients.
* `DFA.isMinimal_iff`: a finite automaton is minimal exactly when it is accessible and reduced;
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
`Language.toDFA`, `Language.leftQuotient_accepts_apply`) and `DFA.reindex`.
-/

@[expose] public section

universe u v w

namespace DFA

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- Every state is reached from the start state by some word. -/
def IsAccessible (M : DFA α σ) : Prop :=
  Function.Surjective M.eval

/-- Distinct states have distinct future languages. -/
def IsReduced (M : DFA α σ) : Prop :=
  Function.Injective M.acceptsFrom

/-- The future language of the state reached by `x` from `s` is the left quotient by `x` of the
future language of `s`. -/
theorem acceptsFrom_evalFrom (M : DFA α σ) (s : σ) (x : List α) :
    M.acceptsFrom (M.evalFrom s x) = (M.acceptsFrom s).leftQuotient x := by
  ext y
  simp [mem_acceptsFrom, evalFrom_of_append]

theorem nil_mem_acceptsFrom (M : DFA α σ) (s : σ) : [] ∈ M.acceptsFrom s ↔ s ∈ M.accept :=
  Iff.rfl

theorem reindex_trans {σ' : Type*} (M : DFA α σ) (g : σ ≃ τ) (h : τ ≃ σ') :
    reindex (g.trans h) M = reindex h (reindex g M) :=
  rfl

/-- The renaming of states of an accessible automaton onto the left quotients of its language:
a state goes to its future language. It is a bijection when the automaton is also reduced. -/
def toLeftQuotient (M : DFA α σ) (hA : M.IsAccessible) (s : σ) :
    Set.range M.accepts.leftQuotient :=
  ⟨M.acceptsFrom s, by
    obtain ⟨x, rfl⟩ := hA s
    exact ⟨x, Language.leftQuotient_accepts_apply M x⟩⟩

theorem toLeftQuotient_bijective (M : DFA α σ) (hA : M.IsAccessible) (hR : M.IsReduced) :
    Function.Bijective (M.toLeftQuotient hA) := by
  refine ⟨fun s t h ↦ hR (congrArg Subtype.val h), ?_⟩
  rintro ⟨_, x, rfl⟩
  exact ⟨M.eval x, Subtype.ext (Language.leftQuotient_accepts_apply M x).symm⟩

/-- An accessible reduced automaton is the automaton of left quotients of its language after a
renaming of states (Hopcroft–Ullman 1979, Theorem 3.10, p. 67). No finiteness is assumed. -/
theorem exists_reindex_eq_toDFA (M : DFA α σ) (hA : M.IsAccessible) (hR : M.IsReduced) :
    ∃ e : σ ≃ Set.range M.accepts.leftQuotient, reindex e M = M.accepts.toDFA := by
  set e := Equiv.ofBijective _ (M.toLeftQuotient_bijective hA hR)
  have he : ∀ s, (e s).val = M.acceptsFrom s := fun _ ↦ rfl
  refine ⟨e, ?_⟩
  have hstep : (reindex e M).step = M.accepts.toDFA.step := by
    funext t a
    obtain ⟨s, rfl⟩ := e.surjective t
    apply Subtype.ext
    rw [reindex_apply_step, Equiv.symm_apply_apply, Language.step_toDFA, he, he,
      ← evalFrom_singleton, acceptsFrom_evalFrom]
  have hstart : (reindex e M).start = M.accepts.toDFA.start :=
    Subtype.ext (by rw [reindex_apply_start, Language.start_toDFA, he]; rfl)
  have haccept : (reindex e M).accept = M.accepts.toDFA.accept := by
    ext t
    obtain ⟨s, rfl⟩ := e.surjective t
    rw [reindex_apply_accept, Set.mem_preimage, Equiv.symm_apply_apply,
      Language.mem_accept_toDFA, he, nil_mem_acceptsFrom]
  cases h : reindex e M
  cases h' : M.accepts.toDFA
  rw [h, h'] at hstep hstart haccept
  simp_all

/-- `exists_reindex_eq_toDFA` for a language named in advance. -/
theorem exists_reindex_eq_toDFA_of_accepts_eq {L : Language α} (M : DFA α σ)
    (hA : M.IsAccessible) (hR : M.IsReduced) (hL : M.accepts = L) :
    ∃ e : σ ≃ Set.range L.leftQuotient, reindex e M = L.toDFA := by
  subst hL
  exact M.exists_reindex_eq_toDFA hA hR

/-- Two accessible reduced automata for the same language are the same automaton up to a
renaming of states: some bijection of states carries start state, transitions and accepting
states of one onto the other (Hopcroft–Ullman 1979, Theorem 3.10, p. 67). No finiteness is
assumed. -/
theorem exists_reindex_eq_of_accepts_eq {M : DFA α σ} {N : DFA α τ} (hMA : M.IsAccessible)
    (hMR : M.IsReduced) (hNA : N.IsAccessible) (hNR : N.IsReduced)
    (h : M.accepts = N.accepts) : ∃ e : σ ≃ τ, reindex e M = N := by
  obtain ⟨e₁, h₁⟩ := M.exists_reindex_eq_toDFA_of_accepts_eq hMA hMR h
  obtain ⟨e₂, h₂⟩ := N.exists_reindex_eq_toDFA hNA hNR
  refine ⟨e₁.trans e₂.symm, ?_⟩
  rw [reindex_trans, h₁, ← h₂, ← symm_reindex, Equiv.symm_apply_apply]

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

/-- A finite automaton with as many states as its language has left quotients is accessible and
reduced. -/
theorem isAccessible_isReduced_of_card_eq [Finite σ] (M : DFA α σ)
    (h : Nat.card σ = Nat.card (Set.range M.accepts.leftQuotient)) :
    M.IsAccessible ∧ M.IsReduced := by
  rw [Nat.card_coe_set_eq, range_leftQuotient_accepts, ← Set.ncard_univ] at h
  have h₁ : (Set.range M.eval).ncard ≤ (Set.univ : Set σ).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  have h₂ := Set.ncard_image_le (f := M.acceptsFrom) (s := Set.range M.eval)
  have hrange : Set.range M.eval = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by omega)
  refine ⟨Set.range_eq_univ.mp hrange, ?_⟩
  rw [hrange] at h
  exact Set.injOn_univ.mp ((Set.ncard_image_iff).mp h.symm)

/-- An accessible reduced automaton has as many states as its language has left quotients. -/
theorem card_eq_of_isAccessible_of_isReduced (M : DFA α σ) (hA : M.IsAccessible)
    (hR : M.IsReduced) : Nat.card σ = Nat.card (Set.range M.accepts.leftQuotient) :=
  Nat.card_congr (Equiv.ofBijective _ (M.toLeftQuotient_bijective hA hR))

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

/-- A finite automaton is minimal exactly when it is accessible and reduced. -/
theorem isMinimal_iff [Finite σ] (M : DFA α σ) :
    M.IsMinimal ↔ M.IsAccessible ∧ M.IsReduced := by
  refine ⟨fun hM ↦ M.isAccessible_isReduced_of_card_eq hM.card_eq,
    fun ⟨hA, hR⟩ n N h ↦ ?_⟩
  rw [M.card_eq_of_isAccessible_of_isReduced hA hR, ← h]
  exact N.card_range_leftQuotient_le.trans_eq (Nat.card_fin n)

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

/-- In the automaton of left quotients, reading `x` from the quotient `s` leads to the left
quotient of `s` by `x`. -/
theorem val_evalFrom_toDFA (s : Set.range L.leftQuotient) (x : List α) :
    (L.toDFA.evalFrom s x).val = s.val.leftQuotient x := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih =>
    rw [DFA.evalFrom_cons, ih, step_toDFA, ← leftQuotient_append]
    rfl

/-- In the automaton of left quotients, the future language of a state is the state itself. -/
theorem acceptsFrom_toDFA (s : Set.range L.leftQuotient) : L.toDFA.acceptsFrom s = s.val := by
  ext y
  rw [DFA.mem_acceptsFrom, mem_accept_toDFA, val_evalFrom_toDFA, mem_leftQuotient,
    List.append_nil]

theorem isAccessible_toDFA : L.toDFA.IsAccessible := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, Subtype.ext (val_evalFrom_toDFA _ x)⟩

theorem isReduced_toDFA : L.toDFA.IsReduced := fun s t h ↦
  Subtype.ext (by rwa [acceptsFrom_toDFA, acceptsFrom_toDFA] at h)

/-- The automaton of left quotients of a regular language is minimal. -/
theorem isMinimal_toDFA [Finite (Set.range L.leftQuotient)] : L.toDFA.IsMinimal :=
  (DFA.isMinimal_iff _).mpr ⟨isAccessible_toDFA, isReduced_toDFA⟩

/-- Every regular language is accepted by a minimal automaton. -/
theorem exists_isMinimal (h : L.IsRegular) :
    ∃ (σ : Type u) (_ : Finite σ) (M : DFA α σ), M.accepts = L ∧ M.IsMinimal :=
  have := h.finite_range_leftQuotient.to_subtype
  ⟨_, inferInstance, L.toDFA, accepts_toDFA L, isMinimal_toDFA⟩

end Language
