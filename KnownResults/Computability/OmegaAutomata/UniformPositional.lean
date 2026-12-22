module

public import KnownResults.Computability.OmegaAutomata.Defs
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.Order

/-!
# One positional strategy for all winning vertices

**`OmegaAutomata.Arena.exists_uniform_winsFrom_of_shift_invariant`** (target 1.1 of the Tau Ceti
roadmap 3371, `notes/known/roadmap-3371/`). Let `W` be a winning condition on plays that does not
change when the first vertex of a play is dropped (a *prefix-independent* condition, such as a
parity condition). If from each vertex of a set some positional strategy of player `i` wins `W`,
one positional strategy wins from all of them at once, on any arena, finite or not.

The proof is the one the roadmap plans (well-order the vertices; at each vertex follow the
strategy of the least vertex whose strategy wins from there); written here in our words. Along a
play that follows it, the strategy in use can only move down in the well-order, since a strategy
winning from a vertex still wins after one of its moves; so it is eventually fixed, the rest of
the play follows one winning strategy, and dropping the beginning does not change `W`.

## Source

S. Le Roux, *Memoryless determinacy of infinite parity games: another simple proof*,
https://arxiv.org/abs/1803.00655, Lemma 1 (as the roadmap cites it). The statement is the
roadmap's (Brett Koonce, Apache-2.0); the proof is ours.
-/

@[expose] public section

namespace OmegaAutomata

namespace Arena

universe u

variable {V : Type u} (G : Arena V)

/-- A condition unchanged by dropping the first vertex is unchanged by dropping any beginning. -/
theorem mem_shift_iff {W : Set (ℕ → V)} (hW : ∀ π : ℕ → V, (fun n ↦ π (n + 1)) ∈ W ↔ π ∈ W)
    (π : ℕ → V) (N : ℕ) : (fun n => π (n + N)) ∈ W ↔ π ∈ W := by
  induction N with
  | zero => simp
  | succ N ih =>
    have : (fun n => π (n + (N + 1))) = fun n => (fun m => π (m + N)) (n + 1) := by
      funext n; congr 1; omega
    rw [this, hW (fun m => π (m + N)), ih]

/-- A positional strategy that wins a prefix-independent condition from `w` still wins after any
move from `w` that it allows. -/
theorem winsFrom_of_move {W : Set (ℕ → V)} (hW : ∀ π : ℕ → V, (fun n ↦ π (n + 1)) ∈ W ↔ π ∈ W)
    {i : Fin 2} {τ : V → V} {w w' : V} (h : G.WinsFrom W i τ w) (hm : G.Move w w')
    (hτ : G.owner w = i → w' = τ w) : G.WinsFrom W i τ w' := by
  refine ⟨h.1, fun π' hπ' h0 hc => ?_⟩
  let π : ℕ → V := fun n => Nat.casesOn n w fun k => π' k
  have hplay : G.IsPlay π := by
    intro n
    cases n with
    | zero => simpa [π, h0] using hm
    | succ k => exact hπ' k
  have hcons : ∀ n, G.owner (π n) = i → π (n + 1) = τ (π n) := by
    intro n
    cases n with
    | zero => intro ho; simpa [π, h0] using hτ ho
    | succ k => exact hc k
  have := h.2 π hplay rfl hcons
  rw [← hW] at this
  exact this

/-- **Target 1.1 of roadmap 3371.** For a condition `W` unchanged by dropping the first vertex of
a play, player `i` has one positional strategy that wins `W` from every vertex from which some
positional strategy of `i` wins `W`. -/
theorem exists_uniform_winsFrom_of_shift_invariant (W : Set (ℕ → V))
    (hW : ∀ π : ℕ → V, (fun n ↦ π (n + 1)) ∈ W ↔ π ∈ W) (i : Fin 2) :
    ∃ σ : V → V, ∀ v, (∃ τ : V → V, G.WinsFrom W i τ v) → G.WinsFrom W i σ v := by
  classical
  let r : V → V → Prop := WellOrderingRel
  have wf : WellFounded r := WellOrderingRel.isWellOrder.wf
  -- a winning strategy for each vertex that has one
  let T : V → V → V := fun u =>
    if h : ∃ τ : V → V, G.WinsFrom W i τ u then h.choose else id
  have hT : ∀ u, (∃ τ : V → V, G.WinsFrom W i τ u) → G.WinsFrom W i (T u) u := fun u h => by
    simp only [T, h, ↓reduceDIte]; exact h.choose_spec
  -- the vertices whose strategy wins from `w`, and the least of them
  let S : V → Set V := fun w => {u | G.WinsFrom W i (T u) w}
  have hS : ∀ w, (∃ τ : V → V, G.WinsFrom W i τ w) → (S w).Nonempty := fun w h => ⟨w, hT w h⟩
  let μ : V → V := fun w =>
    if h : (S w).Nonempty then wf.min (S w) h else w
  have hμ : ∀ w (h : (S w).Nonempty), μ w = wf.min (S w) h := fun w h => by simp only [μ, h, ↓reduceDIte]
  let σ : V → V := fun w =>
    if (S w).Nonempty then T (μ w) w else (G.serial w).choose
  have hσS : ∀ w, (S w).Nonempty → σ w = T (μ w) w := fun w h => by simp only [σ, h, ↓reduceIte]
  have hμS : ∀ w (h : (S w).Nonempty), μ w ∈ S w := fun w h => by
    rw [hμ w h]; exact wf.min_mem _ h
  refine ⟨σ, fun v hv => ⟨fun u hu => ?_, fun π hπ h0 hc => ?_⟩⟩
  · by_cases h : (S u).Nonempty
    · rw [hσS u h]; exact (hμS u h).1 u hu
    · simp only [σ, h, ↓reduceIte]; exact (G.serial u).choose_spec
  -- along the play, the strategy in use wins from the next vertex
  have step : ∀ n, (S (π n)).Nonempty → μ (π n) ∈ S (π (n + 1)) := fun n h =>
    winsFrom_of_move G hW (hμS _ h) (hπ n) fun ho => by rw [hc n ho, hσS _ h]
  have hne : ∀ n, (S (π n)).Nonempty := by
    intro n
    induction n with
    | zero => rw [h0]; exact hS v hv
    | succ n ih => exact ⟨_, step n ih⟩
  have hdec : ∀ n, ¬ r (μ (π n)) (μ (π (n + 1))) := fun n => by
    rw [hμ _ (hne (n + 1))]; exact wf.not_lt_min _ (step n (hne n))
  -- the strategy in use is eventually fixed
  let a : ℕ → V := fun n => μ (π n)
  have hrange : (Set.range a).Nonempty := ⟨a 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := wf.min_mem (Set.range a) hrange
  set m := wf.min (Set.range a) hrange
  have hconst : ∀ k, a (N + k) = m := by
    intro k
    induction k with
    | zero => exact hN
    | succ k ih =>
      have h1 : ¬ r m (a (N + k + 1)) := ih ▸ hdec (N + k)
      have h2 : ¬ r (a (N + k + 1)) m := wf.not_lt_min _ (⟨N + k + 1, rfl⟩ : a (N + k + 1) ∈ Set.range a)
      rw [← add_assoc]
      exact WellOrderingRel.isWellOrder.trichotomous (a (N + k + 1)) m h2 h1
  -- the rest of the play follows the strategy of `m`, which wins from `π N`
  have hwin : G.WinsFrom W i (T m) (π N) := by
    have := hμS _ (hne N); rw [show μ (π N) = m from hN] at this; exact this
  have hsuf := hwin.2 (fun n => π (n + N)) (fun n => by
      simpa [add_right_comm] using hπ (n + N)) (by simp)
    (fun n ho => by
      have e := hc (n + N) ho
      rw [hσS _ (hne _)] at e
      have : μ (π (n + N)) = m := by rw [add_comm]; exact hconst n
      simpa [add_right_comm, this] using e)
  exact (mem_shift_iff hW π N).1 hsuf

end Arena

end OmegaAutomata
