module

public import KnownResultsPaperLib.Computability.OmegaAutomata.PositionalDeterminacy
public import KnownResults.Computability.OmegaAutomata.UltimatelyPeriodic

/-!
# Games won with a finite memory, on finite arenas

**`OmegaAutomata.Arena.exists_determinacy_parityLanguage_of_finite`**: target 2.2 of the Tau Ceti
roadmap 3371 (`notes/known/roadmap-3371/`) on a finite arena with a finite automaton. If player `0`
wins the plays accepted by a deterministic parity automaton `A` reading vertices and player `1`
the others, then from every vertex one of them wins, using the states of `A` as memory. The
roadmap asks it on every arena; that case is still open here.

Both follow from `OmegaAutomata.Arena.exists_determinacy_memory`: for any finite memory `M`, start
`m₀` and update `upd`, and priorities `p v m` on vertices and memories, the parity game on the
product arena `V × M` is positionally determined (target 1.2 on finite arenas,
`OmegaAutomata.Arena.exists_positional_determinacy_of_finite`, from PaperLib), and a positional
strategy on the product is a strategy with memory on the arena.

## Source

The product construction is the one the roadmap plans; see T. Wilke, *ω-Automata*,
https://arxiv.org/abs/1609.03062, §4.5 p. 12 (as the roadmap cites it). The statement of 2.2 is
the roadmap's (Brett Koonce, Apache-2.0); the proof is ours.
-/

@[expose] public section

open Filter

namespace OmegaAutomata

namespace Arena

universe u v w

variable {V : Type u} {M : Type w}

/-- The memory reached after the first `n` vertices of a play. -/
def memRun (m₀ : M) (upd : M → V → M) (π : ℕ → V) : ℕ → M
  | 0 => m₀
  | n + 1 => upd (memRun m₀ upd π n) (π n)

theorem memRun_eq {m₀ : M} {upd : M → V → M} {π : ℕ → V} {μ : ℕ → M} (h0 : μ 0 = m₀)
    (hs : ∀ n, μ (n + 1) = upd (μ n) (π n)) (n : ℕ) : memRun m₀ upd π n = μ n := by
  induction n with
  | zero => exact h0.symm
  | succ n ih => rw [memRun, ih, hs]

/-- The product of an arena with a memory: a move goes along a move of the arena, and the memory
is updated by the vertex left. -/
def withMemory (G : Arena V) (upd : M → V → M) : Arena (V × M) where
  owner x := G.owner x.1
  Move x y := G.Move x.1 y.1 ∧ y.2 = upd x.2 x.1
  serial x := let ⟨w, hw⟩ := G.serial x.1; ⟨(w, upd x.2 x.1), hw, rfl⟩

/-- **Games with a finite memory are determined, on finite arenas.** For a finite memory `M` with
start `m₀` and update `upd`, and priorities `p v m`, one of the players wins from every vertex
with that memory, player `0` the plays whose priorities `p (π n) (μ n)` meet its parity condition
and player `1` the others. -/
theorem exists_determinacy_memory [Finite V] [Finite M] (G : Arena V) (m₀ : M)
    (upd : M → V → M) (p : V → M → ℕ) :
    ∃ nxt₀ nxt₁ : M → V → V, ∀ v,
      G.WinsFromWithMemory {π | ParityWins 0 fun n ↦ p (π n) (memRun m₀ upd π n)} 0 m₀ upd
          nxt₀ v ∨
        G.WinsFromWithMemory {π | ParityWins 0 fun n ↦ p (π n) (memRun m₀ upd π n)}ᶜ 1 m₀ upd
          nxt₁ v := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun x : V × M => p x.1 x.2).bddAbove
  have hΩ : ∀ x : V × M, p x.1 x.2 ≤ d := fun x => hd ⟨x, rfl⟩
  obtain ⟨σ₀, σ₁, hσ⟩ :=
    (G.withMemory upd).exists_positional_determinacy_of_finite (fun x => p x.1 x.2) d hΩ
  refine ⟨fun m u => (σ₀ (u, m)).1, fun m u => (σ₁ (u, m)).1, fun v => ?_⟩
  -- a play with memory is a play of the product that follows the product strategy
  have lift : ∀ (i : Fin 2) (σ : V × M → V × M) (π : ℕ → V) (μ : ℕ → M),
      (∀ x, G.owner x.1 = i → (G.withMemory upd).Move x (σ x)) → G.IsPlay π →
      (∀ n, μ (n + 1) = upd (μ n) (π n)) →
      (∀ n, G.owner (π n) = i → π (n + 1) = (σ (π n, μ n)).1) →
      (G.withMemory upd).IsPlay (fun n => (π n, μ n)) ∧
        ∀ n, (G.withMemory upd).owner (π n, μ n) = i →
          (π (n + 1), μ (n + 1)) = σ (π n, μ n) := by
    intro i σ π μ hleg hπ hμ hc
    refine ⟨fun n => ⟨hπ n, hμ n⟩, fun n hn => Prod.ext (hc n hn) ?_⟩
    rw [hμ, (hleg _ hn).2]
  rcases hσ (v, m₀) with h | h
  · refine Or.inl ⟨fun m u hu => (h.1 (u, m) hu).1, fun π μ hπ h0 hμ0 hμ hc => ?_⟩
    obtain ⟨hplay, hfol⟩ := lift 0 σ₀ π μ h.1 hπ hμ hc
    have := h.2 _ hplay (by simp [h0, hμ0]) hfol
    show ParityWins 0 fun n ↦ p (π n) (memRun m₀ upd π n)
    rw [funext (memRun_eq hμ0 hμ)]
    exact this
  · refine Or.inr ⟨fun m u hu => (h.1 (u, m) hu).1, fun π μ hπ h0 hμ0 hμ hc => ?_⟩
    obtain ⟨hplay, hfol⟩ := lift 1 σ₁ π μ h.1 hπ hμ hc
    have := h.2 _ hplay (by simp [h0, hμ0]) hfol
    have h1 : ParityWins 1 ((fun x : V × M => p x.1 x.2) ∘ fun n => (π n, μ n)) := this
    rw [parityWins_one_comp_iff_not] at h1
    show ¬ ParityWins 0 fun n ↦ p (π n) (memRun m₀ upd π n)
    rw [funext (memRun_eq hμ0 hμ)]
    exact h1

/-- **Target 2.2 of roadmap 3371, on a finite arena with a finite automaton.** If player `0` wins
the plays accepted by the automaton `A` (reading vertices) with priorities `Ω` bounded by `d`, and
player `1` wins the other plays, then from every vertex one of the players wins with the states of
`A` as memory, started at the initial state and updated by the transitions of `A`. -/
theorem exists_determinacy_parityLanguage_of_finite {σ : Type v} [Finite V] [Finite σ]
    (G : Arena V) (A : DFA V σ) (Ω : σ → ℕ) (d : ℕ) (_hΩ : ∀ q, Ω q ≤ d) :
    ∃ nxt₀ nxt₁ : σ → V → V, ∀ v,
      G.WinsFromWithMemory (DFA.parityLanguage A Ω) 0 A.start A.step nxt₀ v ∨
        G.WinsFromWithMemory (DFA.parityLanguage A Ω)ᶜ 1 A.start A.step nxt₁ v := by
  have hW : {π | ParityWins 0 fun n ↦ (fun _ q => Ω q : V → σ → ℕ) (π n)
      (memRun A.start A.step π n)} = DFA.parityLanguage A Ω := by
    ext π
    have : ∀ n, memRun A.start A.step π n = DFA.dfaRun A π n :=
      memRun_eq (DFA.dfaRun_zero A π) (DFA.dfaRun_succ A π)
    simp only [Set.mem_ofPred_eq, this]
    rfl
  obtain ⟨nxt₀, nxt₁, h⟩ := G.exists_determinacy_memory A.start A.step fun _ q => Ω q
  rw [hW] at h
  exact ⟨nxt₀, nxt₁, h⟩

end Arena

end OmegaAutomata
