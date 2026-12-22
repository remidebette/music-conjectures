module

public import KnownResults.Computability.OmegaAutomata.Defs
public import PaperLib.Computability.Automata.ParityGame.Determinacy

/-!
# Finite parity games are positionally determined, in the roadmap's terms

**`OmegaAutomata.Arena.exists_positional_determinacy_of_finite`**: target 1.2 of the Tau Ceti
roadmap 3371 (`notes/known/roadmap-3371/`) on a finite arena. There are positional strategies
`σ₀` of player `0` and `σ₁` of player `1` such that from every vertex one of them wins its
player's parity condition. The roadmap asks it on every arena, finite or not; that case is still
open here.

The proof goes to PaperLib's Zielonka theorem `ParityGame.isPositionallyDetermined_of_finite`
(`PaperLib/Computability/Automata/ParityGame/Determinacy.lean`; PaperLib is AI-written and only
agent-reviewed). PaperLib's games are won by the parity of the *smallest* priority seen
infinitely often, the roadmap's by the *largest*: the priority `Ω v ≤ d` becomes
`2 (d + 1) - Ω v`, which keeps its parity and reverses the order
(`OmegaAutomata.Arena.toParityGame`, `OmegaAutomata.Arena.eveWinsPlay_toParityGame_iff`).

## Source

W. Zielonka, *Infinite games on finitely coloured graphs with applications to automata on infinite
trees*, Theoretical Computer Science 200 (1998), https://doi.org/10.1016/S0304-3975(98)00009-7
(positional determinacy of parity games, by the recursive algorithm PaperLib follows, after
M. Cadilhac and G. A. Pérez, https://arxiv.org/abs/2204.06079). E. Grädel, *Logic and Games*, lecture notes, RWTH Aachen, summer 2009,
https://www.logic.rwth-aachen.de/files/LS/LS-chapter5.pdf,
Theorem 2.4 p. 22 (positions may be infinite, finitely many priorities; there a player who
cannot move loses, while here every vertex has a move). Zielonka and Grädel let the *least*
priority seen infinitely often decide, the roadmap the *largest*. For infinite arenas the roadmap
cites S. Le Roux, https://arxiv.org/abs/1803.00655, Theorem 3 p. 4.
-/

@[expose] public section

open Filter

namespace OmegaAutomata

namespace Arena

universe u

variable {V : Type u}

/-- The PaperLib parity game of an arena: player `0` is Eve, the moves are the successors, and
the priority `Ω v ≤ d` becomes `2 (d + 1) - Ω v`, so that the smallest priority seen infinitely
often there is the largest here. -/
def toParityGame (G : Arena V) (Ω : V → ℕ) (d : ℕ) : ParityGame V :=
  ⟨⟨fun v => if G.owner v = 0 then .eve else .adam, fun v => {w | G.Move v w}⟩,
    fun v => 2 * (d + 1) - Ω v⟩

theorem toParityGame_priority (G : Arena V) (Ω : V → ℕ) (d : ℕ) (v : V) :
    (G.toParityGame Ω d).priority v = 2 * (d + 1) - Ω v := rfl

theorem owner_eq_zero_iff (G : Arena V) (Ω : V → ℕ) (d : ℕ) (v : V) :
    G.owner v = 0 ↔ (G.toParityGame Ω d).owner v = .eve := by
  simp only [toParityGame, TurnArena.mk_owner]
  split_ifs with h <;> simp [h]

theorem owner_eq_one_iff (G : Arena V) (Ω : V → ℕ) (d : ℕ) (v : V) :
    G.owner v = 1 ↔ (G.toParityGame Ω d).owner v = .adam := by
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  simp only [toParityGame, TurnArena.mk_owner]
  rcases h01 (G.owner v) with h | h <;> simp [h]

theorem isPlay_toParityGame_iff (G : Arena V) (Ω : V → ℕ) (d : ℕ) (π : ℕ → V) :
    (G.toParityGame Ω d).IsPlay π ↔ G.IsPlay π := Iff.rfl

/-- On a finite arena with priorities at most `d`, the largest priority seen infinitely often has
the parity of player `i` exactly when the smallest priority of the PaperLib game does. -/
theorem parityWins_iff_minInfPriority [Finite V] (G : Arena V) {Ω : V → ℕ} {d : ℕ}
    (hΩ : ∀ v, Ω v ≤ d) (π : ℕ → V) (i : Fin 2) :
    ParityWins i (fun n => Ω (π n)) ↔
      (2 * (d + 1) - (G.toParityGame Ω d).minInfPriority π) % 2 = i.val := by
  have hfin : (Set.range (G.toParityGame Ω d).priority).Finite := Set.finite_range _
  apply parityWins_iff_of_frequently_of_eventually
  · have hm := (G.toParityGame Ω d).minInfPriority_mem_infOftenPriorities hfin π
    rw [ParityGame.mem_infOftenPriorities_iff] at hm
    refine hm.mono fun n hn => ?_
    rw [toParityGame_priority] at hn
    have := hΩ (π n)
    omega
  · obtain ⟨N, hN⟩ := ParityGame.eventually_le_priority_of_minInfPriority
      (G := G.toParityGame Ω d) (play := π)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [toParityGame_priority] at h1
    have := hΩ (π n)
    omega

/-- Eve wins a play of the PaperLib game exactly when player `0` wins its parity condition. -/
theorem eveWinsPlay_toParityGame_iff [Finite V] (G : Arena V) {Ω : V → ℕ} {d : ℕ}
    (hΩ : ∀ v, Ω v ≤ d) (π : ℕ → V) :
    (G.toParityGame Ω d).EveWinsPlay π ↔ ParityWins 0 (fun n => Ω (π n)) := by
  have hfin : (Set.range (G.toParityGame Ω d).priority).Finite := Set.finite_range _
  have hm := (G.toParityGame Ω d).minInfPriority_mem_infOftenPriorities hfin π
  rw [ParityGame.mem_infOftenPriorities_iff] at hm
  obtain ⟨n, hn⟩ := hm.exists
  rw [toParityGame_priority] at hn
  rw [ParityGame.eveWinsPlay_iff, parityWins_iff_minInfPriority G hΩ, Nat.even_iff,
    and_iff_right (ParityGame.nonempty_infOftenPriorities hfin π)]
  simp only [Fin.val_zero]
  omega

/-- Adam wins a play of the PaperLib game exactly when player `1` wins its parity condition. -/
theorem not_eveWinsPlay_toParityGame_iff [Finite V] (G : Arena V) {Ω : V → ℕ} {d : ℕ}
    (hΩ : ∀ v, Ω v ≤ d) (π : ℕ → V) :
    ¬ (G.toParityGame Ω d).EveWinsPlay π ↔ ParityWins 1 (fun n => Ω (π n)) := by
  rw [eveWinsPlay_toParityGame_iff G hΩ, parityWins_iff_minInfPriority G hΩ,
    parityWins_iff_minInfPriority G hΩ]
  simp only [Fin.val_zero, Fin.val_one]
  omega

/-- **Target 1.2 of roadmap 3371, on a finite arena.** There are positional strategies `σ₀` of
player `0` and `σ₁` of player `1` such that from every vertex one of them wins its player's
parity condition. -/
theorem exists_positional_determinacy_of_finite [Finite V] (G : Arena V) (Ω : V → ℕ) (d : ℕ)
    (hΩ : ∀ v, Ω v ≤ d) :
    ∃ σ₀ σ₁ : V → V, ∀ v,
      G.WinsFrom {π | ParityWins 0 fun n ↦ Ω (π n)} 0 σ₀ v ∨
        G.WinsFrom {π | ParityWins 1 fun n ↦ Ω (π n)} 1 σ₁ v := by
  have hsink : (G.toParityGame Ω d).IsSinkFree := fun v => G.serial v
  obtain ⟨f, g, hf, hg, hfg⟩ := (G.toParityGame Ω d).isPositionallyDetermined_of_finite hsink
  refine ⟨f, g, fun v => (hfg v).imp (fun h => ?_) (fun h => ?_)⟩
  · refine ⟨fun u hu => hf u ((owner_eq_zero_iff G Ω d u).1 hu), fun π hπ h0 hc => ?_⟩
    exact (eveWinsPlay_toParityGame_iff G hΩ π).1
      (h.2 π h0 hπ fun n hn => hc n ((owner_eq_zero_iff G Ω d _).2 hn))
  · refine ⟨fun u hu => hg u ((owner_eq_one_iff G Ω d u).1 hu), fun π hπ h0 hc => ?_⟩
    exact (not_eveWinsPlay_toParityGame_iff G hΩ π).1
      (h.2 π h0 hπ fun n hn => hc n ((owner_eq_one_iff G Ω d _).2 hn))

end Arena

end OmegaAutomata
