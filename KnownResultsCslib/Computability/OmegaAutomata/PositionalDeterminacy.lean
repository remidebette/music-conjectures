module

public import KnownResults.Computability.OmegaAutomata.Defs
public import CslibFrontier.Computability.Automata.Omega.InfiniteParityGameDeterminacy

/-!
# Parity games are positionally determined, in the roadmap's terms

**`OmegaAutomata.Arena.exists_positional_determinacy`**: target 1.2 of the Tau Ceti roadmap 3371
(`notes/known/roadmap-3371/`), on every arena, finite or not, with priorities bounded by `d`.
There are positional strategies `σ₀` of player `0` and `σ₁` of player `1` such that from every
vertex one of them wins its player's parity condition.

The proof goes to cslib-frontier's
`Cslib.Automata.Omega.ParityGame.positional_determinacy_of_prio_le`
(`CslibFrontier/Computability/Automata/Omega/InfiniteParityGameDeterminacy.lean`), which
lets the largest priority seen infinitely often decide, as the roadmap does. Two things are
translated:
- its players are `Bool` (`true` is Even, our player `0`) and its plays are quantified through
  `ParityGame.playOf` against every legal opponent strategy with memory;
- ours quantify over every play that follows the strategy (`OmegaAutomata.Arena.WinsFrom`).

Every such play is the play of the strategy against the opponent that follows it
(`OmegaAutomata.Arena.follow`, `OmegaAutomata.Arena.playOf_follow`).

## Source

For infinite arenas the roadmap cites S. Le Roux, https://arxiv.org/abs/1803.00655, Theorem 3
p. 4.
E. Grädel, *Logic and Games*, lecture notes, RWTH Aachen, summer 2009,
https://www.logic.rwth-aachen.de/files/LS/LS-chapter5.pdf, Theorem 2.4 p. 22: positions may
be infinite and there are finitely many priorities. In Grädel a player who cannot move loses,
while here every vertex has a move. W. Zielonka, *Infinite games on finitely coloured graphs
with applications to automata on infinite trees*, Theoretical Computer Science 200 (1998),
https://doi.org/10.1016/S0304-3975(98)00009-7, for finite arenas. Grädel and Zielonka let the
*least* priority seen infinitely often decide, the roadmap the *largest*.
-/

@[expose] public section

open Filter Cslib.Automata.Omega

namespace OmegaAutomata

namespace Arena

universe u

variable {V : Type u}

/-- The cslib-frontier parity game of an arena with priorities `Ω`: player `0` is Even
(`true`). -/
def toParityGame (G : Arena V) (Ω : V → ℕ) : ParityGame V :=
  ⟨G.Move, G.serial, fun v => decide (G.owner v = 0), Ω⟩

theorem toParityGame_owner_eq_true_iff (G : Arena V) (Ω : V → ℕ) (v : V) :
    (G.toParityGame Ω).owner v = true ↔ G.owner v = 0 :=
  decide_eq_true_iff

theorem toParityGame_owner_eq_false_iff (G : Arena V) (Ω : V → ℕ) (v : V) :
    (G.toParityGame Ω).owner v = false ↔ G.owner v = 1 := by
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  simp only [toParityGame, decide_eq_false_iff_not]
  rcases h01 (G.owner v) with h | h <;> simp [h]

theorem evenWinsPlay_toParityGame_iff (G : Arena V) (Ω : V → ℕ) (π : ℕ → V) :
    (G.toParityGame Ω).EvenWinsPlay π ↔ ParityWins 0 fun n ↦ Ω (π n) := by
  simp [ParityGame.EvenWinsPlay, ParityWins, toParityGame, Nat.even_iff, frequently_atTop,
    eventually_atTop]

theorem oddWinsPlay_toParityGame_iff (G : Arena V) (Ω : V → ℕ) (π : ℕ → V) :
    (G.toParityGame Ω).OddWinsPlay π ↔ ParityWins 1 fun n ↦ Ω (π n) := by
  simp [ParityGame.OddWinsPlay, ParityWins, toParityGame, Nat.odd_iff, frequently_atTop,
    eventually_atTop]

/-- The strategy with memory that follows the play `π`: after a prefix of length `k`, it moves to
`π k` when that is a move, and to some move otherwise. -/
noncomputable def follow (G : Arena V) (π : ℕ → V) : HistStrategy V := fun h =>
  open Classical in
  if G.Move (h.val.getLast h.property) (π h.val.length) then π h.val.length
  else Classical.choose (G.serial (h.val.getLast h.property))

theorem isLegalHist_follow (G : Arena V) (Ω : V → ℕ) (π : ℕ → V) (b : Bool) :
    (G.toParityGame Ω).IsLegalHist b (G.follow π) := by
  intro h _
  show G.Move _ (G.follow π h)
  unfold follow
  split_ifs with hm
  · exact hm
  · exact Classical.choose_spec (G.serial _)

theorem getLast_map_range (π : ℕ → V) (k : ℕ) (hne) :
    ((List.range (k + 1)).map π).getLast hne = π k := by
  simp [List.range_succ]

/-- The play of two strategies is `π` when each step of `π` is the move of the player whose turn
it is, after the prefix of `π` read so far. -/
theorem playOf_eq (Γ : ParityGame V) (σ τ : HistStrategy V) (π : ℕ → V)
    (hstep : ∀ k (h : {l : List V // l ≠ []}), h.val = (List.range (k + 1)).map π →
      (if Γ.owner (π k) = true then σ h else τ h) = π (k + 1)) :
    Γ.playOf σ τ (π 0) = π := by
  have hpre : ∀ k, (Γ.playPrefix σ τ (π 0) k).val = (List.range (k + 1)).map π := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hl : (Γ.playPrefix σ τ (π 0) k).val.getLast (Γ.playPrefix σ τ (π 0) k).property = π k :=
        by simp only [ih, getLast_map_range]
      show (Γ.playPrefix σ τ (π 0) k).val ++ [_] = _
      rw [hl, hstep k _ ih, ih]
      simp [List.range_succ]
  funext k
  simp only [ParityGame.playOf, hpre, getLast_map_range]

/-- A play that follows a positional strategy of player `0` is its play against the opponent that
follows the play. -/
theorem playOf_follow_zero (G : Arena V) (Ω : V → ℕ) (σ : V → V) (π : ℕ → V) (hπ : G.IsPlay π)
    (hc : ∀ n, G.owner (π n) = 0 → π (n + 1) = σ (π n)) :
    (G.toParityGame Ω).playOf (PosStrategy.toHist σ) (G.follow π) (π 0) = π := by
  refine playOf_eq _ _ _ π fun k h hh => ?_
  have hl : h.val.getLast h.property = π k := by simp only [hh, getLast_map_range]
  have hk : h.val.length = k + 1 := by simp [hh]
  split_ifs with ho
  · rw [hc k ((toParityGame_owner_eq_true_iff G Ω _).1 ho)]
    show σ (h.val.getLast h.property) = _
    rw [hl]
  · unfold follow
    rw [hk]
    split_ifs with hm
    · rfl
    · exact absurd (by rw [hl]; exact hπ k) hm

/-- A play that follows a positional strategy of player `1` is its play against the opponent that
follows the play. -/
theorem playOf_follow_one (G : Arena V) (Ω : V → ℕ) (σ : V → V) (π : ℕ → V) (hπ : G.IsPlay π)
    (hc : ∀ n, G.owner (π n) = 1 → π (n + 1) = σ (π n)) :
    (G.toParityGame Ω).playOf (G.follow π) (PosStrategy.toHist σ) (π 0) = π := by
  refine playOf_eq _ _ _ π fun k h hh => ?_
  have hl : h.val.getLast h.property = π k := by simp only [hh, getLast_map_range]
  have hk : h.val.length = k + 1 := by simp [hh]
  split_ifs with ho
  · unfold follow
    rw [hk]
    split_ifs with hm
    · rfl
    · exact absurd (by rw [hl]; exact hπ k) hm
  · rw [hc k ((toParityGame_owner_eq_false_iff G Ω _).1 (by simpa using ho))]
    show σ (h.val.getLast h.property) = _
    rw [hl]

/-- **Target 1.2 of roadmap 3371.** On any arena with priorities at most `d`, there are positional
strategies `σ₀` of player `0` and `σ₁` of player `1` such that from every vertex one of them wins
its player's parity condition. -/
theorem exists_positional_determinacy (G : Arena V) (Ω : V → ℕ) (d : ℕ) (hΩ : ∀ v, Ω v ≤ d) :
    ∃ σ₀ σ₁ : V → V, ∀ v,
      G.WinsFrom {π | ParityWins 0 fun n ↦ Ω (π n)} 0 σ₀ v ∨
        G.WinsFrom {π | ParityWins 1 fun n ↦ Ω (π n)} 1 σ₁ v := by
  obtain ⟨-, hcov, ⟨σE, hσE⟩, ⟨τO, hτO⟩⟩ :=
    ParityGame.positional_determinacy_of_prio_le (G.toParityGame Ω) hΩ
  refine ⟨σE, τO, fun v => ?_⟩
  have hv : v ∈ (G.toParityGame Ω).winEven ∪ (G.toParityGame Ω).winOdd := hcov ▸ Set.mem_univ v
  rcases hv with h | h
  · obtain ⟨hleg, hwin⟩ := hσE v h
    refine Or.inl ⟨fun u hu => hleg u ((toParityGame_owner_eq_true_iff G Ω u).2 hu),
      fun π hπ h0 hc => ?_⟩
    have := hwin _ (G.isLegalHist_follow Ω π false)
    rw [← h0, G.playOf_follow_zero Ω σE π hπ hc] at this
    exact (G.evenWinsPlay_toParityGame_iff Ω π).1 this
  · obtain ⟨hleg, hwin⟩ := hτO v h
    refine Or.inr ⟨fun u hu => hleg u ((toParityGame_owner_eq_false_iff G Ω u).2 hu),
      fun π hπ h0 hc => ?_⟩
    have := hwin _ (G.isLegalHist_follow Ω π true)
    rw [← h0, G.playOf_follow_one Ω τO π hπ hc] at this
    exact (G.oddWinsPlay_toParityGame_iff Ω π).1 this

end Arena

end OmegaAutomata
