module

public import KnownResults.Computability.OmegaAutomata.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Basic

/-!
# A positional strategy wins a parity game exactly when its cycles are good

**`OmegaAutomata.Arena.winsFrom_parity_iff`** (target 1.3 of the Tau Ceti roadmap 3371,
`notes/known/roadmap-3371/`). On a finite arena, a positional strategy `σ` of player `i` wins the
parity condition of `i` from `v` exactly when, on every play from `v` that follows `σ`, every
stretch from a vertex to a later visit of the same vertex has its largest priority of the parity
of `i`.

The proof follows the roadmap's plan, in our words. If a stretch from a vertex back to itself has
a bad largest priority, repeating that stretch forever after reaching it gives a play that
follows `σ` and sees exactly the priorities of the stretch infinitely often, so `σ` loses on it.
Conversely, on a finite arena the priorities seen infinitely often are those of the vertices seen
infinitely often; the largest of them, `p`, is reached at a vertex `q` visited infinitely often,
after the play has entered those vertices for good, and the stretch from one visit of `q` to the
next has largest priority `p`.

Every vertex of an `Arena` has a move (`Arena.serial`), so there are no dead ends to handle.

## Source

E. Grädel, *Logic and Games*, lecture notes, RWTH Aachen, summer 2009,
https://www.logic.rwth-aachen.de/files/LS/LS-chapter5.pdf, proof of Theorem 2.7, pp. 25–26 (with the strategy fixed, no losing cycle can be
reached, on a finite graph); there the *least* priority seen infinitely often decides, here the
*largest*, as in the roadmap. The statement is the roadmap's (Brett Koonce, Apache-2.0); the proof
is ours.
-/

@[expose] public section

open Filter

namespace OmegaAutomata

namespace Arena

universe u

variable {V : Type u}

private theorem succ_mod (m p : ℕ) (hp : 0 < p) :
    (m + 1) % p = if m % p + 1 = p then 0 else m % p + 1 := by
  rw [Nat.add_mod]
  rcases Nat.lt_or_ge 1 p with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := Nat.mod_lt m hp; omega)
  · have hp1 : p = 1 := by omega
    subst hp1
    simp [Nat.mod_one]

/-- Follow a play up to time `m`, then repeat its stretch from `m` to `n` forever. -/
def loopIndex (m n k : ℕ) : ℕ := if k < m then k else m + (k - m) % (n - m)

theorem loopIndex_lt {m n : ℕ} (h : m < n) (k : ℕ) : loopIndex m n k < n := by
  unfold loopIndex
  split_ifs
  · omega
  · have := Nat.mod_lt (k - m) (show 0 < n - m by omega); omega

theorem loopIndex_ge {m n : ℕ} {k : ℕ} (hk : m ≤ k) : m ≤ loopIndex m n k := by
  unfold loopIndex; split_ifs <;> omega

/-- The looped play is again a play: one step of it is one step of the original play. -/
theorem loop_step {π : ℕ → V} {m n : ℕ} (h : m < n) (he : π m = π n) (k : ℕ) :
    π (loopIndex m n (k + 1)) = π (loopIndex m n k + 1) := by
  have hd : 0 < n - m := by omega
  unfold loopIndex
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · rw [show k + 1 - m = 0 by omega, Nat.zero_mod, add_zero, show k + 1 = m by omega]
  · rw [show k + 1 - m = k - m + 1 by omega, succ_mod _ _ hd]
    split_ifs with h3
    · rw [add_zero, he, show m + (k - m) % (n - m) + 1 = n by omega]
    · rw [add_assoc]

/-- The looped play visits, at every time from `m` on, a vertex of the stretch, and every
vertex of the stretch infinitely often. -/
theorem exists_loopIndex_eq {m n : ℕ} (h : m < n) {j : ℕ} (hj : j ∈ Finset.Ico m n) (K : ℕ) :
    ∃ k ≥ K, loopIndex m n k = j := by
  rw [Finset.mem_Ico] at hj
  have hle : K + m ≤ (K + m) * (n - m) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨(K + m) * (n - m) + j, by omega, ?_⟩
  unfold loopIndex
  simp only [show ¬ (K + m) * (n - m) + j < m by omega, ↓reduceIte]
  have e : (K + m) * (n - m) + j - m = (j - m) + (K + m) * (n - m) := by omega
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Target 1.3 of roadmap 3371.** On a finite arena, a positional strategy `σ` of player `i`
that chooses moves wins the parity condition of `i` from `v` exactly when, on every play from `v`
that follows `σ`, every stretch from a vertex to a later visit of the same vertex has largest
priority of the parity of `i`. -/
theorem winsFrom_parity_iff [Finite V] (G : Arena V) (Ω : V → ℕ) (i : Fin 2)
    (σ : V → V) (hσ : ∀ u, G.owner u = i → G.Move u (σ u)) (v : V) :
    G.WinsFrom {π | ParityWins i fun n ↦ Ω (π n)} i σ v ↔
      ∀ π : ℕ → V, G.IsPlay π → π 0 = v →
        (∀ n, G.owner (π n) = i → π (n + 1) = σ (π n)) →
        ∀ m n, m < n → π m = π n → ((Finset.Ico m n).sup fun k ↦ Ω (π k)) % 2 = i.val := by
  constructor
  · rintro ⟨-, hw⟩ π hπ h0 hc m n hmn he
    set f := loopIndex m n
    have hstep := loop_step hmn he
    have hplay : G.IsPlay (fun k => π (f k)) := fun k => by
      show G.Move (π (f k)) (π (f (k + 1)))
      rw [hstep]; exact hπ _
    have hcons : ∀ k, G.owner (π (f k)) = i → π (f (k + 1)) = σ (π (f k)) := fun k ho => by
      rw [hstep]; exact hc _ ho
    have hf0 : f 0 = 0 := by
      show loopIndex m n 0 = 0
      unfold loopIndex; split_ifs <;> simp_all
    obtain ⟨q, hq, hfreq, hev⟩ := hw (fun k => π (f k)) hplay (by simp [hf0, h0]) hcons
    obtain ⟨j0, hj0, hp⟩ := Finset.exists_mem_eq_sup (Finset.Ico m n)
      (Finset.nonempty_Ico.2 hmn) fun k => Ω (π k)
    set p := (Finset.Ico m n).sup fun k ↦ Ω (π k)
    -- the largest priority seen infinitely often is `p`
    have hqp : q ≤ p := by
      obtain ⟨k, hk, hkq⟩ := (frequently_atTop.1 hfreq m)
      rw [← hkq]
      exact Finset.le_sup (f := fun k ↦ Ω (π k)) (Finset.mem_Ico.2
        ⟨loopIndex_ge hk, loopIndex_lt hmn k⟩)
    have hpq : p ≤ q := by
      obtain ⟨K, hK⟩ := eventually_atTop.1 hev
      obtain ⟨k, hk, hkj⟩ := exists_loopIndex_eq hmn hj0 K
      have := hK k hk
      simp only at this
      rwa [show f k = j0 from hkj, ← hp] at this
    rw [le_antisymm hpq hqp]
    exact hq
  · intro hcyc
    refine ⟨hσ, fun π hπ h0 hc => ?_⟩
    show ParityWins i ((fun q => Ω q) ∘ π)
    rw [parityWins_comp_iff]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_mem_infOften π)
    have hfin := Set.toFinite (infOften π)
    have hne : hfin.toFinset.Nonempty := ⟨π N, hfin.mem_toFinset.2 (hN N le_rfl)⟩
    obtain ⟨q0, hq0, hmax⟩ := Finset.exists_mem_eq_sup' hne Ω
    rw [Set.Finite.mem_toFinset] at hq0
    refine ⟨Ω q0, ?_, ⟨q0, hq0, rfl⟩, fun q hq => ?_⟩
    · obtain ⟨m, hm, hmq⟩ := frequently_atTop.1 hq0 N
      obtain ⟨n, hn, hnq⟩ := frequently_atTop.1 hq0 (m + 1)
      have hsup : ((Finset.Ico m n).sup fun k ↦ Ω (π k)) = Ω q0 := by
        refine le_antisymm (Finset.sup_le fun k hk => ?_) ?_
        · rw [← hmax]
          exact Finset.le_sup' Ω (hfin.mem_toFinset.2 (hN k (by
            rw [Finset.mem_Ico] at hk; omega)))
        · rw [← hmq]
          exact Finset.le_sup (f := fun k ↦ Ω (π k)) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      rw [← hsup]
      exact hcyc π hπ h0 hc m n (by omega) (hmq.trans hnq.symm)
    · rw [← hmax]
      exact Finset.le_sup' Ω (hfin.mem_toFinset.2 hq)

end Arena

end OmegaAutomata
