/-
Copyright the contributors to TauCetiProject/TauCetiRoadmap.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the
License.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Finite.Prod

/-!
# Parity conditions and game arenas

The definitions of layer 1 of the Tau Ceti roadmap 3371 (`notes/known/roadmap-3371/`), copied
from its `Suggested.lean` (Brett Koonce, Apache-2.0,
https://github.com/TauCetiProject/TauCetiRoadmap/pull/3371, commit `c772262`):

* `ParityWins i c`: among the priorities `c` takes infinitely often there is a largest, and it
  has the parity of player `i`.
* `Arena`: each vertex has an owner and at least one move; `Arena.IsPlay`, `Arena.WinsFrom` (a
  positional strategy wins a condition from a vertex).

With them, basic facts on the values a sequence takes infinitely often (`infOften`), in a finite
type: the sequence ends inside them, and the parity condition only depends on them
(`parityWins_comp_iff`).
-/

@[expose] public section

open Filter

namespace OmegaAutomata

universe u

/-- 1.0 of roadmap 3371: the parity condition of player `i`: among the values that `c` takes
infinitely often there is a largest one, `p`, and `p % 2 = i`. -/
def ParityWins (i : Fin 2) (c : ℕ → ℕ) : Prop :=
  ∃ p : ℕ, p % 2 = i.val ∧ (∃ᶠ n in atTop, c n = p) ∧ ∀ᶠ n in atTop, c n ≤ p

/-- 1.0 of roadmap 3371: an arena: each vertex is owned by player `0` or player `1`, and every
vertex has at least one move. -/
structure Arena (V : Type u) where
  /-- The player who chooses the move at each vertex. -/
  owner : V → Fin 2
  /-- The move relation. -/
  Move : V → V → Prop
  /-- Every vertex has a move. -/
  serial : ∀ v, ∃ v', Move v v'

namespace Arena

variable {V : Type u}

/-- 1.0 of roadmap 3371: a play: an infinite sequence of vertices in which each vertex is
followed by one of its moves. -/
def IsPlay (G : Arena V) (π : ℕ → V) : Prop :=
  ∀ n, G.Move (π n) (π (n + 1))

/-- 1.0 of roadmap 3371: the positional strategy `σ` of player `i` wins the condition `W` from
`v`: `σ` chooses a move at every vertex of `i`, and every play from `v` that follows `σ` at the
vertices of `i` lies in `W`. -/
def WinsFrom (G : Arena V) (W : Set (ℕ → V)) (i : Fin 2) (σ : V → V) (v : V) : Prop :=
  (∀ u, G.owner u = i → G.Move u (σ u)) ∧
    ∀ π : ℕ → V, G.IsPlay π → π 0 = v →
      (∀ n, G.owner (π n) = i → π (n + 1) = σ (π n)) → π ∈ W

end Arena

/-- The values a sequence takes infinitely often. -/
def infOften {τ : Type*} (r : ℕ → τ) : Set τ :=
  {q | ∃ᶠ n in atTop, r n = q}

section InfOften

variable {τ : Type*} [Finite τ]

/-- A sequence in a finite type is eventually in the set of its values taken infinitely often. -/
theorem eventually_mem_infOften (r : ℕ → τ) : ∀ᶠ n in atTop, r n ∈ infOften r := by
  have h : ∀ q : τ, ∀ᶠ n in atTop, r n = q → q ∈ infOften r := fun q => by
    by_cases hq : q ∈ infOften r
    · exact Eventually.of_forall fun _ _ => hq
    · have : ∀ᶠ n in atTop, ¬ r n = q := not_frequently.mp hq
      exact this.mono fun n hn heq => absurd heq hn
  exact (eventually_all.2 h).mono fun n hn => hn _ rfl

/-- A property met infinitely often by a sequence in a finite type is met by one of its values
taken infinitely often. -/
theorem exists_mem_infOften_of_frequently {r : ℕ → τ} {P : τ → Prop}
    (h : ∃ᶠ n in atTop, P (r n)) : ∃ q ∈ infOften r, P q := by
  by_contra hne
  push Not at hne
  obtain ⟨n, hn, hmem⟩ := (h.and_eventually (eventually_mem_infOften r)).exists
  exact hne _ hmem hn

/-- The values taken infinitely often by `f ∘ r` are the images of those of `r`. -/
theorem infOften_comp {β : Type*} (f : τ → β) (r : ℕ → τ) :
    infOften (f ∘ r) = f '' infOften r := by
  ext b
  constructor
  · intro hb
    obtain ⟨q, hq, hqb⟩ := exists_mem_infOften_of_frequently (P := fun q => f q = b) hb
    exact ⟨q, hq, hqb⟩
  · rintro ⟨q, hq, rfl⟩
    exact hq.mono fun n hn => by simp [hn]

/-- The parity condition on `f ∘ r` depends only on the values `r` takes infinitely often. -/
theorem parityWins_comp_iff (f : τ → ℕ) (r : ℕ → τ) (i : Fin 2) :
    ParityWins i (f ∘ r) ↔
      ∃ p, p % 2 = i.val ∧ (∃ q ∈ infOften r, f q = p) ∧ ∀ q ∈ infOften r, f q ≤ p := by
  refine exists_congr fun p => and_congr Iff.rfl (and_congr ⟨fun h => ?_, ?_⟩ ⟨fun h => ?_, ?_⟩)
  · exact exists_mem_infOften_of_frequently (P := fun q => f q = p) h
  · rintro ⟨q, hq, hqp⟩
    exact hq.mono fun n hn => by simp [hn, hqp]
  · intro q hq
    obtain ⟨n, hn, hle⟩ := (hq.and_eventually h).exists
    simpa [hn] using hle
  · intro h
    exact (eventually_mem_infOften r).mono fun n hn => h _ hn

end InfOften

end OmegaAutomata
