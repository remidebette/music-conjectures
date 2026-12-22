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
# Deterministic ω-automata are told apart by ultimately periodic words

A deterministic automaton (a Mathlib `DFA` with finitely many states) reads an infinite word
`x : ℕ → α`; its run `dfaRun A x` gives the state after each prefix. An acceptance condition that
depends only on the states visited infinitely often (`infOften`; a Muller condition, which covers
Büchi, parity, Rabin and Streett conditions) defines an ω-language.

**`DFA.iff_of_ultimatelyPeriodic`.** Two finite deterministic automata `A`, `A'` with such
conditions `acc`, `acc'` accept the same infinite words as soon as they accept the same
*ultimately periodic* words, those of the form `u v v v …`. For any word `x` there is an
ultimately periodic word `y` on which both runs visit infinitely often exactly the states they
visit infinitely often on `x` (`DFA.exists_ultimatelyPeriodic_infOften_eq`): follow `x` until the
run of the product automaton has entered its states of `x` for good, then repeat a stretch of `x`
from one visit of a state to a later visit of it that meets every state of that set.

**`DFA.parityLanguage_eq_of_ultimatelyPeriodic`** is the case of parity conditions, target 3.2
of the Tau Ceti roadmap 3371 (`notes/known/roadmap-3371/`). The definitions `ParityWins`,
`dfaRun`, `parityLanguage` and the statement of 3.2 are copied from that roadmap's
`Suggested.lean` (Brett Koonce, Apache-2.0, https://github.com/TauCetiProject/TauCetiRoadmap/pull/3371,
commit `c772262`), where the statement was a `sorry`; the proof is ours.

In music: a vamp or a looping progression played after an introduction is an ultimately periodic
word of chords, and two deterministic listeners that judge a progression by what keeps coming
back forever agree on all progressions once they agree on these.

## Source

T. Wilke, *ω-Automata*, https://arxiv.org/abs/1609.03062, Remark 1(1) p. 8: every nonempty
regular ω-language contains an ultimately periodic word. That two different ones are told apart
by such a word follows by Boolean closure; the direct construction here needs neither.
-/

@[expose] public section

open Filter

namespace DFA

universe u v w

variable {α : Type u} {σ : Type v} {σ' : Type w}

/-- 1.0 of roadmap 3371: the parity condition of player `i`: among the values that `c` takes
infinitely often there is a largest one, `p`, and `p % 2 = i`. -/
def ParityWins (i : Fin 2) (c : ℕ → ℕ) : Prop :=
  ∃ p : ℕ, p % 2 = i.val ∧ (∃ᶠ n in atTop, c n = p) ∧ ∀ᶠ n in atTop, c n ≤ p

/-- 2.0 of roadmap 3371: the run of the automaton `A` on the infinite word `x`: its value at `n`
is the state reached after reading the first `n` letters. -/
def dfaRun (A : DFA α σ) (x : ℕ → α) (n : ℕ) : σ :=
  A.eval (List.ofFn fun k : Fin n ↦ x k)

/-- 2.0 of roadmap 3371: the language of the deterministic parity automaton given by `A` and the
priorities `Ω`: the words whose run satisfies the parity condition of player `0`. -/
def parityLanguage (A : DFA α σ) (Ω : σ → ℕ) : Set (ℕ → α) :=
  {x | ParityWins 0 fun n ↦ Ω (dfaRun A x n)}

/-- The values a sequence takes infinitely often. -/
def infOften {τ : Type*} (r : ℕ → τ) : Set τ :=
  {q | ∃ᶠ n in atTop, r n = q}

/-- An infinite word is ultimately periodic: from some point on it repeats with period `p > 0`. -/
def IsUltimatelyPeriodic (x : ℕ → α) : Prop :=
  ∃ N p, 0 < p ∧ ∀ n, N ≤ n → x (n + p) = x n

theorem dfaRun_zero (A : DFA α σ) (x : ℕ → α) : dfaRun A x 0 = A.start := rfl

theorem dfaRun_succ (A : DFA α σ) (x : ℕ → α) (n : ℕ) :
    dfaRun A x (n + 1) = A.step (dfaRun A x n) (x n) := by
  rw [dfaRun, dfaRun, List.ofFn_succ', List.concat_eq_append, eval_append_singleton]
  rfl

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

/-- The run of a transition function from a start state on an infinite word. -/
def runFrom {τ : Type*} (step : τ → α → τ) (q₀ : τ) (x : ℕ → α) : ℕ → τ
  | 0 => q₀
  | n + 1 => step (runFrom step q₀ x n) (x n)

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

/-- **An ultimately periodic word with the same states visited infinitely often.** For a run of
a finite transition function on any word `x`, there is an ultimately periodic word `y` whose run
visits infinitely often exactly the states the run on `x` does. -/
theorem exists_ultimatelyPeriodic_infOften_runFrom_eq {τ : Type*} [Finite τ] (step : τ → α → τ)
    (q₀ : τ) (x : ℕ → α) :
    ∃ y : ℕ → α, IsUltimatelyPeriodic y ∧
      infOften (runFrom step q₀ y) = infOften (runFrom step q₀ x) := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  set R := runFrom step q₀ x with hR
  set S := infOften R
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_mem_infOften R)
  have hq : R N₀ ∈ S := hN₀ N₀ le_rfl
  -- a later time for every state of `S`, and a bound `T` for them all
  let ts : τ → ℕ := fun s =>
    if hs : s ∈ S then Classical.choose (frequently_atTop.1 hs (N₀ + 1)) else N₀ + 1
  have hts : ∀ s ∈ S, N₀ + 1 ≤ ts s ∧ R (ts s) = s := fun s hs => by
    simp only [ts, hs, dite_true]
    exact Classical.choose_spec (frequently_atTop.1 hs (N₀ + 1))
  set T := Finset.univ.sup ts
  have hT : ∀ s, ts s ≤ T := fun s => Finset.le_sup (Finset.mem_univ s)
  obtain ⟨t₁, ht₁, hRt₁⟩ := frequently_atTop.1 hq (T + 1)
  have hT0 : N₀ + 1 ≤ T := (hts _ hq).1.trans (hT _)
  set p := t₁ - N₀ with hp
  have hp0 : 0 < p := by omega
  let g : ℕ → ℕ := fun n => if n < N₀ then n else N₀ + (n - N₀) % p
  have hg_ge : ∀ n, N₀ ≤ n → g n = N₀ + (n - N₀) % p := fun n hn => by
    simp only [g, not_lt.2 hn, ite_false]
  have hg_lt : ∀ n, N₀ ≤ n → N₀ ≤ g n ∧ g n < t₁ := fun n hn => by
    rw [hg_ge n hn]; have := Nat.mod_lt (n - N₀) hp0; omega
  refine ⟨fun n => x (g n), ⟨N₀, p, hp0, fun n hn => ?_⟩, ?_⟩
  · show x (g (n + p)) = x (g n)
    rw [hg_ge _ (by omega), hg_ge _ hn, show n + p - N₀ = n - N₀ + p by omega, Nat.add_mod_right]
  -- the run on `y` follows the run on `x` through `g`
  have hrun : ∀ n, runFrom step q₀ (fun n => x (g n)) n = R (g n) := by
    intro n
    induction n with
    | zero =>
      rcases Nat.eq_zero_or_pos N₀ with h0 | h0
      · simp [g, h0, runFrom, R]
      · simp [g, h0, runFrom, R]
    | succ n ih =>
      rw [runFrom, ih]
      show step (R (g n)) (x (g n)) = R (g (n + 1))
      have hstep : step (R (g n)) (x (g n)) = R (g n + 1) := rfl
      rw [hstep]
      rcases Nat.lt_or_ge (n + 1) N₀ with h | h
      · simp only [g, h, show n < N₀ by omega, ite_true]
      · rcases Nat.lt_or_ge n N₀ with h' | h'
        · have hn : n + 1 = N₀ := by omega
          simp only [g, h', show ¬ n + 1 < N₀ by omega, ite_true, ite_false]
          rw [hn, Nat.sub_self, Nat.zero_mod, add_zero]
        · rw [hg_ge _ h', hg_ge _ h, show n + 1 - N₀ = n - N₀ + 1 by omega, succ_mod _ _ hp0]
          split_ifs with hk
          · rw [add_zero, add_assoc, hk, show N₀ + p = t₁ by omega, hRt₁]
          · rw [add_assoc]
  ext s
  constructor
  · intro hs
    have hs' : ∃ᶠ n in atTop, R (g n) = s := hs.mono fun n hn => by rwa [hrun] at hn
    obtain ⟨n, hn, hge⟩ := (hs'.and_eventually (eventually_ge_atTop N₀)).exists
    rw [← hn]
    exact hN₀ _ (hg_lt n hge).1
  · intro hs
    obtain ⟨hm1, hm⟩ := hts s hs
    set m := ts s
    have hmt : m < t₁ := by have := hT s; omega
    refine frequently_atTop.2 fun a => ⟨m + a * p, ?_, ?_⟩
    · exact le_add_left (Nat.le_mul_of_pos_right a hp0)
    · show runFrom step q₀ (fun n => x (g n)) (m + a * p) = s
      rw [hrun, hg_ge _ (by omega), Nat.sub_add_comm (by omega : N₀ ≤ m), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' (by omega), hm]

/-- The run of `A` is the run of its transition function from its start state. -/
theorem dfaRun_eq_runFrom (A : DFA α σ) (x : ℕ → α) : dfaRun A x = runFrom A.step A.start x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [dfaRun_succ, ih, runFrom]

/-- The run of the product of two automata, read in each factor. -/
theorem runFrom_prod (A : DFA α σ) (A' : DFA α σ') (x : ℕ → α) (n : ℕ) :
    runFrom (fun (q : σ × σ') a => (A.step q.1 a, A'.step q.2 a)) (A.start, A'.start) x n =
      (dfaRun A x n, dfaRun A' x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runFrom, ih, dfaRun_succ, dfaRun_succ]

/-- **One ultimately periodic word for two automata.** For two finite deterministic automata and
any infinite word `x`, an ultimately periodic word on which each run visits infinitely often
exactly the states it visits infinitely often on `x`. -/
theorem exists_ultimatelyPeriodic_infOften_eq [Finite σ] [Finite σ'] (A : DFA α σ)
    (A' : DFA α σ') (x : ℕ → α) :
    ∃ y : ℕ → α, IsUltimatelyPeriodic y ∧ infOften (dfaRun A y) = infOften (dfaRun A x) ∧
      infOften (dfaRun A' y) = infOften (dfaRun A' x) := by
  obtain ⟨y, hy, hinf⟩ := exists_ultimatelyPeriodic_infOften_runFrom_eq
    (fun (q : σ × σ') a => (A.step q.1 a, A'.step q.2 a)) (A.start, A'.start) x
  have hfst : ∀ z, dfaRun A z = Prod.fst ∘ runFrom
      (fun (q : σ × σ') a => (A.step q.1 a, A'.step q.2 a)) (A.start, A'.start) z := fun z => by
    funext n; simp [runFrom_prod]
  have hsnd : ∀ z, dfaRun A' z = Prod.snd ∘ runFrom
      (fun (q : σ × σ') a => (A.step q.1 a, A'.step q.2 a)) (A.start, A'.start) z := fun z => by
    funext n; simp [runFrom_prod]
  exact ⟨y, hy, by rw [hfst, hfst, infOften_comp, infOften_comp, hinf],
    by rw [hsnd, hsnd, infOften_comp, infOften_comp, hinf]⟩

/-- **Ultimately periodic words decide.** Two finite deterministic automata whose acceptance
depends only on the states visited infinitely often (Muller conditions `acc`, `acc'`) accept the
same infinite words as soon as they accept the same ultimately periodic words. -/
theorem iff_of_ultimatelyPeriodic [Finite σ] [Finite σ'] (A : DFA α σ) (acc : Set σ → Prop)
    (A' : DFA α σ') (acc' : Set σ' → Prop)
    (h : ∀ x, IsUltimatelyPeriodic x →
      (acc (infOften (dfaRun A x)) ↔ acc' (infOften (dfaRun A' x))))
    (x : ℕ → α) : acc (infOften (dfaRun A x)) ↔ acc' (infOften (dfaRun A' x)) := by
  obtain ⟨y, hy, h1, h2⟩ := exists_ultimatelyPeriodic_infOften_eq A A' x
  rw [← h1, ← h2]
  exact h y hy

/-- Membership in a parity language depends only on the states visited infinitely often. -/
theorem mem_parityLanguage_iff {τ : Type*} [Finite τ] (B : DFA α τ) (Ω : τ → ℕ) (z : ℕ → α) :
    z ∈ parityLanguage B Ω ↔ ∃ p, p % 2 = 0 ∧
      (∃ q ∈ infOften (dfaRun B z), Ω q = p) ∧ ∀ q ∈ infOften (dfaRun B z), Ω q ≤ p :=
  parityWins_comp_iff Ω (dfaRun B z) 0

/-- **3.2 of roadmap 3371.** Two finite deterministic parity automata accept the same words as
soon as they accept the same ultimately periodic words. -/
theorem parityLanguage_eq_of_ultimatelyPeriodic [Finite σ] [Finite σ'] (A : DFA α σ)
    (Ω : σ → ℕ) (A' : DFA α σ') (Ω' : σ' → ℕ)
    (h : ∀ x : ℕ → α, (∃ N p, 0 < p ∧ ∀ n, N ≤ n → x (n + p) = x n) →
      (x ∈ parityLanguage A Ω ↔ x ∈ parityLanguage A' Ω')) :
    parityLanguage A Ω = parityLanguage A' Ω' := by
  ext x
  rw [mem_parityLanguage_iff, mem_parityLanguage_iff]
  exact iff_of_ultimatelyPeriodic A
    (fun S => ∃ p, p % 2 = 0 ∧ (∃ q ∈ S, Ω q = p) ∧ ∀ q ∈ S, Ω q ≤ p) A'
    (fun S => ∃ p, p % 2 = 0 ∧ (∃ q ∈ S, Ω' q = p) ∧ ∀ q ∈ S, Ω' q ≤ p)
    (fun y hy => by rw [← mem_parityLanguage_iff, ← mem_parityLanguage_iff]; exact h y hy) x

end DFA
