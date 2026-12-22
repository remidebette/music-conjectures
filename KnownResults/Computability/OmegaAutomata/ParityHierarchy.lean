module

public import KnownResults.Computability.OmegaAutomata.UltimatelyPeriodic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The parity hierarchy is strict

**`DFA.parityLanguage_ne_parityWins`**, target 3.3 of the Tau Ceti roadmap 3371
(`notes/known/roadmap-3371/`, statement copied from its `Suggested.lean`, Brett Koonce,
Apache-2.0, https://github.com/TauCetiProject/TauCetiRoadmap/pull/3371, commit `c772262`, where
it was a `sorry`; the proof is ours). Read infinite words over the letters `0, …, k`, and keep
those whose largest letter seen infinitely often is even. A finite deterministic parity automaton
whose priorities all lie in `1, …, k + 1` (so `k + 1` priorities, the smallest odd) never
accepts exactly these words: with `k + 2` priorities, `0, …, k + 1` shifted, one can.

## Proof

If it did, the largest priority on a loop of the automaton from a reachable state would have the
parity of the largest letter of the loop's label (`loopMax_mod_two`: read the word `u z z z …`,
`mem_parityLanguage_lasso`). Build words `z₀, …, z_k` (`Pumped`): `z₀` is `0` repeated
`E = (card σ)!` times, and `z_{j+1}` is `z_j (j+1) z_j` repeated `E` times. Each acts on the states
as an `E`-th iterate, hence idempotently (`iterate_factorial_idem`), so every state it reaches is
the start of a loop labelled by it, and also of a loop labelled by `z_j`, which is how `z_{j+1}`
begins. The largest priority on the `z_{j+1}` loop is at least that on the `z_j` loop and has the
other parity, so it is larger: by induction it is at least `j + 2`. At `j = k` it exceeds `k + 1`.

## Source

T. Wilke, *ω-Automata*, https://arxiv.org/abs/1609.03062, §8.1, p. 23: Remark 9 (a power of
`v^k`, `k` at least the number of states, labels a loop) and the proof of Theorem 15 (towers of
loops of alternating sign, built by the nested words `w_{i+1} = (v w_i)^k`, are invariants of
the language), credited there to K. W. Wagner (1979); §8.2, Corollary 2, p. 24 (the parity index
is the greatest height of a tower). Our words are the same nesting with the target's letters as
loops; the case `k = 1` (Büchi) is cslib's `ωLanguage.IsRegular.not_da_buchi`.

In music: the letters are levels of a hierarchy of events (a chord change, a cadence, a section
end, …), and the words keep the deepest level that keeps coming back. A listener that follows
such a progression with finitely many states and a parity rule needs one more priority than the
levels it tells apart.
-/

@[expose] public section

open Filter OmegaAutomata

namespace DFA

variable {α : Type*} {σ : Type*}

/-- The largest priority of the states met on the loop `z` from `t`, before each letter. -/
def loopMax (A : DFA α σ) (Ω : σ → ℕ) (t : σ) (z : List α) : ℕ :=
  (Finset.range z.length).sup fun i ↦ Ω (A.evalFrom t (z.take i))

theorem sup_even_iff {N : ℕ} (hN : 0 < N) (g : ℕ → ℕ) :
    (∃ p, p % 2 = 0 ∧ (∃ i < N, g i = p) ∧ ∀ i < N, g i ≤ p) ↔
      ((Finset.range N).sup g) % 2 = 0 := by
  constructor
  · rintro ⟨p, hp, ⟨i, hi, rfl⟩, hle⟩
    have : (Finset.range N).sup g = g i :=
      le_antisymm (Finset.sup_le fun j hj ↦ hle j (Finset.mem_range.1 hj))
        (Finset.le_sup (f := g) (Finset.mem_range.2 hi))
    rwa [this]
  · intro h
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_range_iff.2 hN.ne') g
    exact ⟨_, h, ⟨i, Finset.mem_range.1 hi, heq.symm⟩,
      fun j hj ↦ Finset.le_sup (f := g) (Finset.mem_range.2 hj)⟩

/-- The word `u z z z …`. -/
def lasso [Inhabited α] (u z : List α) (n : ℕ) : α :=
  if n < u.length then u.getD n default else z.getD ((n - u.length) % z.length) default

theorem dfaRun_lasso_length [Inhabited α] (A : DFA α σ) (u z : List α) :
    dfaRun A (lasso u z) u.length = A.eval u := by
  rw [dfaRun]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn, lasso]
  simp only [List.length_ofFn] at h₁
  simp [h₁]

theorem dfaRun_lasso [Inhabited α] (A : DFA α σ) (u z : List α) (hz : z ≠ [])
    (hloop : A.evalFrom (A.eval u) z = A.eval u) (m : ℕ) :
    dfaRun A (lasso u z) (u.length + m) =
      A.evalFrom (A.eval u) (z.take (m % z.length)) := by
  have hzl : 0 < z.length := List.length_pos_iff.2 hz
  induction m with
  | zero => simpa using dfaRun_lasso_length A u z
  | succ m ih =>
    rw [← add_assoc, dfaRun_succ, ih]
    have hlt : m % z.length < z.length := Nat.mod_lt _ hzl
    have hx : lasso u z (u.length + m) = z[m % z.length] := by
      simp [lasso, List.getElem?_eq_getElem hlt]
    rw [hx, ← DFA.evalFrom_append_singleton, List.take_concat_get']
    rcases Nat.lt_or_ge (m % z.length + 1) z.length with h | h
    · rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
    · have h' : m % z.length + 1 = z.length := by omega
      rw [h', List.take_length, hloop, ← Nat.mod_add_mod, h', Nat.mod_self, List.take_zero,
        DFA.evalFrom_nil]

theorem lasso_add [Inhabited α] (u z : List α) (m : ℕ) :
    lasso u z (u.length + m) = z.getD (m % z.length) default := by
  simp [lasso]

theorem mem_infOften_dfaRun_lasso [Inhabited α] (A : DFA α σ) {u z : List α} (hz : z ≠ [])
    (hloop : A.evalFrom (A.eval u) z = A.eval u) (q : σ) :
    q ∈ infOften (dfaRun A (lasso u z)) ↔
      ∃ i < z.length, A.evalFrom (A.eval u) (z.take i) = q := by
  have hzl : 0 < z.length := List.length_pos_iff.2 hz
  constructor
  · intro h
    obtain ⟨n, hq, hn⟩ := (h.and_eventually (eventually_ge_atTop u.length)).exists
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [dfaRun_lasso A u z hz hloop] at hq
    exact ⟨_, Nat.mod_lt _ hzl, hq⟩
  · rintro ⟨i, hi, rfl⟩
    refine frequently_atTop.2 fun a ↦ ⟨u.length + (i + z.length * a),
      by have := Nat.le_mul_of_pos_left a hzl; omega, ?_⟩
    rw [dfaRun_lasso A u z hz hloop, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem mem_infOften_lasso [Inhabited α] {u z : List α} (hz : z ≠ []) (a : α) :
    a ∈ infOften (lasso u z) ↔ a ∈ z := by
  have hzl : 0 < z.length := List.length_pos_iff.2 hz
  constructor
  · intro h
    obtain ⟨n, ha, hn⟩ := (h.and_eventually (eventually_ge_atTop u.length)).exists
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [lasso_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hzl)] at ha
    rw [← ha]
    exact List.getElem_mem _
  · intro ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    refine frequently_atTop.2 fun b ↦ ⟨u.length + (i + z.length * b),
      by have := Nat.le_mul_of_pos_left b hzl; omega, ?_⟩
    rw [lasso_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]

/-- On the word `u z z z …`, when `z` is a loop from the state reached by `u`, a parity automaton
accepts exactly when the largest priority met on the loop is even. -/
theorem mem_parityLanguage_lasso [Inhabited α] [Finite σ] (A : DFA α σ) (Ω : σ → ℕ)
    {u z : List α} (hz : z ≠ []) (hloop : A.evalFrom (A.eval u) z = A.eval u) :
    lasso u z ∈ parityLanguage A Ω ↔ loopMax A Ω (A.eval u) z % 2 = 0 := by
  rw [mem_parityLanguage_iff, loopMax, ← sup_even_iff (List.length_pos_iff.2 hz)]
  simp only [mem_infOften_dfaRun_lasso A hz hloop]
  constructor
  · rintro ⟨p, hp, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hle⟩
    exact ⟨_, hp, ⟨i, hi, rfl⟩, fun j hj ↦ hle _ ⟨j, hj, rfl⟩⟩
  · rintro ⟨p, hp, ⟨i, hi, rfl⟩, hle⟩
    exact ⟨_, hp, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, fun _ ⟨j, hj, hq⟩ ↦ hq ▸ hle j hj⟩

/-- The largest priority on a loop does not drop when the loop goes on. -/
theorem loopMax_le_append (A : DFA α σ) (Ω : σ → ℕ) (t : σ) (a b : List α) :
    loopMax A Ω t a ≤ loopMax A Ω t (a ++ b) :=
  Finset.sup_le fun i hi ↦ by
    have hi' := Finset.mem_range.1 hi
    have : (a ++ b).take i = a.take i := by simp [List.take_append, hi'.le]
    rw [← this]
    exact Finset.le_sup (f := fun i ↦ Ω (A.evalFrom t ((a ++ b).take i)))
      (Finset.mem_range.2 (by simp; omega))

/-- The word `w` written `e` times. -/
def rep (e : ℕ) (w : List α) : List α := (List.replicate e w).flatten

theorem evalFrom_rep (A : DFA α σ) (e : ℕ) (w : List α) (s : σ) :
    A.evalFrom s (rep e w) = (fun s ↦ A.evalFrom s w)^[e] s := by
  induction e generalizing s with
  | zero => simp [rep]
  | succ e ih =>
    rw [Function.iterate_succ_apply, ← ih, rep, List.replicate_succ, List.flatten_cons,
      DFA.evalFrom_of_append, rep]

theorem mem_rep {e : ℕ} {w : List α} {a : α} : a ∈ rep e w ↔ e ≠ 0 ∧ a ∈ w := by
  simp only [rep, List.mem_flatten, List.mem_replicate]
  constructor
  · rintro ⟨l, ⟨he, rfl⟩, ha⟩
    exact ⟨he, ha⟩
  · rintro ⟨he, ha⟩
    exact ⟨w, ⟨he, rfl⟩, ha⟩

theorem rep_succ (e : ℕ) (w : List α) : rep (e + 1) w = w ++ rep e w := by
  simp [rep, List.replicate_succ]

/-- In a finite type, the `(card σ)!`-th iterate of any map is idempotent. -/
theorem iterate_factorial_idem [Fintype σ] (f : σ → σ) (x : σ) :
    f^[(Fintype.card σ).factorial] (f^[(Fintype.card σ).factorial] x) =
      f^[(Fintype.card σ).factorial] x := by
  set N := Fintype.card σ
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N + 1) ↦ f^[i] x) (by simp [N])
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab))
  set p := (b : ℕ) - a with hp
  have hp0 : 0 < p := by simp only [hp]; exact Nat.sub_pos_of_lt hlt
  have hpN : p ≤ N := by have := b.2; omega
  have hper : ∀ n, (a : ℕ) ≤ n → f^[n + p] x = f^[n] x := fun n hn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hb : (a : ℕ) + d + p = d + b := by omega
    rw [hb, Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, add_comm]
  have hmul : ∀ n c, (a : ℕ) ≤ n → f^[n + c * p] x = f^[n] x := fun n c hn ↦ by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, ← add_assoc, hper _ (by omega), ih]
  have haN : (a : ℕ) ≤ N.factorial := (Nat.lt_succ_iff.1 a.2).trans (Nat.self_le_factorial N)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hp0 hpN
  rw [← Function.iterate_add_apply, hc, mul_comm, hmul _ _ (by rw [mul_comm, ← hc]; exact haN)]

section Hierarchy

variable {k : ℕ}

/-- The word `u z z z …` lies in the language of the target exactly when the largest letter of
`z` is even. -/
theorem lasso_mem_maxEven_iff {u z : List (Fin (k + 1))} (hz : z ≠ []) {j : ℕ}
    (hle : ∀ a ∈ z, (a : ℕ) ≤ j) (hj : ∃ a ∈ z, (a : ℕ) = j) :
    lasso u z ∈ {x : ℕ → Fin (k + 1) | ParityWins 0 fun n ↦ (x n : ℕ)} ↔ j % 2 = 0 := by
  change ParityWins 0 (Fin.val ∘ lasso u z) ↔ _
  rw [parityWins_comp_iff]
  simp only [mem_infOften_lasso hz]
  constructor
  · rintro ⟨p, hp, ⟨q, hq, rfl⟩, hmax⟩
    obtain ⟨a, ha, rfl⟩ := hj
    have := hmax a ha
    have := hle q hq
    have : (q : ℕ) = a := by omega
    simpa [this] using hp
  · intro h
    obtain ⟨a, ha, rfl⟩ := hj
    exact ⟨a, by simpa using h, ⟨a, ha, rfl⟩, hle⟩

/-- If the automaton recognises the target, the largest priority on a loop from a reachable state
has the parity of the largest letter of the loop. -/
theorem loopMax_mod_two [Finite σ] {A : DFA (Fin (k + 1)) σ} {Ω : σ → ℕ}
    (hL : parityLanguage A Ω = {x | ParityWins 0 fun n ↦ (x n : ℕ)}) {u z : List (Fin (k + 1))}
    (hz : z ≠ []) (hloop : A.evalFrom (A.eval u) z = A.eval u) {j : ℕ}
    (hle : ∀ a ∈ z, (a : ℕ) ≤ j) (hj : ∃ a ∈ z, (a : ℕ) = j) :
    loopMax A Ω (A.eval u) z % 2 = j % 2 := by
  have h := (mem_parityLanguage_lasso A Ω hz hloop).symm.trans
    ((Set.ext_iff.1 hL (lasso u z)).trans (lasso_mem_maxEven_iff hz hle hj))
  rcases Nat.mod_two_eq_zero_or_one (loopMax A Ω (A.eval u) z) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;> simp_all

/-- The invariant of the construction: a word `z` over the letters up to `j`, containing `j`,
acting idempotently on the states, such that every loop it makes from a reachable state meets a
priority above `j`. -/
def Pumped (A : DFA (Fin (k + 1)) σ) (Ω : σ → ℕ) (j : ℕ) : Prop :=
  ∃ z : List (Fin (k + 1)), z ≠ [] ∧ (∀ a ∈ z, (a : ℕ) ≤ j) ∧ (∃ a ∈ z, (a : ℕ) = j) ∧
    (∀ s, A.evalFrom (A.evalFrom s z) z = A.evalFrom s z) ∧
    ∀ u, A.evalFrom (A.eval u) z = A.eval u → j + 1 ≤ loopMax A Ω (A.eval u) z

theorem rep_ne_nil {e : ℕ} (he : e ≠ 0) {w : List α} (hw : w ≠ []) : rep e w ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil w hw
  exact List.ne_nil_of_mem (mem_rep.2 ⟨he, ha⟩)

theorem evalFrom_rep_idem [Fintype σ] (A : DFA α σ) (w : List α) (s : σ) :
    A.evalFrom (A.evalFrom s (rep (Fintype.card σ).factorial w)) (rep (Fintype.card σ).factorial w)
      = A.evalFrom s (rep (Fintype.card σ).factorial w) := by
  rw [evalFrom_rep, evalFrom_rep, iterate_factorial_idem]

theorem pumped_zero [Fintype σ] (A : DFA (Fin (k + 1)) σ) (Ω : σ → ℕ) (hΩ : ∀ q, 1 ≤ Ω q) :
    Pumped A Ω 0 := by
  have hE := (Nat.factorial_pos (Fintype.card σ)).ne'
  refine ⟨rep (Fintype.card σ).factorial [0], rep_ne_nil hE (by simp), fun a ha ↦ ?_,
    ⟨0, mem_rep.2 ⟨hE, by simp⟩, rfl⟩, evalFrom_rep_idem A _, fun u _ ↦ ?_⟩
  · have := (mem_rep.1 ha).2
    simp_all
  · have hz : 0 < (rep (Fintype.card σ).factorial [(0 : Fin (k + 1))]).length :=
      List.length_pos_iff.2 (rep_ne_nil hE (by simp))
    refine (hΩ (A.eval u)).trans ?_
    have := Finset.le_sup (f := fun i ↦ Ω (A.evalFrom (A.eval u)
      ((rep (Fintype.card σ).factorial [(0 : Fin (k + 1))]).take i))) (Finset.mem_range.2 hz)
    simpa [loopMax] using this

theorem pumped_succ [Fintype σ] {A : DFA (Fin (k + 1)) σ} {Ω : σ → ℕ}
    (hL : parityLanguage A Ω = {x | ParityWins 0 fun n ↦ (x n : ℕ)}) {j : ℕ} (hj : j + 1 ≤ k)
    (h : Pumped A Ω j) : Pumped A Ω (j + 1) := by
  obtain ⟨z, hz, hle, hmem, hidem, hmax⟩ := h
  set E := (Fintype.card σ).factorial
  have hE : E ≠ 0 := (Nat.factorial_pos _).ne'
  set c : Fin (k + 1) := ⟨j + 1, by omega⟩
  set w := z ++ ([c] ++ z) with hw
  have hw0 : w ≠ [] := by simp [hw, hz]
  have hle' : ∀ a ∈ rep E w, (a : ℕ) ≤ j + 1 := fun a ha ↦ by
    have := (mem_rep.1 ha).2
    simp only [hw, List.mem_append, List.mem_singleton] at this
    rcases this with h | rfl | h
    · exact (hle a h).trans (Nat.le_succ j)
    · rfl
    · exact (hle a h).trans (Nat.le_succ j)
  have hmem' : ∃ a ∈ rep E w, (a : ℕ) = j + 1 := ⟨c, mem_rep.2 ⟨hE, by simp [hw]⟩, rfl⟩
  refine ⟨rep E w, rep_ne_nil hE hw0, hle', hmem', evalFrom_rep_idem A w, fun u hu ↦ ?_⟩
  -- the state is fixed by `z`, since reading `rep E w` ends by reading `z`
  have hfix : A.evalFrom (A.eval u) z = A.eval u := by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hE
    have : A.eval u = A.evalFrom (A.evalFrom (A.evalFrom (A.eval u) (rep e w)) (z ++ [c])) z := by
      conv_lhs => rw [← hu, evalFrom_rep, he, Function.iterate_succ_apply', ← evalFrom_rep]
      rw [hw, ← List.append_assoc, DFA.evalFrom_of_append]
    rw [this, hidem]
  have h1 := hmax u hfix
  have h2 := loopMax_mod_two hL hz hfix hle hmem
  have h3 := loopMax_mod_two hL (rep_ne_nil hE hw0) hu hle' hmem'
  have h4 : loopMax A Ω (A.eval u) z ≤ loopMax A Ω (A.eval u) (rep E w) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hE
    rw [he, rep_succ, hw, List.append_assoc]
    exact loopMax_le_append A Ω _ z _
  omega

/-- **3.3 of roadmap 3371.** The parity hierarchy is strict: no finite deterministic parity
automaton with priorities between `1` and `k + 1` accepts the infinite words over `{0, …, k}`
whose largest letter occurring infinitely often is even. -/
theorem parityLanguage_ne_parityWins [Finite σ] (k : ℕ) (A : DFA (Fin (k + 1)) σ)
    (Ω : σ → ℕ) (hΩ : ∀ q, Ω q ∈ Set.Icc 1 (k + 1)) :
    parityLanguage A Ω ≠ {x | ParityWins 0 fun n ↦ (x n : ℕ)} := by
  intro hL
  cases nonempty_fintype σ
  have hP : ∀ j ≤ k, Pumped A Ω j := fun j ↦ by
    induction j with
    | zero => exact fun _ ↦ pumped_zero A Ω fun q ↦ (hΩ q).1
    | succ j ih => exact fun hj ↦ pumped_succ hL hj (ih (by omega))
  obtain ⟨z, hz, hle, hmem, hidem, hmax⟩ := hP k le_rfl
  have hfix : A.evalFrom (A.eval z) z = A.eval z := hidem A.start
  have h1 := hmax z hfix
  have h2 := loopMax_mod_two hL hz hfix hle hmem
  have h3 : loopMax A Ω (A.eval z) z ≤ k + 1 := Finset.sup_le fun i _ ↦ (hΩ _).2
  omega

end Hierarchy

end DFA
