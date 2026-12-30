module

public import KnownResultsPaperLib.Combinatorics.Graph.TurnBlocks
public import MusicConjectures.Paths.StepBlocks

/-!
# A check for starts and blocks whose steps permute a layer

The walks of `StepBlockCheck.lean`, for `TurnBlocks.lean`: any layer `H`, any number of steps.

* `Turn`: a start and a block as lists of numbers, `Turn.Good` what the kernel checks, and
  **`Turn.Good.isHamiltonDecomposableInto`**: Hamilton cycles for every number of blocks.
* `plus`, `round`: the layer of two steps `a` and `b` equal to their own opposite: `0`, `a`,
  `b`, `a + b`, numbered 0 to 3, so that the sum is the exclusive or.
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph

variable {ν : ℕ}

variable [NeZero ν] {H : Type*} (π : Fin ν → Equiv.Perm H) (up : Fin ν → Bool)

instance [Fintype H] (κ r : Row ν H) : Decidable (Two π up κ r) := by unfold Two; infer_instance

/-- One move from the place `a.2` of the layer `a.1`: `2 i` along the step `i`, `2 i + 1` against
it. With `s`, also `2 ν` from the layer `n` to the layer `0`, and `2 ν + 1` back. -/
def go (w : ℕ → Row ν H) (n : ℕ) (s : Option (Equiv.Perm H)) (c : Fin ν) (m : ℕ) (a : ℕ × H) :
    Option (ℕ × H) :=
  if m < 2 * ν then
    let i : Fin ν := Fin.ofNat ν (m / 2)
    let j := (up i).toNat
    if m % 2 = 0 then if a.1 < n ∧ w a.1 i a.2 = c then some (a.1 + j, π i a.2) else none
    else if j ≤ a.1 ∧ a.1 - j < n ∧ w (a.1 - j) i ((π i).symm a.2) = c then
      some (a.1 - j, (π i).symm a.2)
      else none
  else match s with
    | none => none
    | some s => if m = 2 * ν then if a.1 = n then some (0, s a.2) else none
      else if a.1 = 0 then some (n, s.symm a.2) else none

/-- The places met from `a`, `a` included. -/
def trace (w : ℕ → Row ν H) (n : ℕ) (s : Option (Equiv.Perm H)) (c : Fin ν) :
    List ℕ → ℕ × H → List (ℕ × H)
  | [], a => [a]
  | m :: ms, a => a :: match go π up w n s c m a with
    | none => []
    | some b => trace w n s c ms b

variable {π up} {w : ℕ → Row ν H} {n : ℕ} {c : Fin ν} {F : ℕ → H → Prop}

theorem go_eq {s : Option (Equiv.Perm H)} (hF : Keeps π up w n c F)
    (hs : ∀ t ∈ s, ∀ p, F n p = F 0 (t p)) {m : ℕ} {a b : ℕ × H}
    (h : go π up w n s c m a = some b) : F b.1 b.2 = F a.1 a.2 := by
  unfold go at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · next h3 =>
        obtain rfl := Option.some.inj h
        exact (hF _ h3.1 _ _ h3.2).symm
      · cases h
    · split at h
      · next h3 =>
        obtain rfl := Option.some.inj h
        have := hF _ h3.2.1 _ _ h3.2.2
        rwa [Nat.sub_add_cancel h3.1, Equiv.apply_symm_apply] at this
      · cases h
  · cases s with
    | none => cases h
    | some s =>
      dsimp only at h
      split at h
      · split at h
        · next h3 =>
          obtain rfl := Option.some.inj h
          have := hs s rfl a.2
          rw [← h3] at this
          exact this.symm
        · cases h
      · split at h
        · next h3 =>
          obtain rfl := Option.some.inj h
          have := hs s rfl (s.symm a.2)
          rw [Equiv.apply_symm_apply] at this
          rw [this, h3]
        · cases h

theorem trace_eq {s : Option (Equiv.Perm H)} (hF : Keeps π up w n c F)
    (hs : ∀ t ∈ s, ∀ p, F n p = F 0 (t p)) {ms : List ℕ} {a b : ℕ × H}
    (h : b ∈ trace π up w n s c ms a) : F b.1 b.2 = F a.1 a.2 := by
  induction ms generalizing a with
  | nil => obtain rfl := List.mem_singleton.1 h; rfl
  | cons m ms ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · cases k : go π up w n s c m a with
      | none => simp [k] at h
      | some a' =>
        rw [k] at h
        exact (ih h).trans (go_eq hF hs k)

/-- A walk that meets every place shows that the colour is in one piece. -/
theorem one_of_trace {o : H} {s : Equiv.Perm H} {ms : List ℕ}
    (h : ∀ l < n, ∀ q, (l, q) ∈ trace π up w n (some s) c ms (0, o)) : One π up o w n s c :=
  fun _ hF hs l hl q => trace_eq hF (fun t ht p => by
    obtain rfl := Option.some.inj ht; exact hs p) (h l hl q)

/-- Walks through the block, `T i p` from the edge that enters along the step `i` from the place
`p`. -/
theorem passes_of_trace {κ : Row ν H} (T : Fin ν → H → List ℕ)
    (h : ∀ i p, up i = true → κ i p = c →
      (n, π i p) ∈ trace π up w n none c (T i p) (0, π i p))
    (h' : ∀ l < n, ∀ q, ∃ i p, up i = true ∧ κ i p = c ∧
      (l, q) ∈ trace π up w n none c (T i p) (0, π i p)) : Passes π up w n κ c := by
  intro F hF
  have hs : ∀ t ∈ (none : Option (Equiv.Perm H)), ∀ p, F n p = F 0 (t p) := by simp
  refine ⟨fun i p hi hc => (trace_eq hF hs (h i p hi hc)).symm, fun l hl q => ?_⟩
  obtain ⟨i, p, hi, hc, k⟩ := h' l hl q
  exact ⟨i, p, hi, hc, trace_eq hF hs k⟩

/-- A start and a block, as numbers. -/
structure Turn where
  /-- The number of layers of the start. -/
  n : ℕ
  /-- The number of layers of the block. -/
  d : ℕ
  /-- The colours of the start: the layer, the step, the place. -/
  start : List (List (List ℕ))
  /-- The colours of the block. -/
  block : List (List (List ℕ))
  /-- For each colour, a walk that meets every place of the start. -/
  tour : List (List ℕ)
  /-- For each step that climbs and each place, a walk through the block. -/
  strand : List (List (List ℕ))

namespace Turn

/-- The rows of a list, when `num` numbers the places of a layer. -/
def word (ν : ℕ) [NeZero ν] (num : H → ℕ) (L : List (List (List ℕ))) (l : ℕ) : Row ν H := fun i p =>
  Fin.ofNat ν (((L.getD l []).getD i.val []).getD (num p) 0)

variable (T : Turn) (π : Fin ν → Equiv.Perm H) (up : Fin ν → Bool) (s : Equiv.Perm H) (o : H)
  (num : H → ℕ)

/-- The colours at the end of the block. -/
def last (ν : ℕ) [NeZero ν] : Row ν H := word ν num T.block (T.d - 1)

section decide

variable [DecidableEq H]

/-- The walk through the block from an edge that enters. -/
def pass (i : Fin ν) (p : H) : List (ℕ × H) :=
  trace π up (word ν num T.block) T.d none (T.last num ν i p)
    ((T.strand.getD i.val []).getD (num p) []) (0, π i p)

/-- The start and the block end with the same colours, and each place has two edges of each
colour. -/
def Regular : Prop :=
  (∀ i, up i = true → ∀ p, word ν num T.start (T.n - 1) i p = T.last num ν i p) ∧
  (∀ l < T.n, Two π up (below π (word ν num T.start) T.n s l) (word ν num T.start l)) ∧
  ∀ l < T.d, Two π up (if l = 0 then T.last num ν else word ν num T.block (l - 1))
    (word ν num T.block l)

/-- The walks of the start meet every place. -/
def Joined : Prop := ∀ c : Fin ν, ∀ l < T.n, ∀ q,
  (l, q) ∈ trace π up (word ν num T.start) T.n (some s) c (T.tour.getD c.val []) (0, o)

/-- The place `q` of the layer `l` of the block is on a walk of the colour `c`. -/
def Met (c : Fin ν) (l : ℕ) (q : H) : Prop :=
  ∃ i, ∃ p, up i = true ∧ T.last num ν i p = c ∧ (l, q) ∈ T.pass π up num i p

/-- The walks through the block leave it where they enter, and meet every place. -/
def Crossed : Prop :=
  (∀ i, up i = true → ∀ p, (T.d, π i p) ∈ T.pass π up num i p) ∧
  ∀ c, ∀ l < T.d, ∀ q, T.Met π up num c l q

/-- What the kernel checks: `π` and `up` are the steps, `s` the closing, `o` a place. -/
def Good : Prop :=
  0 < T.n ∧ 0 < T.d ∧ T.Regular π up s num ∧ T.Joined π up s o num ∧ T.Crossed π up num

variable [Fintype H]

instance (c : Fin ν) (l : ℕ) (q : H) : Decidable (T.Met π up num c l q) := by
  unfold Met
  infer_instance

instance : Decidable (T.Regular π up s num) := by unfold Regular; infer_instance

instance : Decidable (T.Joined π up s o num) := by unfold Joined; infer_instance

instance : Decidable (T.Crossed π up num) := by unfold Crossed; infer_instance

instance : Decidable (T.Good π up s o num) := by unfold Good; infer_instance

end decide

variable {T π up s o num}

theorem Good.start (h : T.Good π up s o num) : TurnBlocks.Good π up o (word ν num T.start) T.n s :=
  ⟨h.2.2.1.2.1, fun c => one_of_trace (h.2.2.2.1 c)⟩

theorem Good.block (h : T.Good π up s o num) :
    Block π up (word ν num T.block) T.d (T.last num ν) :=
  ⟨h.2.1, fun _ _ => rfl, h.2.2.1.2.2, fun c => passes_of_trace
    (fun i p => (T.strand.getD i.val []).getD (num p) [])
    (fun i p hi hc => by have := h.2.2.2.2.1 i hi p; rwa [pass, hc] at this) fun l hl q => by
      obtain ⟨i, p, hi, hc, k⟩ := h.2.2.2.2.2 c l hl q
      exact ⟨i, p, hi, hc, by rwa [pass, hc] at k⟩⟩

/-- **A start and a block that the kernel has checked**, for any number `k` of blocks. -/
theorem Good.isHamiltonDecomposableInto {A : Type*} [Finite A] {G : SimpleGraph A}
    {P : Fin ν → Equiv.Perm A} (h : T.Good π up s o num) (k : ℕ) (f : ℕ → H → A)
    (bij : Function.Bijective fun a : Fin (T.n + k * T.d) × H => f a.1 a.2)
    (hs : ∀ p, f (T.n + k * T.d) p = f 0 (s p))
    (hP : ∀ l < T.n + k * T.d, ∀ i p, P i (f l p) = f (l + (up i).toNat) (π i p))
    (hG : ∀ x y, G.Adj x y ↔ ∃ m, y = move P x m) (inj : ∀ x, Function.Injective (move P x)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto G ν :=
  isHamiltonDecomposableInto_of_block h.start h.1 (fun i hi => funext (h.2.2.1.1 i hi)) h.block k f
    bij hs hP hG inj

end Turn

/-! ### The layer of two steps equal to their own opposite -/

/-- Adding the place `x`. -/
def plus (x : Fin 4) : Equiv.Perm (Fin 4) where
  toFun p := p ^^^ x
  invFun p := p ^^^ x
  left_inv := by decide +revert
  right_inv := by decide +revert

/-- One place on, round `0`, `a`, `a + b`, `b`. -/
def round : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- Of three steps, the first two climb. -/
def climb : Fin 3 → Bool := ![true, true, false]

/-- Of two steps, the first climbs. -/
def climbOne : Fin 2 → Bool := ![true, false]

/-- On a layer, the first of the two steps changes nothing and the second goes round. -/
def turnsOne : Fin 2 → Equiv.Perm (Fin 4) := ![Equiv.refl _, round]

/-- On a layer, the second of the three steps adds `x` and the third goes round. -/
def turns (x : Fin 4) : Fin 3 → Equiv.Perm (Fin 4) := ![plus 0, plus x, round]

end TurnBlocks
