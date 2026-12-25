module

public import MusicConjectures.Paths.TurnBlocks

/-!
# A check for starts and blocks whose steps permute a layer

The walks of `StepBlockCheck.lean`, for `TurnBlocks.lean`. The layer is that of two steps `a`
and `b` equal to their own opposite: `0`, `a`, `b`, `a + b`, numbered 0 to 3, so that the sum is
the exclusive or. The first step climbs, the second climbs and adds the place `x`, the third
goes round `0`, `a`, `a + b`, `b`.

* `Turn`: a start and a block as lists of numbers, `Turn.Good` what the kernel checks.
* `Turn.Good.start`, `Turn.Good.block`: what `TurnBlocks.isHamiltonDecomposableInto_of_block`
  asks.
-/

@[expose] public section

namespace TurnBlocks

open SimpleGraph StepBlocks

variable {H : Type*} (π : Fin 3 → Equiv.Perm H) (up : Fin 3 → Bool)

instance [Fintype H] (κ r : Row H) : Decidable (Two π up κ r) := by unfold Two; infer_instance

/-- One move from the place `a.2` of the layer `a.1`: `2 i` along the step `i`, `2 i + 1` against
it. With `s`, also `6` from the layer `n` to the layer `0`, and `7` back. -/
def go (w : ℕ → Row H) (n : ℕ) (s : Option (Equiv.Perm H)) (c : Fin 3) (m : ℕ) (a : ℕ × H) :
    Option (ℕ × H) :=
  if m < 6 then
    let i : Fin 3 := Fin.ofNat 3 (m / 2)
    let j := (up i).toNat
    if m % 2 = 0 then if a.1 < n ∧ w a.1 i a.2 = c then some (a.1 + j, π i a.2) else none
    else if j ≤ a.1 ∧ a.1 - j < n ∧ w (a.1 - j) i ((π i).symm a.2) = c then
      some (a.1 - j, (π i).symm a.2)
      else none
  else match s with
    | none => none
    | some s => if m = 6 then if a.1 = n then some (0, s a.2) else none
      else if a.1 = 0 then some (n, s.symm a.2) else none

/-- The places met from `a`, `a` included. -/
def trace (w : ℕ → Row H) (n : ℕ) (s : Option (Equiv.Perm H)) (c : Fin 3) :
    List ℕ → ℕ × H → List (ℕ × H)
  | [], a => [a]
  | m :: ms, a => a :: match go π up w n s c m a with
    | none => []
    | some b => trace w n s c ms b

variable {π up} {w : ℕ → Row H} {n : ℕ} {c : Fin 3} {F : ℕ → H → Prop}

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
theorem passes_of_trace {κ : Row H} (T : Fin 3 → H → List ℕ)
    (h : ∀ i p, up i = true → κ i p = c →
      (n, π i p) ∈ trace π up w n none c (T i p) (0, π i p))
    (h' : ∀ l < n, ∀ q, ∃ i p, up i = true ∧ κ i p = c ∧
      (l, q) ∈ trace π up w n none c (T i p) (0, π i p)) : Passes π up w n κ c := by
  intro F hF
  have hs : ∀ t ∈ (none : Option (Equiv.Perm H)), ∀ p, F n p = F 0 (t p) := by simp
  refine ⟨fun i p hi hc => (trace_eq hF hs (h i p hi hc)).symm, fun l hl q => ?_⟩
  obtain ⟨i, p, hi, hc, k⟩ := h' l hl q
  exact ⟨i, p, hi, hc, trace_eq hF hs k⟩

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

/-- The steps that climb: the first two. -/
def climb : Fin 3 → Bool := ![true, true, false]

/-- The three steps on a layer. -/
def turns (x : Fin 4) : Fin 3 → Equiv.Perm (Fin 4) := ![plus 0, plus x, round]

/-- A start and a block, as numbers. -/
structure Turn where
  /-- What the second step adds to the first. -/
  x : Fin 4
  /-- The place where the layers close. -/
  c : Fin 4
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

variable (T : Turn)

/-- The rows of a list. -/
def word (L : List (List (List ℕ))) (l : ℕ) : Row (Fin 4) := fun i p =>
  Fin.ofNat 3 (((L.getD l []).getD i.val []).getD p.val 0)

/-- The colours at the end of the block. -/
def last : Row (Fin 4) := word T.block (T.d - 1)

/-- The walk through the block from an edge that enters. -/
def pass (i : Fin 3) (p : Fin 4) : List (ℕ × Fin 4) :=
  trace (turns T.x) climb (word T.block) T.d none (T.last i p)
    ((T.strand.getD i.val []).getD p.val []) (0, turns T.x i p)

/-- The start and the block end with the same colours, and each place has two edges of each
colour. -/
def Regular : Prop :=
  (∀ i, climb i = true → ∀ p, word T.start (T.n - 1) i p = T.last i p) ∧
  (∀ l < T.n, Two (turns T.x) climb (below (turns T.x) (word T.start) T.n (plus T.c) l)
    (word T.start l)) ∧
  ∀ l < T.d, Two (turns T.x) climb (if l = 0 then T.last else word T.block (l - 1)) (word T.block l)

/-- The walks of the start meet every place. -/
def Joined : Prop := ∀ c : Fin 3, ∀ l < T.n, ∀ q,
  (l, q) ∈ trace (turns T.x) climb (word T.start) T.n (some (plus T.c)) c
    (T.tour.getD c.val []) (0, 0)

/-- The place `q` of the layer `l` of the block is on a walk of the colour `c`. -/
def Met (c : Fin 3) (l : ℕ) (q : Fin 4) : Prop :=
  ∃ i, ∃ p, climb i = true ∧ T.last i p = c ∧ (l, q) ∈ T.pass i p

instance (c : Fin 3) (l : ℕ) (q : Fin 4) : Decidable (T.Met c l q) := by
  unfold Met
  infer_instance

/-- The walks through the block leave it where they enter, and meet every place. -/
def Crossed : Prop :=
  (∀ i, climb i = true → ∀ p, (T.d, turns T.x i p) ∈ T.pass i p) ∧
  ∀ c, ∀ l < T.d, ∀ q, T.Met c l q

instance : Decidable T.Regular := by unfold Regular; infer_instance

instance : Decidable T.Joined := by unfold Joined; infer_instance

instance : Decidable T.Crossed := by unfold Crossed; infer_instance

/-- What the kernel checks. -/
def Good : Prop := 0 < T.n ∧ 0 < T.d ∧ T.Regular ∧ T.Joined ∧ T.Crossed

instance : Decidable T.Good := by unfold Good; infer_instance

variable {T}

theorem Good.start (h : T.Good) :
    TurnBlocks.Good (turns T.x) climb 0 (word T.start) T.n (plus T.c) :=
  ⟨h.2.2.1.2.1, fun c => one_of_trace (h.2.2.2.1 c)⟩

theorem Good.block (h : T.Good) : Block (turns T.x) climb (word T.block) T.d T.last :=
  ⟨h.2.1, fun _ _ => rfl, h.2.2.1.2.2, fun c => passes_of_trace
    (fun i p => (T.strand.getD i.val []).getD p.val [])
    (fun i p hi hc => by have := h.2.2.2.2.1 i hi p; rwa [pass, hc] at this) fun l hl q => by
      obtain ⟨i, p, hi, hc, k⟩ := h.2.2.2.2.2 c l hl q
      exact ⟨i, p, hi, hc, by rwa [pass, hc] at k⟩⟩

end Turn

end TurnBlocks
