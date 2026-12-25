module

public import MusicConjectures.Paths.StepBlocks

/-!
# A check for starts and blocks

`StepBlocks.lean` asks that each colour of a start is in one piece, and that each strand of a block
leaves it at the place where it enters. Here a walk shows it. `trace` follows a list of moves and
keeps the places that it meets; it stops at a move whose edge has another colour.

* `one_of_trace`: a walk that meets every place of the start.
* `passes_of_trace`: walks that go through the block, one from each edge that enters.
* `Stock`: a start and a block as lists of numbers, `Stock.Good` what the kernel checks, and
  **`Stock.Good.isHamiltonDecomposableInto`** three Hamilton cycles for every number of blocks.

The stocks are in `StepBlockStocks1.lean` and `StepBlockStocks2.lean`.
-/

@[expose] public section

namespace StepBlocks

open SimpleGraph

universe v

variable {H : Type*} [AddCommGroup H] (e : Fin 3 → H) (up : Fin 3 → Bool)

instance [Fintype H] (κ r : Row H) : Decidable (Two e up κ r) := by unfold Two; infer_instance

/-- One move from the place `a.2` of the layer `a.1`: `2 i` along the step `i`, `2 i + 1` against
it. With `s`, also `6` from the layer `n` to the layer `0`, and `7` back. -/
def go (w : ℕ → Row H) (n : ℕ) (s : Option H) (c : Fin 3) (m : ℕ) (a : ℕ × H) : Option (ℕ × H) :=
  if m < 6 then
    let i : Fin 3 := Fin.ofNat 3 (m / 2)
    let j := (up i).toNat
    if m % 2 = 0 then if a.1 < n ∧ w a.1 i a.2 = c then some (a.1 + j, a.2 + e i) else none
    else if j ≤ a.1 ∧ a.1 - j < n ∧ w (a.1 - j) i (a.2 - e i) = c then some (a.1 - j, a.2 - e i)
      else none
  else match s with
    | none => none
    | some s => if m = 6 then if a.1 = n then some (0, a.2 + s) else none
      else if a.1 = 0 then some (n, a.2 - s) else none

/-- The places met from `a`, `a` included. -/
def trace (w : ℕ → Row H) (n : ℕ) (s : Option H) (c : Fin 3) : List ℕ → ℕ × H → List (ℕ × H)
  | [], a => [a]
  | m :: ms, a => a :: match go e up w n s c m a with
    | none => []
    | some b => trace w n s c ms b

variable {e up} {w : ℕ → Row H} {n : ℕ} {c : Fin 3} {F : ℕ → H → Prop}

theorem go_eq {s : Option H} (hF : Keeps e up w n c F)
    (hs : ∀ t ∈ s, ∀ p, F n p = F 0 (p + t)) {m : ℕ} {a b : ℕ × H}
    (h : go e up w n s c m a = some b) : F b.1 b.2 = F a.1 a.2 := by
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
        rwa [Nat.sub_add_cancel h3.1, sub_add_cancel] at this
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
          have := hs s rfl (a.2 - s)
          rw [sub_add_cancel] at this
          rw [this, h3]
        · cases h

theorem trace_eq {s : Option H} (hF : Keeps e up w n c F)
    (hs : ∀ t ∈ s, ∀ p, F n p = F 0 (p + t)) {ms : List ℕ} {a b : ℕ × H}
    (h : b ∈ trace e up w n s c ms a) : F b.1 b.2 = F a.1 a.2 := by
  induction ms generalizing a with
  | nil => obtain rfl := List.mem_singleton.1 h; rfl
  | cons m ms ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · cases k : go e up w n s c m a with
      | none => simp [k] at h
      | some a' =>
        rw [k] at h
        exact (ih h).trans (go_eq hF hs k)

/-- A walk that meets every place shows that the colour is in one piece. -/
theorem one_of_trace {s : H} {ms : List ℕ}
    (h : ∀ l < n, ∀ q, (l, q) ∈ trace e up w n (some s) c ms (0, 0)) : One e up w n s c :=
  fun _ hF hs l hl q => trace_eq hF (fun t ht p => by
    obtain rfl := Option.some.inj ht; exact hs p) (h l hl q)

/-- Walks through the block, `T i p` from the edge that enters along the step `i` from the place
`p`. -/
theorem passes_of_trace {κ : Row H} (T : Fin 3 → H → List ℕ)
    (h : ∀ i p, up i = true → κ i p = c →
      (n, p + e i) ∈ trace e up w n none c (T i p) (0, p + e i))
    (h' : ∀ l < n, ∀ q, ∃ i p, up i = true ∧ κ i p = c ∧
      (l, q) ∈ trace e up w n none c (T i p) (0, p + e i)) : Passes e up w n κ c := by
  intro F hF
  have hs : ∀ t ∈ (none : Option H), ∀ p, F n p = F 0 (p + t) := by simp
  refine ⟨fun i p hi hc => (trace_eq hF hs (h i p hi hc)).symm, fun l hl q => ?_⟩
  obtain ⟨i, p, hi, hc, k⟩ := h' l hl q
  exact ⟨i, p, hi, hc, trace_eq hF hs k⟩

/-- A start and a block, with layers `ZMod (k + 1) × ZMod (m + 1)`, as numbers. -/
structure Stock where
  /-- One less than the size of the first note clock. -/
  k : ℕ
  /-- One less than the size of the second. -/
  m : ℕ
  /-- The places of the three steps; for a step that climbs, less the direction `z`. -/
  e : Fin 3 → ℕ × ℕ
  /-- The steps that climb. -/
  up : Fin 3 → Bool
  /-- The place where the layers close. -/
  s : ℕ × ℕ
  /-- The number of layers of the start. -/
  n : ℕ
  /-- The number of layers of the block. -/
  d : ℕ
  /-- The colours of the start: the layer, the step, the place. -/
  start : List (List (List ℕ))
  /-- The colours of the block. -/
  block : List (List (List ℕ))
  /-- For each colour, a walk that meets every place of the start. -/
  tour : Fin 3 → List ℕ
  /-- For each step that climbs and each place, a walk through the block. -/
  strand : Fin 3 → List (List ℕ)

namespace Stock

variable (T : Stock)

/-- A layer. -/
abbrev Q : Type := ZMod (T.k + 1) × ZMod (T.m + 1)

/-- The number of a place in the lists. -/
def index (p : T.Q) : ℕ := p.1.val * (T.m + 1) + p.2.val

/-- The place of a step. -/
def step (i : Fin 3) : T.Q := ((T.e i).1, (T.e i).2)

/-- Where the layers close. -/
def close : T.Q := (T.s.1, T.s.2)

/-- The rows of a list. -/
def word (L : List (List (List ℕ))) (l : ℕ) : Row T.Q := fun i p =>
  Fin.ofNat 3 (((L.getD l []).getD i.val []).getD (T.index p) 0)

/-- The walk from an edge that enters the block. -/
def through (i : Fin 3) (p : T.Q) : List ℕ := (T.strand i).getD (T.index p) []

/-- The start and the block end with the same colours, and each place has two edges of each
colour. -/
def Regular : Prop :=
  (∀ i, T.up i = true → ∀ p, T.word T.start (T.n - 1) i p = T.word T.block (T.d - 1) i p) ∧
  (∀ l < T.n, Two T.step T.up (below (T.word T.start) T.n T.close l) (T.word T.start l)) ∧
  ∀ l < T.d, Two T.step T.up (if l = 0 then T.word T.block (T.d - 1) else T.word T.block (l - 1))
    (T.word T.block l)

/-- The walks of the start meet every place. -/
def Joined : Prop := ∀ c, ∀ l < T.n, ∀ q,
  (l, q) ∈ trace T.step T.up (T.word T.start) T.n (some T.close) c (T.tour c) (0, 0)

/-- The walk through the block from an edge that enters. -/
def pass (i : Fin 3) (p : T.Q) : List (ℕ × T.Q) :=
  trace T.step T.up (T.word T.block) T.d none (T.word T.block (T.d - 1) i p) (T.through i p)
    (0, p + T.step i)

/-- The place `q` of the layer `l` of the block is on a walk of the colour `c`. -/
def Met (c : Fin 3) (l : ℕ) (q : T.Q) : Prop :=
  ∃ i, ∃ p : T.Q, T.up i = true ∧ T.word T.block (T.d - 1) i p = c ∧ (l, q) ∈ T.pass i p

instance (c : Fin 3) (l : ℕ) (q : T.Q) : Decidable (T.Met c l q) := by
  unfold Met
  infer_instance

/-- The walks through the block leave it where they enter, and meet every place. -/
def Crossed : Prop :=
  (∀ i, T.up i = true → ∀ p, (T.d, p + T.step i) ∈ T.pass i p) ∧
  ∀ c, ∀ l < T.d, ∀ q, T.Met c l q

instance : Decidable T.Regular := by unfold Regular; infer_instance

instance : Decidable T.Joined := by unfold Joined; infer_instance

instance : Decidable T.Crossed := by unfold Crossed; infer_instance

/-- What the kernel checks. -/
def Good : Prop := 0 < T.n ∧ 0 < T.d ∧ T.Regular ∧ T.Joined ∧ T.Crossed

instance : Decidable T.Good := by unfold Good; infer_instance

variable {T} {A : Type v} [AddCommGroup A] [Finite A] {u : Fin 3 → A} {z : A} {ι : T.Q →+ A}

/-- **A start and a block that the kernel has checked**: three Hamilton cycles on every group with
these layers, for any number `k` of blocks. -/
theorem Good.isHamiltonDecomposableInto (h : T.Good) (k : ℕ) (six : Function.Injective (val u))
    (hu : ∀ i, u i = (T.up i).toNat • z + ι (T.step i)) (hz : (T.n + k * T.d) • z = ι T.close)
    (card : Nat.card A = (T.n + k * T.d) * ((T.k + 1) * (T.m + 1)))
    (gen : AddSubgroup.closure (Set.range u) = ⊤) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph (Set.range u)) 3 := by
  obtain ⟨hn, hd, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  exact isHamiltonDecomposableInto_of_block ⟨h2, fun c => one_of_trace (h4 c)⟩ hn
    (κ := T.word T.block (T.d - 1)) (fun i hi => funext (h1 i hi))
    ⟨hd, fun _ _ => rfl, h3, fun c => passes_of_trace T.through
      (fun i p hi hc => by have := h5 i hi p; rwa [pass, hc] at this) fun l hl q => by
        obtain ⟨i, p, hi, hc, k⟩ := h6 c l hl q
        exact ⟨i, p, hi, hc, by rwa [pass, hc] at k⟩⟩ k six hu hz
    (by rw [card]; simp) gen

end Stock

end StepBlocks
