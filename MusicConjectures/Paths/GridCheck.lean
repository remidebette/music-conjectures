module

public import MusicConjectures.Paths.GridBlocks

/-!
# A check for four pieces that grow in two directions

The pieces of `GridBlocks.lean` as lists of numbers. The walks of `StepBlockCheck.lean` serve the
start and the two blocks, the columns read as rows. The tile has walks of its own (`traceG`).

* `Quad.Good`: what the kernel checks.
* **`Quad.Good.pieces`**: the four pieces, for `Pieces.isHamiltonDecomposableInto`.

The pieces are in `GridQuads.lean`.
-/

@[expose] public section

namespace GridBlocks

open SimpleGraph StepBlocks

variable {K : Type*} [AddCommGroup K] (e : Fin 3 → K) (up side : Fin 3 → Bool)

/-- One move in a tile from the row `a.1`, the column `a.2.1` and the place `a.2.2`: `2 i` along the
step `i`, any other number against the step `m / 2`. -/
def goG (C : Table K) (R d : ℕ) (c : Fin 3) (m : ℕ) (a : ℕ × ℕ × K) : Option (ℕ × ℕ × K) :=
  let i : Fin 3 := Fin.ofNat 3 (m / 2)
  let x := (up i).toNat
  let y := (side i).toNat
  if m % 2 = 0 then
    if a.1 < R ∧ a.2.1 < d ∧ C a.1 a.2.1 i a.2.2 = c then some (a.1 + x, a.2.1 + y, a.2.2 + e i)
    else none
  else if x ≤ a.1 ∧ y ≤ a.2.1 ∧ a.1 - x < R ∧ a.2.1 - y < d ∧
      C (a.1 - x) (a.2.1 - y) i (a.2.2 - e i) = c then some (a.1 - x, a.2.1 - y, a.2.2 - e i)
    else none

/-- The places met from `a`, `a` included. -/
def traceG (C : Table K) (R d : ℕ) (c : Fin 3) : List ℕ → ℕ × ℕ × K → List (ℕ × ℕ × K)
  | [], a => [a]
  | m :: ms, a => a :: match goG e up side C R d c m a with
    | none => []
    | some b => traceG C R d c ms b

variable {e up side} {C : Table K} {R d : ℕ} {c : Fin 3} {F : ℕ → ℕ → K → Prop}

theorem goG_eq (hF : KeepsG e up side C R d c F) {m : ℕ} {a b : ℕ × ℕ × K}
    (h : goG e up side C R d c m a = some b) : F b.1 b.2.1 b.2.2 = F a.1 a.2.1 a.2.2 := by
  unfold goG at h
  dsimp only at h
  split at h
  · split at h
    · next h3 =>
      obtain rfl := Option.some.inj h
      exact (hF _ h3.1 _ h3.2.1 _ _ h3.2.2).symm
    · cases h
  · split at h
    · next h3 =>
      obtain rfl := Option.some.inj h
      have := hF _ h3.2.2.1 _ h3.2.2.2.1 _ _ h3.2.2.2.2
      rwa [Nat.sub_add_cancel h3.1, Nat.sub_add_cancel h3.2.1, sub_add_cancel] at this
    · cases h

theorem traceG_eq (hF : KeepsG e up side C R d c F) {ms : List ℕ} {a b : ℕ × ℕ × K}
    (h : b ∈ traceG e up side C R d c ms a) : F b.1 b.2.1 b.2.2 = F a.1 a.2.1 a.2.2 := by
  induction ms generalizing a with
  | nil => obtain rfl := List.mem_singleton.1 h; rfl
  | cons m ms ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · cases k : goG e up side C R d c m a with
      | none => simp [k] at h
      | some a' =>
        rw [k] at h
        exact (ih h).trans (goG_eq hF k)

instance [Fintype K] (T : Table K) (R M : ℕ) : Decidable (TwoG e up side T R M) := by
  unfold TwoG
  infer_instance

/-- Four pieces with `K = ZMod (k + 1)`, as numbers. -/
structure Quad where
  /-- One less than the size of `K`. -/
  k : ℕ
  /-- One less than the number of rows of the start. -/
  r : ℕ
  /-- One less than the number of columns of the start. -/
  m : ℕ
  /-- The number of rows to insert. -/
  d' : ℕ
  /-- The number of columns to insert. -/
  d : ℕ
  /-- The places of the steps in `K`. -/
  e : Fin 3 → ℕ
  /-- The steps that go up one row. -/
  up : Fin 3 → Bool
  /-- The steps that go to the next column. -/
  side : Fin 3 → Bool
  /-- The start: for each row and step, the colours by column and place. -/
  S : List (List (List ℕ))
  /-- The columns to insert. -/
  D : List (List (List ℕ))
  /-- The rows to insert. -/
  B : List (List (List ℕ))
  /-- The tile. -/
  C : List (List (List ℕ))
  /-- For each colour, a walk that meets every place of the start. -/
  tour : Fin 3 → List ℕ
  /-- Walks through the columns, by step, then row and place. -/
  strandD : Fin 3 → List (List ℕ)
  /-- Walks through the rows, by step, then column and place. -/
  strandB : Fin 3 → List (List ℕ)
  /-- Walks through the tile to the right. -/
  right : Fin 3 → List (List ℕ)
  /-- Walks through the tile upwards. -/
  above : Fin 3 → List (List ℕ)

namespace Quad

variable (T : Quad)

/-- The fixed group. -/
abbrev G : Type := ZMod (T.k + 1)

/-- The places of the steps. -/
def step (i : Fin 3) : T.G := (T.e i : T.G)

/-- A list as a table. -/
def table (L : List (List (List ℕ))) : Table T.G := fun r j i q =>
  Fin.ofNat 3 (((L.getD r []).getD i.val []).getD (j * (T.k + 1) + q.val) 0)

/-- A walk from a list. -/
def path (L : Fin 3 → List (List ℕ)) (i : Fin 3) (j : ℕ) (q : T.G) : List ℕ :=
  (L i).getD (j * (T.k + 1) + q.val) []

/-- The walk through a block of `n` rows and `w + 1` columns. -/
def pass (up side : Fin 3 → Bool) (X : Table T.G) (L : Fin 3 → List (List ℕ)) (n w : ℕ) (i : Fin 3)
    (p : ZMod (w + 1) × T.G) : List (ℕ × ZMod (w + 1) × T.G) :=
  trace (along T.step side (w + 1)) up (rows X (w + 1)) n none (rows X (w + 1) (n - 1) i p)
    (T.path L i p.1.val p.2) (0, p + along T.step side (w + 1) i)

/-- The place `p` of the row `l` is on a walk of the colour `c`. -/
def Met (up side : Fin 3 → Bool) (X : Table T.G) (L : Fin 3 → List (List ℕ)) (n w : ℕ) (c : Fin 3)
    (l : ℕ) (p : ZMod (w + 1) × T.G) : Prop :=
  ∃ i, ∃ p' : ZMod (w + 1) × T.G, up i = true ∧ rows X (w + 1) (n - 1) i p' = c ∧
    (l, p) ∈ T.pass up side X L n w i p'

instance (up side : Fin 3 → Bool) (X : Table T.G) (L : Fin 3 → List (List ℕ)) (n w : ℕ)
    (c : Fin 3) (l : ℕ) (p : ZMod (w + 1) × T.G) : Decidable (T.Met up side X L n w c l p) := by
  unfold Met
  infer_instance

/-- The walks through a block leave it where they enter, and meet every place. -/
def Crossed (up side : Fin 3 → Bool) (X : Table T.G) (L : Fin 3 → List (List ℕ)) (n w : ℕ) : Prop :=
  (∀ i, up i = true → ∀ p, (n, p + along T.step side (w + 1) i) ∈ T.pass up side X L n w i p) ∧
  ∀ c, ∀ l < n, ∀ p, T.Met up side X L n w c l p

instance (up side : Fin 3 → Bool) (X : Table T.G) (L : Fin 3 → List (List ℕ)) (n w : ℕ) :
    Decidable (T.Crossed up side X L n w) := by
  unfold Crossed
  infer_instance

/-- The walk through the tile that enters on the left. -/
def toRight (r : ℕ) (i : Fin 3) (q : T.G) : List (ℕ × ℕ × T.G) :=
  traceG T.step T.up T.side (T.table T.C) T.d' T.d (T.table T.C r (T.d - 1) i q)
    (T.path T.right i r q) (r, 0, q + T.step i)

/-- The walk through the tile that enters below. -/
def toTop (j : ℕ) (i : Fin 3) (q : T.G) : List (ℕ × ℕ × T.G) :=
  traceG T.step T.up T.side (T.table T.C) T.d' T.d (T.table T.C (T.d' - 1) j i q)
    (T.path T.above i j q) (0, j, q + T.step i)

/-- A walk to the right of the colour `c` meets `a`. -/
def MetRight (c : Fin 3) (a : ℕ × ℕ × T.G) : Prop :=
  ∃ r < T.d', ∃ i q, T.side i = true ∧ T.table T.C r (T.d - 1) i q = c ∧ a ∈ T.toRight r i q

/-- A walk upwards of the colour `c` meets `a`. -/
def MetTop (c : Fin 3) (a : ℕ × ℕ × T.G) : Prop :=
  ∃ j < T.d, ∃ i q, T.up i = true ∧ T.table T.C (T.d' - 1) j i q = c ∧ a ∈ T.toTop j i q

instance (c : Fin 3) (a : ℕ × ℕ × T.G) : Decidable (T.MetRight c a) := by
  unfold MetRight
  infer_instance

instance (c : Fin 3) (a : ℕ × ℕ × T.G) : Decidable (T.MetTop c a) := by
  unfold MetTop
  infer_instance

/-- The place `a` is on the walk `L`. -/
def On (a : ℕ × ℕ × T.G) (L : List (ℕ × ℕ × T.G)) : Prop := a ∈ L

instance (a : ℕ × ℕ × T.G) (L : List (ℕ × ℕ × T.G)) : Decidable (T.On a L) := by
  unfold On
  infer_instance

/-- The walks to the right go straight across. -/
def Rightwards : Prop :=
  ∀ r < T.d', ∀ i, T.side i = true → ∀ q : T.G, T.On (r, T.d, q + T.step i) (T.toRight r i q)

/-- The walks upwards go straight across. -/
def Upwards : Prop :=
  ∀ j < T.d, ∀ i, T.up i = true → ∀ q : T.G, T.On (T.d', j, q + T.step i) (T.toTop j i q)

/-- The walks of each colour meet every place of the tile. -/
def Covered : Prop :=
  ∀ c, ∀ r < T.d', ∀ j < T.d, ∀ q : T.G, T.MetRight c (r, j, q) ∨ T.MetTop c (r, j, q)

instance : Decidable T.Rightwards := by unfold Rightwards; infer_instance

instance : Decidable T.Upwards := by unfold Upwards; infer_instance

instance : Decidable T.Covered := by unfold Covered; infer_instance

/-- The walks through the tile go straight across, and meet every place. -/
def Tile : Prop := T.Rightwards ∧ T.Upwards ∧ T.Covered

instance : Decidable T.Tile := by unfold Tile; infer_instance

/-- Two edges of each colour at each place, in the four pieces. -/
def Regular : Prop :=
  TwoG T.step T.up T.side (T.table T.S) (T.r + 1) (T.m + 1) ∧
  TwoG T.step T.up T.side (T.table T.D) (T.r + 1) T.d ∧
  TwoG T.step T.up T.side (T.table T.B) T.d' (T.m + 1) ∧
  TwoG T.step T.up T.side (T.table T.C) T.d' T.d

instance : Decidable T.Regular := by unfold Regular; infer_instance

/-- The pieces fit together. -/
def Fit : Prop :=
  ((∀ r < T.r + 1, ∀ i, T.side i = true → ∀ q,
      T.table T.S r T.m i q = T.table T.D r (T.d - 1) i q) ∧
    ∀ r < T.d', ∀ i, T.side i = true → ∀ q,
      T.table T.B r T.m i q = T.table T.C r (T.d - 1) i q) ∧
  (∀ j < T.m + 1, ∀ i, T.up i = true → ∀ q,
      T.table T.S T.r j i q = T.table T.B (T.d' - 1) j i q) ∧
    ∀ j < T.d, ∀ i, T.up i = true → ∀ q,
      T.table T.D T.r j i q = T.table T.C (T.d' - 1) j i q

instance : Decidable T.Fit := by unfold Fit; infer_instance

/-- The walks of the start meet every place. -/
def Joined : Prop := ∀ c, ∀ l < T.r + 1, ∀ p : ZMod (T.m + 1) × T.G,
  (l, p) ∈ trace (along T.step T.side (T.m + 1)) T.up (rows (T.table T.S) (T.m + 1)) (T.r + 1)
    (some 0) c (T.tour c) (0, 0)

instance : Decidable T.Joined := by unfold Joined; infer_instance

/-- What the kernel checks. -/
def Good : Prop :=
  (0 < T.d' ∧ 0 < T.d) ∧ (∀ i, T.side i = true → T.up i = false) ∧ T.Regular ∧ T.Fit ∧ T.Joined ∧
  T.Crossed T.side T.up (turn (T.table T.D)) T.strandD T.d T.r ∧
  T.Crossed T.up T.side (T.table T.B) T.strandB T.d' T.m ∧ T.Tile

instance : Decidable T.Good := by unfold Good; infer_instance

variable {T}

theorem Crossed.passes {up side : Fin 3 → Bool} {X : Table T.G} {L : Fin 3 → List (List ℕ)}
    {n w : ℕ} (h : T.Crossed up side X L n w) (c : Fin 3) :
    Passes (along T.step side (w + 1)) up (rows X (w + 1)) n (rows X (w + 1) (n - 1)) c :=
  passes_of_trace (fun i p => T.path L i p.1.val p.2)
    (fun i p hi hc => by have := h.1 i hi p; rwa [pass, hc] at this) fun l hl p => by
      obtain ⟨i, p', hi, hc, k⟩ := h.2 c l hl p
      exact ⟨i, p', hi, hc, by rwa [pass, hc] at k⟩

theorem Tile.passC (h : T.Tile) (c : Fin 3) :
    PassC T.step T.up T.side (T.table T.C) T.d' T.d c := by
  intro F hF
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr i q hi hc => ?_, fun j hj i q hi hc => ?_, fun r hr j hj q => ?_⟩
  · have := h1 r hr i hi q
    rw [On, toRight, hc] at this
    exact (traceG_eq hF this).symm
  · have := h2 j hj i hi q
    rw [On, toTop, hc] at this
    exact (traceG_eq hF this).symm
  · rcases h3 c r hr j hj q with ⟨r', hr', i, q', hi, hc, k⟩ | ⟨j', hj', i, q', hi, hc, k⟩
    · rw [toRight, hc] at k
      exact Or.inl ⟨r', hr', i, q', hi, hc, traceG_eq hF k⟩
    · rw [toTop, hc] at k
      exact Or.inr ⟨j', hj', i, q', hi, hc, traceG_eq hF k⟩

/-- **Four pieces that the kernel has checked.** -/
theorem Good.pieces (h : T.Good) : Pieces T.step T.up T.side (T.table T.S) (T.table T.D)
    (T.table T.B) (T.table T.C) (T.r + 1) (T.m + 1) T.d' T.d := by
  obtain ⟨⟨h1, h2⟩, dis, two, ⟨⟨f1, f2⟩, f3, f4⟩, joined, hD, hB, hC⟩ := h
  have dis' : ∀ i, T.up i = true → T.side i = false := fun i hu => by
    cases hs : T.side i
    · rfl
    · rw [dis i hs] at hu; cases hu
  exact
    { pos := ⟨Nat.succ_pos _, Nat.succ_pos _, h1, h2⟩
      dis := dis
      two := two
      right := ⟨fun r hr i hi => funext (f1 r hr i hi), fun r hr i hi => funext (f2 r hr i hi)⟩
      top := ⟨fun j hj i hi => funext (f3 j hj i hi), fun j hj i hi => funext (f4 j hj i hi)⟩
      one := fun c => oneG_of_rows dis (one_of_trace (joined c))
      passD := fun c => passD_of_turn (passG_of_rows dis' (hD.passes c))
      passB := fun c => passG_of_rows dis (hB.passes c)
      passC := hC.passC }

end Quad

end GridBlocks
