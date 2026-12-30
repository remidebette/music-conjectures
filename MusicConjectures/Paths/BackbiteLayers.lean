module

public import MusicConjectures.Paths.BackbiteShare

/-!
# Notes in layers: a checker for lists of cases

The notes lie in layers of `k` notes. Inside a layer they form a ring (the **rungs**; for `k = 3`
all three are joined), and each note is joined to the note of the same line in the next layer and
in the one before (the **rails**). This file is the checker of `BackbiteShare` for such a layout:
a partial row (`Backbite.Tree.Row`) is a list of notes and gaps, a case asks where a note is, or
what comes before or after one, until a few backbites close it, and a case may be closed by an
earlier one.

A note is numbered `k * i + l`, for the line `l` of the layer `i`. A `Net` says which notes are
known by their number, and what is above and below them, so that the same machine reads a stretch of
layers (`strip`) and a whole small ring (`ring`).

One rule is new (`dead`). Every note of a row but the two ends has two neighbours in the row. If a
note not yet placed has room for one neighbour only, it is the last note of the row; two such notes,
or one when the last note is already known, are impossible.

`run_spec` says what a run that passes proves.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Layers

open List SimpleGraph
open Backbite.Tree (Row Fits fits_append Con con con_spec force force_eq forceRow forceRow_eq rev
  rev_eq has has_iff cut cut_spec locs mem_locs push mem_push rec_eq exists_locs)

variable {V : Type*} {G D : SimpleGraph V}

/-! ### The notes and their neighbours -/

/-- The layout: `k` notes in a layer; the notes from `lo` to `hi` are known by their number; `up`
and `dn` are the notes above and below. -/
structure Net where
  (k lo hi : ℕ) (up dn : ℕ → ℕ)

/-- A stretch of layers. -/
def strip (k lo hi : ℕ) : Net := ⟨k, lo, hi, fun a => Nat.add a k, fun a => Nat.sub a k⟩

/-- A ring of `s + 1` layers; going up from the last one leads to the first, `t` lines further. -/
def ring (k s t : ℕ) : Net where
  k := k
  lo := 0
  hi := Nat.pred (Nat.mul k (Nat.succ s))
  up a := bif Nat.blt a (Nat.mul k s) then Nat.add a k
    else Nat.mod (Nat.add (Nat.sub a (Nat.mul k s)) t) k
  dn a := bif Nat.ble k a then Nat.sub a k
    else Nat.add (Nat.mul k s) (Nat.mod (Nat.add a (Nat.sub k t)) k)

/-- The next line in the same layer. -/
def rt (P : Net) (a : ℕ) : ℕ :=
  Nat.add (Nat.mul P.k (Nat.div a P.k)) (Nat.mod (Nat.succ (Nat.mod a P.k)) P.k)

/-- The line before in the same layer. -/
def lf (P : Net) (a : ℕ) : ℕ :=
  Nat.add (Nat.mul P.k (Nat.div a P.k)) (Nat.mod (Nat.add (Nat.mod a P.k) (Nat.pred P.k)) P.k)

/-- The note is known by its number. -/
def inn (P : Net) (a : ℕ) : Bool := Nat.ble P.lo a && Nat.ble a P.hi

/-- `a` and `b` are joined by a rail. -/
def isRail (P : Net) (a b : ℕ) : Bool := Nat.beq b (P.up a) || Nat.beq b (P.dn a)

/-- `a` and `b` are neighbours. -/
def isNbr (P : Net) (a b : ℕ) : Bool :=
  isRail P a b || (Nat.beq b (rt P a) || Nat.beq b (lf P a))

/-- The note is known by its number. -/
def In (P : Net) (a : ℕ) : Prop := P.lo ≤ a ∧ a ≤ P.hi

theorem inn_iff {P : Net} {a : ℕ} : inn P a = true ↔ In P a := by simp [inn, In]

/-- All notes of the partial row are known by their numbers. -/
def Inside (P : Net) (r : Row) : Prop := ∀ a, some a ∈ r → In P a

/-- The numbers of the layout name the vertices of `G` rightly; `D` has the rails. -/
structure Names (P : Net) (G D : SimpleGraph V) (g : ℕ → V) : Prop where
  adj {a : ℕ} {w : V} : In P a → G.Adj (g a) w →
    w = g (P.up a) ∨ w = g (P.dn a) ∨ w = g (rt P a) ∨ w = g (lf P a)
  nbr {a b : ℕ} : In P a → In P b → (isNbr P a b = true ↔ G.Adj (g a) (g b))
  rail {a b : ℕ} : In P a → In P b → (isRail P a b = true ↔ D.Adj (g a) (g b))
  inj {a b : ℕ} : In P a → In P b → g a = g b → a = b

/-- The rows we look at, `R`, and how backbites link them, `L`. The backbites may take away only
the steps from `z` to `y` with `c z y`. -/
structure Rows (P : Net) (c : ℕ → ℕ → Bool) (G : SimpleGraph V) (g : ℕ → V)
    (R : List V → Prop) (L : List V → List V → Prop) : Prop where
  ham {l : List V} : R l → IsHamPath G l
  refl (l : List V) : L l l
  trans {l₁ l₂ l₃ : List V} : L l₁ l₂ → L l₂ l₃ → L l₁ l₃
  reverse {l : List V} : R l → R l.reverse ∧ L l l.reverse
  bite {x y z : ℕ} {l₁ l₂ : List V} : In P x → In P y → In P z → c z y = true →
    l₁.head? = some (g x) → l₁.getLast? = some (g z) → l₂.head? = some (g y) →
    G.Adj (g x) (g y) → R (l₁ ++ l₂) → R (l₁.reverse ++ l₂) ∧ L (l₁ ++ l₂) (l₁.reverse ++ l₂)

/-! ### The machine -/

/-- If `r` begins with a note, it is a neighbour of `a`. -/
def meet (P : Net) (a : ℕ) : Row → Bool
  | some b :: _ => isNbr P a b
  | _ => true

/-- The rows `F w`, for the neighbours `w` of `v` not yet in `r`, on top of `st`. -/
noncomputable def news (P : Net) (v : ℕ) (r : Row) (F : ℕ → Row) (st : List Row) : List Row :=
  push (!has (P.up v) r) (F (P.up v)) <| push (!has (P.dn v) r) (F (P.dn v)) <|
    push (!has (rt P v) r) (F (rt P v)) <| push (!has (lf P v) r) (F (lf P v)) st

/-- `1` for a rung, `0` for a rail. -/
def jt (P : Net) (a b : ℕ) : ℕ := bif isRail P a b then 0 else 1

/-- The rules of a run: `cut z y`, the backbites may take away the step from `z` to `y`;
`stop k r a b`, the row `r`, reached with `a` rungs made and `b` taken away, closes the case, for
the reason numbered `k`; `bad k r`, no row we look at has the shape of `r`, for the reason `k`. -/
structure Kit where
  cut : ℕ → ℕ → Bool
  stop : ℕ → Row → ℕ → ℕ → Bool
  bad : ℕ → Row → Bool

/-- The backbite of the row `r` to `y`; then `F`, with the new row and the rungs made and taken
away. -/
noncomputable def turn (P : Net) (K : Kit) (y : ℕ) (r : Row) (F : Row → ℕ → ℕ → Bool) : Bool :=
  match r with
  | some x :: _ => isNbr P x y && cut y (fun t s =>
      match t with
      | some z :: _ => K.cut z y &&
          forceRow (rev (rev t []) s) fun r => F r (jt P x y) (jt P z y)
      | _ => false) r []
  | _ => false

/-- Backbites from `r`, then the reason `k`. They are the pairs of digits of `ms`, from the right:
`v + 1` for a backbite of the first note to `v`, `99` to read the row backwards. -/
noncomputable def play (P : Net) (K : Kit) (k i : ℕ) : ℕ → Row → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ => false)
    (fun _ ih ms r a b =>
      Bool.rec
        (Bool.rec
          (force (Nat.pred (Nat.mod ms 100)) fun y =>
            turn P K y r fun r i j => ih (Nat.div ms 100) r (Nat.add a i) (Nat.add b j))
          (forceRow (rev r []) fun r => ih (Nat.div ms 100) r a b)
          (Nat.beq (Nat.mod ms 100) 99))
        (K.stop k r a b) (Nat.beq ms 0)) i

/-- A question about the note `v` of the row `r`; then `F`, with the answers on top of the stack
`st`. The kinds: `1`, in which gap is `v`? `2`, what follows it? `3`, what comes before it? -/
noncomputable def ask (P : Net) (k v : ℕ) (r : Row) (st : List Row) (F : List Row → Bool) : Bool :=
  Bool.rec
    ((inn P (P.up v) && (inn P (P.dn v) && (inn P (rt P v) && inn P (lf P v)))) &&
      cut v (fun t s =>
        Bool.rec
          (match t with
            | none :: t => F (push (meet P v t) (rev t s) <|
                news P v r (fun w => rev t (none :: some w :: s)) st)
            | _ => false)
          (match s with
            | a :: none :: s => F (push (meet P v s) (rev t (a :: s)) <|
                news P v r (fun w => rev t (a :: some w :: none :: s)) st)
            | _ => false)
          (Nat.beq k 2)) r [])
    (inn P v && (!has v r && F (locs v st r []))) (Nat.beq k 1)

/-- The machine: it reads the operations and keeps a stack of partial rows still to treat. The last
digit of an operation is its kind: `0`, backbites and a reason (four digits); `4`, no row has this
shape, with a reason; else a question (`ask`). -/
noncomputable def run (P : Net) (K : Kit) (ops : List ℕ) : List Row → Bool :=
  List.rec (fun st => st.isEmpty)
    (fun op _ ih st =>
      match st with
      | [] => false
      | r :: st => forceRow r fun r =>
          Bool.rec
            (Bool.rec
              (force (Nat.div op 10) fun v => ask P (Nat.mod op 10) v r st ih)
              (force (Nat.div op 10) (fun k => K.bad k r) && ih st)
              (Nat.beq (Nat.mod op 10) 4))
            (force (Nat.mod (Nat.div op 10) 10000) (fun k =>
              play P K k 30 (Nat.div op 100000) r 0 0) && ih st)
            (Nat.beq (Nat.mod op 10) 0)) ops

/-! ### Impossible rows -/

/-- The row begins with a gap. -/
def gapped : Row → Bool
  | none :: _ => true
  | _ => false

/-- The row begins with a note. -/
def noted : Row → Bool
  | some _ :: _ => true
  | _ => false

/-- The note `u` has a gap beside it in the partial row, or is not in it; `p`: a gap comes just
before. -/
noncomputable def free (u : ℕ) (r : Row) : Bool → Bool :=
  List.rec (fun _ => true)
    (fun x r ih p => Option.rec (ih true)
      (fun a => Bool.rec (ih false) (p || gapped r) (Nat.beq a u)) x) r

/-- `1` for true. -/
def one (b : Bool) : ℕ := bif b then 1 else 0

/-- How many neighbours the note `w`, not in `r`, may still have in the row. -/
noncomputable def room (P : Net) (w : ℕ) (r : Row) : ℕ :=
  Nat.add (Nat.add (one (free (P.up w) r false)) (one (free (P.dn w) r false)))
    (Nat.add (one (free (rt P w) r false)) (one (free (lf P w) r false)))

/-- The note `w` is not in `r`, and has room for one neighbour at most. -/
noncomputable def lone (P : Net) (w : ℕ) (r : Row) : Bool :=
  inn P w && (!has w r && Nat.ble (room P w r) 1)

/-- No row has this shape: `w` has no room for a neighbour; or for one only, and the last note is
known, or `w'` has room for one only as well. -/
noncomputable def dead (P : Net) (w w' : ℕ) (r : Row) : Bool :=
  noted r && (lone P w r && (Nat.beq (room P w r) 0 || (noted (rev r []) ||
    (lone P w' r && !Nat.beq w w'))))

/-- No row has this shape: `v` stands beside `w` in the row, but both places beside `v` are taken by
other notes. -/
noncomputable def miss (P : Net) (v w : ℕ) (r : Row) : Bool :=
  inn P w && (!free v r false && !con v w r)

variable {g : ℕ → V}

theorem free_spec {u : ℕ} {r : Row} {p : Bool} (h : free u r p = false) :
    ∃ r₁ r₂, r = r₁ ++ some u :: r₂ ∧ gapped r₂ = false ∧
      ((r₁ = [] ∧ p = false) ∨ ∃ r₀ c, r₁ = r₀ ++ [some c]) := by
  induction r generalizing p with
  | nil => simp [free] at h
  | cons x r ih =>
    rcases x with _ | a
    · obtain ⟨r₁, r₂, rfl, h2, ⟨-, h3⟩ | ⟨r₀, c, rfl⟩⟩ := ih (p := true) h
      · simp at h3
      · exact ⟨none :: (r₀ ++ [some c]), r₂, rfl, h2, .inr ⟨none :: r₀, c, rfl⟩⟩
    · have e : free u (some a :: r) p = bif Nat.beq a u then p || gapped r else free u r false :=
        rec_eq _ _ _
      rw [e] at h
      cases ha : Nat.beq a u <;> rw [ha] at h
      · obtain ⟨r₁, r₂, rfl, h2, ⟨rfl, -⟩ | ⟨r₀, c, rfl⟩⟩ := ih h
        · exact ⟨[some a], r₂, rfl, h2, .inr ⟨[], a, rfl⟩⟩
        · exact ⟨some a :: (r₀ ++ [some c]), r₂, rfl, h2, .inr ⟨some a :: r₀, c, rfl⟩⟩
      · obtain rfl := Nat.eq_of_beq_eq_true ha
        obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
        exact ⟨[], r, rfl, h2, .inl ⟨rfl, h1⟩⟩

/-- When both places beside `u` are taken, a note beside it in the row is one of the partial
row. -/
theorem beside {u : ℕ} {r : Row} (h : free u r false = false) {l : List V} (hl : l.Nodup)
    (hf : Fits g r l) {w : V} (hw : Con (g u) w l) :
    ∃ s t c, w = g c ∧ (r = s ++ some c :: some u :: t ∨ r = s ++ some u :: some c :: t) := by
  obtain ⟨r₁, r₂, rfl, h2, h3⟩ := free_spec h
  obtain ⟨l₁, _, rfl, h4, l₂, rfl, h5⟩ := fits_append.mp hf
  rcases Share.con_middle hl hw with h6 | h6
  · rcases h3 with ⟨rfl, -⟩ | ⟨r₀, c, rfl⟩
    · obtain rfl : l₁ = [] := h4
      simp at h6
    · have h7 : l₁.getLast? = some (g c) := by
        rw [← head?_reverse]; exact h4.reverse.head? (by simp)
      exact ⟨r₀, r₂, c, Option.some.inj (h6.symm.trans h7), .inl (by simp)⟩
  · rcases r₂ with _ | ⟨_ | c, r₂⟩
    · obtain rfl : l₂ = [] := h5
      simp at h6
    · simp [gapped] at h2
    · exact ⟨r₁, r₂, c, Option.some.inj (h6.symm.trans (h5.head? rfl)), .inr rfl⟩

theorem con_mk (a b : ℕ) (s t : Row) : con a b (s ++ some a :: some b :: t) = true ∧
    con b a (s ++ some a :: some b :: t) = true := by
  induction s with
  | nil =>
    constructor
    · change ((Nat.beq a a && Nat.beq b b) || (Nat.beq a b && Nat.beq b a) || _) = true
      simp
    · change ((Nat.beq a b && Nat.beq b a) || (Nat.beq a a && Nat.beq b b) || _) = true
      simp
  | cons x s ih =>
    exact ⟨(Bool.or_eq_true _ _).mpr (.inr ih.1), (Bool.or_eq_true _ _).mpr (.inr ih.2)⟩

section

variable {P : Net} (w : Names P G D g)
include w

theorem miss_spec {v u : ℕ} {r : Row} (h : miss P v u r = true) (hr : Inside P r) {l : List V}
    (hl : l.Nodup) (hf : Fits g r l) : ¬Con (g v) (g u) l := by
  simp only [miss, Bool.and_eq_true, inn_iff, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  intro hc
  obtain ⟨s, t, c, e, h4⟩ := beside h2 hl hf hc
  have hcr : some c ∈ r := by rcases h4 with rfl | rfl <;> simp
  obtain rfl := w.inj h1 (hr _ hcr) e
  rcases h4 with rfl | rfl
  · rw [(con_mk _ _ _ _).2] at h3; simp at h3
  · rw [(con_mk _ _ _ _).1] at h3; simp at h3

/-- A note with room for one neighbour at most is the last note; it has room for one. -/
theorem last_of_lone {v : ℕ} {r : Row} (h : lone P v r = true) (hn : noted r = true)
    (hr : Inside P r) {l : List V} (hl : IsHamPath G l) (hf : Fits g r l) :
    l.getLast? = some (g v) ∧ 0 < room P v r := by
  simp only [lone, Bool.and_eq_true, inn_iff, Nat.ble_eq, Bool.not_eq_true'] at h
  obtain ⟨hv, h1, h2⟩ := h
  have hvr : ∀ c, some c ∈ r → g v ≠ g c := fun c hc e => by
    rw [← w.inj hv (hr c hc) e, ← has_iff, h1] at hc
    simp at hc
  -- a neighbour of `v` in the row has room
  have key : ∀ b, Con (g b) (g v) l → free b r false = true := fun b hb => by
    rw [← Bool.not_eq_false]
    intro h3
    obtain ⟨s, t, c, e, h4⟩ := beside h3 hl.1 hf hb
    exact hvr c (by rcases h4 with rfl | rfl <;> simp) e
  obtain ⟨l₁, l₂, rfl⟩ := append_of_mem (hl.2.1 (g v))
  have hch := isChain_append.mp hl.2.2
  obtain rfl | ⟨l₁, u, rfl⟩ := eq_nil_or_concat' l₁
  · rcases r with _ | ⟨_ | c, r⟩
    · simp [noted] at hn
    · simp [noted] at hn
    · obtain ⟨_, e, -⟩ := hf
      exact absurd (by simpa using congrArg head? e) (hvr c (by simp))
  have hu : G.Adj (g v) u := (hch.2.2 u (by simp) _ rfl).symm
  have hcu : Con u (g v) (l₁ ++ [u] ++ g v :: l₂) := ⟨l₁, l₂, .inl (by simp)⟩
  have hone : ∀ b, u = g b → one (free b r false) = 1 := fun b hb => by
    subst hb; rw [key b hcu]; rfl
  have e : room P v r = one (free (P.up v) r false) + one (free (P.dn v) r false) +
    (one (free (rt P v) r false) + one (free (lf P v) r false)) := rfl
  rw [e] at h2 ⊢
  refine ⟨?_, ?_⟩
  · rcases l₂ with _ | ⟨u', l₂⟩
    · simp
    exfalso
    have hu' : G.Adj (g v) u' := (isChain_cons_cons.mp hch.2.1).1
    have hcu' : Con u' (g v) (l₁ ++ [u] ++ g v :: u' :: l₂) := ⟨l₁ ++ [u], l₂, .inr (by simp)⟩
    have hone' : ∀ b, u' = g b → one (free b r false) = 1 := fun b hb => by
      subst hb; rw [key b hcu']; rfl
    have hne : u ≠ u' := fun e =>
      (nodup_append.mp hl.1).2.2 u (by simp) u' (by simp) e
    rcases w.adj hv hu with e1 | e1 | e1 | e1 <;> rcases w.adj hv hu' with e2 | e2 | e2 | e2 <;>
      first
      | exact hne (e1.trans e2.symm)
      | (have k1 := hone _ e1
         have k2 := hone' _ e2
         omega)
  · rcases w.adj hv hu with e1 | e1 | e1 | e1 <;>
      (have k1 := hone _ e1; omega)

theorem dead_spec {v v' : ℕ} {r : Row} (h : dead P v v' r = true) (hr : Inside P r) {l : List V}
    (hl : IsHamPath G l) : ¬Fits g r l := by
  intro hf
  simp only [dead, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨hn, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := last_of_lone w h1 hn hr hl hf
  simp only [lone, Bool.and_eq_true, inn_iff, Bool.not_eq_true'] at h1
  rcases h2 with h2 | h2 | ⟨h2, h5⟩
  · omega
  · rw [rev_eq, append_nil] at h2
    rcases hr' : r.reverse with _ | ⟨_ | c, s⟩
    · simp [hr', noted] at h2
    · simp [hr', noted] at h2
    · have hc : some c ∈ r := by rw [← mem_reverse, hr']; simp
      have h6 : l.getLast? = some (g c) := by
        rw [← head?_reverse]; exact hf.reverse.head? (by rw [hr']; rfl)
      have h7 := w.inj h1.1 (hr c hc) (Option.some.inj (h3.symm.trans h6))
      rw [← h7, ← has_iff, h1.2.1] at hc
      simp at hc
  · have h6 := (last_of_lone w h2 hn hr hl hf).1
    simp only [lone, Bool.and_eq_true, inn_iff] at h2
    exact Nat.ne_of_beq_eq_false h5 (w.inj h1.1 h2.1 (Option.some.inj (h3.symm.trans h6)))

/-! ### The machine is right -/

theorem jt_eq {a b : ℕ} (ha : In P a) (hb : In P b) : jt P a b = off D (g a) (g b) := by
  unfold jt
  by_cases e : isRail P a b = true
  · rw [e, off_eq_zero.mpr ((w.rail ha hb).mp e)]; rfl
  · rw [Bool.eq_false_of_not_eq_true e, off_eq_one fun hc => e ((w.rail ha hb).mpr hc)]
    rfl

variable {K : Kit} {R : List V → Prop} {L : List V → List V → Prop} (hL : Rows P K.cut G g R L)
include hL

/-- One backbite. -/
theorem turn_spec {y : ℕ} {r : Row} {F : Row → ℕ → ℕ → Bool} (ht : turn P K y r F = true)
    (hr : Inside P r) {l : List V} (hl : R l) (hf : Fits g r l) :
    ∃ r' i j l', F r' i j = true ∧ Inside P r' ∧ R l' ∧ L l l' ∧ Fits g r' l' ∧
      joints D l' + j = joints D l + i := by
  unfold turn at ht
  split at ht
  · next x r₁ =>
    obtain ⟨hxy, ht⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨t, s, e, ht⟩ := cut_spec ht
    rcases t with _ | ⟨_ | z, t⟩
    · simp at ht
    · simp at ht
    simp only [forceRow_eq, rev_eq, reverse_reverse, append_nil] at ht
    obtain ⟨hzy, ht⟩ := (Bool.and_eq_true _ _).mp ht
    have e : some x :: r₁ = (some z :: t).reverse ++ some y :: s := by simpa using e
    rw [e] at hf hr
    have hz : In P z := hr z (by simp)
    have hy : In P y := hr y (by simp)
    have hx : In P x := hr x (by rw [← e]; simp)
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := fits_append.mp hf
    have h3 : Fits g (some z :: t) l₁.reverse := by simpa using h1.reverse
    have h4 : l₁.getLast? = some (g z) := by rw [← head?_reverse]; exact h3.head? rfl
    have h5 : l₂.head? = some (g y) := h2.head? rfl
    have h6 : l₁.head? = some (g x) := by
      have h0 := (e ▸ hf).head? (a := x) rfl
      cases l₁ with
      | nil => simp at h4
      | cons => simpa using h0
    obtain ⟨h7, h8⟩ := hL.bite hx hy hz hzy h6 h4 h5 ((w.nbr hx hy).mp hxy) hl
    refine ⟨_, _, _, l₁.reverse ++ l₂, ht, fun a ha => hr a ?_, h7, h8,
      fits_append.mpr ⟨_, _, rfl, h3, h2⟩, ?_⟩
    · simp only [mem_append, mem_reverse]
      exact mem_append.mp (by simpa using ha)
    · rw [joints_append h4 h5, joints_append (by rw [getLast?_reverse]; exact h6) h5,
        joints_reverse, jt_eq w hx hy, jt_eq w hz hy]
      omega
  · simp at ht

omit w hL in
theorem play_succ (P : Net) (K : Kit) (k i ms : ℕ) (r : Row) (a b : ℕ) :
    play P K k (i + 1) ms r a b =
      bif Nat.beq ms 0 then K.stop k r a b
      else bif Nat.beq (ms % 100) 99 then play P K k i (ms / 100) r.reverse a b
      else turn P K (ms % 100 - 1) r fun r j j' =>
        play P K k i (ms / 100) r (a + j) (b + j') := by
  have e : play P K k (i + 1) ms r a b =
      bif Nat.beq ms 0 then K.stop k r a b
      else bif Nat.beq (ms % 100) 99 then
        forceRow (rev r []) fun r => play P K k i (ms / 100) r a b
      else force (ms % 100 - 1) fun y => turn P K y r fun r j j' =>
        play P K k i (ms / 100) r (a + j) (b + j') := by
    refine (rec_eq (β := Bool) _ _ _).trans ?_
    congr 1
    exact rec_eq (β := Bool) _ _ _
  rw [e, forceRow_eq, force_eq, rev_eq, append_nil]

omit w hL in
/-- What the reasons of a kit give: the row `l₀` has the property `Z`. -/
def Stops (P : Net) (K : Kit) (D : SimpleGraph V) (g : ℕ → V) (R : List V → Prop)
    (L : List V → List V → Prop) (l₀ : List V) (Z : Prop) : Prop :=
  ∀ k r a b l, K.stop k r a b = true → Inside P r → Fits g r l → R l → L l₀ l →
    joints D l + b = joints D l₀ + a → Z

theorem play_spec {l₀ : List V} {Z : Prop} (hZ : Stops P K D g R L l₀ Z) {k i ms : ℕ} {r : Row}
    {a b : ℕ} (hw : play P K k i ms r a b = true) (hr : Inside P r) {l : List V}
    (hf : Fits g r l) (hl : R l) (h0 : L l₀ l) (hj : joints D l + b = joints D l₀ + a) : Z := by
  induction i generalizing ms r a b l with
  | zero => simp [play] at hw
  | succ i ih =>
    rw [play_succ] at hw
    cases h1 : Nat.beq ms 0 <;> rw [h1] at hw
    swap
    · exact hZ _ _ _ _ _ hw hr hf hl h0 hj
    cases h9 : Nat.beq (ms % 100) 99 <;> rw [h9] at hw <;>
      simp only [Bool.cond_true, Bool.cond_false] at hw
    · obtain ⟨r', j, j', l', h1, h2, h3, h4, h5, h6⟩ := turn_spec w hL hw hr hl hf
      exact ih h1 h2 h5 h3 (hL.trans h0 h4) (by omega)
    · obtain ⟨h1, h2⟩ := hL.reverse hl
      exact ih hw (fun a ha => hr a (by simpa using ha)) hf.reverse h1 (hL.trans h0 h2)
        (by rwa [joints_reverse])

omit hL in
/-- The answers that `news` gives: a neighbour of `v` not in `r`. -/
theorem mem_news {v : ℕ} (hv : In P v)
    (hn : In P (P.up v) ∧ In P (P.dn v) ∧ In P (rt P v) ∧ In P (lf P v)) {r : Row}
    {F : ℕ → Row} {st : List Row} {u : V} (hu : G.Adj (g v) u)
    (hr : ∀ a, some a ∈ r → g a ≠ u) :
    ∃ b, In P b ∧ u = g b ∧ F b ∈ news P v r F st := by
  have key : ∀ b, u = g b → (!has b r) = true := fun b e => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, has_iff]
    exact fun hc => hr b hc e.symm
  obtain ⟨h1, h2, h3, h4⟩ := hn
  simp only [news, mem_push]
  rcases w.adj hv hu with e | e | e | e
  · exact ⟨_, h1, e, Or.inl ⟨key _ e, rfl⟩⟩
  · exact ⟨_, h2, e, Or.inr (Or.inl ⟨key _ e, rfl⟩)⟩
  · exact ⟨_, h3, e, Or.inr (Or.inr (Or.inl ⟨key _ e, rfl⟩))⟩
  · exact ⟨_, h4, e, Or.inr (Or.inr (Or.inr (Or.inl ⟨key _ e, rfl⟩)))⟩

omit w hL in
theorem of_mem_news {v : ℕ}
    (hn : In P (P.up v) ∧ In P (P.dn v) ∧ In P (rt P v) ∧ In P (lf P v)) {r x : Row}
    {F : ℕ → Row} {st : List Row} (hx : x ∈ news P v r F st) :
    x ∈ st ∨ ∃ b, In P b ∧ x = F b := by
  simp only [news, mem_push] at hx
  rcases hx with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
  · exact Or.inr ⟨_, hn.1, h⟩
  · exact Or.inr ⟨_, hn.2.1, h⟩
  · exact Or.inr ⟨_, hn.2.2.1, h⟩
  · exact Or.inr ⟨_, hn.2.2.2, h⟩
  · exact Or.inl h

omit w hL in
theorem subset_news {v : ℕ} {r x : Row} {F : ℕ → Row} {st : List Row} (hx : x ∈ st) :
    x ∈ news P v r F st := by
  simp only [news, mem_push]
  tauto

omit hL in
/-- **A question**: a row that fits `r` fits one of the answers. -/
theorem ask_spec {k v : ℕ} {r : Row} {st : List Row} {F : List Row → Bool}
    (ha : ask P k v r st F = true) (hr : Inside P r) (hst : ∀ x ∈ st, Inside P x) :
    ∃ st', F st' = true ∧ (∀ x ∈ st, x ∈ st') ∧ (∀ x ∈ st', Inside P x) ∧
      ∀ l, IsHamPath G l → Fits g r l → ∃ x ∈ st', Fits g x l := by
  have e : ask P k v r st F = bif Nat.beq k 1 then
      inn P v && (!has v r && F (locs v st r [])) else
      (inn P (P.up v) && (inn P (P.dn v) && (inn P (rt P v) && inn P (lf P v)))) &&
      cut v (fun t s =>
        Bool.rec
          (match t with
            | none :: t => F (push (meet P v t) (rev t s) <|
                news P v r (fun w => rev t (none :: some w :: s)) st)
            | _ => false)
          (match s with
            | a :: none :: s => F (push (meet P v s) (rev t (a :: s)) <|
                news P v r (fun w => rev t (a :: some w :: none :: s)) st)
            | _ => false)
          (Nat.beq k 2)) r [] := rec_eq (β := Bool) _ _ _
  rw [e] at ha
  clear e
  cases h1 : Nat.beq k 1 <;> rw [h1] at ha <;>
    simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true, inn_iff] at ha
  swap
  · -- where is `v`?
    obtain ⟨hv, hn, hF⟩ := ha
    have hn : some v ∉ r := by simpa [← Bool.not_eq_true, has_iff] using hn
    refine ⟨_, hF, fun x hx => mem_locs.mpr (Or.inl hx), fun x hx => ?_, fun l hl hf => ?_⟩
    · rcases mem_locs.mp hx with hx | ⟨r₁, r₂, rfl, rfl⟩
      · exact hst x hx
      · intro a ha
        have : a = v ∨ some a ∈ r₁ ++ none :: r₂ := by simp at ha ⊢; tauto
        exact this.elim (· ▸ hv) (hr a)
    · obtain ⟨r₁, r₂, rfl, h2⟩ := exists_locs hf (hl.2.1 (g v)) fun a ha e =>
        hn (w.inj (hr a ha) hv e ▸ ha)
      exact ⟨_, mem_locs.mpr (Or.inr ⟨r₁, r₂, rfl, rfl⟩), by simpa using h2⟩
  obtain ⟨hn, hF⟩ := ha
  obtain ⟨t, s, er, hF⟩ := cut_spec hF
  obtain rfl : r = t.reverse ++ some v :: s := by simpa using er
  have hv : In P v := hr v (by simp)
  have hmeet : ∀ x : Row, Inside P x → (∀ b y, x = some b :: y →
      G.Adj (g v) (g b)) → meet P v x = true := by
    intro x hx hG
    rcases x with _ | ⟨_ | b, y⟩
    · rfl
    · rfl
    · exact (w.nbr hv (hx b (by simp))).mpr (hG b y rfl)
  cases h2 : Nat.beq k 2 <;> rw [h2] at hF <;> dsimp only at hF
  · -- what comes before `v`?
    split at hF
    swap
    · simp at hF
    next t _ =>
    simp only [rev_eq] at hF
    refine ⟨_, hF, fun x hx => mem_push.mpr (Or.inr (subset_news hx)), fun x hx => ?_,
      fun l hl hf => ?_⟩
    · rcases mem_push.mp hx with ⟨-, rfl⟩ | hx
      · exact fun a ha => hr a (by simp at ha ⊢; tauto)
      · rcases of_mem_news hn hx with hx | ⟨b, hb, rfl⟩
        · exact hst x hx
        · intro a ha
          have : a = b ∨ some a ∈ (none :: t).reverse ++ some v :: s := by simp at ha ⊢; tauto
          exact this.elim (· ▸ hb) (hr a)
    · have hf' := hf
      rw [reverse_cons, append_assoc] at hf'
      obtain ⟨l₁, _, rfl, h3, u, _, rfl, l₂, rfl, h4⟩ := fits_append.mp hf'
      have hc := hl.2.2
      obtain rfl | ⟨u, c, rfl⟩ := eq_nil_or_concat' u
      · refine ⟨_, mem_push.mpr (Or.inl ⟨hmeet t (fun a ha => hr a (by simp [ha])) ?_, rfl⟩),
          fits_append.mpr ⟨l₁, _, rfl, h3, l₂, rfl, h4⟩⟩
        rintro b y rfl
        have h5 : l₁.getLast? = some (g b) := by
          rw [← head?_reverse]; exact h3.reverse.head? (by simp)
        exact ((isChain_append.mp hc).2.2 _ h5 _ (by simp)).symm
      · have h5 : G.Adj (g v) c := by
          rw [← append_assoc] at hc
          exact ((isChain_append.mp hc).2.2 c (by simp) _ (by simp)).symm
        obtain ⟨b, hb, rfl, h6⟩ := mem_news w (st := st)
          (F := fun w => t.reverse ++ none :: some w :: some v :: s) hv hn h5
          (r := (none :: t).reverse ++ some v :: s) (by
            intro a ha e
            have hnd := hl.1
            rcases (by simpa using ha : some a ∈ t ∨ a = v ∨ some a ∈ s) with ha | rfl | ha
            · have := h3.mem (mem_reverse.mpr ha)
              rw [e] at this
              exact (nodup_append.mp hnd).2.2 _ this _ (by simp) rfl
            · exact h5.ne e
            · have := h4.mem ha
              rw [e] at this
              rw [← append_assoc] at hnd
              exact (nodup_append.mp hnd).2.2 _ (by simp) _ (mem_cons_of_mem _ this) rfl)
        exact ⟨_, mem_push.mpr (Or.inr h6), fits_append.mpr ⟨l₁,
          u ++ g b :: g v :: l₂, by simp, h3, u, _, rfl, _, rfl, _, rfl, h4⟩⟩
  · -- what follows `v`?
    split at hF
    swap
    · simp at hF
    next _ a s e =>
    obtain ⟨rfl, rfl⟩ : some v = a ∧ _ = none :: s := by simpa using e
    clear e
    simp only [rev_eq] at hF
    refine ⟨_, hF, fun x hx => mem_push.mpr (Or.inr (subset_news hx)), fun x hx => ?_,
      fun l hl hf => ?_⟩
    · rcases mem_push.mp hx with ⟨-, rfl⟩ | hx
      · exact fun a ha => hr a (by simp at ha ⊢; tauto)
      · rcases of_mem_news hn hx with hx | ⟨b, hb, rfl⟩
        · exact hst x hx
        · intro a ha
          have : a = b ∨ some a ∈ t.reverse ++ some v :: none :: s := by simp at ha ⊢; tauto
          exact this.elim (· ▸ hb) (hr a)
    · obtain ⟨l₁, _, rfl, h3, _, rfl, u, l₂, rfl, h4⟩ := fits_append.mp hf
      have hc := (isChain_append.mp hl.2.2).2.1
      rcases u with _ | ⟨c, u⟩
      · refine ⟨_, mem_push.mpr (Or.inl ⟨hmeet s (fun a ha => hr a (by simp [ha])) ?_, rfl⟩),
          fits_append.mpr ⟨l₁, _, rfl, h3, _, rfl, h4⟩⟩
        rintro b y rfl
        obtain ⟨_, rfl, -⟩ := h4
        exact (isChain_cons_cons.mp hc).1
      · have h5 : G.Adj (g v) c := (isChain_cons_cons.mp hc).1
        obtain ⟨b, hb, rfl, h6⟩ := mem_news w (st := st)
          (F := fun w => t.reverse ++ some v :: some w :: none :: s) hv hn h5
          (r := t.reverse ++ some v :: none :: s) (by
            intro a ha e
            have hnd := hl.1
            rcases (by simpa using ha : some a ∈ t ∨ a = v ∨ some a ∈ s) with ha | rfl | ha
            · have := h3.mem (mem_reverse.mpr ha)
              rw [e] at this
              exact (nodup_append.mp hnd).2.2 _ this _ (by simp) rfl
            · exact h5.ne e
            · have := h4.mem ha
              rw [e] at this
              have hnd := (nodup_cons.mp (nodup_append.mp hnd).2.1).2
              exact (nodup_append.mp hnd).2.2 _ mem_cons_self _ this rfl)
        exact ⟨_, mem_push.mpr (Or.inr h6), fits_append.mpr ⟨l₁, _, rfl, h3, _, rfl, _, rfl,
          u, l₂, rfl, h4⟩⟩

omit w hL in
theorem run_cons (P : Net) (K : Kit) (op : ℕ) (ops : List ℕ) (r : Row) (st : List Row) :
    run P K (op :: ops) (r :: st) = bif Nat.beq (op % 10) 0 then
        play P K (op / 10 % 10000) 30 (op / 100000) r 0 0 && run P K ops st
      else bif Nat.beq (op % 10) 4 then K.bad (op / 10) r && run P K ops st
      else ask P (op % 10) (op / 10) r st (run P K ops) := by
  have e : run P K (op :: ops) (r :: st) = forceRow r fun r => bif Nat.beq (op % 10) 0 then
        force (op / 10 % 10000) (fun k => play P K k 30 (op / 100000) r 0 0) && run P K ops st
      else bif Nat.beq (op % 10) 4 then force (op / 10) (fun k => K.bad k r) && run P K ops st
      else force (op / 10) fun v => ask P (op % 10) v r st (run P K ops) := by
    refine Eq.trans ?_ (congrArg (forceRow r) (funext fun r => (rec_eq (β := Bool) _ _ _).trans
      (congrArg (fun x => bif _ then _ else x) (rec_eq (β := Bool) _ _ _))))
    rfl
  rw [e, forceRow_eq, force_eq, force_eq, force_eq]

/-- **A run that passes is right**: a row that fits one of the partial rows of the stack has the
property that the reasons of the kit give. -/
theorem run_spec {l : List V} {Z : Prop} (hZ : Stops P K D g R L l Z)
    (hB : ∀ k r, K.bad k r = true → Inside P r → ¬Fits g r l)
    (hl : R l) {ops : List ℕ} {st : List Row} (hrun : run P K ops st = true)
    (hst : ∀ x ∈ st, Inside P x) {r : Row} (hr : r ∈ st) (hf : Fits g r l) : Z := by
  induction ops generalizing st r with
  | nil => cases st <;> simp [run] at hr hrun
  | cons op ops ih =>
    rcases st with _ | ⟨s, st⟩
    · simp at hr
    have hs := hst s (by simp)
    have hst' : ∀ x ∈ st, Inside P x := fun x hx => hst x (by simp [hx])
    rw [run_cons] at hrun
    cases h0 : Nat.beq (op % 10) 0 <;> rw [h0] at hrun <;>
      simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at hrun
    · cases h4 : Nat.beq (op % 10) 4 <;> rw [h4] at hrun <;>
        simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at hrun
      · obtain ⟨st', h1, h2, h3, h4⟩ := ask_spec w hrun hs hst'
        rcases mem_cons.mp hr with rfl | hr
        · obtain ⟨x, h5, h6⟩ := h4 l (hL.ham hl) hf
          exact ih h1 h3 h5 h6
        · exact ih h1 h3 (h2 r hr) hf
      · rcases mem_cons.mp hr with rfl | hr
        · exact (hB _ _ hrun.1 hs hf).elim
        · exact ih hrun.2 hst' hr hf
    · rcases mem_cons.mp hr with rfl | hr
      · exact play_spec w hL hZ hrun.1 hs hf hl (hL.refl l) rfl
      · exact ih hrun.2 hst' hr hf

end

end Backbite.Layers
