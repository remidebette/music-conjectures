module

public import MusicConjectures.Paths.BackbiteNear

/-!
# Two steps on a ring: a checker for trees of cases, with induction

Notes on a ring of `n`, each joined to the notes `p` and `q` away, up and down
(`Backbite.Tree.Line`). The **rails** are the steps of `p`, and the joints of a row
(`Backbite.joints`) its steps of `q`. If backbites always lead from a row with a joint to one with
fewer (`Lower`), they link all rows. This file proves that a certificate which passes a check
(`run`) shows `Lower` for all rows that begin with a given step (`of_run`); the kernel
checks the certificates elsewhere.

* **A tree of cases.** A partial row (`Row`) is a list of notes and gaps. A certificate asks where
  a note is, or what comes before or after one, until a few backbites close the case (`win`).
* **How a case is closed.** The backbites take a joint away; or they make no more joints than they
  take away, and then the ends of the row are a rail apart (it can be opened at a joint), or its
  first step is of the other kind, already settled, or it is closed by induction. For the steps 2
  and 3 there is one more ending, the turn-back (`Turned`).
* **The induction.** Seen from its first note, in the direction of its first step, the new row
  begins as the old one did. What must go down is the part of the row from the note `m₁` below the
  first one to the end, or, when that part stays the same, the part from the note `m₂` below. One
  measure serves every case of the tree, so that nothing can go round in a circle.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Tree

open List SimpleGraph

variable {V : Type*} {G D : SimpleGraph V}

/-- Backbites lead from the row `l` to one with fewer joints, if `l` has any. -/
def Lower (G D : SimpleGraph V) (l : List V) : Prop :=
  0 < joints D l → ∃ l', Linked G l l' ∧ joints D l' < joints D l

theorem Lower.of_linked {l l' : List V} (h : Lower G D l') (h₁ : Linked G l l')
    (hj : joints D l' ≤ joints D l) : Lower G D l := by
  intro h0
  rcases hj.lt_or_eq with h2 | h2
  · exact ⟨l', h₁, h2⟩
  · obtain ⟨m, h3, h4⟩ := h (h2 ▸ h0)
    exact ⟨m, h₁.trans h3, h2 ▸ h4⟩

/-- A row whose ends are a rail apart is opened at a joint. -/
theorem lower_of_ends {l : List V} (hl : IsHamPath G l) {x t : V} (hx : l.head? = some x)
    (ht : l.getLast? = some t) (hG : G.Adj x t) (hD : D.Adj x t) : Lower G D l := by
  intro h0
  obtain ⟨l', h1, h2⟩ := exists_linked_turn hl hx ht hG h0
  rw [off_eq_zero.mpr hD.symm] at h2
  exact ⟨l', h1, by omega⟩

variable [Ring V]

/-- The notes `f a` of a ring of `n`, joined to `f (a ± p)` by the rails `D` and to `f (a ± q)` by
the other step; they are read upwards or downwards from a note `s`. -/
structure Line (n p q : ℕ) (G D : SimpleGraph V) (f : ℤ → V) : Prop where
  adj {a : ℤ} {w : V} : G.Adj (f a) w ↔
    w = f (a + p) ∨ w = f (a - p) ∨ w = f (a + q) ∨ w = f (a - q)
  rail {a : ℤ} {w : V} : D.Adj (f a) w ↔ w = f (a + p) ∨ w = f (a - p)
  eq {a b : ℤ} : f a = f b ↔ (n : ℤ) ∣ a - b
  seen : ∃ s : V, (∀ a, f a = s + a) ∨ ∀ a, f a = s - a

namespace Line

variable {n p q : ℕ} {f : ℤ → V}

/-- The line seen from another note. -/
theorem up (h : Line n p q G D f) (x : ℤ) : Line n p q G D fun a => f (x + a) := by
  refine ⟨fun {a w} => ?_, fun {a w} => ?_, fun {a b} => ?_, ?_⟩
  · rw [h.adj]; ring_nf
  · rw [h.rail]; ring_nf
  · rw [h.eq]; ring_nf
  · obtain ⟨s, hs | hs⟩ := h.seen
    · exact ⟨s + x, Or.inl fun a => by rw [hs]; push_cast; abel⟩
    · exact ⟨s - x, Or.inr fun a => by rw [hs]; push_cast; abel⟩

/-- The line seen from another note, in the other direction. -/
theorem down (h : Line n p q G D f) (x : ℤ) : Line n p q G D fun a => f (x - a) := by
  refine ⟨fun {a w} => ?_, fun {a w} => ?_, fun {a b} => ?_, ?_⟩
  · rw [h.adj]; ring_nf; tauto
  · rw [h.rail]; ring_nf; tauto
  · rw [h.eq, ← dvd_neg]; ring_nf
  · obtain ⟨s, hs | hs⟩ := h.seen
    · exact ⟨s + x, Or.inr fun a => by rw [hs]; push_cast; abel⟩
    · exact ⟨s - x, Or.inl fun a => by rw [hs]; push_cast; abel⟩

end Line

/-! ### Partial rows -/

/-- A partial row: notes, and gaps (`none`) that stand for any number of notes. -/
abbrev Row := List (Option ℕ)

variable {g : ℕ → V}

/-- The row `l` has the shape of the partial row. -/
def Fits (g : ℕ → V) : Row → List V → Prop
  | [], l => l = []
  | some a :: r, l => ∃ l', l = g a :: l' ∧ Fits g r l'
  | none :: r, l => ∃ u l', l = u ++ l' ∧ Fits g r l'

omit [Ring V] in
theorem fits_append {r s : Row} {l : List V} :
    Fits g (r ++ s) l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ Fits g r l₁ ∧ Fits g s l₂ := by
  induction r generalizing l with
  | nil => simp [Fits]
  | cons a r ih =>
    rcases a with _ | a
    · simp only [cons_append, Fits, ih]
      constructor
      · rintro ⟨u, l', rfl, l₁, l₂, rfl, h1, h2⟩
        exact ⟨u ++ l₁, l₂, by simp, ⟨u, l₁, rfl, h1⟩, h2⟩
      · rintro ⟨_, l₂, rfl, ⟨u, l₁, rfl, h1⟩, h2⟩
        exact ⟨u, l₁ ++ l₂, by simp, l₁, l₂, rfl, h1, h2⟩
    · simp only [cons_append, Fits, ih]
      constructor
      · rintro ⟨l', rfl, l₁, l₂, rfl, h1, h2⟩
        exact ⟨g a :: l₁, l₂, by simp, ⟨l₁, rfl, h1⟩, h2⟩
      · rintro ⟨_, l₂, rfl, ⟨l₁, rfl, h1⟩, h2⟩
        exact ⟨l₁ ++ l₂, by simp, l₁, l₂, rfl, h1, h2⟩

omit [Ring V] in
theorem Fits.reverse {r : Row} {l : List V} (h : Fits g r l) : Fits g r.reverse l.reverse := by
  induction r generalizing l with
  | nil => simpa [Fits] using h
  | cons a r ih =>
    rw [reverse_cons, fits_append]
    rcases a with _ | a
    · obtain ⟨u, l', rfl, h⟩ := h
      exact ⟨_, u.reverse, reverse_append, ih h, u.reverse, [], by simp, rfl⟩
    · obtain ⟨l', rfl, h⟩ := h
      exact ⟨_, [g a], reverse_cons, ih h, [], rfl, rfl⟩

omit [Ring V] in
theorem Fits.mem {r : Row} {l : List V} (h : Fits g r l) {a : ℕ} (ha : some a ∈ r) :
    g a ∈ l := by
  obtain ⟨s, t, rfl⟩ := append_of_mem ha
  obtain ⟨_, _, rfl, -, _, rfl, -⟩ := fits_append.mp h
  simp

omit [Ring V] in
theorem Fits.head? {r : Row} {l : List V} (h : Fits g r l) {a : ℕ}
    (ha : r.head? = some (some a)) : l.head? = some (g a) := by
  cases r with
  | nil => simp at ha
  | cons b r =>
    obtain rfl : b = some a := by simpa using ha
    obtain ⟨l', rfl, -⟩ := h
    rfl

/-! ### The machine

The notes are written as natural numbers, `c` for the first note, and steps are counted modulo `M`:
either `M = n` and `c = 0`, or, for `n` large, `M` is any number large enough that the notes between
`lo` and `hi` never meet the edge. The functions are written for speed in the kernel: with the
recursors themselves (about four times faster than equations here), and with `force`. -/

/-- `F x`, with `x` computed first: the kernel would otherwise compute it at each use. -/
noncomputable def force (x : ℕ) (F : ℕ → Bool) : Bool :=
  Nat.rec (F 0) (fun k _ => F (k + 1)) x

/-- `F r`, with `r` computed first. -/
noncomputable def forceRow (r : Row) : (Row → Bool) → Bool :=
  List.rec (fun F => F [])
    (fun x _ ih F => Option.rec (ih fun r => F (none :: r))
      (fun a => force a fun a => ih fun r => F (some a :: r)) x) r

/-- What the machine needs to know: the numbers above, the steps `p` and `q`, the first step `k` of
the rows to treat and the other one `o`, a shift `e` for the notes of a certificate, whether the
rows that begin with `o` are settled, the two notes of the measure, `m₁` and `m₂` below the first,
and whether a turn-back closes a case: `0` never, `1` for the row itself, `2` after backbites. -/
structure Par where
  (M e lo hi c p q k o : ℕ) (known : Bool) (m₁ m₂ tb : ℕ)

/-- `d` higher. -/
def up (P : Par) (d a : ℕ) : ℕ := Nat.mod (Nat.add a d) P.M

/-- `d` lower. -/
def dn (P : Par) (d a : ℕ) : ℕ := Nat.mod (Nat.add a (Nat.sub P.M d)) P.M

/-- The note is between `lo` and `hi`. -/
def inn (P : Par) (a : ℕ) : Bool := Nat.ble P.lo a && Nat.ble a P.hi

/-- `b` is `d` away from `a`. -/
def isStep (P : Par) (d a b : ℕ) : Bool := Nat.beq b (up P d a) || Nat.beq b (dn P d a)

/-- `a` and `b` are neighbours. -/
def isNbr (P : Par) (a b : ℕ) : Bool := isStep P P.p a b || isStep P P.q a b

/-- The partial row has the note `y`. -/
noncomputable def has (y : ℕ) (r : Row) : Bool :=
  List.rec false (fun x _ ih => Option.rec ih (fun a => Bool.rec ih true (Nat.beq a y)) x) r

/-- The note `u` comes before the note `w`. -/
noncomputable def before (u w : ℕ) (r : Row) : Bool :=
  List.rec false
    (fun x r ih => Option.rec ih (fun a => Bool.rec ih (has w r) (Nat.beq a u)) x) r

/-- Cut a partial row before the note `y`: `F t s`, for the first part `t`, read backwards, and the
rest `s`. The first part starts on top of a given one, `[]` at first. -/
noncomputable def cut (y : ℕ) (F : Row → Row → Bool) (r : Row) : Row → Bool :=
  List.rec (fun _ => false)
    (fun x r ih t => Option.rec (ih (none :: t))
      (fun a => Bool.rec (ih (some a :: t)) (F t (some a :: r)) (Nat.beq a y)) x) r

/-- `t` read backwards, then `s`. -/
noncomputable def rev (t : Row) : Row → Row :=
  List.rec (fun s => s) (fun x _ ih s => ih (x :: s)) t

/-- The note `v` put in each gap of `r`, on top of the stack `st`; `t` is the part before, read
backwards. -/
noncomputable def locs (v : ℕ) (st : List Row) (r : Row) : Row → List Row :=
  List.rec (fun _ => st)
    (fun x r ih t => Option.rec (rev t (none :: some v :: none :: r) :: ih (none :: t))
      (fun a => ih (some a :: t)) x) r

/-- If `r` begins with a note, it is a neighbour of `a`. -/
def meet (P : Par) (a : ℕ) : Row → Bool
  | some b :: _ => isNbr P a b
  | _ => true

/-- `x` on top of the stack `st`, if `b`. -/
def push (b : Bool) (x : Row) (st : List Row) : List Row := bif b then x :: st else st

/-- The rows `F w`, for the neighbours `w` of `v` not yet in `r`, on top of `st`. -/
noncomputable def news (P : Par) (v : ℕ) (r : Row) (F : ℕ → Row) (st : List Row) : List Row :=
  push (!has (up P P.p v) r) (F (up P P.p v)) <| push (!has (dn P P.p v) r) (F (dn P P.p v)) <|
    push (!has (up P P.q v) r) (F (up P P.q v)) <| push (!has (dn P P.q v) r) (F (dn P P.q v)) st

/-- `1` for a joint, `0` for a rail. -/
def jt (P : Par) (a b : ℕ) : ℕ := bif isStep P P.p a b then 0 else 1

/-- The two ends are a rail apart. -/
noncomputable def ends (P : Par) (r : Row) : Bool :=
  match r, rev r [] with
  | some x :: _, some t :: _ => isStep P P.p x t
  | _, _ => false

/-- The first step is of the kind already settled. -/
def other (P : Par) : Row → Bool
  | some x :: some y :: _ => P.known && isStep P P.o x y
  | _ => false

/-- Every partial row of `Q` has the note `w`. -/
noncomputable def stays (w : ℕ) (Q : List Row) : Bool :=
  List.rec true (fun s _ ih => has w s && ih) Q

/-- The measure goes down: it was given by `P.m₁` and `P.m₂` in the row `r₀`; now it is given by
`w₁` and `w₂`, which come after every place where the row was turned (`Q`: the parts not moved). -/
noncomputable def less (P : Par) (r₀ : Row) (Q : List Row) (w₁ w₂ : ℕ) : Bool :=
  stays w₁ Q && (before (dn P P.m₁ P.c) w₁ r₀ ||
    (Nat.beq (dn P P.m₁ P.c) w₁ && has w₁ r₀ && (stays w₂ Q && before (dn P P.m₂ P.c) w₂ r₀)))

/-- The induction applies: the row begins as the first one did, and the measure is less. -/
noncomputable def back (P : Par) (r₀ : Row) (Q : List Row) : Row → Bool
  | some x :: some y :: _ =>
    (Nat.beq y (up P P.k x) && less P r₀ Q (dn P P.m₁ x) (dn P P.m₂ x)) ||
      (Nat.beq y (dn P P.k x) && less P r₀ Q (up P P.m₁ x) (up P P.m₂ x))
  | _ => false

/-- The notes `a` and `b` are next to each other in the partial row. -/
noncomputable def con (a b : ℕ) (r : Row) : Bool :=
  List.rec false (fun x r ih =>
    (match x, r with
      | some c, some d :: _ => (Nat.beq c a && Nat.beq d b) || (Nat.beq c b && Nat.beq d a)
      | _, _ => false) || ih) r

/-- The row from `x` to `t` is closed by a turn-back (`Turned`), read in the direction of `u`. -/
noncomputable def turned (u d : ℕ → ℕ → ℕ) (x t : ℕ) (r : Row) : Bool :=
  con x (u 2 x) r && (con (d 2 x) (d 4 x) r &&
    ((Nat.beq t (d 3 x) && (con (d 1 x) (d 3 x) r && (con (d 2 x) (d 5 x) r &&
        con (d 5 x) (d 7 x) r))) ||
      (Nat.beq t (u 3 x) && (con (u 3 x) (u 5 x) r && (con (d 1 x) (u 1 x) r &&
        con (d 2 x) (u 1 x) r)))))

/-- A turn-back at the two ends of the row, in one direction or the other. -/
noncomputable def tback (P : Par) (r : Row) : Bool :=
  match r, rev r [] with
  | some x :: _, some t :: _ => turned (up P) (dn P) x t r || turned (dn P) (up P) x t r
  | _, _ => false

/-- The case is closed, `a` joints made and `b` taken away. -/
noncomputable def fin (P : Par) (r₀ : Row) (Q : List Row) (r : Row) (a b : ℕ) : Bool :=
  Nat.blt a b || (Nat.ble a b && (ends P r || (other P r || (back P r₀ Q r ||
    ((Nat.beq P.tb 1 && tback P r₀) || (Nat.beq P.tb 2 && tback P r))))))

/-- The backbite of the row `r` to `y`; then `F`, with the part not moved, the new row, and the
joints made and taken away. -/
noncomputable def turn (P : Par) (y : ℕ) (r : Row) (F : Row → Row → ℕ → ℕ → Bool) : Bool :=
  match r with
  | some x :: _ => isNbr P x y && cut y (fun t s =>
      match t with
      | some z :: _ => forceRow (rev (rev t []) s) fun r => F s r (jt P x y) (jt P z y)
      | _ => false) r []
  | _ => false

/-- Backbites from `r` close the case `r₀`. They are the pairs of digits of `ms`, from the right:
`v + 1` for a backbite of the first note to `v`, `99` to read the row backwards. So far `a` joints
were made and `b` taken away; `Q` has the parts of the row that were not moved. The first number
bounds the number of backbites. -/
noncomputable def win (P : Par) (r₀ : Row) (i : ℕ) : ℕ → List Row → Row → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ _ => false)
    (fun _ ih ms Q r a b =>
      Bool.rec
        (Bool.rec
          (force (Nat.mod (Nat.add (Nat.pred (Nat.mod ms 100)) P.e) P.M) fun y =>
            turn P y r fun s r i j =>
              ih (Nat.div ms 100) (s :: Q) r (Nat.add a i) (Nat.add b j))
          (forceRow (rev r []) fun r => ih (Nat.div ms 100) ([] :: Q) r a b)
          (Nat.beq (Nat.mod ms 100) 99))
        (fin P r₀ Q r a b) (Nat.beq ms 0)) i

/-- A question about the note `v` of the row `r`; then `F`, with the answers on top of the stack
`st`. The kinds: `1`, in which gap is `v`? `2`, what follows it? `3`, what comes before it? -/
noncomputable def ask (P : Par) (k v : ℕ) (r : Row) (st : List Row) (F : List Row → Bool) : Bool :=
  Bool.rec
    ((inn P (up P P.p v) && (inn P (dn P P.p v) && (inn P (up P P.q v) && inn P (dn P P.q v)))) &&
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
digit of an operation is its kind: `0` for backbites that close the case, or a question (`ask`). -/
noncomputable def run (P : Par) (ops : List ℕ) : List Row → Bool :=
  List.rec (fun st => st.isEmpty)
    (fun op _ ih st =>
      match st with
      | [] => false
      | r :: st => forceRow r fun r =>
          Bool.rec
            (force (Nat.mod (Nat.add (Nat.div op 10) P.e) P.M) fun v =>
              ask P (Nat.mod op 10) v r st ih)
            (win P r 12 (Nat.div op 10) [] r 0 0 && ih st)
            (Nat.beq (Nat.mod op 10) 0)) ops

/-! ### The machine, equation by equation -/

theorem rec_eq {β : Type*} (c : Bool) (x y : β) :
    (Bool.rec x y c : β) = bif c then y else x := by cases c <;> rfl

theorem force_eq (x : ℕ) (F : ℕ → Bool) : force x F = F x := by cases x <;> rfl

theorem forceRow_eq (r : Row) (F : Row → Bool) : forceRow r F = F r := by
  induction r generalizing F with
  | nil => rfl
  | cons x r ih =>
    rcases x with _ | a
    · exact ih _
    · change (force a fun a => forceRow r fun r => F (some a :: r)) = _
      rw [force_eq, ih]

theorem rev_eq (t s : Row) : rev t s = t.reverse ++ s := by
  induction t generalizing s with
  | nil => rfl
  | cons x t ih => exact (ih _).trans (by simp)

theorem has_iff {y : ℕ} {r : Row} : has y r = true ↔ some y ∈ r := by
  induction r with
  | nil => simp [has]
  | cons x r ih =>
    rcases x with _ | a
    · exact ih.trans (by simp)
    · have e : has y (some a :: r) = bif Nat.beq a y then true else has y r := rec_eq _ _ _
      rw [e, Bool.cond_true_left, Bool.or_eq_true, ih, Nat.beq_eq]
      simp [eq_comm]

theorem before_spec {u w : ℕ} {r : Row} (h : before u w r = true) :
    ∃ s t, r = s ++ some u :: t ∧ some w ∈ t := by
  induction r with
  | nil => simp [before] at h
  | cons x r ih =>
    rcases x with _ | a
    · obtain ⟨s, t, rfl, ht⟩ := ih h
      exact ⟨none :: s, t, rfl, ht⟩
    · have e : before u w (some a :: r) = bif Nat.beq a u then has w r else before u w r :=
        rec_eq _ _ _
      rw [e] at h
      cases hu : Nat.beq a u <;> rw [hu] at h
      · obtain ⟨s, t, rfl, ht⟩ := ih h
        exact ⟨some a :: s, t, rfl, ht⟩
      · obtain rfl := Nat.eq_of_beq_eq_true hu
        exact ⟨[], r, rfl, has_iff.mp h⟩

theorem cut_spec {y : ℕ} {F : Row → Row → Bool} {r t₀ : Row} (h : cut y F r t₀ = true) :
    ∃ t s, t₀.reverse ++ r = t.reverse ++ some y :: s ∧ F t (some y :: s) = true := by
  induction r generalizing t₀ with
  | nil => simp [cut] at h
  | cons x r ih =>
    rcases x with _ | a
    · simpa using ih (t₀ := none :: t₀) h
    · have e : cut y F (some a :: r) t₀ =
          bif Nat.beq a y then F t₀ (some a :: r) else cut y F r (some a :: t₀) :=
        rec_eq _ _ _
      rw [e] at h
      cases ha : Nat.beq a y <;> rw [ha] at h
      · simpa using ih h
      · obtain rfl := Nat.eq_of_beq_eq_true ha
        exact ⟨t₀, r, rfl, h⟩

theorem mem_push {b : Bool} {x r : Row} {st : List Row} :
    r ∈ push b x st ↔ (b = true ∧ r = x) ∨ r ∈ st := by
  cases b <;> simp [push]

/-- What a question or a closed case leaves on the stack keeps the rows that were there. -/
theorem mem_locs {v : ℕ} {st : List Row} {r t x : Row} :
    x ∈ locs v st r t ↔
      x ∈ st ∨ ∃ r₁ r₂, r = r₁ ++ none :: r₂ ∧
        x = t.reverse ++ r₁ ++ none :: some v :: none :: r₂ := by
  induction r generalizing t with
  | nil => simp [locs]
  | cons y r ih =>
    have key : (∃ r₁ r₂, y :: r = r₁ ++ none :: r₂ ∧
        x = t.reverse ++ r₁ ++ none :: some v :: none :: r₂) ↔
        (y = none ∧ x = t.reverse ++ none :: some v :: none :: r) ∨
        ∃ r₁ r₂, r = r₁ ++ none :: r₂ ∧
          x = (y :: t).reverse ++ r₁ ++ none :: some v :: none :: r₂ := by
      constructor
      · rintro ⟨_ | ⟨z, r₁⟩, r₂, h, rfl⟩
        · obtain ⟨rfl, rfl⟩ := by simpa using h
          simp
        · obtain ⟨rfl, rfl⟩ := by simpa using h
          exact Or.inr ⟨r₁, r₂, rfl, by simp⟩
      · rintro (⟨rfl, rfl⟩ | ⟨r₁, r₂, rfl, rfl⟩)
        · exact ⟨[], r, rfl, by simp⟩
        · exact ⟨y :: r₁, r₂, rfl, by simp⟩
    rw [key]
    rcases y with _ | a
    · change x ∈ rev t _ :: locs v st r (none :: t) ↔ _
      rw [mem_cons, ih, rev_eq]
      simp only [true_and]
      tauto
    · change x ∈ locs v st r (some a :: t) ↔ _
      rw [ih]
      simp

/-! ### The machine is right -/

/-- The note is between `lo` and `hi`. -/
def In (P : Par) (a : ℕ) : Prop := P.lo ≤ a ∧ a ≤ P.hi

instance (P : Par) (a : ℕ) : Decidable (In P a) := inferInstanceAs (Decidable (_ ∧ _))

theorem inn_iff {P : Par} {a : ℕ} : inn P a = true ↔ In P a := by
  simp [inn, In]

/-- The numbers of the machine name the notes rightly: between `lo` and `hi`, also after a step of
at most `R`. -/
structure Window (P : Par) (R : ℕ) (f : ℤ → V) : Prop where
  up {a d : ℕ} : In P a → d ≤ R → In P (up P d a) →
    f ((Tree.up P d a : ℕ) - P.c) = f (a - P.c + d)
  dn {a d : ℕ} : In P a → d ≤ R → In P (dn P d a) →
    f ((Tree.dn P d a : ℕ) - P.c) = f (a - P.c - d)
  eq_up {a b d : ℕ} : In P a → In P b → d ≤ R → f (b - P.c) = f (a - P.c + d) → b = Tree.up P d a
  eq_dn {a b d : ℕ} : In P a → In P b → d ≤ R → f (b - P.c) = f (a - P.c - d) → b = Tree.dn P d a

/-- How much of the row is left from the note `v` on. -/
noncomputable def rest (v : V) (l : List V) : ℕ :=
  open Classical in (l.dropWhile fun w => decide (w ≠ v)).length

omit [Ring V] in
theorem rest_append {v : V} {l₁ : List V} (h : v ∉ l₁) (l₂ : List V) :
    rest v (l₁ ++ l₂) = rest v l₂ := by
  classical
  unfold rest
  rw [dropWhile_append_of_pos]
  intro w hw
  simpa using fun e : w = v => h (e ▸ hw)

omit [Ring V] in
theorem rest_cons_self (v : V) (l : List V) : rest v (v :: l) = l.length + 1 := by
  simp [rest]

omit [Ring V] in
theorem rest_le (v : V) (l : List V) : rest v l ≤ l.length := by
  classical
  exact (dropWhile_suffix _).length_le

/-- The measure of the row `l`, seen by `f`. -/
noncomputable def size (P : Par) (f : ℤ → V) (l : List V) : ℕ ×ₗ ℕ :=
  toLex (rest (f (-P.m₁)) l, rest (f (-P.m₂)) l)

/-- The row `l`, seen by `f`, begins with a step of `k` up. -/
def Starts (k : ℕ) (f : ℤ → V) (l : List V) : Prop := ∃ t, l = f 0 :: f k :: t

section

variable {P : Par} {n R : ℕ} {f : ℤ → V}

/-- The notes as the machine numbers them. -/
def note (P : Par) (f : ℤ → V) (a : ℕ) : V := f (a - P.c)

omit [Ring V] in
theorem isStep_iff (w : Window P R f) {d a b : ℕ} (hd : d ≤ R) (ha : In P a) (hb : In P b) :
    isStep P d a b = true ↔ note P f b = f (a - P.c + d) ∨ note P f b = f (a - P.c - d) := by
  simp only [isStep, Bool.or_eq_true, Nat.beq_eq]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (w.up ha hd hb)
    · exact Or.inr (w.dn ha hd hb)
  · exact Or.imp (w.eq_up ha hb hd) (w.eq_dn ha hb hd)

variable (w : Window P R f) (h : Line n P.p P.q G D f) (hp : P.p ≤ R) (hq : P.q ≤ R)

include w h hp in
theorem rail_iff {a b : ℕ} (ha : In P a) (hb : In P b) :
    isStep P P.p a b = true ↔ D.Adj (note P f a) (note P f b) := by
  rw [isStep_iff w hp ha hb]; exact h.rail.symm

include w h hp hq in
theorem isNbr_iff {a b : ℕ} (ha : In P a) (hb : In P b) :
    isNbr P a b = true ↔ G.Adj (note P f a) (note P f b) := by
  rw [isNbr, Bool.or_eq_true, isStep_iff w hp ha hb, isStep_iff w hq ha hb, or_assoc]
  exact h.adj.symm

include w in
omit [Ring V] in
theorem note_inj {a b : ℕ} (ha : In P a) (hb : In P b) (e : note P f a = note P f b) : a = b :=
  (w.eq_up hb ha (Nat.zero_le _) (by simpa [note] using e)).trans
    (w.eq_up hb hb (Nat.zero_le _) (by simp)).symm

include w h hp in
theorem jt_eq {a b : ℕ} (ha : In P a) (hb : In P b) :
    jt P a b = off D (note P f a) (note P f b) := by
  unfold jt
  by_cases e : isStep P P.p a b = true
  · rw [e, off_eq_zero.mpr ((rail_iff w h hp ha hb).mp e)]; rfl
  · rw [Bool.eq_false_of_not_eq_true e, off_eq_one fun hc => e ((rail_iff w h hp ha hb).mpr hc)]
    rfl

/-- All notes of the partial row are between `lo` and `hi`. -/
def Inside (P : Par) (r : Row) : Prop := ∀ a, some a ∈ r → In P a

include w h hp hq in
/-- One backbite. -/
theorem turn_spec {y : ℕ} {r : Row} {F : Row → Row → ℕ → ℕ → Bool} (ht : turn P y r F = true)
    (hr : Inside P r) {l : List V} (hl : l.Nodup) (hf : Fits (note P f) r l) :
    ∃ s r' i j l', F s r' i j = true ∧ Inside P r' ∧ Linked G l l' ∧ Fits (note P f) r' l' ∧
      joints D l' + j = joints D l + i ∧
      ∀ v, some v ∈ s → rest (note P f v) l' = rest (note P f v) l := by
  unfold turn at ht
  split at ht
  · next x r₁ =>
    obtain ⟨hxy, ht⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨t, s, e, ht⟩ := cut_spec ht
    rcases t with _ | ⟨_ | z, t⟩
    · simp at ht
    · simp at ht
    simp only [forceRow_eq, rev_eq, reverse_reverse, append_nil] at ht
    have e : some x :: r₁ = (some z :: t).reverse ++ some y :: s := by simpa using e
    rw [e] at hf hr
    have hz : In P z := hr z (by simp)
    have hy : In P y := hr y (by simp)
    have hx : In P x := hr x (by rw [← e]; simp)
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := fits_append.mp hf
    have h3 : Fits (note P f) (some z :: t) l₁.reverse := by simpa using h1.reverse
    have h4 : l₁.getLast? = some (note P f z) := by rw [← head?_reverse]; exact h3.head? rfl
    have h5 : l₂.head? = some (note P f y) := h2.head? rfl
    have h6 : l₁.head? = some (note P f x) := by
      have h0 := (e ▸ hf).head? (a := x) rfl
      cases l₁ with
      | nil => simp at h4
      | cons => simpa using h0
    refine ⟨_, _, _, _, l₁.reverse ++ l₂, ht, fun a ha => hr a ?_,
      linked_front h6 h5 ((isNbr_iff w h hp hq hx hy).mp hxy), fits_append.mpr ⟨_, _, rfl, h3, h2⟩,
      ?_, fun v hv => ?_⟩
    · simp only [mem_append, mem_reverse]
      exact mem_append.mp (by simpa using ha)
    · rw [joints_append h4 h5, joints_append (by rw [getLast?_reverse]; exact h6) h5,
        joints_reverse, jt_eq w h hp hx hy, jt_eq w h hp hz hy]
      omega
    · have hv : note P f v ∉ l₁ := fun hc =>
        (nodup_append.mp hl).2.2 _ hc _ (h2.mem hv) rfl
      rw [rest_append hv, rest_append (by simpa using hv)]
  · simp at ht

omit [Ring V] in
theorem before_rest {u v : ℕ} {r : Row} (hb : before u v r = true) {l : List V} (hl : l.Nodup)
    (hf : Fits (note P f) r l) :
    some u ∈ r ∧ some v ∈ r ∧ rest (note P f v) l < rest (note P f u) l := by
  obtain ⟨s, t, rfl, ht⟩ := before_spec hb
  refine ⟨by simp, by simp [ht], ?_⟩
  obtain ⟨l₁, _, rfl, -, l₂, rfl, h2⟩ := fits_append.mp hf
  have hv := h2.mem ht
  have hn := nodup_append.mp hl
  rw [rest_append (v := note P f u) fun hc => hn.2.2 _ hc _ (by simp) rfl, rest_cons_self,
    rest_append (v := note P f v) fun hc => hn.2.2 _ hc _ (mem_cons_of_mem _ hv) rfl]
  have e := rest_append (l₁ := [note P f u]) (v := note P f v)
    (by simpa using fun e : note P f v = note P f u => (nodup_cons.mp hn.2.1).1 (e ▸ hv)) l₂
  rw [singleton_append] at e
  rw [e]
  exact Nat.lt_succ_of_le (rest_le _ _)

theorem stays_iff {v : ℕ} {Q : List Row} : stays v Q = true ↔ ∀ s ∈ Q, some v ∈ s := by
  induction Q with
  | nil => simp [stays]
  | cons s Q ih =>
    change (has v s && stays v Q) = true ↔ _
    rw [Bool.and_eq_true, has_iff, ih]
    simp

/-- What a tree can prove of rows: a property that `Lower` gives, and that comes back along
backbites which make no more joints than they take away. -/
structure Goal (G D : SimpleGraph V) (Z : List V → Prop) : Prop where
  lower {l : List V} : Lower G D l → Z l
  back {l l' : List V} : Z l' → Linked G l l' → joints D l' ≤ joints D l → Z l

omit [Ring V] in
theorem goal_lower : Goal G D (Lower G D) := ⟨id, fun h => h.of_linked⟩

/-- What the induction gives: rows seen by some `f'`, beginning with the step `k`, whose measure is
less than that of `l₀` seen by `f`. -/
def Below (P : Par) (n : ℕ) (G D : SimpleGraph V) (Z : List V → Prop) (f : ℤ → V)
    (l₀ : List V) : Prop :=
  ∀ f' l, Line n P.p P.q G D f' → IsHamPath G l → Starts P.k f' l →
    size P f' l < size P f l₀ → Z l

/-- What is settled: the rows that begin with the other step. -/
def Settled (P : Par) (n : ℕ) (G D : SimpleGraph V) (Z : List V → Prop) : Prop :=
  P.known = true → ∀ f' l, Line n P.p P.q G D f' → IsHamPath G l → Starts P.o f' l → Z l

/-- Two vertices are next to each other in a list. -/
def Con (a b : V) (l : List V) : Prop := ∃ s t, l = s ++ a :: b :: t ∨ l = s ++ b :: a :: t

/-- **A turn-back** at the ends of the row, for the steps 2 and 3. The two steps of 3 from `-3` to
`0` and from `-5` to `-2`, with the steps of 2 from `0` to `2`, `-1` to `-3`, `-2` to `-4` and `-5`
to `-7`, join the two strands above and the two strands below. One of the two steps of 3 joins the
last note of the row to the first, `f 0`. -/
def Turned (f : ℤ → V) (l : List V) : Prop :=
  l.head? = some (f 0) ∧ Con (f 0) (f 2) l ∧ Con (f (-2)) (f (-4)) l ∧
    ((l.getLast? = some (f (-3)) ∧ Con (f (-1)) (f (-3)) l ∧ Con (f (-2)) (f (-5)) l ∧
        Con (f (-5)) (f (-7)) l) ∨
      (l.getLast? = some (f 3) ∧ Con (f 3) (f 5) l ∧ Con (f (-1)) (f 1) l ∧
        Con (f (-2)) (f 1) l))

/-- What the turn-backs give, for the row `l₀`. -/
def Twisted (P : Par) (n R : ℕ) (G D : SimpleGraph V) (Z : List V → Prop) (l₀ : List V) : Prop :=
  (P.tb = 1 → 7 ≤ R ∧ ∀ f', Line n P.p P.q G D f' → Turned f' l₀ → Z l₀) ∧
    (P.tb = 2 → 7 ≤ R ∧ ∀ f' l, Line n P.p P.q G D f' → IsHamPath G l → Turned f' l → Z l)

omit [Ring V] in
theorem con_spec {a b : ℕ} {r : Row} {g : ℕ → V} (h : con a b r = true) {l : List V}
    (hf : Fits g r l) : some a ∈ r ∧ some b ∈ r ∧ Con (g a) (g b) l := by
  induction r generalizing l with
  | nil => simp [con] at h
  | cons x r ih =>
    change (_ || con a b r) = true at h
    obtain h | h' := (Bool.or_eq_true _ _).mp h
    · split at h
      · next c d r =>
        obtain ⟨_, rfl, t, rfl, -⟩ := hf
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp, by simp, [], t, Or.inl rfl⟩
        · exact ⟨by simp, by simp, [], t, Or.inr rfl⟩
      · simp at h
    · rcases x with _ | c
      · obtain ⟨u, l', rfl, hf⟩ := hf
        obtain ⟨h1, h2, s, t, e | e⟩ := ih h' hf <;>
          refine ⟨mem_cons_of_mem _ h1, mem_cons_of_mem _ h2, u ++ s, t, ?_⟩ <;> simp [e]
      · obtain ⟨l', rfl, hf⟩ := hf
        obtain ⟨h1, h2, s, t, e | e⟩ := ih h' hf <;>
          refine ⟨mem_cons_of_mem _ h1, mem_cons_of_mem _ h2, g c :: s, t, ?_⟩ <;> simp [e]

omit [Ring V] in
theorem turned_spec {f' : ℤ → V} {u d : ℕ → ℕ → ℕ} {x t : ℕ} {r : Row}
    (h : turned u d x t r = true) (hr : Inside P r) {l : List V} (hf : Fits (note P f) r l)
    (hx : l.head? = some (note P f x)) (ht : l.getLast? = some (note P f t)) (hti : In P t)
    (h0 : note P f x = f' 0) (hu : ∀ m : ℕ, m ≤ 7 → In P (u m x) → note P f (u m x) = f' m)
    (hd : ∀ m : ℕ, m ≤ 7 → In P (d m x) → note P f (d m x) = f' (-m)) : Turned f' l := by
  have U : ∀ m : ℕ, m ≤ 7 → some (u m x) ∈ r → note P f (u m x) = f' m :=
    fun m hm h => hu m hm (hr _ h)
  have E : ∀ m : ℕ, m ≤ 7 → some (d m x) ∈ r → note P f (d m x) = f' (-m) :=
    fun m hm h => hd m hm (hr _ h)
  simp only [turned, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have c1 := con_spec h1 hf
  have c2 := con_spec h2 hf
  rw [h0, U 2 (by norm_num) c1.2.1] at c1
  rw [E 2 (by norm_num) c2.1, E 4 (by norm_num) c2.2.1] at c2
  refine ⟨h0 ▸ hx, c1.2.2, c2.2.2, ?_⟩
  rcases h3 with ⟨rfl, h3, h4, h5⟩ | ⟨rfl, h3, h4, h5⟩
  · have c3 := con_spec h3 hf
    have c4 := con_spec h4 hf
    have c5 := con_spec h5 hf
    rw [E 1 (by norm_num) c3.1, E 3 (by norm_num) c3.2.1] at c3
    rw [E 2 (by norm_num) c4.1, E 5 (by norm_num) c4.2.1] at c4
    rw [E 5 (by norm_num) c5.1, E 7 (by norm_num) c5.2.1] at c5
    rw [hd 3 (by norm_num) hti] at ht
    exact Or.inl ⟨ht, c3.2.2, c4.2.2, c5.2.2⟩
  · have c3 := con_spec h3 hf
    have c4 := con_spec h4 hf
    have c5 := con_spec h5 hf
    rw [U 3 (by norm_num) c3.1, U 5 (by norm_num) c3.2.1] at c3
    rw [E 1 (by norm_num) c4.1, U 1 (by norm_num) c4.2.1] at c4
    rw [E 2 (by norm_num) c5.1, U 1 (by norm_num) c5.2.1] at c5
    rw [hu 3 (by norm_num) hti] at ht
    exact Or.inr ⟨ht, c3.2.2, c4.2.2, c5.2.2⟩

include w h in
theorem tback_spec (hR : 7 ≤ R) {r : Row} (ht : tback P r = true) (hr : Inside P r) {l : List V}
    (hf : Fits (note P f) r l) : ∃ f', Line n P.p P.q G D f' ∧ Turned f' l := by
  unfold tback at ht
  split at ht
  · next x r' t _ e =>
    rw [rev_eq, append_nil] at e
    have hx := hr x (by simp)
    have hti := hr t (by rw [← mem_reverse, e]; simp)
    have k1 := hf.head? (a := x) rfl
    have k2 : l.getLast? = some (note P f t) := by
      rw [← head?_reverse]; exact hf.reverse.head? (by rw [e]; rfl)
    rcases (Bool.or_eq_true _ _).mp ht with ht | ht
    · refine ⟨_, h.up (x - P.c), turned_spec ht hr hf k1 k2 hti (by simp [note])
        (fun m hm hi => w.up hx (hm.trans hR) hi) fun m hm hi => ?_⟩
      rw [note, w.dn hx (hm.trans hR) hi, sub_eq_add_neg _ (m : ℤ)]
    · refine ⟨_, h.down (x - P.c), turned_spec ht hr hf k1 k2 hti (by simp [note])
        (fun m hm hi => w.dn hx (hm.trans hR) hi) fun m hm hi => ?_⟩
      rw [note, w.up hx (hm.trans hR) hi, sub_neg_eq_add]
  · simp at ht

include w in
omit [Ring V] in
theorem less_spec (h1 : P.m₁ ≤ R) (h2 : P.m₂ ≤ R) (hc : In P P.c) {r₀ : Row} {Q : List Row}
    {w₁ w₂ : ℕ} (hs : less P r₀ Q w₁ w₂ = true) (hr : Inside P r₀) {l₀ l : List V}
    (hl₀ : l₀.Nodup) (hf : Fits (note P f) r₀ l₀)
    (hQ : ∀ v, (∀ s ∈ Q, some v ∈ s) → rest (note P f v) l = rest (note P f v) l₀) {f' : ℤ → V}
    (e1 : In P w₁ → f' (-P.m₁) = note P f w₁) (e2 : In P w₂ → f' (-P.m₂) = note P f w₂) :
    size P f' l < size P f l₀ := by
  have key : ∀ m ≤ R, In P (dn P m P.c) → f (-m) = note P f (dn P m P.c) := fun m hm hi => by
    rw [note, w.dn hc hm hi]; simp
  simp only [less, Bool.and_eq_true, Bool.or_eq_true, stays_iff, Nat.beq_eq, has_iff] at hs
  rw [size, size, Prod.Lex.toLex_lt_toLex]
  obtain ⟨hs, hb | ⟨⟨hb, hw⟩, hs', hb'⟩⟩ := hs
  · obtain ⟨k1, k2, k3⟩ := before_rest hb hl₀ hf
    left
    rwa [e1 (hr _ k2), key _ h1 (hr _ k1), hQ _ hs]
  · obtain ⟨k1, k2, k3⟩ := before_rest hb' hl₀ hf
    right
    dsimp only
    rw [e1 (hr _ hw), key _ h1 (hb ▸ hr _ hw), hQ _ hs, hb, e2 (hr _ k2), key _ h2 (hr _ k1),
      hQ _ hs']
    exact ⟨rfl, k3⟩

include w h in
/-- The row begins with a step of `d`: seen from its first note, it is one of the rows `Starts`. -/
theorem starts_up {d x y : ℕ} {r : Row} (hd : d ≤ R) (hx : In P x) (hy : In P y)
    (e : y = up P d x) {l : List V} (hf : Fits (note P f) (some x :: some y :: r) l) :
    Line n P.p P.q G D (fun a => f (x - P.c + a)) ∧ Starts d (fun a => f (x - P.c + a)) l := by
  obtain ⟨_, rfl, t, rfl, -⟩ := hf
  refine ⟨h.up _, t, ?_⟩
  subst e
  simp only [note, add_zero, w.up hx hd hy]

include w h in
theorem starts_dn {d x y : ℕ} {r : Row} (hd : d ≤ R) (hx : In P x) (hy : In P y)
    (e : y = dn P d x) {l : List V} (hf : Fits (note P f) (some x :: some y :: r) l) :
    Line n P.p P.q G D (fun a => f (x - P.c - a)) ∧ Starts d (fun a => f (x - P.c - a)) l := by
  obtain ⟨_, rfl, t, rfl, -⟩ := hf
  refine ⟨h.down _, t, ?_⟩
  subst e
  simp only [note, sub_zero, w.dn hx hd hy]

/-- The bounds on the steps and the notes of the measure. -/
structure Small (P : Par) (R : ℕ) : Prop where
  p : P.p ≤ R
  q : P.q ≤ R
  k : P.k ≤ R
  o : P.o ≤ R
  m₁ : P.m₁ ≤ R
  m₂ : P.m₂ ≤ R
  c : In P P.c

include w h in
theorem fin_spec (hR : Small P R) {Z : List V → Prop} (hZ : Goal G D Z) {r₀ r : Row}
    {Q : List Row} {a b : ℕ} {l₀ l : List V}
    (hw : fin P r₀ Q r a b = true) (hI : Below P n G D Z f l₀) (hS : Settled P n G D Z)
    (hT : Twisted P n R G D Z l₀) (hr₀ : Inside P r₀) (hr : Inside P r) (hl₀ : IsHamPath G l₀)
    (hf₀ : Fits (note P f) r₀ l₀)
    (hf : Fits (note P f) r l) (hL : Linked G l₀ l) (hj : joints D l + b = joints D l₀ + a)
    (hQ : ∀ v, (∀ s ∈ Q, some v ∈ s) → rest (note P f v) l = rest (note P f v) l₀) :
    Z l₀ := by
  have hl := hL.isHamPath hl₀
  simp only [fin, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hw
  rcases hw with hab | ⟨hab, hw⟩
  · exact hZ.lower fun _ => ⟨l, hL, by omega⟩
  rcases hw with hw | hw | hw | ⟨htb, hw⟩ | ⟨htb, hw⟩
  rotate_right
  · obtain ⟨h1, h2⟩ := hT.2 (Nat.eq_of_beq_eq_true htb)
    obtain ⟨f', h3, h4⟩ := tback_spec w h h1 hw hr hf
    exact hZ.back (h2 f' l h3 hl h4) hL (by omega)
  rotate_right
  · obtain ⟨h1, h2⟩ := hT.1 (Nat.eq_of_beq_eq_true htb)
    obtain ⟨f', h3, h4⟩ := tback_spec w h h1 hw hr₀ hf₀
    exact h2 f' h3 h4
  all_goals refine hZ.back ?_ hL (by omega)
  · unfold ends at hw
    split at hw
    · next x r' t _ e =>
      rw [rev_eq, append_nil] at e
      have ht : some t ∈ some x :: r' := by rw [← mem_reverse, e]; simp
      have hD := (rail_iff w h hR.p (hr x (by simp)) (hr t ht)).mp hw
      refine hZ.lower <| lower_of_ends hl (hf.head? rfl) ?_ (h.adj.mpr ?_) hD
      · rw [← head?_reverse]
        exact hf.reverse.head? (by rw [e]; rfl)
      · exact (h.rail.mp hD).elim Or.inl fun e => Or.inr (Or.inl e)
    · simp at hw
  · unfold other at hw
    split at hw
    · next x y r =>
      simp only [Bool.and_eq_true, isStep, Bool.or_eq_true, Nat.beq_eq] at hw
      have hx := hr x (by simp)
      have hy := hr y (by simp)
      rcases hw.2 with e | e
      · obtain ⟨h1, h2⟩ := starts_up w h hR.o hx hy e hf
        exact hS hw.1 _ _ h1 hl h2
      · obtain ⟨h1, h2⟩ := starts_dn w h hR.o hx hy e hf
        exact hS hw.1 _ _ h1 hl h2
    · simp at hw
  · unfold back at hw
    split at hw
    · next x y r =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hw
      have hx := hr x (by simp)
      have hy := hr y (by simp)
      rcases hw with ⟨e, hw⟩ | ⟨e, hw⟩
      · obtain ⟨h1, h2⟩ := starts_up w h hR.k hx hy e hf
        refine hI _ _ h1 hl h2 (less_spec w hR.m₁ hR.m₂ hR.c hw hr₀ hl₀.1 hf₀ hQ
          (fun hi => ?_) fun hi => ?_)
        · rw [note, w.dn hx hR.m₁ hi, sub_eq_add_neg _ (P.m₁ : ℤ)]
        · rw [note, w.dn hx hR.m₂ hi, sub_eq_add_neg _ (P.m₂ : ℤ)]
      · obtain ⟨h1, h2⟩ := starts_dn w h hR.k hx hy e hf
        refine hI _ _ h1 hl h2 (less_spec w hR.m₁ hR.m₂ hR.c hw hr₀ hl₀.1 hf₀ hQ
          (fun hi => ?_) fun hi => ?_)
        · rw [note, w.up hx hR.m₁ hi, sub_neg_eq_add]
        · rw [note, w.up hx hR.m₂ hi, sub_neg_eq_add]
    · simp at hw

theorem win_succ (P : Par) (r₀ : Row) (i ms : ℕ) (Q : List Row) (r : Row) (a b : ℕ) :
    win P r₀ (i + 1) ms Q r a b =
      bif Nat.beq ms 0 then fin P r₀ Q r a b
      else bif Nat.beq (ms % 100) 99 then win P r₀ i (ms / 100) ([] :: Q) r.reverse a b
      else turn P ((ms % 100 - 1 + P.e) % P.M) r fun s r j k =>
        win P r₀ i (ms / 100) (s :: Q) r (a + j) (b + k) := by
  have e : win P r₀ (i + 1) ms Q r a b =
      bif Nat.beq ms 0 then fin P r₀ Q r a b
      else bif Nat.beq (ms % 100) 99 then
        forceRow (rev r []) fun r => win P r₀ i (ms / 100) ([] :: Q) r a b
      else force ((ms % 100 - 1 + P.e) % P.M) fun y => turn P y r fun s r j k =>
        win P r₀ i (ms / 100) (s :: Q) r (a + j) (b + k) := by
    refine (rec_eq (β := Bool) _ _ _).trans ?_
    congr 1
    exact rec_eq (β := Bool) _ _ _
  rw [e, forceRow_eq, force_eq, rev_eq, append_nil]

include w h in
theorem win_spec (hR : Small P R) {Z : List V → Prop} (hZ : Goal G D Z) {r₀ : Row}
    {l₀ : List V} (hI : Below P n G D Z f l₀) (hS : Settled P n G D Z)
    (hT : Twisted P n R G D Z l₀) (hr₀ : Inside P r₀) (hl₀ : IsHamPath G l₀)
    (hf₀ : Fits (note P f) r₀ l₀) {i ms : ℕ} {Q : List Row} {r : Row} {a b : ℕ}
    (hw : win P r₀ i ms Q r a b = true) (hr : Inside P r) {l : List V}
    (hf : Fits (note P f) r l) (hL : Linked G l₀ l) (hj : joints D l + b = joints D l₀ + a)
    (hQ : ∀ v, (∀ s ∈ Q, some v ∈ s) → rest (note P f v) l = rest (note P f v) l₀) :
    Z l₀ := by
  induction i generalizing ms Q r a b l with
  | zero => simp [win] at hw
  | succ i ih =>
    rw [win_succ] at hw
    cases h0 : Nat.beq ms 0 <;> rw [h0] at hw
    swap
    · exact fin_spec w h hR hZ hw hI hS hT hr₀ hr hl₀ hf₀ hf hL hj hQ
    cases h9 : Nat.beq (ms % 100) 99 <;> rw [h9] at hw <;>
      simp only [Bool.cond_true, Bool.cond_false] at hw
    · obtain ⟨s, r', j, k, l', h1, h2, h3, h4, h5, h6⟩ :=
        turn_spec w h hR.p hR.q hw hr (hL.isHamPath hl₀).1 hf
      refine ih h1 h2 h4 (hL.trans h3) (by omega) fun v hv => ?_
      rw [h6 v (hv s (by simp)), hQ v fun s' hs' => hv s' (by simp [hs'])]
    · refine ih hw (fun a ha => hr a (by simpa using ha)) hf.reverse (hL.trans (.reverse l))
        (by rwa [joints_reverse]) fun v hv => ?_
      simpa using hv [] (by simp)

/-! ### The questions -/

omit [Ring V] in
theorem exists_locs {g : ℕ → V} {r : Row} {l : List V} (hf : Fits g r l) {v : ℕ} (hv : g v ∈ l)
    (hr : ∀ a, some a ∈ r → g a ≠ g v) :
    ∃ r₁ r₂, r = r₁ ++ none :: r₂ ∧ Fits g (r₁ ++ none :: some v :: none :: r₂) l := by
  induction r generalizing l with
  | nil => obtain rfl : l = [] := hf
           simp at hv
  | cons a r ih =>
    have hr' : ∀ a, some a ∈ r → g a ≠ g v := fun a ha => hr a (mem_cons_of_mem _ ha)
    rcases a with _ | a
    · obtain ⟨u, l', rfl, hf⟩ := hf
      rcases mem_append.mp hv with hv | hv
      · obtain ⟨u₁, u₂, rfl⟩ := append_of_mem hv
        exact ⟨[], r, rfl, u₁, _, by simp, u₂ ++ l', rfl, u₂, l', rfl, hf⟩
      · obtain ⟨r₁, r₂, rfl, h2⟩ := ih hf hv hr'
        exact ⟨none :: r₁, r₂, rfl, u, l', rfl, h2⟩
    · obtain ⟨l', rfl, hf⟩ := hf
      have hv : g v ∈ l' := (mem_cons.mp hv).resolve_left fun e => hr a (by simp) e.symm
      obtain ⟨r₁, r₂, rfl, h2⟩ := ih hf hv hr'
      exact ⟨some a :: r₁, r₂, rfl, l', rfl, h2⟩

include w h in
/-- The answers that `news` gives: a neighbour of `v` not in `r`. -/
theorem mem_news (hR : Small P R) {v : ℕ} (hv : In P v)
    (hn : In P (up P P.p v) ∧ In P (dn P P.p v) ∧ In P (up P P.q v) ∧ In P (dn P P.q v)) {r : Row}
    {F : ℕ → Row} {st : List Row} {u : V} (hu : G.Adj (note P f v) u)
    (hr : ∀ a, some a ∈ r → note P f a ≠ u) :
    ∃ b, In P b ∧ u = note P f b ∧ F b ∈ news P v r F st := by
  have key : ∀ b, u = note P f b → (!has b r) = true := fun b e => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, has_iff]
    exact fun hc => hr b hc e.symm
  obtain ⟨h1, h2, h3, h4⟩ := hn
  simp only [news, mem_push]
  rcases h.adj.mp hu with e | e | e | e
  · have e : u = note P f (up P P.p v) := e.trans (w.up hv hR.p h1).symm
    exact ⟨_, h1, e, Or.inl ⟨key _ e, rfl⟩⟩
  · have e : u = note P f (dn P P.p v) := e.trans (w.dn hv hR.p h2).symm
    exact ⟨_, h2, e, Or.inr (Or.inl ⟨key _ e, rfl⟩)⟩
  · have e : u = note P f (up P P.q v) := e.trans (w.up hv hR.q h3).symm
    exact ⟨_, h3, e, Or.inr (Or.inr (Or.inl ⟨key _ e, rfl⟩))⟩
  · have e : u = note P f (dn P P.q v) := e.trans (w.dn hv hR.q h4).symm
    exact ⟨_, h4, e, Or.inr (Or.inr (Or.inr (Or.inl ⟨key _ e, rfl⟩)))⟩

theorem of_mem_news {v : ℕ} (hn : In P (Tree.up P P.p v) ∧ In P (dn P P.p v) ∧
    In P (up P P.q v) ∧ In P (dn P P.q v)) {r x : Row} {F : ℕ → Row} {st : List Row}
    (hx : x ∈ news P v r F st) : x ∈ st ∨ ∃ b, In P b ∧ x = F b := by
  simp only [news, mem_push] at hx
  rcases hx with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
  · exact Or.inr ⟨_, hn.1, h⟩
  · exact Or.inr ⟨_, hn.2.1, h⟩
  · exact Or.inr ⟨_, hn.2.2.1, h⟩
  · exact Or.inr ⟨_, hn.2.2.2, h⟩
  · exact Or.inl h

theorem subset_news {v : ℕ} {r x : Row} {F : ℕ → Row} {st : List Row} (hx : x ∈ st) :
    x ∈ news P v r F st := by
  simp only [news, mem_push]
  tauto

include w h in
/-- **A question**: a row that fits `r` fits one of the answers. -/
theorem ask_spec (hR : Small P R) {k v : ℕ} {r : Row} {st : List Row} {F : List Row → Bool}
    (ha : ask P k v r st F = true) (hr : Inside P r) (hst : ∀ x ∈ st, Inside P x) :
    ∃ st', F st' = true ∧ (∀ x ∈ st, x ∈ st') ∧ (∀ x ∈ st', Inside P x) ∧
      ∀ l, IsHamPath G l → Fits (note P f) r l → ∃ x ∈ st', Fits (note P f) x l := by
  have e : ask P k v r st F = bif Nat.beq k 1 then
      inn P v && (!has v r && F (locs v st r [])) else
      (inn P (up P P.p v) && (inn P (dn P P.p v) && (inn P (up P P.q v) && inn P (dn P P.q v)))) &&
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
    · obtain ⟨r₁, r₂, rfl, h2⟩ := exists_locs hf (hl.2.1 (note P f v)) fun a ha e =>
        hn (note_inj w (hr a ha) hv e ▸ ha)
      exact ⟨_, mem_locs.mpr (Or.inr ⟨r₁, r₂, rfl, rfl⟩), by simpa using h2⟩
  obtain ⟨hn, hF⟩ := ha
  obtain ⟨t, s, er, hF⟩ := cut_spec hF
  obtain rfl : r = t.reverse ++ some v :: s := by simpa using er
  have hv : In P v := hr v (by simp)
  have hmeet : ∀ x : Row, Inside P x → (∀ b y, x = some b :: y →
      G.Adj (note P f v) (note P f b)) → meet P v x = true := by
    intro x hx hG
    rcases x with _ | ⟨_ | b, y⟩
    · rfl
    · rfl
    · exact (isNbr_iff w h hR.p hR.q hv (hx b (by simp))).mpr (hG b y rfl)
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
        have h5 : l₁.getLast? = some (note P f b) := by
          rw [← head?_reverse]; exact h3.reverse.head? (by simp)
        exact ((isChain_append.mp hc).2.2 _ h5 _ (by simp)).symm
      · have h5 : G.Adj (note P f v) c := by
          rw [← append_assoc] at hc
          exact ((isChain_append.mp hc).2.2 c (by simp) _ (by simp)).symm
        obtain ⟨b, hb, rfl, h6⟩ := mem_news w h hR (st := st)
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
          u ++ note P f b :: note P f v :: l₂, by simp, h3, u, _, rfl, _, rfl, _, rfl, h4⟩⟩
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
      · have h5 : G.Adj (note P f v) c := (isChain_cons_cons.mp hc).1
        obtain ⟨b, hb, rfl, h6⟩ := mem_news w h hR (st := st)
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

theorem run_cons (P : Par) (op : ℕ) (ops : List ℕ) (r : Row) (st : List Row) :
    run P (op :: ops) (r :: st) = bif Nat.beq (op % 10) 0 then
        win P r 12 (op / 10) [] r 0 0 && run P ops st
      else ask P (op % 10) ((op / 10 + P.e) % P.M) r st (run P ops) := by
  have e : run P (op :: ops) (r :: st) = forceRow r fun r => bif Nat.beq (op % 10) 0 then
        win P r 12 (op / 10) [] r 0 0 && run P ops st
      else force ((op / 10 + P.e) % P.M) fun v => ask P (op % 10) v r st (run P ops) := by
    refine Eq.trans ?_ (congrArg (forceRow r) (funext fun r => rec_eq (β := Bool) _ _ _))
    rfl
  rw [e, forceRow_eq, force_eq]

include w h in
theorem run_spec (hR : Small P R) {Z : List V → Prop} (hZ : Goal G D Z) {l : List V}
    (hI : Below P n G D Z f l) (hS : Settled P n G D Z) (hT : Twisted P n R G D Z l)
    (hl : IsHamPath G l) {ops : List ℕ} {st : List Row} (hrun : run P ops st = true)
    (hst : ∀ x ∈ st, Inside P x) {r : Row} (hr : r ∈ st) (hf : Fits (note P f) r l) :
    Z l := by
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
    · obtain ⟨st', h1, h2, h3, h4⟩ := ask_spec w h hR hrun hs hst'
      rcases mem_cons.mp hr with rfl | hr
      · obtain ⟨x, h5, h6⟩ := h4 l hl hf
        exact ih h1 h3 h5 h6
      · exact ih h1 h3 (h2 r hr) hf
    · rcases mem_cons.mp hr with rfl | hr
      · exact win_spec w h hR hZ hI hS hT hs hl hf hrun.1 hs hf .refl rfl fun _ _ => rfl
      · exact ih hrun.2 hst' hr hf

end

/-- The partial row to start from: the first note, then a step of `k` up. -/
def root (P : Par) : Row := [some P.c, some (up P P.k P.c), none]

/-- **A certificate that passes the check is right**: from every row that begins with a step of `k`,
what the tree proves holds. By strong induction on the measure. -/
theorem of_run {P : Par} {n R : ℕ} (hR : Small P R) {Z : List V → Prop} (hZ : Goal G D Z)
    (hW : ∀ f, Line n P.p P.q G D f → Window P R f) (hk : In P (up P P.k P.c))
    (hS : Settled P n G D Z) (hT : ∀ l, Twisted P n R G D Z l) {ops : List ℕ}
    (hrun : run P ops [root P] = true) {f : ℤ → V}
    {l : List V} (h : Line n P.p P.q G D f) (hl : IsHamPath G l) (hs : Starts P.k f l) :
    Z l := by
  induction hm : size P f l using WellFoundedLT.induction generalizing f l with
  | _ m ih =>
    subst hm
    have w := hW f h
    obtain ⟨t, rfl⟩ := hs
    have e0 : f 0 = note P f P.c := by simp [note]
    have e1 : f P.k = note P f (up P P.k P.c) := by simp [note, w.up hR.c hR.k hk]
    refine run_spec w h hR hZ (fun f' l' h1 h2 h3 h4 => ih _ h4 h1 h2 h3 rfl) hS (hT _) hl hrun
      (fun x hx a ha => ?_) mem_cons_self
      (e0 ▸ e1 ▸ ⟨_, rfl, _, rfl, t, [], by simp, rfl⟩)
    · obtain rfl := by simpa using hx
      rcases (by simpa [root] using ha : a = P.c ∨ a = up P P.k P.c) with rfl | rfl
      · exact hR.c
      · exact hk

/-! ### The two ways to number the notes -/

/-- Modulo `n`. -/
theorem Line.window_mod {P : Par} {n R : ℕ} {f : ℤ → V} (h : Line n P.p P.q G D f) (hM : P.M = n)
    (hc : P.c = 0) (hh : P.hi + 1 = n) (hR : R ≤ n) : Window P R f := by
  have hn : 0 < n := by omega
  have key : ∀ b x : ℕ, b < n → (n : ℤ) ∣ (b : ℤ) - x → b = x % n := fun b x hb hd => by
    rw [← Nat.mod_eq_of_lt hb]
    exact ((Nat.modEq_iff_dvd.mpr hd).symm : b ≡ x [MOD n])
  have key' : ∀ x : ℕ, (n : ℤ) ∣ ((x % n : ℕ) : ℤ) - x := fun x => by
    rw [← dvd_neg, neg_sub]
    exact Nat.modEq_iff_dvd.mp (Nat.mod_modEq x n)
  constructor
  · intro a d _ hd _
    rw [h.eq]
    have := key' (a + d)
    change (n : ℤ) ∣ (((a + d) % P.M : ℕ) : ℤ) - _ - _
    rw [hM, hc]
    push_cast at this ⊢
    simpa using this
  · intro a d _ hd _
    rw [h.eq]
    have := key' (a + (n - d))
    change (n : ℤ) ∣ (((a + (P.M - d)) % P.M : ℕ) : ℤ) - _ - _
    rw [hM, hc]
    push_cast [Nat.cast_sub (hd.trans hR)] at this ⊢
    have := dvd_add this (dvd_refl (n : ℤ))
    convert this using 1
    ring
  · intro a b d _ hb hd he
    change b = (a + d) % P.M
    rw [hM]
    refine key _ _ (by have := hb.2; omega) ?_
    have := h.eq.mp he
    rw [hc] at this
    push_cast at this ⊢
    simpa using this
  · intro a b d _ hb hd he
    change b = (a + (P.M - d)) % P.M
    rw [hM]
    refine key _ _ (by have := hb.2; omega) ?_
    have := dvd_sub (h.eq.mp he) (dvd_refl (n : ℤ))
    rw [hc] at this
    push_cast [Nat.cast_sub (hd.trans hR)] at this ⊢
    convert this using 1
    ring

/-- On the integers, for `n` large. -/
theorem Line.window_int {P : Par} {n R : ℕ} {f : ℤ → V} (h : Line n P.p P.q G D f)
    (hM : P.hi + R < P.M) (hn : P.hi - P.lo + R < n) : Window P R f := by
  have small : ∀ z : ℤ, (n : ℤ) ∣ z → |z| < n → z = 0 := fun z h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd h1 h2
  constructor
  · intro a d ha hd _
    have h1 := ha.2
    change f (((a + d) % P.M : ℕ) - _) = _
    rw [Nat.mod_eq_of_lt (by omega)]
    push_cast; ring_nf
  · intro a d ha hd hb
    have h1 := ha.2
    have h2 := hb.2
    change (a + (P.M - d)) % P.M ≤ _ at h2
    change f (((a + (P.M - d)) % P.M : ℕ) - _) = _
    rcases Nat.lt_or_ge a d with h3 | h3
    · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    · have e : a + (P.M - d) = a - d + P.M := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      push_cast [Nat.cast_sub h3]; ring_nf
  · intro a b d ha hb hd he
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨h3, h4⟩ := hb
    have := small _ (h.eq.mp he) (by rw [abs_lt]; omega)
    change b = (a + d) % P.M
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro a b d ha hb hd he
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨h3, h4⟩ := hb
    have := small _ (h.eq.mp he) (by rw [abs_lt]; omega)
    have e : a + (P.M - d) = b + P.M := by omega
    change b = (a + (P.M - d)) % P.M
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end Backbite.Tree
