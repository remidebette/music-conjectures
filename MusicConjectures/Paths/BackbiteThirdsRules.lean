module

public import Init.Data.RArray
public import MusicConjectures.Paths.BackbiteShare
public import MusicConjectures.Paths.BackbiteTreeRing

/-!
# Steps 3 and 4: what closes a case

Notes on a ring of `n`, joined by the steps 3 (the rails) and 4, minor and major thirds in
semitones. Two books of cases (`BackbiteShare`) treat them.

* **The start** (`Begun`): from any row, backbites lead to one with fewer steps of 4, or to one
  with a **block**: twelve notes in a line, every rail between them in the row, with an end of the
  row near the top of the block.
* **The sweep** (`Grown`): from a row with a block, backbites make the block longer, and an end of
  the row is again near its top. The rails taken away are only those just above the block; for each
  number of free notes left, from 21 down to 1, a few more cases never touch the other end of the
  block.

A case speaks of notes in a stretch of the ring, and refers to cases treated before it. So it holds
for `n` notes as soon as its stretch, and those of the cases it needs, fit in the ring: each entry
of a book says from which `n` on (`least`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Thirds

open List SimpleGraph Backbite.Tree Backbite.Share

/-- The notes from `lo` to `hi`, around the note `30`. -/
abbrev par (lo hi : ℕ) : Par := ⟨200, 0, lo, hi, 30, 3, 4, 3, 4, false, 3, 3, 0⟩

/-- A partial row written as a number, two digits for each place from the right: `1` for a gap,
`a + 2` for the note `a`. -/
noncomputable def dec (x : ℕ) : Row :=
  Nat.rec (fun _ => []) (fun _ ih x => Bool.rec
    ((Bool.rec (some (Nat.sub (Nat.mod x 100) 2)) none (Nat.beq (Nat.mod x 100) 1)) ::
      ih (Nat.div x 100)) [] (Nat.beq x 0)) 60 x

/-- All notes of the row are between `lo` and `hi`. -/
noncomputable def insideB (P : Par) (r : Row) : Bool :=
  List.rec true (fun x _ ih => Option.rec ih (fun a => inn P a && ih) x) r

theorem insideB_spec {P : Par} {r : Row} (h : insideB P r = true) : Inside P r := by
  induction r with
  | nil => simp [Inside]
  | cons x r ih =>
    rcases x with _ | a
    · intro b hb
      exact ih h b (by simpa using hb)
    · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      intro b hb
      rcases mem_cons.mp hb with e | hb
      · exact Option.some.inj e ▸ inn_iff.mp h1
      · exact ih h2 b hb

/-- `F a`, `F (a + 1)`, ..., `m` of them. -/
noncomputable def every (F : ℕ → Bool) (m : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ ih a => F a && ih (Nat.succ a)) m

theorem every_spec {F : ℕ → Bool} {m a : ℕ} (h : every F m a = true) {i : ℕ} (h1 : a ≤ i)
    (h2 : i < a + m) : F i = true := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
    rcases h1.eq_or_lt with rfl | h1
    · exact h3
    · exact ih h4 h1 (by omega)

variable {V : Type*} {G D : SimpleGraph V} [Ring V] {n lo hi : ℕ} {f : ℤ → V}

theorem window (h : Line n 3 4 G D f) (hi' : hi + 4 < 200) (hn : hi - lo + 4 < n) :
    Window (par lo hi) 4 f :=
  Line.window_int (P := par lo hi) h hi' hn

theorem small (h1 : lo ≤ 30) (h2 : 30 ≤ hi) : Small (par lo hi) 4 :=
  ⟨Nat.le_succ 3, Nat.le_refl 4, Nat.le_succ 3, Nat.le_refl 4, Nat.le_succ 3, Nat.le_succ 3, h1, h2⟩

omit [Ring V] in
/-- `b` is the note 3 above `a`. -/
theorem eq_add {P : Par} (w : Window P 4 f) (hM : P.hi + 4 < P.M) {a b : ℕ} (ha : In P a)
    (hb : In P b) (e : note P f b = f (a - P.c + 3)) : b = a + 3 := by
  have := w.eq_up (d := 3) ha hb (by omega) (by simpa [note] using e)
  rw [this]
  exact Nat.mod_eq_of_lt (by have := ha.2; change a + 3 < _; omega)

/-! ### The sweep -/

/-- Backbites that may take away the steps of 4, and the rails from a note between `m₀` and `m`; in
the sweep, `m₀` is `19`. -/
def cutTo (P : Par) (m₀ m z y : ℕ) : Bool :=
  !isStep P 3 z y || (Nat.ble m₀ (Nat.sub z (Nat.sub z y)) && Nat.ble (Nat.sub z (Nat.sub z y)) m)

/-- The rails above the note numbered `m`, up to the block, are in the row (`0` has the number
`30`). -/
def Above (n m : ℕ) (f : ℤ → V) (l : List V) : Prop :=
  ∀ i : ℤ, (m : ℤ) - 30 < i → i ≤ n - 12 → Con (f i) (f (i + 3)) l

/-- The row `l'` keeps these rails of `l`. -/
def Kept (n m : ℕ) (f : ℤ → V) (l l' : List V) : Prop :=
  ∀ i : ℤ, (m : ℤ) - 30 < i → i ≤ n - 12 → Con (f i) (f (i + 3)) l → Con (f i) (f (i + 3)) l'

/-- Backbites that keep the rails above `m` make the block longer by `b` notes. An end of the row
is near its top, unless nothing is left free (`t`). -/
def Grown (n m t : ℕ) (G : SimpleGraph V) (f : ℤ → V) (l : List V) : Prop :=
  ∃ l', ∃ b : ℕ, 1 ≤ b ∧ Linked G l l' ∧ Kept n m f l l' ∧
    (∀ i : ℤ, -11 ≤ i → i < b - 2 → Con (f i) (f (i + 3)) l') ∧
    ((∃ e : ℤ, b - 2 ≤ e ∧ e ≤ b + 4 ∧ l'.head? = some (f e)) ∨ (t = 1 ∧ m ≤ 30 + b))

omit [Ring V] in
/-- A rail that the backbites may take away is one from `m₀` to `m`. -/
theorem cutTo_rail {P : Par} (w : Window P 4 f) (hM : P.hi + 4 < P.M) {m₀ m a b : ℕ} (ha : In P a)
    (hb : In P b) (h : cutTo P m₀ m a b = true) {i : ℤ}
    (e : (f i = note P f a ∧ f (i + 3) = note P f b) ∨ (f i = note P f b ∧ f (i + 3) = note P f a))
    (hf : ∀ i j : ℤ, f i = f j → f (i + 3) = f (j + 3)) :
    ∃ v, In P v ∧ f i = note P f v ∧ m₀ ≤ v ∧ v ≤ m := by
  have st : isStep P 3 a b = true := by
    rw [isStep_iff w (by omega) ha hb]
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl (by rw [← e2]; exact hf _ _ e1)
    · right
      have h1 := hf _ _ (e1 : f i = f (b - P.c))
      have h2 : note P f a = f (b - P.c + 3) := e2 ▸ h1
      have h3 := eq_add w hM hb ha h2
      subst h3
      rw [← e1, e1]; unfold note; congr 1; push_cast; ring
  simp only [cutTo, st, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq,
    Nat.sub_eq] at h
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := eq_add w hM ha hb (by rw [← e2]; exact hf _ _ e1)
    exact ⟨a, ha, e1, by omega, by omega⟩
  · have := eq_add w hM hb ha (by rw [← e2]; exact hf _ _ e1)
    exact ⟨b, hb, e1, by omega, by omega⟩

theorem line_add (h : Line n 3 4 G D f) (i j : ℤ) (e : f i = f j) : f (i + 3) = f (j + 3) := by
  rw [h.eq] at e ⊢
  simpa using e

omit [Ring V] in
/-- From the row `l`, backbites lead to a row settled before, with fewer rails to take away. -/
theorem Grown.of_linked {m t m' t' : ℕ} {l l' : List V} (h : Grown n m' t' G f l')
    (hL : Linked G l l') (hk : Kept n m f l l') (hm : m' ≤ m)
    (ht : t' = 1 → t = 1 ∧ m' = m) : Grown n m t G f l := by
  obtain ⟨l₁, b, h1, h2, h3, h4, h5⟩ := h
  exact ⟨l₁, b, h1, hL.trans h2, fun i h6 h7 h8 => h3 i (by omega) h7 (hk i h6 h7 h8), h4,
    h5.imp id fun h => by
      obtain ⟨h6, rfl⟩ := ht h.1
      exact ⟨h6, h.2⟩⟩

/-- An entry of a book is a number. Its digits from the right: `t` (one), `m` (two), then two each
for the notes `hi` and `lo` of its stretch, the least number of notes, and `used`; then the partial
row. The books for one number of notes have the row just after `m`. This is `m`. -/
def lim (e : ℕ) : ℕ := Nat.mod (Nat.div e 10) 100

/-- Whether the rails above `m` are known to be in the row. -/
def tag (e : ℕ) : ℕ := Nat.mod e 10

/-- The partial row, in a book for one number of notes. -/
noncomputable def rowOf (e : ℕ) : Row := dec (Nat.div e 1000)

/-- The highest note of the stretch. -/
def top (e : ℕ) : ℕ := Nat.mod (Nat.div e 1000) 100

/-- The lowest note of the stretch. -/
def bot (e : ℕ) : ℕ := Nat.mod (Nat.div e 100000) 100

/-- The entry holds from this number of notes on. -/
def least (e : ℕ) : ℕ := Nat.mod (Nat.div e 10000000) 100

/-- The proof uses the entry itself only when at least this many notes are free. -/
def used (e : ℕ) : ℕ := Nat.mod (Nat.div e 1000000000) 100

/-- The partial row, in a book for all numbers of notes. -/
noncomputable def row (e : ℕ) : Row := dec (Nat.div e 100000000000)

/-- The note numbered `a`, with the number `30` for `f 0`. -/
def mid (f : ℤ → V) (a : ℕ) : V := f (a - (30 : ℕ))

/-- The neighbours known of the note `a`, when the rails from the notes `v` with `k v` are in the
row. -/
def known (k : ℕ → Bool) (a : ℕ) : List ℕ :=
  bif k a then (bif Nat.ble 3 a && k (Nat.sub a 3) then [Nat.add a 3, Nat.sub a 3]
    else [Nat.add a 3])
  else (bif Nat.ble 3 a && k (Nat.sub a 3) then [Nat.sub a 3] else [])

theorem mem_known {k : ℕ → Bool} {a b : ℕ} (h : b ∈ known k a) :
    (b = a + 3 ∧ k a = true) ∨ (a = b + 3 ∧ k b = true) := by
  unfold known at h
  cases h1 : k a <;> cases h2 : (Nat.ble 3 a && k (Nat.sub a 3)) <;> rw [h1, h2] at h <;>
    simp only [Bool.cond_true, Bool.cond_false, mem_cons, not_mem_nil, or_false, Nat.add_eq,
      Nat.sub_eq] at h
  · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
    have := Nat.ble_eq.mp h3
    exact .inr ⟨by omega, h ▸ h4⟩
  · exact .inl ⟨h, rfl⟩
  · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
    have := Nat.ble_eq.mp h3
    rcases h with h | h
    · exact .inl ⟨h, rfl⟩
    · exact .inr ⟨by omega, h ▸ h4⟩

/-- The block has grown by `b` notes, in the row `r`. -/
noncomputable def longer (m t b : ℕ) (r : Row) : Bool :=
  Nat.ble 1 b && (every (fun v => con v (Nat.add v 3) r) (Nat.add 9 b) 19 &&
    ((match r with
      | some x :: _ => Nat.ble (Nat.add 28 b) x && Nat.ble x (Nat.add 34 b)
      | _ => false) || (Nat.beq t 1 && Nat.ble m (Nat.add 30 b))))

/-- The rules of the sweep, for the case `i` of the book `B`, with its `L` (`least`), `m` and `t`.
The reasons: `b < 100`, the block has grown by `b` notes; `100 + j`, the case `j`, treated
before. A neighbour known to be there may be just above the stretch. -/
noncomputable def sweep (lo hi : ℕ) (B : Lean.RArray ℕ) (i L m t : ℕ) : Kit where
  cut := cutTo (par lo hi) 19 m
  stop k r _ _ := Bool.rec
    (Nat.blt (Nat.sub k 100) i && force (B.get (Nat.sub k 100)) fun e =>
      Nat.ble (least e) L && (Nat.ble (lim e) m && ((Nat.beq (tag e) 0 ||
        (Nat.beq t 1 && Nat.beq (lim e) m)) && emb (fun a => a) r false (row e))))
    (longer m t k r) (Nat.blt k 100)
  bad r := Nat.beq t 1 && lacks (par lo (hi + 3)) (known (Nat.blt m)) r 1

/-- What a case of the sweep says, for the partial row `r`. -/
def Swept (n : ℕ) (r : Row) (m t : ℕ) (G D : SimpleGraph V) : Prop :=
  ∀ f l, Line n 3 4 G D f → IsHamPath G l → (t = 1 → Above n m f l) → Fits (mid f) r l →
    Grown n m t G f l

/-- The case `i` of the sweep passes. -/
noncomputable def sweeps (B : Lean.RArray ℕ) (i : ℕ) (ops : List ℕ) : Bool :=
  force (B.get i) fun e => force (bot e) fun lo => force (top e) fun hi => force (least e) fun L =>
    force (lim e) fun m => force (tag e) fun t =>
      (Nat.ble lo 23 && (Nat.ble 30 hi && Nat.blt (hi - lo + 4) L)) && forceRow (row e) fun r =>
        insideB (par lo hi) r && run (par lo hi) (sweep lo hi B i L m t) ops [r]

/-- The case `i` of a book for one number of notes passes. -/
noncomputable def passes (P : Par) (K : ℕ → Kit) (B : Lean.RArray ℕ) (i : ℕ) (ops : List ℕ) :
    Bool :=
  forceRow (rowOf (B.get i)) fun r => insideB P r && run P (K i) ops [r]

omit [Ring V] in
theorem longer_spec {P : Par} {m t b : ℕ} {r : Row} (hb : longer m t b r = true) {l : List V}
    (hf : Fits (note P f) r l) : 1 ≤ b ∧
      (∀ v, 19 ≤ v → v < 28 + b → Con (note P f v) (note P f (v + 3)) l) ∧
      ((∃ x, l.head? = some (note P f x) ∧ 28 + b ≤ x ∧ x ≤ 34 + b) ∨ (t = 1 ∧ m ≤ 30 + b)) := by
  simp only [longer, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hb
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨h1, fun v h4 h5 => ?_, h3.imp (fun h => ?_) id⟩
  · exact (con_spec (every_spec h2 h4 (by change v < 19 + (9 + b); omega)) hf).2.2
  · split at h
    · next x _ =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      exact ⟨x, hf.head? rfl, h⟩
    · simp at h

omit [Ring V] in
theorem mid_eq (f : ℤ → V) (i : ℤ) (h : -30 ≤ i) : mid f (i + 30).toNat = f i := by
  unfold mid; congr 1; push_cast; omega

omit [Ring V] in
theorem mid_three (f : ℤ → V) (v : ℕ) : mid f (v + 3) = f ((v : ℤ) - (30 : ℕ) + 3) := by
  unfold mid; congr 1; push_cast; ring

theorem kept_of_keeps (h : Line n 3 4 G D f) (w : Window (par lo hi) 4 f) (h3 : hi + 4 < 200)
    {m : ℕ} {l l' : List V} (hk : Keeps (par lo hi) (cutTo (par lo hi) 19 m) f l l') :
    Kept n m f l l' := by
  intro i h4 h5 h6
  rcases hk _ _ h6 with h7 | ⟨a, b, h7, h8, h9, h10⟩
  · exact h7
  · obtain ⟨v, -, h11, h12, h13⟩ := cutTo_rail w h3 h7 h8 h9 h10 (line_add h)
    have := Int.eq_zero_of_abs_lt_dvd (h.eq.mp h11) (by
      change |i - (v - (30 : ℕ))| < n
      rw [abs_lt]; omega)
    change i - (v - (30 : ℕ)) = 0 at this
    omega

/-- A case of the sweep that passes is right, when the ones before it are. -/
theorem swept_step {B : Lean.RArray ℕ} {i : ℕ} {ops : List ℕ} (hrun : sweeps B i ops = true)
    (hn : least (B.get i) ≤ n) (ih : ∀ j < i, least (B.get j) ≤ n →
      Swept n (row (B.get j)) (lim (B.get j)) (tag (B.get j)) G D) :
    Swept n (row (B.get i)) (lim (B.get i)) (tag (B.get i)) G D := by
  intro f l h hl ha hf
  simp only [sweeps, force_eq, forceRow_eq] at hrun
  generalize B.get i = e at hrun hn ha hf ⊢
  generalize lim e = m at hrun ha ⊢
  generalize tag e = t at hrun ha ⊢
  have h3 : top e < 100 := Nat.mod_lt _ (by decide)
  generalize top e = hi at hrun h3
  generalize bot e = lo at hrun
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hrun
  obtain ⟨⟨h1, h2, h4⟩, hr, hrun⟩ := hrun
  have w := window (lo := lo) (hi := hi) h (by omega) (by omega)
  have hr := insideB_spec hr
  refine run_spec (P := par lo hi) w h (small (by omega) h2) (fun k r a b l' hs hr hf hL _ hk => ?_)
    (fun r hb hr hf => ?_) hl hrun (by simpa using hr) mem_cons_self hf
  · have hk := kept_of_keeps h w (by omega) hk
    dsimp only [sweep] at hs
    cases hk1 : Nat.blt k 100 <;> rw [hk1] at hs
    · dsimp only at hs
      rw [force_eq] at hs
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hs
      obtain ⟨h4, h9, h5, h6, h7⟩ := hs
      refine Grown.of_linked (ih _ h4 (h9.trans hn) f l' h (hL.isHamPath hl) (fun ht => ?_)
        (emb_spec (free := false) h7 (fun _ _ _ => rfl) hf)) hL hk h5 fun ht => ?_
      · rcases h6 with h6 | ⟨h6, h8⟩
        · omega
        · rw [h8]; exact fun i h10 h11 => hk i h10 h11 (ha h6 i h10 h11)
      · rcases h6 with h6 | h6
        · omega
        · exact h6
    · obtain ⟨h4, h5, h6⟩ := longer_spec (P := par lo hi) hs hf
      refine ⟨l', k, h4, hL, hk, fun i h7 h8 => ?_, h6.imp ?_ id⟩
      · have := h5 (i + 30).toNat (by omega) (by omega)
        change Con (mid f _) (mid f _) l' at this
        rwa [mid_three, mid_eq f i (by omega),
          show ((i + 30).toNat : ℤ) - (30 : ℕ) + 3 = i + 3 by omega] at this
      · rintro ⟨x, h7, h8, h9⟩
        exact ⟨x - (30 : ℕ), by omega, by omega, h7⟩
  · simp only [sweep, Bool.and_eq_true, Nat.beq_eq] at hb
    have key : ∀ v, In (par lo (hi + 3)) (v + 3) → m < v →
        Con (note (par lo (hi + 3)) f v) (note (par lo (hi + 3)) f (v + 3)) l := fun v h6 h7 => by
      have h6 : v + 3 ≤ hi + 3 := h6.2
      change Con (mid f v) (mid f (v + 3)) l
      rw [mid_three]
      exact ha hb.1 _ (by omega) (by omega)
    have w' : Window (par lo (hi + 3)) 0 f :=
      Line.window_int (P := par lo (hi + 3)) h (by change hi + 3 + 0 < 200; omega)
        (by change hi + 3 - lo + 0 < n; omega)
    refine lacks_spec w' hb.2 (fun a ha => ⟨(hr a ha).1, (hr a ha).2.trans (Nat.le_add_right _ 3)⟩)
      (l₁ := []) hl.1 hf (fun _ => .inl ⟨rfl, rfl⟩) fun a b ha' hb' hb'' => ?_
    rcases mem_known hb' with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
    · exact key a hb'' (Nat.blt_eq.mp h4)
    · exact Share.Con.symm (key b ha' (Nat.blt_eq.mp h4))

/-- Consecutive cases of a book pass, from the case `i` on. -/
noncomputable def passAll (F : ℕ → List ℕ → Bool) (L : List (List ℕ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun ops _ ih i => F i ops && ih (Nat.succ i)) L

theorem passAll_spec {F : ℕ → List ℕ → Bool} {L : List (List ℕ)} {a : ℕ}
    (h : passAll F L a = true) {i : ℕ} (h1 : a ≤ i) (h2 : i < a + L.length) :
    ∃ ops, F i ops = true := by
  induction L generalizing a with
  | nil => simp at h2; omega
  | cons ops L ih =>
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨ops, h3⟩
    · exact ih h4 h1 (by simp at h2; omega)

/-- **The book of the sweep**: when every case passes, every case is right, for `n` notes from its
`least` on. -/
theorem swept {B : Lean.RArray ℕ} {N : ℕ} (hB : ∀ i < N, ∃ ops, sweeps B i ops = true) :
    ∀ i < N, least (B.get i) ≤ n →
      Swept n (row (B.get i)) (lim (B.get i)) (tag (B.get i)) G D := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi' hn
    obtain ⟨ops, hops⟩ := hB i hi'
    exact swept_step hops hn fun j hj hn => ih j hj (hj.trans hi') hn

/-! ### The start -/

/-- A row with a block, and its first note near the top. -/
def Block (n : ℕ) (G D : SimpleGraph V) (l : List V) : Prop :=
  ∃ f, Line n 3 4 G D f ∧ (∀ i : ℤ, -11 ≤ i → i ≤ -3 → Con (f i) (f (i + 3)) l) ∧
    ∃ e : ℤ, -2 ≤ e ∧ e ≤ 4 ∧ l.head? = some (f e)

/-- Backbites lead to a row with fewer joints, or with a block. -/
def Begun (n : ℕ) (G D : SimpleGraph V) (l : List V) : Prop :=
  ∃ l', Linked G l l' ∧ (joints D l' < joints D l ∨ Block n G D l')

/-- The note `a`, seen from `x`: upwards for `0`, downwards for `1`. -/
def seen (s x a : ℕ) : ℕ :=
  Nat.rec (Nat.sub (Nat.add a x) 30) (fun _ _ => Nat.sub (Nat.add x 30) a) s

/-- The line seen from `x`. -/
def look (s x : ℕ) (f : ℤ → V) : ℤ → V :=
  Nat.rec (fun a => f ((x - 30 : ℤ) + a)) (fun _ _ a => f ((x - 30 : ℤ) - a)) s

theorem look_line (h : Line n 3 4 G D f) (s x : ℕ) : Line n 3 4 G D (look s x f) := by
  cases s with
  | zero => exact h.up _
  | succ => exact h.down _

omit [Ring V] in
theorem note_look {s x a : ℕ} (hlo : 1 ≤ lo) (h : In (par lo hi) (seen s x a)) :
    note (par lo hi) (look s x f) a = note (par lo hi) f (seen s x a) := by
  have := h.1
  cases s with
  | zero =>
    change lo ≤ a + x - 30 at this
    change f _ = f (((a + x - 30 : ℕ) : ℤ) - (30 : ℕ))
    congr 1; change (x - 30 : ℤ) + (a - (30 : ℕ)) = _; omega
  | succ =>
    change lo ≤ x + 30 - a at this
    change f _ = f (((x + 30 - a : ℕ) : ℤ) - (30 : ℕ))
    congr 1; change (x - 30 : ℤ) - (a - (30 : ℕ)) = _; omega

/-- The rules of the start, for the case `i` of the book `B`, with its `L` (`least`). The reasons:
`99`, fewer joints;
`e + 10 s`, a block, the first note `e - 2` above its top, read upwards or downwards;
`100 + 2 j + s`, the case `j`, treated before. -/
noncomputable def start (B : Lean.RArray ℕ) (i L : ℕ) : Kit where
  cut _ _ := true
  stop k r a b := match r with
    | some x :: _ => Bool.rec
      (Bool.rec
        (Nat.ble a b && (Nat.blt (Nat.div (Nat.sub k 100) 2) i &&
          force (B.get (Nat.div (Nat.sub k 100) 2)) fun e =>
            Nat.ble (least e) L && emb (seen (Nat.mod k 2) x) r false (row e)))
        (force (seen (Nat.div k 10) x (Nat.sub 32 (Nat.mod k 10))) fun t =>
          Nat.ble (Nat.mod k 10) 6 && (Nat.beq (seen (Nat.div k 10) t (Nat.add 28 (Nat.mod k 10))) x
            && every (fun v => con (seen (Nat.div k 10) t v)
              (seen (Nat.div k 10) t (Nat.add v 3)) r) 9 19))
        (Nat.blt k 99))
      (Nat.blt a b) (Nat.beq k 99)
    | _ => false
  bad _ := false

/-- What a case of the start says, for the partial row `r`. -/
def Started (n : ℕ) (r : Row) (G D : SimpleGraph V) : Prop :=
  ∀ f l, Line n 3 4 G D f → IsHamPath G l → Fits (mid f) r l → Begun n G D l

/-- The case `i` of the start passes. -/
noncomputable def starts (B : Lean.RArray ℕ) (i : ℕ) (ops : List ℕ) : Bool :=
  force (B.get i) fun e => force (bot e) fun lo => force (top e) fun hi => force (least e) fun L =>
    (Nat.ble 1 lo && (Nat.ble lo 30 && (Nat.ble 30 hi && Nat.blt (hi - lo + 4) L))) &&
      forceRow (row e) fun r => insideB (par lo hi) r && run (par lo hi) (start B i L) ops [r]

/-- A case of the start that passes is right, when the ones before it are. -/
theorem started_step {B : Lean.RArray ℕ} {i : ℕ} {ops : List ℕ} (hrun : starts B i ops = true)
    (hn : least (B.get i) ≤ n)
    (ih : ∀ j < i, least (B.get j) ≤ n → Started n (row (B.get j)) G D) :
    Started n (row (B.get i)) G D := by
  intro f l h hl hf
  simp only [starts, force_eq, forceRow_eq] at hrun
  generalize B.get i = e at hrun hn hf
  have h3 : top e < 100 := Nat.mod_lt _ (by decide)
  generalize top e = hi at hrun h3
  generalize bot e = lo at hrun
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hrun
  obtain ⟨⟨h0, h1, h2, h4⟩, hr, hrun⟩ := hrun
  have w := window (lo := lo) (hi := hi) h (by omega) (by omega)
  have hr := insideB_spec hr
  refine run_spec (P := par lo hi) w h (small h1 h2) (fun k r a b l' hs hr hf hL hj hk => ?_)
    (fun r hb => by simp [start] at hb) hl hrun (by simpa using hr) mem_cons_self hf
  dsimp only [start] at hs
  split at hs
  · next x r =>
    cases hk1 : Nat.beq k 99 <;> rw [hk1] at hs
    · cases hk2 : Nat.blt k 99 <;> rw [hk2] at hs <;> dsimp only at hs
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
        obtain ⟨h4, h5, h6⟩ := hs
        rw [force_eq] at h6
        obtain ⟨h9, h6⟩ := (Bool.and_eq_true _ _).mp h6
        obtain ⟨m, h7, h8⟩ := ih _ h5 ((Nat.ble_eq.mp h9).trans hn) _ l'
          (look_line h (Nat.mod k 2) x) (hL.isHamPath hl)
          (emb_spec (free := false) h6 (fun a _ ha => note_look h0 (hr _ ha)) hf)
        exact ⟨m, hL.trans h7, h8.imp (fun h => by omega) id⟩
      · rw [force_eq] at hs
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hs
        obtain ⟨h4, h5, h6⟩ := hs
        generalize seen (Nat.div k 10) x (Nat.sub 32 (Nat.mod k 10)) = t at h5 h6
        have hx : In (par lo hi) x := hr x (by simp)
        refine ⟨l', hL, .inr ⟨look (Nat.div k 10) t f, look_line h _ _, fun i h7 h8 => ?_,
          (Nat.mod k 10 : ℕ) - 2, by omega, by omega, ?_⟩⟩
        · obtain ⟨v, rfl⟩ : ∃ v : ℕ, i = v - 30 := ⟨(i + 30).toNat, by omega⟩
          obtain ⟨h9, h10, h11⟩ := con_spec (every_spec h6 (i := v) (by omega) (by omega)) hf
          have e1 := note_look (f := f) h0 (hr _ h9)
          have e2 := note_look (f := f) h0 (hr _ h10)
          rw [← e1, ← e2] at h11
          have e3 : (v : ℤ) - 30 + 3 = ((v + 3 : ℕ) : ℤ) - (30 : ℕ) := by push_cast; ring
          rw [e3]
          exact h11
        · rw [hf.head? rfl]
          have e1 := note_look (f := f) h0 (h5.symm ▸ hx)
          rw [h5] at e1
          rw [← e1]
          have e3 : ((Nat.mod k 10 : ℕ) : ℤ) - 2 = ((28 + Nat.mod k 10 : ℕ) : ℤ) - (30 : ℕ) := by
            push_cast; ring
          rw [e3]
          rfl
    · exact ⟨l', hL, .inl (by have := Nat.blt_eq.mp hs; omega)⟩
  · simp at hs

/-- **The book of the start**: when every case passes, every case is right, for `n` notes from its
`least` on. -/
theorem started {B : Lean.RArray ℕ} {N : ℕ} (hB : ∀ i < N, ∃ ops, starts B i ops = true) :
    ∀ i < N, least (B.get i) ≤ n → Started n (row (B.get i)) G D := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi' hn
    obtain ⟨ops, hops⟩ := hB i hi'
    exact started_step hops hn fun j hj hn => ih j hj (hj.trans hi') hn

end Backbite.Thirds
