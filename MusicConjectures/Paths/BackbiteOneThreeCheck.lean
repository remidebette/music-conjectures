module

public import MusicConjectures.Paths.BackbiteNear

/-!
# Steps 1 and 3: the slide, and a checker for trees of cases

Notes on a line or a ring, each joined to the notes 1 and 3 away (`Backbite.OneThree.Line`). The
**rails** are the steps of 1, and the joints of a row (`Backbite.joints`) its steps of 3. If
backbites always lead from a row with a joint to one with fewer, they link all rows. Two parts.

* **The slide** (`Line.slide`). When the row starts at `0` and `2` and `4` come before `1`, any
  number of backbites, each trading a rail for a rail, may be needed: they bring the two ends of the
  row a rail apart, and the row can then be opened at a joint.
* **The other rows, by a tree of cases** (`run`). A partial row (`State`) is a list of notes and
  gaps. A certificate asks where a note is, or what comes before or after one, until a few backbites
  take a joint away or a slide can start. `lower_of_run` proves that a certificate that passes
  the check is right; `BackbiteOneThree` has the kernel check the certificates.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.OneThree

open List SimpleGraph

variable {V : Type*} {G D : SimpleGraph V} {f : ℤ → V}

/-- Backbites lead from the row `l` to one with fewer joints, if `l` has any. -/
def Lower (G D : SimpleGraph V) (l : List V) : Prop :=
  0 < joints D l → ∃ l', Linked G l l' ∧ joints D l' < joints D l

/-- The notes `f a`, joined to `f (a ± 1)` by the rails `D` and to `f (a ± 3)` by the other step;
notes less than `9` apart are different. -/
structure Line (G D : SimpleGraph V) (f : ℤ → V) : Prop where
  adj {a : ℤ} {w : V} : G.Adj (f a) w ↔
    w = f (a + 1) ∨ w = f (a - 1) ∨ w = f (a + 3) ∨ w = f (a - 3)
  rail {a : ℤ} {w : V} : D.Adj (f a) w ↔ w = f (a + 1) ∨ w = f (a - 1)
  inj {a b : ℤ} : f a = f b → a - b < 9 → b - a < 9 → a = b

namespace Line

theorem le (h : Line G D f) {a b : ℤ} (hab : D.Adj (f a) (f b)) : G.Adj (f a) (f b) :=
  h.adj.mpr ((h.rail.mp hab).elim Or.inl fun e => Or.inr (Or.inl e))

/-- The line seen from another note, in either direction. -/
theorem shift (h : Line G D f) (x : ℤ) {e : ℤ} (he : e = 1 ∨ e = -1) :
    Line G D fun a => f (x + e * a) := by
  rcases he with rfl | rfl
  · refine ⟨fun {a w} => ?_, fun {a w} => ?_, fun {a b} hab h1 h2 => ?_⟩
    · rw [h.adj]; ring_nf
    · rw [h.rail]; ring_nf
    · have := h.inj hab (by omega) (by omega); omega
  · refine ⟨fun {a w} => ?_, fun {a w} => ?_, fun {a b} hab h1 h2 => ?_⟩
    · rw [h.adj]; ring_nf; tauto
    · rw [h.rail]; ring_nf; tauto
    · have := h.inj hab (by omega) (by omega); omega

/-- A row whose ends are a rail apart is opened at a joint. -/
theorem lower_of_ends (_h : Line G D f) {l₀ l : List V} (hl₀ : IsHamPath G l₀)
    (h₀ : Linked G l₀ l) (hj : joints D l ≤ joints D l₀) {x t : V} (hx : l.head? = some x)
    (ht : l.getLast? = some t) (hG : G.Adj x t) (hD : D.Adj x t) : Lower G D l₀ := by
  intro hpos
  rcases Nat.eq_zero_or_pos (joints D l) with h0 | h0
  · exact ⟨l, h₀, by omega⟩
  obtain ⟨l', h1, h2⟩ := exists_linked_turn (h₀.isHamPath hl₀) hx ht hG h0
  rw [off_eq_zero.mpr hD.symm] at h2
  exact ⟨l', h₀.trans h1, by omega⟩

/-- **The slide.** The row starts at `0`; `2` and `4` come before `1`; and either `-2` does too, or
`-1` comes after `1` and the second note is not `-3`. Then backbites that keep the number of joints
bring the two ends a rail apart. -/
theorem slide (h : Line G D f) {U R : List V} (hl : IsHamPath G (U ++ f 1 :: R))
    (h0 : U.head? = some (f 0)) (h2 : f 2 ∈ U) (h4 : f 4 ∈ U)
    (hc : f (-2) ∈ U ∨ f (-1) ∈ R ∧ U[1]? ≠ some (f (-3))) :
    ∃ l' x t, Linked G (U ++ f 1 :: R) l' ∧ joints D l' = joints D (U ++ f 1 :: R) ∧
      l'.head? = some x ∧ l'.getLast? = some t ∧ G.Adj x t ∧ D.Adj x t := by
  induction hn : R.length using Nat.strong_induction_on generalizing f U R with
  | _ n ih =>
  have hnd := hl.1
  have hch := hl.2.2
  have m0 : f 0 ∈ U := mem_of_head? h0
  have hd0 : (U ++ f 1 :: R).head? = some (f 0) := by simp [head?_append, h0]
  have r01 : D.Adj (f 0) (f 1) := h.rail.mpr (Or.inl rfl)
  have r0m : D.Adj (f 0) (f (-1)) := h.rail.mpr (Or.inr rfl)
  -- what follows `1`
  rcases R with _ | ⟨r, R⟩
  · exact ⟨_, _, _, .refl, rfl, hd0, by simp, h.le r01, r01⟩
  have hr : r = f (-2) ∧ f (-2) ∉ U := by
    have h5 : G.Adj (f 1) r := by
      have := (isChain_append.mp hch).2.1
      exact (isChain_cons_cons.mp this).1
    have h6 : r ∉ U := by grind
    rcases h.adj.mp h5 with e | e | e | e <;> norm_num at e <;> subst e <;> tauto
  obtain ⟨rfl, hr⟩ := hr
  obtain ⟨hm, h3⟩ := hc.resolve_left hr
  have hm : f (-1) ∈ R := by
    rcases mem_cons.mp hm with e | e
    · have := h.inj e (by norm_num) (by norm_num); omega
    · exact e
  rcases R with _ | ⟨r, R⟩
  · simp at hm
  by_cases hr1 : r = f (-1)
  · -- one backbite
    subst hr1
    have e1 : U ++ f 1 :: f (-2) :: f (-1) :: R = (U ++ [f 1, f (-2)]) ++ f (-1) :: R := by simp
    have e2 : (U ++ [f 1, f (-2)]).reverse ++ f (-1) :: R =
      (f (-2) :: f 1 :: U.reverse) ++ f (-1) :: R := by simp
    have hU : (U ++ [f 1, f (-2)]).head? = some (f 0) := by simp [head?_append, h0]
    have hlink : Linked G (U ++ f 1 :: f (-2) :: f (-1) :: R)
        ((f (-2) :: f 1 :: U.reverse) ++ f (-1) :: R) := by
      rw [e1, ← e2]; exact linked_front hU rfl (h.le r0m)
    have hj : joints D ((f (-2) :: f 1 :: U.reverse) ++ f (-1) :: R) =
        joints D (U ++ f 1 :: f (-2) :: f (-1) :: R) := by
      rw [e1, ← e2, joints_append (a := f 0) (b := f (-1))
        (by rw [getLast?_reverse]; exact hU) rfl,
        joints_append (a := f (-2)) (b := f (-1)) (by simp) rfl, joints_reverse,
        off_eq_zero.mpr r0m,
        off_eq_zero.mpr (h.rail.mpr (Or.inl (by norm_num)))]
    suffices hc' : f (-4) ∈ f (-2) :: f 1 :: U.reverse ∨
        f (-3) ∈ R ∧ (f (-2) :: f 1 :: U.reverse)[1]? ≠ some (f (-5)) by
      have h' := h.shift (-2) (Or.inl rfl)
      obtain ⟨l', x, t, k1, k2, k3⟩ := ih R.length (by simp at hn; omega) h'
        (U := f (-2) :: f 1 :: U.reverse) (R := R) (by simpa using hlink.isHamPath hl) (by simp)
        (by simp [m0]) (by simp [h2]) (by simpa using hc') rfl
      have k2 : joints D l' = joints D ((f (-2) :: f 1 :: U.reverse) ++ f (-1) :: R) := by
        simpa using k2
      exact ⟨l', x, t, hlink.trans (by simpa using k1), k2.trans hj, k3⟩
    have m3 : f (-3) ∈ U ++ f 1 :: f (-2) :: f (-1) :: R := hl.2.1 _
    have n1 : f (-3) ≠ f 1 := fun e => by have := h.inj e (by omega) (by omega); omega
    have n2 : f (-3) ≠ f (-2) := fun e => by have := h.inj e (by omega) (by omega); omega
    have n3 : f (-3) ≠ f (-1) := fun e => by have := h.inj e (by omega) (by omega); omega
    have m3 : f (-3) ∈ U ∨ f (-3) ∈ R := by simpa [n1, n2, n3] using m3
    rcases m3 with m3 | m3
    swap
    · right
      refine ⟨m3, ?_⟩
      simp only [getElem?_cons_succ, getElem?_cons_zero, ne_eq, Option.some.injEq]
      exact fun e => by have := h.inj e (by omega) (by omega); omega
    left
    suffices f (-4) ∈ U by simp [this]
    obtain ⟨A, B, rfl⟩ := append_of_mem m3
    have hcU := (isChain_append.mp hch).1
    have hcA := isChain_append.mp hcU
    obtain ⟨p, hp⟩ := exists_last (l := A) (by
      rintro rfl
      have := h.inj (by simpa using h0) (by omega) (by omega)
      omega)
    have ap : G.Adj (f (-3)) p := (hcA.2.2 p (by simp [hp]) _ (by simp)).symm
    have mp := mem_of_getLast? hp
    have hp0 : p ≠ f 0 := by
      rintro rfl
      obtain ⟨A', rfl⟩ := getLast?_eq_some_iff.mp hp
      rcases A' with _ | ⟨a, A'⟩
      · simp at h3
      · obtain rfl : a = f 0 := by simpa using h0
        simp at hnd
    rcases B with _ | ⟨q, B⟩
    · have := (isChain_append.mp hch).2.2 (f (-3)) (by simp) (f 1) (by simp)
      rcases h.adj.mp this with e | e | e | e <;>
        (have := h.inj e (by omega) (by omega); omega)
    have aq : G.Adj (f (-3)) q := (isChain_cons_cons.mp hcA.2.1).1
    have hpq : p ≠ q := (nodup_append.mp (nodup_append.mp hnd).1).2.2 p mp q (by simp)
    have hq0 : q ≠ f 0 := by
      rintro rfl
      rcases A with _ | ⟨a, A⟩
      · simp at hp
      · obtain rfl : a = f 0 := by simpa using h0
        simp at hnd
    have np : p ≠ f (-2) := by rintro rfl; exact hr (by simp [mp])
    have nq : q ≠ f (-2) := by rintro rfl; exact hr (by simp)
    rcases h.adj.mp ap with e | e | e | e <;> norm_num at e <;> try first
      | exact absurd e np | exact absurd e hp0 | (rw [← e]; simp [mp])
    rcases h.adj.mp aq with e' | e' | e' | e' <;> norm_num at e' <;> try first
      | exact absurd e' nq | exact absurd e' hq0 | (rw [← e']; simp)
    exact absurd (e.trans e'.symm) hpq
  · -- `-1` is the last note
    have hm : f (-1) ∈ R := by
      rcases mem_cons.mp hm with e | e
      · exact absurd e.symm hr1
      · exact e
    obtain ⟨A, B, rfl⟩ := append_of_mem hm
    have hcR : (r :: A ++ f (-1) :: B).IsChain G.Adj := by
      have := (isChain_append.mp hch).2.1
      exact (isChain_cons_cons.mp (isChain_cons_cons.mp this).2).2
    have hcA := isChain_append.mp hcR
    have d1 := (nodup_append.mp hnd).2.2
    have d2 := (nodup_append.mp hnd).2.1
    have d3 : (r :: (A ++ f (-1) :: B)).Nodup := (nodup_cons.mp (nodup_cons.mp d2).2).2
    have d4 := (nodup_cons.mp (nodup_cons.mp d2).2).1
    obtain ⟨p, hp⟩ := exists_last (l := r :: A) (by simp)
    have ap : G.Adj (f (-1)) p := (hcA.2.2 p hp _ (by simp)).symm
    have mp : p ∈ r :: A := mem_of_getLast? hp
    have key : ∀ w, G.Adj (f (-1)) w → w ∉ U → w ≠ f (-2) → w = f (-4) := by
      intro w hw h5 h6
      rcases h.adj.mp hw with e | e | e | e <;> norm_num at e <;> subst e <;> tauto
    have hp4 := key p ap (fun hU => d1 p hU p (by simp at mp ⊢; tauto) rfl)
      (by rintro rfl; exact d4 (by simp at mp ⊢; tauto))
    rcases B with _ | ⟨q, B⟩
    · refine ⟨_, f 0, f (-1), .refl, rfl, hd0, ?_, h.le r0m, r0m⟩
      simp [getLast?_append, getLast?_cons]
    have aq : G.Adj (f (-1)) q := (isChain_cons_cons.mp hcA.2.1).1
    have hq4 := key q aq (fun hU => d1 q hU q (by simp) rfl)
      (by rintro rfl; exact d4 (by simp))
    rw [← cons_append] at d3
    exact absurd (hp4.trans hq4.symm) ((nodup_append.mp d3).2.2 p mp q (by simp))

end Line

/-! ### Partial rows -/

/-- A partial row: notes, and gaps (`none`) that stand for any number of notes. -/
abbrev State := List (Option ℤ)

/-- The row `l` has the shape of the partial row. -/
def Fits (f : ℤ → V) : State → List V → Prop
  | [], l => l = []
  | some a :: r, l => ∃ l', l = f a :: l' ∧ Fits f r l'
  | none :: r, l => ∃ u l', l = u ++ l' ∧ Fits f r l'

theorem fits_append {r s : State} {l : List V} :
    Fits f (r ++ s) l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ Fits f r l₁ ∧ Fits f s l₂ := by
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
        exact ⟨f a :: l₁, l₂, by simp, ⟨l₁, rfl, h1⟩, h2⟩
      · rintro ⟨_, l₂, rfl, ⟨l₁, rfl, h1⟩, h2⟩
        exact ⟨l₁ ++ l₂, by simp, l₁, l₂, rfl, h1, h2⟩

theorem Fits.reverse {r : State} {l : List V} (h : Fits f r l) : Fits f r.reverse l.reverse := by
  induction r generalizing l with
  | nil => simpa [Fits] using h
  | cons a r ih =>
    rw [reverse_cons, fits_append]
    rcases a with _ | a
    · obtain ⟨u, l', rfl, h⟩ := h
      exact ⟨_, u.reverse, reverse_append, ih h, u.reverse, [], by simp, rfl⟩
    · obtain ⟨l', rfl, h⟩ := h
      exact ⟨_, [f a], reverse_cons, ih h, [], rfl, rfl⟩

theorem Fits.mem {r : State} {l : List V} (h : Fits f r l) {a : ℤ} (ha : some a ∈ r) :
    f a ∈ l := by
  induction r generalizing l with
  | nil => simp at ha
  | cons b r ih =>
    rcases b with _ | b
    · obtain ⟨u, l', rfl, h⟩ := h
      exact mem_append_right _ (ih h (by simpa using ha))
    · obtain ⟨l', rfl, h⟩ := h
      rcases mem_cons.mp ha with e | ha
      · cases e; simp
      · exact mem_cons_of_mem _ (ih h ha)

theorem Fits.head? {r : State} {l : List V} (h : Fits f r l) {a : ℤ}
    (ha : r.head? = some (some a)) : l.head? = some (f a) := by
  cases r with
  | nil => simp at ha
  | cons b r =>
    obtain rfl : b = some a := by simpa using ha
    obtain ⟨l', rfl, -⟩ := h
    rfl

/-! ### The machine -/

/-- The neighbours of a note, modulo `m` (`m = 0`: on the integers), the rails first. -/
def nbrs (m a : ℤ) : List ℤ := [(a + 1) % m, (a - 1) % m, (a + 3) % m, (a - 3) % m]

/-- A rail from `a` to `b`. -/
def isRail (m a b : ℤ) : Bool := b == (a + 1) % m || b == (a - 1) % m

/-- A partial row that no row fits: a note twice, or two notes in a row that are not joined. -/
def bad (m : ℤ) : State → Bool
  | [] => false
  | none :: r => bad m r
  | some a :: r => r.contains (some a) || bad m r ||
      match r with
      | some b :: _ => !(nbrs m a).contains b
      | _ => false

/-- One operation of a certificate. -/
inductive Op where
  /-- Backbites at the first note, each to the note given; `none` reads the row backwards. -/
  | win (ms : List (Option ℤ))
  /-- In which gap is the note? -/
  | loc (v : ℤ)
  /-- What follows the note? -/
  | suc (v : ℤ)
  /-- What comes before the note? -/
  | pre (v : ℤ)

/-- The note `v` put in each gap. -/
def locs (v : ℤ) : State → List State
  | [] => []
  | none :: r => (none :: some v :: none :: r) :: (locs v r).map (none :: ·)
  | some a :: r => (locs v r).map (some a :: ·)

/-- The answers to: what follows `v`, when a gap does? -/
def sucs (m v : ℤ) : State → List State
  | [] => [[]]
  | none :: r => (sucs m v r).map (none :: ·)
  | some a :: r =>
    if a = v then
      match r with
      | none :: q => (some a :: q) :: (nbrs m a).map fun w => some a :: some w :: none :: q
      | _ => [some a :: r]
    else (sucs m v r).map (some a :: ·)

/-- The answers to: what comes before `v`, when a gap does? -/
def pres (m v : ℤ) : State → List State
  | [] => [[]]
  | some a :: r => (pres m v r).map (some a :: ·)
  | none :: r =>
    match r with
    | some a :: q =>
      if a = v then
        (some a :: q) :: (nbrs m a).map fun w => none :: some w :: some a :: q
      else (pres m v r).map (none :: ·)
    | _ => (pres m v r).map (none :: ·)

/-- Cut a partial row before the note `y`; the first part, on top of `p`, is read backwards. -/
def cut (y : ℤ) : State → State → Option (State × State)
  | _, [] => none
  | p, x :: r => if x = some y then some (p, x :: r) else cut y (x :: p) r

/-- `1` for a joint, `0` for a rail. -/
def jt (m a b : ℤ) : ℕ := if isRail m a b then 0 else 1

/-- The backbite to `y`, with the joints it makes and those it takes away. -/
def turn (m y : ℤ) (r : State) : Option (State × ℕ × ℕ) :=
  match r.head?, cut y [] r with
  | some (some x), some (some c :: p, q) =>
    if (nbrs m x).contains y then some (some c :: p ++ q, jt m x y, jt m c y) else none
  | _, _ => none

/-- The two ends are a rail apart. -/
def ends (m : ℤ) (r : State) : Bool :=
  match r.head?, r.getLast? with
  | some (some x), some (some t) => isRail m x t
  | _, _ => false

/-- The slide (`Line.slide`) can start at `x`, in the direction `e`; `b` is the second note. -/
def slides (m x b e : ℤ) (r : State) : Bool :=
  match cut ((x + e * 1) % m) [] r with
  | some (p, _ :: q) =>
    p.contains (some ((x + e * 2) % m)) && p.contains (some ((x + e * 4) % m)) &&
      (p.contains (some ((x + e * (-2)) % m)) ||
        (q.contains (some ((x + e * (-1)) % m)) && b != (x + e * (-3)) % m))
  | _ => false

/-- Backbites `ms` from `r` take a joint away, or as many as they make and then the ends are a rail
apart or a slide can start. So far `a` joints were made, `b` taken away. -/
def win (m : ℤ) : List (Option ℤ) → State → ℕ → ℕ → Bool
  | none :: ms, r, a, b => win m ms r.reverse a b
  | some y :: ms, r, a, b =>
    match turn m (y % m) r with
    | some (r', i, j) => win m ms r' (a + i) (b + j)
    | none => false
  | [], r, a, b => decide (a < b) || (decide (a ≤ b) && (ends m r ||
      match r with
      | some x :: some c :: _ => slides m x c 1 r || slides m x c (-1) r
      | _ => false))

/-- All notes of a partial row are between `lo` and `hi`. -/
def within (lo hi : ℤ) (r : State) : Bool :=
  r.all fun x => match x with
    | none => true
    | some a => decide (lo ≤ a) && decide (a ≤ hi)

/-- The machine: it reads the operations and keeps a stack of partial rows still to treat. -/
def run (m lo hi : ℤ) : List Op → List State → Bool
  | [], st => st.isEmpty
  | _ :: _, [] => false
  | op :: ops, r :: st =>
    match op with
    | .win ms => win m ms r 0 0 && run m lo hi ops st
    | .loc v => within lo hi [some (v % m)] && !r.contains (some (v % m)) &&
        run m lo hi ops ((locs (v % m) r).filter (!bad m ·) ++ st)
    | .suc v => (sucs m (v % m) r).all (within lo hi) &&
        run m lo hi ops ((sucs m (v % m) r).filter (!bad m ·) ++ st)
    | .pre v => (pres m (v % m) r).all (within lo hi) &&
        run m lo hi ops ((pres m (v % m) r).filter (!bad m ·) ++ st)

/-! ### The machine is right -/

/-- Between `lo` and `hi`, numbers modulo `m` name different notes, also after a step. -/
structure Window (m lo hi : ℤ) (f : ℤ → V) : Prop where
  mod (a : ℤ) : f (a % m) = f a
  sep {a b d : ℤ} : lo ≤ a → a ≤ hi → lo ≤ b → b ≤ hi → -3 ≤ d → d ≤ 3 → f b = f (a + d) →
    b = (a + d) % m

variable {m lo hi : ℤ}

theorem within_iff {r : State} : within lo hi r = true ↔ ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi := by
  simp only [within, all_eq_true]
  constructor
  · intro h a ha
    simpa using h _ ha
  · rintro h (_ | a) ha
    · rfl
    · simpa using h a ha

namespace Window

theorem eq (w : Window m lo hi f) {a b : ℤ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (h : f a = f b) : a = b := by
  have h1 := w.sep (d := 0) hb.1 hb.2 ha.1 ha.2 (by norm_num) (by norm_num) (by simpa using h)
  have h2 := w.sep (d := 0) hb.1 hb.2 hb.1 hb.2 (by norm_num) (by norm_num) (by simp)
  exact h1.trans h2.symm

theorem exists_nbr (w : Window m lo hi f) (h : Line G D f) {a : ℤ} {v : V} (hv : G.Adj (f a) v) :
    ∃ b ∈ nbrs m a, v = f b := by
  simp only [nbrs, mem_cons, not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, w.mod]
  exact h.adj.mp hv

theorem mem_nbrs (w : Window m lo hi f) (h : Line G D f) {a b : ℤ} (ha : lo ≤ a ∧ a ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) (hv : G.Adj (f a) (f b)) : b ∈ nbrs m a := by
  have key := fun d h1 h2 => w.sep (d := d) ha.1 ha.2 hb.1 hb.2 h1 h2
  simp only [nbrs, mem_cons, not_mem_nil, or_false]
  rcases h.adj.mp hv with e | e | e | e
  · exact Or.inl (key 1 (by norm_num) (by norm_num) e)
  · exact Or.inr (Or.inl (key (-1) (by norm_num) (by norm_num) e))
  · exact Or.inr (Or.inr (Or.inl (key 3 (by norm_num) (by norm_num) e)))
  · exact Or.inr (Or.inr (Or.inr (key (-3) (by norm_num) (by norm_num) e)))

theorem adj_of_mem (w : Window m lo hi f) (h : Line G D f) {a b : ℤ} (hb : b ∈ nbrs m a) :
    G.Adj (f a) (f b) := by
  simp only [nbrs, mem_cons, not_mem_nil, or_false] at hb
  rw [h.adj]
  rcases hb with rfl | rfl | rfl | rfl <;> simp [w.mod]

theorem rail_of (w : Window m lo hi f) (h : Line G D f) {a b : ℤ} (hb : isRail m a b = true) :
    D.Adj (f a) (f b) := by
  rw [h.rail]
  rcases (by simpa [isRail] using hb : b = (a + 1) % m ∨ b = (a - 1) % m) with rfl | rfl <;>
    simp [w.mod]

theorem off_le (w : Window m lo hi f) (h : Line G D f) (a b : ℤ) :
    off D (f a) (f b) ≤ jt m a b := by
  unfold jt
  split
  · next hb => rw [off_eq_zero.mpr (w.rail_of h hb)]
  · exact off_le_one _ _

theorem le_off (w : Window m lo hi f) (h : Line G D f) {a b : ℤ} (ha : lo ≤ a ∧ a ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) : jt m a b ≤ off D (f a) (f b) := by
  unfold jt
  split
  · exact Nat.zero_le _
  · next hn =>
    rw [off_eq_one]
    intro hr
    apply hn
    have key := fun d h1 h2 => w.sep (d := d) ha.1 ha.2 hb.1 hb.2 h1 h2
    rcases h.rail.mp hr with e | e
    · simp [isRail, key 1 (by norm_num) (by norm_num) e]
    · simp [isRail, key (-1) (by norm_num) (by norm_num) e, sub_eq_add_neg]

theorem not_bad (w : Window m lo hi f) (h : Line G D f) {r : State} {l : List V}
    (hr : ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi) (hf : Fits f r l) (hnd : l.Nodup)
    (hc : l.IsChain G.Adj) : bad m r = false := by
  induction r generalizing l with
  | nil => rfl
  | cons a r ih =>
    have hr' : ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi := fun a ha => hr a (mem_cons_of_mem _ ha)
    rcases a with _ | a
    · obtain ⟨u, l', rfl, hf⟩ := hf
      exact ih hr' hf (nodup_append.mp hnd).2.1 (isChain_append.mp hc).2.1
    · obtain ⟨l', rfl, hf⟩ := hf
      have h1 : some a ∉ r := fun ha => (nodup_cons.mp hnd).1 (hf.mem ha)
      have h2 := ih hr' hf (nodup_cons.mp hnd).2 (isChain_cons.mp hc).2
      rcases r with _ | ⟨_ | b, r⟩
      · rfl
      · simp only [bad, Bool.or_false] at h2 ⊢
        simpa [h2] using h1
      · obtain ⟨l'', rfl, -⟩ := hf
        have h3 := w.mem_nbrs h (hr a (by simp)) (hr b (by simp)) (isChain_cons_cons.mp hc).1
        rw [bad, h2]
        simpa [h3] using h1

end Window

theorem exists_locs {r : State} {l : List V} (hf : Fits f r l) {v : ℤ} (hv : f v ∈ l)
    (hr : ∀ a, some a ∈ r → f a ≠ f v) : ∃ r' ∈ locs v r, Fits f r' l := by
  induction r generalizing l with
  | nil => obtain rfl : l = [] := hf
           simp at hv
  | cons a r ih =>
    have hr' : ∀ a, some a ∈ r → f a ≠ f v := fun a ha => hr a (mem_cons_of_mem _ ha)
    rcases a with _ | a
    · obtain ⟨u, l', rfl, hf⟩ := hf
      rcases mem_append.mp hv with hv | hv
      · obtain ⟨u₁, u₂, rfl⟩ := append_of_mem hv
        exact ⟨_, mem_cons_self, u₁, _, by simp, u₂ ++ l', rfl, u₂, l', rfl, hf⟩
      · obtain ⟨r', h1, h2⟩ := ih hf hv hr'
        exact ⟨none :: r', mem_cons_of_mem _ (mem_map_of_mem h1), u, l', rfl, h2⟩
    · obtain ⟨l', rfl, hf⟩ := hf
      have hv : f v ∈ l' := (mem_cons.mp hv).resolve_left fun e => hr a (by simp) e.symm
      obtain ⟨r', h1, h2⟩ := ih hf hv hr'
      exact ⟨some a :: r', mem_map_of_mem h1, l', rfl, h2⟩

theorem exists_sucs (w : Window m lo hi f) (h : Line G D f) (v : ℤ) {r : State} {l : List V}
    (hf : Fits f r l) (hc : l.IsChain G.Adj) : ∃ r' ∈ sucs m v r, Fits f r' l := by
  induction r generalizing l with
  | nil => exact ⟨[], by simp [sucs], hf⟩
  | cons a r ih =>
    rcases a with _ | a
    · obtain ⟨u, l', rfl, hf⟩ := hf
      obtain ⟨r', h1, h2⟩ := ih hf (isChain_append.mp hc).2.1
      exact ⟨none :: r', mem_map_of_mem h1, u, l', rfl, h2⟩
    · have hf₀ := hf
      obtain ⟨l', rfl, hf⟩ := hf
      have old : ∃ r' ∈ (sucs m v r).map (some a :: ·), Fits f r' (f a :: l') := by
        obtain ⟨r', h1, h2⟩ := ih hf (isChain_cons.mp hc).2
        exact ⟨some a :: r', mem_map_of_mem h1, l', rfl, h2⟩
      have stay : ∃ r' ∈ [some a :: r], Fits f r' (f a :: l') := ⟨_, by simp, hf₀⟩
      rcases r with _ | ⟨_ | b, r⟩ <;> simp only [sucs] at old ⊢ <;> split
      · exact stay
      · exact old
      · obtain ⟨u, l', rfl, hf⟩ := hf
        rcases u with _ | ⟨c, u⟩
        · exact ⟨_, mem_cons_self, l', rfl, hf⟩
        · obtain ⟨b, hb, rfl⟩ := w.exists_nbr h (isChain_cons_cons.mp hc).1
          exact ⟨_, mem_cons_of_mem _ (mem_map_of_mem hb), _, rfl, _, rfl, u, l', rfl, hf⟩
      · exact old
      · exact stay
      · exact old

theorem exists_pres (w : Window m lo hi f) (h : Line G D f) (v : ℤ) {r : State} {l : List V}
    (hf : Fits f r l) (hc : l.IsChain G.Adj) : ∃ r' ∈ pres m v r, Fits f r' l := by
  induction r generalizing l with
  | nil => exact ⟨[], by simp [pres], hf⟩
  | cons a r ih =>
    rcases a with _ | a
    · obtain ⟨u, l', rfl, hf⟩ := hf
      have old : ∃ r' ∈ (pres m v r).map (none :: ·), Fits f r' (u ++ l') := by
        obtain ⟨r', h1, h2⟩ := ih hf (isChain_append.mp hc).2.1
        exact ⟨none :: r', mem_map_of_mem h1, u, l', rfl, h2⟩
      rcases r with _ | ⟨_ | b, r⟩
      · exact old
      · exact old
      · simp only [pres]
        split
        · obtain ⟨l', rfl, hf⟩ := hf
          obtain rfl | ⟨u, c, rfl⟩ := eq_nil_or_concat' u
          · exact ⟨_, mem_cons_self, l', rfl, hf⟩
          · have := (isChain_append.mp hc).2.2 c (by simp) (f b) (by simp)
            obtain ⟨d, hd, rfl⟩ := w.exists_nbr h this.symm
            exact ⟨_, mem_cons_of_mem _ (mem_map_of_mem hd), u, _, by simp, _, rfl, l', rfl, hf⟩
        · simpa only [pres] using old
    · obtain ⟨l', rfl, hf⟩ := hf
      obtain ⟨r', h1, h2⟩ := ih hf (isChain_cons.mp hc).2
      exact ⟨some a :: r', by simpa [pres] using h1, l', rfl, h2⟩

theorem cut_eq {y : ℤ} {p r p' q : State} (h : cut y p r = some (p', q)) :
    p.reverse ++ r = p'.reverse ++ q ∧ q.head? = some (some y) := by
  induction r generalizing p with
  | nil => simp [cut] at h
  | cons x r ih =>
    rw [cut] at h
    split at h
    · next hx =>
      obtain ⟨rfl, rfl⟩ := by simpa using h
      simp [hx]
    · simpa using ih h

theorem turn_spec (w : Window m lo hi f) (h : Line G D f) {y : ℤ} {r r' : State} {i j : ℕ}
    (ht : turn m y r = some (r', i, j)) (hr : ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi) {l : List V}
    (hf : Fits f r l) : (∀ a, some a ∈ r' → lo ≤ a ∧ a ≤ hi) ∧
      ∃ l', Linked G l l' ∧ Fits f r' l' ∧ joints D l' + j ≤ joints D l + i := by
  unfold turn at ht
  split at ht
  · next x c p q hx hcut =>
    split at ht
    · next hy =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using ht
      obtain ⟨e, hq⟩ := cut_eq hcut
      obtain rfl : r = (some c :: p).reverse ++ q := by simpa using e
      have hyr : some y ∈ q := mem_of_head? hq
      refine ⟨fun a ha => hr a ?_, ?_⟩
      · simp only [mem_append, mem_reverse]
        exact mem_append.mp (by simpa using ha)
      have h0 := hf.head? hx
      obtain ⟨l₁, l₂, rfl, h1, h2⟩ := fits_append.mp hf
      have h3 := h1.reverse
      rw [reverse_reverse] at h3
      have h4 : l₁.getLast? = some (f c) := by rw [← head?_reverse]; exact h3.head? rfl
      have h5 : l₂.head? = some (f y) := h2.head? hq
      have h6 : l₁.head? = some (f x) := by
        cases l₁ with
        | nil => simp at h4
        | cons => simpa using h0
      have hxy := w.adj_of_mem h (by simpa using hy : y ∈ nbrs m x)
      refine ⟨_, linked_front h6 h5 hxy, by simpa using fits_append.mpr ⟨_, _, rfl, h3, h2⟩, ?_⟩
      rw [joints_append h4 h5, joints_append (by rw [getLast?_reverse]; exact h6) h5,
        joints_reverse]
      have k1 := w.off_le h x y
      have k2 := w.le_off h (hr c (by simp)) (hr y (by simp [hyr]))
      omega
    · simp at ht
  · simp at ht

theorem slide_spec (w : Window m lo hi f) (h : Line G D f) {x b e : ℤ} {r : State}
    (he : e = 1 ∨ e = -1) (hs : slides m x b e (some x :: some b :: r) = true)
    (hr : ∀ a, some a ∈ some x :: some b :: r → lo ≤ a ∧ a ≤ hi) {l₀ l : List V}
    (hl₀ : IsHamPath G l₀) (h₀ : Linked G l₀ l) (hj : joints D l ≤ joints D l₀)
    (hf : Fits f (some x :: some b :: r) l) : Lower G D l₀ := by
  unfold slides at hs
  split at hs
  · next p c q hcut =>
    obtain ⟨e1, hq⟩ := cut_eq hcut
    obtain rfl : c = some ((x + e * 1) % m) := by simpa using hq
    have hx := hr x (by simp)
    have hb := hr b (by simp)
    have h' := h.shift x he
    have hl := h₀.isHamPath hl₀
    have hl0 : l.head? = some (f x) := hf.head? rfl
    have hl1 : l[1]? = some (f b) := by
      obtain ⟨_, rfl, _, rfl, -⟩ := hf
      rfl
    rw [show some x :: some b :: r = p.reverse ++ some ((x + e * 1) % m) :: q by simpa using e1]
      at hf
    obtain ⟨U, _, rfl, h1, R, rfl, h2⟩ := fits_append.mp hf
    rw [w.mod] at *
    simp only [Bool.and_eq_true, Bool.or_eq_true, contains_iff_mem, bne_iff_ne] at hs
    obtain ⟨⟨k2, k4⟩, k⟩ := hs
    have mem : ∀ {d : ℤ}, some ((x + d) % m) ∈ p → f (x + d) ∈ U := fun hd => by
      rw [← w.mod]; exact h1.mem (mem_reverse.mpr hd)
    have hU0 : U.head? = some (f x) := by
      rcases U with _ | ⟨u, U⟩
      · have := mem k2; simp at this
      · simpa using hl0
    have hU1 : ∀ v, U[1]? = some v → v = f b := by
      intro v hv
      rw [getElem?_append_left (by
        by_contra hc
        rw [getElem?_eq_none (by omega)] at hv; simp at hv), hv] at hl1
      simpa using hl1
    obtain ⟨l', y, t, h3, h4, h5, h6, h7, h8⟩ := h'.slide (U := U) (R := R) hl
      (by simpa using hU0) (mem k2) (mem k4) (by
        rcases k with k | ⟨k, hne⟩
        · exact Or.inl (mem k)
        · refine Or.inr ⟨by rw [← w.mod]; exact h2.mem k, fun hc => hne ?_⟩
          rcases he with rfl | rfl
          · exact w.sep hx.1 hx.2 hb.1 hb.2 (by norm_num) (by norm_num) (hU1 _ hc).symm
          · exact w.sep hx.1 hx.2 hb.1 hb.2 (by norm_num) (by norm_num) (hU1 _ hc).symm)
    exact h.lower_of_ends hl₀ (h₀.trans h3) (by omega) h5 h6 h7 h8
  · simp at hs

theorem win_spec (w : Window m lo hi f) (h : Line G D f) {ms : List (Option ℤ)} {r : State}
    {a b : ℕ} (hw : win m ms r a b = true) (hr : ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi)
    {l₀ l : List V} (hl₀ : IsHamPath G l₀) (h₀ : Linked G l₀ l)
    (hj : joints D l + b ≤ joints D l₀ + a) (hf : Fits f r l) : Lower G D l₀ := by
  induction ms generalizing r a b l with
  | nil =>
    simp only [win, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with hab | ⟨hab, hw | hw⟩
    · exact fun _ => ⟨l, h₀, by omega⟩
    · unfold ends at hw
      split at hw
      · next x t hx ht =>
        have h1 := w.rail_of h hw
        refine h.lower_of_ends hl₀ h₀ (by omega) (hf.head? hx) ?_ (h.le h1) h1
        rw [← head?_reverse]
        exact hf.reverse.head? (by rw [head?_reverse]; exact ht)
      · simp at hw
    · split at hw
      · rcases (Bool.or_eq_true _ _).mp hw with hw | hw
        · exact slide_spec w h (Or.inl rfl) hw hr hl₀ h₀ (by omega) hf
        · exact slide_spec w h (Or.inr rfl) hw hr hl₀ h₀ (by omega) hf
      · simp at hw
  | cons y ms ih =>
    rcases y with _ | y
    · exact ih hw (by simpa using hr) (h₀.trans (Linked.reverse l)) (by rwa [joints_reverse])
        hf.reverse
    · simp only [win] at hw
      split at hw
      · next r' i j ht =>
        obtain ⟨h1, l', h2, h3, h4⟩ := turn_spec w h ht hr hf
        exact ih hw h1 (h₀.trans h2) (by omega) h3
      · simp at hw

/-- **A certificate that passes the check is right**: from every row that fits one of the partial
rows of the stack, backbites lead to a row with fewer joints. -/
theorem lower_of_run (w : Window m lo hi f) (h : Line G D f) {ops : List Op} {st : List State}
    (hrun : run m lo hi ops st = true) (hst : ∀ r ∈ st, ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi)
    {r : State} (hr : r ∈ st) {l : List V} (hl : IsHamPath G l) (hf : Fits f r l) :
    Lower G D l := by
  induction ops generalizing st r with
  | nil => cases st <;> simp [run] at hr hrun
  | cons op ops ih =>
    rcases st with _ | ⟨s, st⟩
    · simp at hr
    have hs := hst s (by simp)
    have hst' : ∀ r ∈ st, ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi := fun r hr => hst r (by simp [hr])
    -- a question: its answers replace the partial row
    have ask : ∀ L : List State, run m lo hi ops (L.filter (!bad m ·) ++ st) = true →
        (∀ r ∈ L, ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi) →
        (Fits f s l → ∃ r' ∈ L, Fits f r' l) → Lower G D l := by
      intro L h1 h2 h3
      have h4 : ∀ r ∈ L.filter (!bad m ·) ++ st, ∀ a, some a ∈ r → lo ≤ a ∧ a ≤ hi := by
        intro r hr
        rcases mem_append.mp hr with hr | hr
        · exact h2 r (mem_filter.mp hr).1
        · exact hst' r hr
      rcases mem_cons.mp hr with rfl | hr
      · obtain ⟨r', h5, h6⟩ := h3 hf
        refine ih h1 h4 (mem_append_left _ (mem_filter.mpr ⟨h5, ?_⟩)) h6
        simp [w.not_bad h (h2 r' h5) h6 hl.1 hl.2.2]
      · exact ih h1 h4 (mem_append_right _ hr) hf
    rcases op with ms | v | v | v <;> simp only [run, Bool.and_eq_true] at hrun
    · rcases mem_cons.mp hr with rfl | hr
      · exact win_spec w h hrun.1 hs hl .refl (by omega) hf
      · exact ih hrun.2 hst' hr hf
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hrun
      have hv := within_iff.mp h1 (v % m) (by simp)
      have h2 : some (v % m) ∉ s := by simpa using h2
      refine ask _ h3 (fun r hr a ha => ?_) fun hf => exists_locs hf (hl.2.1 _) fun a ha e =>
        h2 (w.eq (hs a ha) hv e ▸ ha)
      have : ∀ {s r : State}, r ∈ locs (v % m) s → some a ∈ r → a = v % m ∨ some a ∈ s := by
        intro s
        induction s with
        | nil => simp [locs]
        | cons b s ih =>
          intro r hr ha
          rcases b with _ | b
          · simp only [locs, mem_cons, mem_map] at hr
            rcases hr with rfl | ⟨r, hr, rfl⟩
            · simpa using ha
            · simpa using ih hr (by simpa using ha)
          · simp only [locs, mem_map] at hr
            obtain ⟨r, hr, rfl⟩ := hr
            rcases mem_cons.mp ha with e | ha
            · exact Or.inr (by simp [e])
            · exact (ih hr ha).imp_right (mem_cons_of_mem _)
      rcases this hr ha with rfl | ha
      · exact hv
      · exact hs a ha
    · exact ask _ hrun.2 (fun r hr => within_iff.mp (all_eq_true.mp hrun.1 r hr)) fun hf =>
        exists_sucs w h _ hf hl.2.2
    · exact ask _ hrun.2 (fun r hr => within_iff.mp (all_eq_true.mp hrun.1 r hr)) fun hf =>
        exists_pres w h _ hf hl.2.2

end Backbite.OneThree
