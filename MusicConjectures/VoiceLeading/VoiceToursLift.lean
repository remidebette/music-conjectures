module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup

/-!
# Lifting a closed tour through a window of three notes

The general step of Enns's proof (T. C. Enns, *Discrete Math.* 122 (1993) 153–165, Lemmas 3 and
4 pp. 155–157 and Lemma 8 pp. 162–164) widens the note clock by two notes: one note of the small
note clock becomes a window of three. A chord of the small note clock that holds that note is
*blown up* into three chords of the big note clock, one for each place of the note in the window (a column of three
cells, rows `0`, `1`, `2`); a chord that does not hold it stays one chord. This file is the part of
that step that knows nothing of notes: lists and grids.

A closed tour of the small chords (a list, `CChain`) is lifted run by run (`lift`). A *run* is a
stretch of blown-up chords between two chords that are not: its cells form a grid of three rows,
entered on an outer row (row `0` or `2`, `side`) from the chord before and left on an outer row
to the chord after. The grid is crossed column by column, top to bottom then bottom to top
(`cols`); when the parity of the run does not lead out on the right row, the first two columns are
crossed in a zigzag instead (`grid`). Every cell is reached once, every step is a move
(`lift_cchain`, `lift_perm`). A run of one chord is never entered and left on the same side, since
the chords before and after it differ (`side` is one-to-one, the hypothesis `hinj`).

A column crossed whole gives the two steps `0 – 1` and `1 – 2` of one chord; two lifted tours
that each have such a step at chords that are a move apart can be joined into one
(`CChain.open`, `path_of_full`, used in `VoiceToursSquare`). `lift_full_of_three` and
`lift_full_of_two` say where whole columns are sure: two blown-up chords before, in the same run,
or a run of two chords entered and left on the same side, closing the tour.

This formulation (runs, the zigzag, joining at whole columns) is ours; Enns describes the step by
twelve "inserts" (Fig. 2 p. 156) and joins the two tours through his "Property C".
-/

@[expose] public section

namespace VoiceTours.TourLift

open List

variable {α : Type*}

/-! ### Closed chains -/

/-- A **closed chain**: `a :: t` with each element related to the next one and the last one to
`a` (a closed tour written as a list). -/
def CChain (R : α → α → Prop) : List α → Prop
  | [] => False
  | a :: t => IsChain R (a :: t ++ [a])

/-- **Open a closed chain at a step `u – v`**: going round from `v` gives a chain back to `u`. -/
theorem CChain.open {R : α → α → Prop} {l₁ l₂ : List α} {u v : α}
    (h : CChain R (l₁ ++ u :: v :: l₂)) : IsChain R (v :: l₂ ++ l₁ ++ [u]) := by
  cases l₁ with
  | nil =>
    simp only [CChain, nil_append] at h
    simpa using h.tail
  | cons a t =>
    simp only [CChain] at h
    have h' : IsChain R ((a :: t) ++ u :: v :: (l₂ ++ [a])) := by simpa using h
    rw [isChain_append_cons_cons] at h'
    have := IsChain.append_overlap (l₁ := v :: l₂) (l₂ := [a]) (l₃ := t ++ [u])
      (by simpa using h'.2.2) (by simpa using h'.1) (by simp)
    simpa using this

theorem perm_open {l₁ l₂ : List α} {u v : α} :
    (v :: l₂ ++ l₁ ++ [u]) ~ (l₁ ++ u :: v :: l₂) := by
  calc (v :: l₂ ++ l₁ ++ [u]) ~ (u :: v :: l₂ ++ l₁) := by
        simpa using (perm_append_comm (l₁ := v :: l₂ ++ l₁) (l₂ := [u]))
    _ ~ l₁ ++ u :: v :: l₂ := by simpa using (perm_append_comm (l₁ := u :: v :: l₂) (l₂ := l₁))

/-- Opening the other way round (the relation symmetric): from `u` back to `v`. -/
theorem CChain.open' {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {l₁ l₂ : List α} {u v : α}
    (h : CChain R (l₁ ++ u :: v :: l₂)) : IsChain R (u :: l₁.reverse ++ l₂.reverse ++ [v]) := by
  have h2 : IsChain R (v :: l₂ ++ l₁ ++ [u]).reverse :=
    isChain_reverse.2 (h.open.imp fun a b hab => hR _ _ hab)
  simpa using h2

/-- **Turn a closed chain round** to start at any of its elements. -/
theorem CChain.rotate {R : α → α → Prop} {l₁ l₂ : List α} {a : α}
    (h : CChain R (l₁ ++ a :: l₂)) : CChain R (a :: l₂ ++ l₁) := by
  rcases eq_nil_or_concat l₁ with rfl | ⟨l₁', u, rfl⟩
  · simpa using h
  rw [concat_eq_append] at h ⊢
  · have hua : R u a := by
      cases l₁' with
      | nil => simp only [CChain, cons_append] at h; exact (isChain_cons_cons.1 h).1
      | cons b t =>
        simp only [CChain] at h
        have h' : IsChain R ((b :: t) ++ u :: a :: (l₂ ++ [b])) := by simpa using h
        exact (isChain_append_cons_cons.1 h').2.1
    have ho := (show CChain R (l₁' ++ u :: a :: l₂) by simpa using h).open
    show IsChain R (a :: l₂ ++ (l₁' ++ [u]) ++ [a])
    have := ho.append (l₂ := [a]) (.singleton a) (by
      intro y hy z hz
      rw [getLast?_concat] at hy
      simp only [head?_cons, Option.mem_def, Option.some.injEq] at hy hz
      subst hy hz; exact hua)
    simpa using this

/-- **A closed chain read backwards** (the relation symmetric). -/
theorem CChain.reverse {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {x : α} {L : List α}
    (h : CChain R (x :: L)) : CChain R (x :: L.reverse) := by
  have h2 : IsChain R (x :: L ++ [x]).reverse :=
    isChain_reverse.2 ((show IsChain R (x :: L ++ [x]) from h).imp fun a b hab => hR _ _ hab)
  show IsChain R (x :: L.reverse ++ [x])
  simpa using h2

/-- **Join two chains into a closed chain**, when the end of each is related to the start of the
other. -/
theorem CChain.join {R : α → α → Prop} {P₁ P₂ : List α} {a₁ b₁ a₂ b₂ : α}
    (h₁ : IsChain R (a₁ :: P₁ ++ [b₁])) (h₂ : IsChain R (a₂ :: P₂ ++ [b₂])) (hb₁ : R b₁ a₂)
    (hb₂ : R b₂ a₁) : CChain R (a₁ :: P₁ ++ [b₁] ++ a₂ :: P₂ ++ [b₂]) := by
  show IsChain R (a₁ :: P₁ ++ [b₁] ++ a₂ :: P₂ ++ [b₂] ++ [a₁])
  have h3 := h₂.append (l₂ := [a₁]) (.singleton a₁) (by
    intro y hy z hz
    rw [getLast?_concat] at hy
    simp only [head?_cons, Option.mem_def, Option.some.injEq] at hy hz
    subst hy hz; exact hb₂)
  have h4 := h₁.append h3 (by
    intro y hy z hz
    rw [getLast?_concat] at hy
    simp only [head?_cons, head?_append, Option.mem_def, Option.some.injEq, Option.or_some] at hy hz
    subst hy hz; exact hb₁)
  simpa using h4

/-- **Put a chord with only two neighbours at the end**: a closed chain of distinct elements, at
least three, through `x` whose neighbours are each the one element with property `P` or the one
with property `P'`, can be read as `u, …, v, x` with `P u` and `P' v`. -/
theorem CChain.orient {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {Q : List α}
    (h : CChain R Q) (hnd : Q.Nodup) (h3 : 3 ≤ Q.length) {x : α} (hx : x ∈ Q)
    {P P' : α → Prop} (hP : ∀ a b, P a → P b → a = b) (hP' : ∀ a b, P' a → P' b → a = b)
    (hxuv : ∀ z, R x z → P z ∨ P' z) :
    ∃ u v M, P u ∧ P' v ∧ CChain R (u :: M ++ [v, x]) ∧ (u :: M ++ [v, x]) ~ Q := by
  obtain ⟨l₁, l₂, rfl⟩ := append_of_mem hx
  have hr : CChain R (x :: (l₂ ++ l₁)) := by simpa using h.rotate
  have hp : (x :: (l₂ ++ l₁)) ~ (l₁ ++ x :: l₂) := by
    simpa using perm_append_comm (l₁ := x :: l₂) (l₂ := l₁)
  have hnd' := hp.nodup_iff.2 hnd
  have hlen : 2 ≤ (l₂ ++ l₁).length := by
    have := hp.length_eq; simp only [length_append, length_cons] at this h3 ⊢; omega
  generalize hL : l₂ ++ l₁ = L at hr hp hnd' hlen
  obtain ⟨s, L', rfl⟩ := exists_cons_of_ne_nil (ne_nil_of_length_pos (by omega : 0 < L.length))
  obtain ⟨M, s', rfl⟩ : ∃ M s', L' = M ++ [s'] := by
    rcases eq_nil_or_concat L' with h0 | ⟨M, s', h0⟩
    · subst h0; simp at hlen
    · exact ⟨M, s', by simpa using h0⟩
  have hc : IsChain R (x :: s :: M ++ [s'] ++ [x]) := hr
  have hxs : R x s := (isChain_cons_cons.1 hc).1
  have hxs' : R x s' := by
    have : IsChain R ((x :: s :: M) ++ s' :: x :: []) := by simpa using hc
    exact hR _ _ (isChain_append_cons_cons.1 this).2.1
  have hss' : s ≠ s' := by
    intro he; subst he
    simp at hnd'
  have hfwd : CChain R (s :: M ++ [s', x]) := by
    have := (show CChain R ([x] ++ s :: (M ++ [s'])) by simpa using hr).rotate
    simpa using this
  have hfwdp : (s :: M ++ [s', x]) ~ (l₁ ++ x :: l₂) := by
    refine Perm.trans ?_ hp
    simpa using perm_append_comm (l₁ := s :: M ++ [s']) (l₂ := [x])
  have hbwd : CChain R (s' :: M.reverse ++ [s, x]) := by
    have h1 := hr.reverse hR
    have h2 := (show CChain R ([x] ++ s' :: (M.reverse ++ [s])) by simpa using h1).rotate
    simpa using h2
  have hbwdp : (s' :: M.reverse ++ [s, x]) ~ (l₁ ++ x :: l₂) := by
    refine Perm.trans ?_ hp
    have : (s' :: M.reverse ++ [s, x]) = ((s :: M ++ [s']).reverse ++ [x]) := by simp
    rw [this]
    refine (perm_append_comm).trans ?_
    exact (reverse_perm _).cons x
  rcases hxuv s hxs with hs | hs
  · rcases hxuv s' hxs' with hs' | hs'
    · exact absurd (hP _ _ hs hs') hss'
    · exact ⟨s, s', M, hs, hs', hfwd, hfwdp⟩
  · rcases hxuv s' hxs' with hs' | hs'
    · exact ⟨s', s, M.reverse, hs', hs, hbwd, hbwdp⟩
    · exact absurd (hP' _ _ hs hs') hss'

theorem CChain.ne_nil {R : α → α → Prop} {l : List α} (h : CChain R l) : l ≠ [] := by
  rintro rfl; exact h

theorem CChain.isChain {R : α → α → Prop} {l : List α} (h : CChain R l) : IsChain R l := by
  cases l with
  | nil => exact absurd h id
  | cons a t => exact (show IsChain R (a :: t ++ [a]) from h).prefix ⟨[a], rfl⟩

theorem CChain.getLast_head {R : α → α → Prop} {l : List α} (h : CChain R l) (hne : l ≠ []) :
    R (l.getLast hne) (l.head hne) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    have h' : IsChain R ((a :: t) ++ [a]) := h
    rw [isChain_append] at h'
    exact h'.2.2 _ (by rw [getLast?_eq_some_getLast hne]; rfl) _ (by simp)

/-! ### Grids of three rows -/

/-- The other outer row: `0 ↔ 2` (and `1` stays). -/
def flip (e : Fin 3) : Fin 3 := 2 - e

theorem flip_flip (e : Fin 3) : flip (flip e) = e := by revert e; decide

theorem flip_ne_one {e : Fin 3} (h : e ≠ 1) : flip e ≠ 1 := by revert e; decide

variable {S V : Type*} (blown : S → Bool) (cell : S → Fin 3 → V) (single : S → V)
  (side : S → S → Fin 3)

/-- Columns crossed whole, the first from row `e`, then alternately. -/
def cols : List S → Fin 3 → List V
  | [], _ => []
  | a :: t, e => cell a e :: cell a 1 :: cell a (flip e) :: cols t (flip e)

/-- The grid of a run entered on row `e` and left on row `f`: whole columns, or a zigzag through
the first two columns when the parity asks for it. -/
def grid (l : List S) (e f : Fin 3) : List V :=
  match l with
  | a :: b :: t =>
    if (if (a :: b :: t).length % 2 = 0 then e else flip e) = f then cols cell (a :: b :: t) e
    else cell a e :: cell b e :: cell b 1 :: cell a 1 :: cell a (flip e) :: cell b (flip e) ::
      cols cell t (flip e)
  | l => cols cell l e

/-- The lift of the chords after `prev`, up to (not including) `last`, run by run. -/
def liftAux (last : S) (prev : S) : List S → List V
  | [] => []
  | a :: t =>
    if blown a then
      grid cell (a :: t.takeWhile blown) (side a prev)
          (side ((a :: t.takeWhile blown).getLast (cons_ne_nil _ _))
            ((t.dropWhile blown).headD last)) ++
        liftAux last ((a :: t.takeWhile blown).getLast (cons_ne_nil _ _)) (t.dropWhile blown)
    else single a :: liftAux last a t
termination_by l => l.length
decreasing_by
  · simp only [length_cons]; have := length_dropWhile_le blown t; omega
  · simp

/-- **The lift of a closed tour** that starts with a chord not blown up. -/
def lift : List S → List V
  | [] => []
  | p :: t => single p :: liftAux blown cell single side p p t

/-! #### Whole columns -/

theorem cols_full {l : List S} {x : S} (hx : x ∈ l) {e : Fin 3} (he : e ≠ 1) :
    ∃ Q₁ Q₂ e', e' ≠ 1 ∧ cols cell l e = Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: Q₂ := by
  induction l generalizing e with
  | nil => simp at hx
  | cons a t ih =>
    rcases mem_cons.1 hx with rfl | hx
    · exact ⟨[], cols cell t (flip e), e, he, rfl⟩
    · obtain ⟨Q₁, Q₂, e', he', h⟩ := ih hx (flip_ne_one he)
      exact ⟨cell a e :: cell a 1 :: cell a (flip e) :: Q₁, Q₂, e', he', by simp [cols, h]⟩

/-- The column of an element two places or more into a run is crossed whole. -/
theorem grid_full {a b : S} {t : List S} {x : S} (hx : x ∈ t) {e : Fin 3} (he : e ≠ 1) (f : Fin 3) :
    ∃ Q₁ Q₂ e', e' ≠ 1 ∧
      grid cell (a :: b :: t) e f = Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: Q₂ := by
  simp only [grid]
  obtain ⟨Q₁, Q₂, e', he', h⟩ := cols_full cell hx (flip_ne_one he)
  split_ifs <;> first
    | exact cols_full cell (mem_cons_of_mem _ (mem_cons_of_mem _ hx)) he
    | exact ⟨_ :: _ :: _ :: _ :: _ :: _ :: Q₁, Q₂, e', he', by rw [h]; rfl⟩

/-- A run of two chords entered and left on the same row: both columns whole. -/
theorem grid_two {a b : S} {e : Fin 3} :
    grid cell [a, b] e e = [cell a e, cell a 1, cell a (flip e)] ++
      cell b (flip e) :: cell b 1 :: cell b (flip (flip e)) :: [] := by
  simp [grid, cols]

/-! #### Splitting the lift at a chord not blown up -/

theorem takeWhile_append_of_false {p : α → Bool} {l₁ l₂ : List α} {u : α} (hu : p u = false) :
    (l₁ ++ u :: l₂).takeWhile p = l₁.takeWhile p := by
  induction l₁ with
  | nil => simp [hu]
  | cons a t ih => by_cases ha : p a <;> simp [ha, ih]

theorem dropWhile_append_of_false {p : α → Bool} {l₁ l₂ : List α} {u : α} (hu : p u = false) :
    (l₁ ++ u :: l₂).dropWhile p = l₁.dropWhile p ++ u :: l₂ := by
  induction l₁ with
  | nil => simp [hu]
  | cons a t ih => by_cases ha : p a <;> simp [ha, ih]

theorem liftAux_nil (last prev : S) : liftAux blown cell single side last prev [] = [] := by
  rw [liftAux]

theorem liftAux_cons_of_false {last prev a : S} {t : List S} (ha : blown a = false) :
    liftAux blown cell single side last prev (a :: t) =
      single a :: liftAux blown cell single side last a t := by
  rw [liftAux]; simp [ha]

theorem liftAux_cons_of_true {last prev a : S} {t : List S} (ha : blown a = true) :
    liftAux blown cell single side last prev (a :: t) =
      grid cell (a :: t.takeWhile blown) (side a prev)
          (side ((a :: t.takeWhile blown).getLast (cons_ne_nil _ _))
            ((t.dropWhile blown).headD last)) ++
        liftAux blown cell single side last
          ((a :: t.takeWhile blown).getLast (cons_ne_nil _ _)) (t.dropWhile blown) := by
  rw [liftAux]; simp [ha]

/-- **Runs never cross a chord that is not blown up**: the lift splits there. -/
theorem liftAux_split {u : S} (hu : blown u = false) (last : S) (l₂ : List S) :
    ∀ (l₁ : List S) (prev : S), liftAux blown cell single side last prev (l₁ ++ u :: l₂) =
      liftAux blown cell single side u prev l₁ ++
        single u :: liftAux blown cell single side last u l₂
  | [], prev => by rw [nil_append, liftAux_cons_of_false _ _ _ _ hu, liftAux_nil, nil_append]
  | a :: t, prev => by
    by_cases ha : blown a = true
    · have h1 := takeWhile_append_of_false (l₁ := t) (l₂ := l₂) hu
      have h2 := dropWhile_append_of_false (l₁ := t) (l₂ := l₂) hu
      rw [cons_append, liftAux_cons_of_true _ _ _ _ ha, liftAux_cons_of_true _ _ _ _ ha,
        append_assoc]
      simp only [h1, h2]
      have := liftAux_split hu last l₂ (t.dropWhile blown)
        ((a :: t.takeWhile blown).getLast (cons_ne_nil _ _))
      rw [this]
      congr 3
      cases hd : t.dropWhile blown <;> simp
    · simp only [Bool.not_eq_true] at ha
      rw [cons_append, liftAux_cons_of_false _ _ _ _ ha, liftAux_cons_of_false _ _ _ _ ha,
        liftAux_split hu last l₂ t a, cons_append]
termination_by l₁ => l₁.length
decreasing_by
  all_goals simp only [length_cons]
  all_goals have := length_dropWhile_le blown t
  all_goals omega

/-- A whole run followed by a chord not blown up (or by nothing). -/
theorem liftAux_run {R L : List S} (hR : ∀ x ∈ R, blown x = true) (hne : R ≠ [])
    {last : S} (hL : blown (L.headD last) = false) (prev : S) :
    liftAux blown cell single side last prev (R ++ L) =
      grid cell R (side (R.head hne) prev) (side (R.getLast hne) (L.headD last)) ++
        liftAux blown cell single side last (R.getLast hne) L := by
  obtain ⟨a, t, rfl⟩ := exists_cons_of_ne_nil hne
  have ht : (t ++ L).takeWhile blown = t := by
    rw [takeWhile_append_of_pos (fun x hx => hR x (mem_cons_of_mem _ hx))]
    cases L with
    | nil => simp
    | cons b L' => simp at hL; simp [hL]
  have hd : (t ++ L).dropWhile blown = L := by
    rw [dropWhile_append_of_pos (fun x hx => hR x (mem_cons_of_mem _ hx))]
    cases L with
    | nil => simp
    | cons b L' => simp at hL; simp [hL]
  rw [cons_append, liftAux_cons_of_true _ _ _ _ (hR a (mem_cons_self))]
  simp only [ht, hd, head_cons]

/-! #### Every step a move -/

theorem eq_flip_of_ne {e f : Fin 3} (he : e ≠ 1) (hf : f ≠ 1) (h : e ≠ f) : f = flip e := by
  revert e f; decide

section Chain

variable (adjS : S → S → Prop) (adjV : V → V → Prop)
  (hsymmV : ∀ u v, adjV u v → adjV v u)
  (hrow : ∀ x y, adjS x y → blown x = true → blown y = true → ∀ r, adjV (cell x r) (cell y r))
  (h01 : ∀ x, blown x = true → adjV (cell x 0) (cell x 1))
  (h12 : ∀ x, blown x = true → adjV (cell x 1) (cell x 2))

include hsymmV h01 h12 in
theorem col_adj {x : S} (hx : blown x = true) {e : Fin 3} (he : e ≠ 1) :
    adjV (cell x e) (cell x 1) ∧ adjV (cell x 1) (cell x (flip e)) := by
  have : e = 0 ∨ e = 2 := by revert e; decide
  rcases this with rfl | rfl
  · exact ⟨h01 x hx, h12 x hx⟩
  · exact ⟨hsymmV _ _ (h12 x hx), hsymmV _ _ (h01 x hx)⟩

include hsymmV hrow h01 h12 in
/-- Whole columns: a chain, and on to `o` when the last cell is a move from `o`. -/
theorem cols_chain_to : ∀ (l : List S) (hl : l ≠ []) (e : Fin 3) (o : V), e ≠ 1 →
    (∀ x ∈ l, blown x = true) → IsChain adjS l →
    adjV (cell (l.getLast hl) (if l.length % 2 = 0 then e else flip e)) o →
    IsChain adjV (cols cell l e ++ [o])
  | [a], _, e, o, he, hb, _, ho => by
    have := col_adj blown cell adjV hsymmV h01 h12 (hb a (by simp)) he
    simp only [cols, cons_append, nil_append]
    simp only [getLast_singleton, length_singleton, Nat.one_mod, Nat.one_ne_zero, ite_false] at ho
    exact .cons_cons this.1 (.cons_cons this.2 (.cons_cons ho (.singleton _)))
  | a :: b :: t, _, e, o, he, hb, hch, ho => by
    have := col_adj blown cell adjV hsymmV h01 h12 (hb a (by simp)) he
    have hab : adjS a b := (isChain_cons_cons.1 hch).1
    have ih := cols_chain_to (b :: t) (cons_ne_nil _ _) (flip e) o (flip_ne_one he)
      (fun x hx => hb x (mem_cons_of_mem _ hx)) hch.tail (by
        rw [getLast_cons (cons_ne_nil _ _)] at ho
        convert ho using 2
        simp only [length_cons]
        by_cases h : t.length % 2 = 0
        · simp [show (t.length + 1) % 2 ≠ 0 by omega, show (t.length + 1 + 1) % 2 = 0 by omega,
            flip_flip]
        · simp [show (t.length + 1) % 2 = 0 by omega, show (t.length + 1 + 1) % 2 ≠ 0 by omega])
    simp only [cols, cons_append] at ih ⊢
    exact .cons_cons this.1 (.cons_cons this.2 (.cons_cons
      (hrow a b hab (hb a (by simp)) (hb b (by simp)) _) ih))

include hsymmV hrow h01 h12 in
/-- **The grid of a run is a chain**, from `o₁` (before the run, a move to its first cell) to `o₂`
(after it, a move from its last cell). -/
theorem grid_chain_to (l : List S) (hl : l ≠ []) {e f : Fin 3} (o₁ o₂ : V) (he : e ≠ 1)
    (hf : f ≠ 1) (h1 : l.length = 1 → e ≠ f) (hb : ∀ x ∈ l, blown x = true)
    (hch : IsChain adjS l) (ho₁ : adjV o₁ (cell (l.head hl) e))
    (ho₂ : adjV (cell (l.getLast hl) f) o₂) :
    IsChain adjV (o₁ :: grid cell l e f ++ [o₂]) := by
  match l, hl with
  | [a], _ =>
    have hf' := eq_flip_of_ne he hf (h1 rfl)
    have := cols_chain_to blown cell adjS adjV hsymmV hrow h01 h12 [a] (by simp) e o₂ he hb hch
      (by simpa [hf'] using ho₂)
    simp only [grid] at this ⊢
    simp only [cols] at this ho₁ ⊢
    exact .cons_cons ho₁ this
  | a :: b :: t, _ =>
    have hab : adjS a b := (isChain_cons_cons.1 hch).1
    have ha := hb a (by simp)
    have hbb := hb b (by simp)
    simp only [head_cons] at ho₁
    simp only [grid]
    by_cases hc : (if (a :: b :: t).length % 2 = 0 then e else flip e) = f
    · simp only [hc, ite_true]
      have := cols_chain_to blown cell adjS adjV hsymmV hrow h01 h12 (a :: b :: t) (by simp) e o₂
        he hb hch (by rw [hc]; exact ho₂)
      simp only [cols, cons_append] at this ⊢
      exact .cons_cons ho₁ this
    · simp only [hc, ite_false]
      have hcol := col_adj blown cell adjV hsymmV h01 h12 ha he
      have hcolb := col_adj blown cell adjV hsymmV h01 h12 hbb he
      have hexit : (if (a :: b :: t).length % 2 = 0 then e else flip e) ≠ 1 := by
        split_ifs <;> simp [he, flip_ne_one he]
      have hf' := eq_flip_of_ne hexit hf hc
      have tail : IsChain adjV (cell b (flip e) :: cols cell t (flip e) ++ [o₂]) := by
        cases t with
        | nil =>
          simp at hf'
          simp only [getLast_cons_cons, getLast_singleton] at ho₂
          simp only [cols]
          exact .cons_cons (by rw [← hf']; exact ho₂) (.singleton _)
        | cons c t' =>
          have hbc : adjS b c := (isChain_cons_cons.1 hch.tail).1
          have := cols_chain_to blown cell adjS adjV hsymmV hrow h01 h12 (c :: t') (by simp)
            (flip e) o₂ (flip_ne_one he) (fun x hx => hb x (by simp_all))
            hch.tail.tail (by
              rw [getLast_cons_cons, getLast_cons_cons] at ho₂
              convert ho₂ using 2
              rw [hf']
              simp only [length_cons]
              by_cases h : t'.length % 2 = 0
              · simp [show (t'.length + 1) % 2 ≠ 0 by omega,
                  show (t'.length + 1 + 1 + 1) % 2 ≠ 0 by omega]
              · simp [show (t'.length + 1) % 2 = 0 by omega,
                  show (t'.length + 1 + 1 + 1) % 2 = 0 by omega])
          simp only [cols, cons_append] at this ⊢
          exact .cons_cons (hrow b c hbc hbb (hb c (by simp)) _) this
      simp only [cons_append]
      refine .cons_cons ho₁ (.cons_cons (hrow a b hab ha hbb e) (.cons_cons hcolb.1
        (.cons_cons (hsymmV _ _ (hrow a b hab ha hbb 1)) (.cons_cons hcol.2
          (.cons_cons (hrow a b hab ha hbb _) ?_)))))
      simpa using tail

end Chain

/-! #### Every cell once -/

/-- The cells of a chord: three if it is blown up, else one. -/
def fibre (x : S) : List V := if blown x then [cell x 0, cell x 1, cell x 2] else [single x]

theorem col_perm (a : S) {e : Fin 3} (he : e ≠ 1) :
    [cell a e, cell a 1, cell a (flip e)] ~ [cell a 0, cell a 1, cell a 2] := by
  have : [e, 1, flip e] ~ [(0 : Fin 3), 1, 2] := by revert e; decide
  simpa using this.map (cell a)

theorem cols_perm : ∀ (l : List S) {e : Fin 3}, e ≠ 1 →
    cols cell l e ~ l.flatMap fun x => [cell x 0, cell x 1, cell x 2]
  | [], _, _ => by simp [cols]
  | a :: t, e, he => by
    simp only [cols, flatMap_cons]
    have := (col_perm cell a he).append (cols_perm t (flip_ne_one he))
    simpa using this

theorem zig_perm : ∀ e : Fin 3, e ≠ 1 →
    [(0, e), (1, e), (1, 1), (0, 1), (0, flip e), (1, flip e)] ~
      [((0 : Fin 2), (0 : Fin 3)), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] := by
  decide

theorem grid_perm (l : List S) {e : Fin 3} (he : e ≠ 1) (f : Fin 3) :
    grid cell l e f ~ l.flatMap fun x => [cell x 0, cell x 1, cell x 2] := by
  match l with
  | a :: b :: t =>
    simp only [grid]
    by_cases hc : (if (a :: b :: t).length % 2 = 0 then e else flip e) = f
    · simp only [hc, ite_true]; exact cols_perm cell _ he
    · simp only [hc, ite_false]
      have hz := zig_perm e he
      have h1 := hz.map fun p : Fin 2 × Fin 3 => cell (if p.1 = 0 then a else b) p.2
      have h2 := h1.append (cols_perm cell t (flip_ne_one he))
      simpa using h2
  | [] => simp [grid, cols]
  | [a] => simpa [grid] using cols_perm cell [a] he

variable (side : S → S → Fin 3)

theorem liftAux_perm (hs : ∀ x y, side x y ≠ 1) (last : S) :
    ∀ (l : List S) (prev : S),
      liftAux blown cell single side last prev l ~ l.flatMap (fibre blown cell single)
  | [], prev => by rw [liftAux_nil]; simp
  | a :: t, prev => by
    by_cases ha : blown a = true
    · rw [liftAux_cons_of_true _ _ _ _ ha]
      have h1 := grid_perm cell (a :: t.takeWhile blown) (hs a prev)
        (side ((a :: t.takeWhile blown).getLast (cons_ne_nil _ _)) ((t.dropWhile blown).headD last))
      have h2 := liftAux_perm hs last (t.dropWhile blown)
        ((a :: t.takeWhile blown).getLast (cons_ne_nil _ _))
      have h3 : (a :: t.takeWhile blown).flatMap (fun x => [cell x 0, cell x 1, cell x 2]) =
          (a :: t.takeWhile blown).flatMap (fibre blown cell single) := by
        refine flatMap_congr fun x hx => ?_
        have : blown x = true := by
          rcases mem_cons.1 hx with rfl | hx
          · exact ha
          · exact mem_takeWhile_imp hx
        simp [fibre, this]
      refine (h1.append h2).trans ?_
      rw [h3, ← flatMap_append, cons_append, takeWhile_append_dropWhile]
    · simp only [Bool.not_eq_true] at ha
      rw [liftAux_cons_of_false _ _ _ _ ha, flatMap_cons]
      simpa [fibre, ha] using (liftAux_perm hs last t a).cons (single a)
termination_by l => l.length
decreasing_by
  all_goals simp only [length_cons]
  all_goals have := length_dropWhile_le blown t
  all_goals omega

theorem lift_perm (hs : ∀ x y, side x y ≠ 1) {p : S} (hp : blown p = false) (t : List S) :
    lift blown cell single side (p :: t) ~ (p :: t).flatMap (fibre blown cell single) := by
  simp only [lift, flatMap_cons, fibre, hp]
  exact (liftAux_perm blown cell single side hs p t p).cons _

/-! #### Every step a move, along the whole lift -/

section LiftChain

variable (adjS : S → S → Prop) (adjV : V → V → Prop)
  (hsymmS : ∀ u v, adjS u v → adjS v u) (hsymmV : ∀ u v, adjV u v → adjV v u)
  (hrow : ∀ x y, adjS x y → blown x = true → blown y = true → ∀ r, adjV (cell x r) (cell y r))
  (h01 : ∀ x, blown x = true → adjV (cell x 0) (cell x 1))
  (h12 : ∀ x, blown x = true → adjV (cell x 1) (cell x 2))
  (hsingle : ∀ x y, adjS x y → blown x = false → blown y = false → adjV (single x) (single y))
  (hexit : ∀ x y, adjS x y → blown x = true → blown y = false →
    adjV (cell x (side x y)) (single y))
  (hinj : ∀ x y z, adjS x y → adjS x z → blown x = true → blown y = false → blown z = false →
    side x y = side x z → y = z)
  (hs : ∀ x y, side x y ≠ 1)

include hsymmS hsymmV hrow h01 h12 hsingle hexit hinj hs in
theorem liftAux_chain (last : S) (hlast : blown last = false) (N : ℕ) :
    ∀ (l : List S), l.length < N → ∀ (prev : S), blown prev = false →
      IsChain adjS (prev :: l ++ [last]) →
      (prev :: l).Nodup → last ∉ l → (prev = last → 2 ≤ l.length) →
      IsChain adjV (single prev :: liftAux blown cell single side last prev l ++ [single last]) := by
  induction N with
  | zero => intro l hl; simp at hl
  | succ N ihN =>
  intro l hN prev
  match l with
  | [] =>
    intro hprev hch _ _ _
    rw [liftAux_nil]
    simpa using hsingle prev last (by simpa using hch) hprev hlast
  | a :: t =>
    intro hprev hch hnd hl h2
    by_cases ha : blown a = true
    · rw [liftAux_cons_of_true _ _ _ _ ha]
      have hb' : ∀ x ∈ t.takeWhile blown, blown x = true := fun x hx => mem_takeWhile_imp hx
      have hd' : ∀ n dw', t.dropWhile blown = n :: dw' → blown n = false := by
        intro n dw' hd
        have := head_dropWhile_not blown (l := t) (by rw [hd]; simp)
        simp only [hd, head_cons] at this
        simpa using this
      have ht : t = t.takeWhile blown ++ t.dropWhile blown := (takeWhile_append_dropWhile).symm
      generalize t.takeWhile blown = tw at *
      generalize t.dropWhile blown = dw at *
      subst ht
      obtain ⟨next, rest, hrest, hnextb, hcase⟩ : ∃ next rest, dw ++ [last] = next :: rest ∧
          blown next = false ∧ ((dw = [] ∧ next = last) ∨ ∃ dw', dw = next :: dw') := by
        rcases dw with _ | ⟨n, dw'⟩
        · exact ⟨last, [], rfl, hlast, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨n, dw' ++ [last], rfl, hd' n dw' rfl, Or.inr ⟨dw', rfl⟩⟩
      have hhd : dw.headD last = next := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨dw', rfl⟩ <;> rfl
      rw [hhd]
      have hb : ∀ x ∈ a :: tw, blown x = true := by
        intro x hx; rcases mem_cons.1 hx with rfl | hx
        · exact ha
        · exact hb' x hx
      have hch' : IsChain adjS ((prev :: a :: tw) ++ next :: rest) := by
        rw [← hrest]; simpa using hch
      rw [isChain_append] at hch'
      obtain ⟨hc1, hc2, hc3⟩ := hch'
      have hg : adjS ((a :: tw).getLast (cons_ne_nil _ _)) next := by
        apply hc3
        · rw [getLast?_eq_some_getLast (by simp)]; simp [getLast_cons (cons_ne_nil _ _)]
        · simp
      have hpa : adjS prev a := (isChain_cons_cons.1 hc1).1
      have hgrid := grid_chain_to blown cell adjS adjV hsymmV hrow h01 h12 (a :: tw)
        (cons_ne_nil _ _) (single prev) (single next) (hs _ _) (hs _ _) (by
          intro h1 heq
          have htw0 : tw = [] := by simpa using h1
          subst htw0
          have := hinj a prev next (hsymmS _ _ hpa) (by simpa using hg) ha hprev hnextb
            (by simpa using heq)
          subst this
          rcases hcase with ⟨rfl, rfl⟩ | ⟨dw', rfl⟩
          · have := h2 rfl; simp at this
          · simp at hnd)
        hb hc1.tail (hsymmV _ _ (hexit a prev (hsymmS _ _ hpa) ha hprev))
        (hexit _ _ hg (hb _ (getLast_mem _)) hnextb)
      rcases hcase with ⟨rfl, rfl⟩ | ⟨dw', rfl⟩
      · rw [liftAux_nil, append_nil]
        simpa using hgrid
      · rw [liftAux_cons_of_false _ _ _ _ hnextb]
        have ih := ihN dw' (by simp at hN; omega) next hnextb (by
            have : IsChain adjS (next :: rest) := hc2
            simp only [cons_append, cons.injEq] at hrest
            rw [← hrest.2] at this; simpa using this)
          (hnd.sublist (((sublist_append_right _ _).cons _).cons _))
          (fun h => hl (by simp [h]))
          (fun h => absurd (by simp [h]) hl)
        have := IsChain.append_overlap (l₁ := single prev :: grid cell (a :: tw) (side a prev)
          (side ((a :: tw).getLast (cons_ne_nil _ _)) next)) (l₂ := [single next])
          (l₃ := liftAux blown cell single side last next dw' ++ [single last])
          (by simpa using hgrid) (by simpa using ih) (by simp)
        simpa using this
    · simp only [Bool.not_eq_true] at ha
      rw [liftAux_cons_of_false _ _ _ _ ha]
      have ih := ihN t (by simp at hN; omega) a ha (by simpa using hch.tail) (nodup_cons.1 hnd).2
        (fun h => hl (mem_cons_of_mem _ h))
        (fun h => absurd (h ▸ mem_cons_self) hl)
      have hpa : adjS prev a := (isChain_cons_cons.1 hch).1
      simpa using IsChain.cons_cons (hsingle _ _ hpa hprev ha) ih

include hsymmS hsymmV hrow h01 h12 hsingle hexit hinj hs in
/-- **The lift of a closed tour is a closed tour** of the cells. -/
theorem lift_cchain {p : S} {t : List S} (hp : blown p = false) (hQ : CChain adjS (p :: t))
    (hnd : (p :: t).Nodup) (h2 : 2 ≤ t.length) : CChain adjV (lift blown cell single side (p :: t)) :=
  liftAux_chain blown cell single side adjS adjV hsymmS hsymmV hrow h01 h12 hsingle hexit hinj hs
    p hp (t.length + 1) t (by omega) p hp hQ hnd (nodup_cons.1 hnd).1 (fun _ => h2)

end LiftChain

/-! #### Where columns are crossed whole -/

theorem exists_last_single : ∀ (A : List S), ∃ A₀ R, A = A₀ ++ R ∧ (∀ r ∈ R, blown r = true) ∧
    (A₀ = [] ∨ ∃ A₁ u, A₀ = A₁ ++ [u] ∧ blown u = false)
  | [] => ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | a :: A => by
    obtain ⟨A₀, R, rfl, hR, h0⟩ := exists_last_single A
    rcases h0 with rfl | ⟨A₁, u, rfl, hu⟩
    · by_cases ha : blown a = true
      · exact ⟨[], a :: R, rfl, fun r hr => by
          rcases mem_cons.1 hr with rfl | hr
          exacts [ha, hR r hr], Or.inl rfl⟩
      · exact ⟨[a], R, rfl, hR, Or.inr ⟨[], a, rfl, by simpa using ha⟩⟩
    · exact ⟨a :: (A₁ ++ [u]), R, rfl, hR, Or.inr ⟨a :: A₁, u, rfl, hu⟩⟩

/-- The column of `x` is crossed whole, `x` two chords or more into its run. -/
theorem liftAux_full (hs : ∀ x y, side x y ≠ 1) (last prev : S) {R B : List S} {z w x : S}
    (hR : ∀ r ∈ R, blown r = true) (hz : blown z = true) (hw : blown w = true)
    (hx : blown x = true) :
    ∃ Q₁ Q₂ e', e' ≠ 1 ∧ liftAux blown cell single side last prev (R ++ z :: w :: x :: B) =
      Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: Q₂ := by
  obtain ⟨a, R', hRa⟩ : ∃ a R', R ++ [z] = a :: R' := by
    cases R with
    | nil => exact ⟨z, [], rfl⟩
    | cons r R => exact ⟨r, R ++ [z], rfl⟩
  have hR' : ∀ r ∈ R', blown r = true := by
    intro r hr
    have : r ∈ R ++ [z] := by rw [hRa]; exact mem_cons_of_mem _ hr
    rcases mem_append.1 this with h | h
    · exact hR r h
    · simp at h; subst h; exact hz
  have ha : blown a = true := by
    have : a ∈ R ++ [z] := by rw [hRa]; exact mem_cons_self
    rcases mem_append.1 this with h | h
    · exact hR a h
    · simp at h; subst h; exact hz
  have hl : R ++ z :: w :: x :: B = a :: (R' ++ w :: x :: B) := by
    rw [show R ++ z :: w :: x :: B = (R ++ [z]) ++ w :: x :: B by simp, hRa]; rfl
  rw [hl, liftAux_cons_of_true _ _ _ _ ha]
  have htw : (R' ++ w :: x :: B).takeWhile blown = R' ++ w :: x :: B.takeWhile blown := by
    rw [takeWhile_append_of_pos hR']; simp [hw, hx]
  rw [htw]
  obtain ⟨b, t', hbt, hxt⟩ : ∃ b t', R' ++ w :: x :: B.takeWhile blown = b :: t' ∧ x ∈ t' := by
    cases R' with
    | nil => exact ⟨w, x :: B.takeWhile blown, rfl, mem_cons_self⟩
    | cons r R'' => exact ⟨r, R'' ++ w :: x :: B.takeWhile blown, rfl, by simp⟩
  rw [hbt]
  obtain ⟨Q₁, Q₂, e', he', h⟩ := grid_full cell hxt (hs a prev) (side ((a :: b :: t').getLast
    (cons_ne_nil _ _)) (((R' ++ w :: x :: B).dropWhile blown).headD last))
  refine ⟨Q₁, Q₂ ++ liftAux blown cell single side last ((a :: b :: t').getLast (cons_ne_nil _ _))
    ((R' ++ w :: x :: B).dropWhile blown), e', he', ?_⟩
  rw [h]; simp

theorem lift_full_of_three (hs : ∀ x y, side x y ≠ 1) {p : S}
    {A B : List S} {z w x : S} (hz : blown z = true) (hw : blown w = true)
    (hx : blown x = true) :
    ∃ Q₁ Q₂ e', e' ≠ 1 ∧ lift blown cell single side (p :: A ++ z :: w :: x :: B) =
      Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: Q₂ := by
  obtain ⟨A₀, R, rfl, hR, h0⟩ := exists_last_single blown A
  rcases h0 with rfl | ⟨A₁, u, rfl, hu⟩
  · obtain ⟨Q₁, Q₂, e', he', h⟩ := liftAux_full blown cell single side hs p p (B := B) hR hz hw hx
    exact ⟨single p :: Q₁, Q₂, e', he', by simp [lift, h]⟩
  · obtain ⟨Q₁, Q₂, e', he', h⟩ := liftAux_full blown cell single side hs p u (B := B) hR hz hw hx
    refine ⟨single p :: (liftAux blown cell single side u p A₁ ++ single u :: Q₁), Q₂, e', he', ?_⟩
    have := liftAux_split blown cell single side hu p (R ++ z :: w :: x :: B) A₁ p
    simp only [lift, cons_append, append_assoc, nil_append] at this ⊢
    rw [this, h]

/-- The column of `x` is crossed whole when its run is `w, x`, closing the tour, entered and left
on the same row. -/
theorem lift_full_of_two (hs : ∀ x y, side x y ≠ 1) {p : S} (hp : blown p = false)
    {A : List S} {w x : S} (hw : blown w = true) (hx : blown x = true)
    (hside : ∀ u, blown u = false → side w u = side x p) :
    ∃ Q₁ Q₂ e', e' ≠ 1 ∧ lift blown cell single side (p :: A ++ [w, x]) =
      Q₁ ++ cell x e' :: cell x 1 :: cell x (flip e') :: Q₂ := by
  obtain ⟨A₀, R, rfl, hR, h0⟩ := exists_last_single blown A
  rcases eq_nil_or_concat R with rfl | ⟨R₁, z, rfl⟩
  · have hrun : ∀ u, blown u = false →
        liftAux blown cell single side p u [w, x] =
          [cell w (side x p), cell w 1, cell w (flip (side x p))] ++
            cell x (flip (side x p)) :: cell x 1 :: cell x (flip (flip (side x p))) :: [] := by
      intro u hu
      have := liftAux_run blown cell single side (R := [w, x]) (L := [])
        (by simp [hw, hx]) (by simp) (last := p) (by simpa using hp) u
      rw [append_nil] at this
      rw [this, liftAux_nil, append_nil]
      simp only [head_cons, getLast_cons_cons, getLast_singleton, headD_nil, hside u hu]
      exact grid_two cell
    rcases h0 with rfl | ⟨A₁, u, rfl, hu⟩
    · refine ⟨[single p, cell w (side x p), cell w 1, cell w (flip (side x p))], [],
        flip (side x p), flip_ne_one (hs _ _), ?_⟩
      simp only [lift, nil_append, append_nil, cons_append]
      rw [hrun p hp]; simp
    · refine ⟨single p :: (liftAux blown cell single side u p A₁ ++
        [single u, cell w (side x p), cell w 1, cell w (flip (side x p))]), [],
        flip (side x p), flip_ne_one (hs _ _), ?_⟩
      have := liftAux_split blown cell single side hu p [w, x] A₁ p
      simp only [lift, cons_append, append_assoc, append_nil, nil_append] at this ⊢
      rw [this, hrun u hu]; simp
  · have hz : blown z = true := hR z (by simp)
    have := lift_full_of_three blown cell single side hs (p := p) (A := A₀ ++ R₁) (B := []) hz hw hx
    simpa using this

/-! #### Joining two lifted tours -/

/-- **A whole column opens the tour into a path** from row `2` to row `1` of that chord. -/
theorem path_of_full {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {C : List α}
    (hC : CChain R C) {f : Fin 3 → α} {Q₁ Q₂ : List α} {e : Fin 3} (he : e ≠ 1)
    (hCeq : C = Q₁ ++ f e :: f 1 :: f (flip e) :: Q₂) :
    ∃ P, IsChain R (f 2 :: P ++ [f 1]) ∧ (f 2 :: P ++ [f 1]) ~ C := by
  have key : ∀ e : Fin 3, e ≠ 1 → e = 0 ∨ e = 2 := by decide
  rcases key e he with rfl | rfl
  · have h' : C = (Q₁ ++ [f 0]) ++ f 1 :: f 2 :: Q₂ := by rw [hCeq]; simp [flip]
    rw [h'] at hC ⊢
    refine ⟨Q₂ ++ (Q₁ ++ [f 0]), ?_, ?_⟩
    · simpa using hC.open
    · simpa using (perm_open (l₁ := Q₁ ++ [f 0]) (l₂ := Q₂) (u := f 1) (v := f 2))
  · have h' : C = Q₁ ++ f 2 :: f 1 :: (f 0 :: Q₂) := by rw [hCeq]; simp [flip]
    rw [h'] at hC ⊢
    refine ⟨Q₁.reverse ++ (f 0 :: Q₂).reverse, ?_, ?_⟩
    · simpa using hC.open' hR
    · have h1 : (f 2 :: (Q₁.reverse ++ (f 0 :: Q₂).reverse) ++ [f 1]) ~
          (f 2 :: (Q₁ ++ (f 0 :: Q₂)) ++ [f 1]) :=
        ((((reverse_perm Q₁).append (reverse_perm _))).cons _).append_right _
      refine h1.trans ?_
      have h2 : (f 2 :: (Q₁ ++ f 0 :: Q₂) ++ [f 1]) ~ (f 1 :: f 2 :: (Q₁ ++ f 0 :: Q₂)) := by
        simpa using perm_append_comm (l₁ := f 2 :: (Q₁ ++ f 0 :: Q₂)) (l₂ := [f 1])
      refine h2.trans ?_
      refine (Perm.swap (f 2) (f 1) _).trans ?_
      exact (perm_middle.trans (perm_middle.cons _)).symm

end VoiceTours.TourLift
