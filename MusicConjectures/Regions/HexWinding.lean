module

public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Ring

/-!
# Hexagonal pads, steps 1 and 2: a closed path goes round at most once

On hexagonal pads whose steps are `1` and `2` (`HexOneTwo`), the cell `(a, b)` has the value
`a + 2b`, and the cells of one value lie on a line, one *turn* of `(2, -1)` apart. Glue the cells
of each value into one point: the pads become the graph on `ℤ` whose steps are `±1`, `±2` and
`±3` (a *cylinder* three cells round), and a step of `d` values changes the row by `rise d`
(`0` for `±1`, `±1` for `±2` and `±3`). Going round a closed path, the rows change in all by
`csum`, the number of turns the path makes round the cylinder.

**Theorem** (`csum_closed`). A closed path in this graph that does not pass a value twice goes
round at most once: its `csum` is `-1`, `0` or `1`. For a path whose two ends are one step apart
(`csum_path`), the rows at its ends differ as for touching cells, or one turn more or less.

This is the key lemma (step 2) of the note `notes/problems/mo-92966.md`, section "Hexagonal
pads, steps 1 and 2". The note proves it on the plane with the Jordan curve theorem for closed
grid paths (Alkin, Miroshnikov and Skopenkov, *A short proof of the discrete Jordan curve
theorem*, Canad. Math. Bull. 60 (2017), §3, p. 127). Here the proof is by induction on the
length, removing the highest value (`wind`): the stronger statement is that the sign of the turn
is read off the two neighbours of the highest value (`turnSign`), and removing that value keeps
this true (`local_step`, a check over the few ways the top of a path can look).

Mathlib results relied on: `List.isChain_split`, `List.perm_middle`, `List.Nodup.perm`.
-/

@[expose] public section

namespace HexOneTwo

/-! ### Rises and their sums -/

/-- The row change of a step of `d` values between touching cells (`|d| ≤ 3`): `0` for `±1`,
`±1` for `±2` and `±3`. -/
def rise (d : ℤ) : ℤ := if 2 ≤ d then 1 else if d ≤ -2 then -1 else 0

theorem rise_neg (d : ℤ) : rise (-d) = -rise d := by
  unfold rise; split_ifs <;> omega

/-- A step of the graph on `ℤ`: two values `1`, `2` or `3` apart. -/
def Step (a b : ℤ) : Prop := a ≠ b ∧ a - 3 ≤ b ∧ b ≤ a + 3

/-- The sum of the rises along a list of values. -/
def csum : List ℤ → ℤ
  | a :: b :: t => rise (b - a) + csum (b :: t)
  | _ => 0

theorem csum_cons_cons (a b : ℤ) (t : List ℤ) :
    csum (a :: b :: t) = rise (b - a) + csum (b :: t) := rfl

@[simp] theorem csum_singleton (a : ℤ) : csum [a] = 0 := rfl

/-- Cutting a list at one of its values splits the sum. -/
theorem csum_split (X Y : List ℤ) (y : ℤ) :
    csum (X ++ y :: Y) = csum (X ++ [y]) + csum (y :: Y) := by
  induction X with
  | nil => simp
  | cons a X ih =>
    cases X with
    | nil => simp [csum_cons_cons]
    | cons b X =>
      simp only [List.cons_append] at ih ⊢
      rw [csum_cons_cons, csum_cons_cons, ih]; ring

/-- The sign of the turn of a closed path, read off the two neighbours `p` (before) and `s`
(after) of its highest value, as their distances below it. -/
def turnSign (p s : ℤ) : ℤ :=
  if (p = -3 ∧ s = -1) ∨ (p = -2 ∧ s = -3) ∨ (p = -2 ∧ s = -1) then 1 else -1

/-! ### The local checks -/

/-- A triangle turns as its top says. -/
theorem base_step {M s p : ℤ} (hs : M - 3 ≤ s ∧ s < M) (hp : M - 3 ≤ p ∧ p < M) :
    rise (s - M) + (rise (p - s) + rise (M - p)) = 0 ∨
      rise (s - M) + (rise (p - s) + rise (M - p)) = turnSign (p - M) (s - M) := by
  unfold rise turnSign; split_ifs <;> omega

/-- Removing the highest value `M`, whose neighbours are `p` and `s`, from a closed path: the
new highest value `M'` has the neighbours `p'` and `s'`. If the shorter path turns as its top
says, so does the longer one. -/
theorem local_step {M s p M' s' p' W : ℤ} (hs : M - 3 ≤ s) (hp : M - 3 ≤ p) (hsp : s ≠ p)
    (hM' : M' < M) (hsM' : s ≤ M') (hpM' : p ≤ M') (hs' : M' - 3 ≤ s' ∧ s' < M')
    (hp' : M' - 3 ≤ p' ∧ p' < M') (hsp' : s' ≠ p')
    (hcase : (M' = s ∧ p' = p) ∨ (M' = p ∧ s' = s) ∨ (M' ≠ s ∧ M' ≠ p ∧ s' ≠ s ∧ p' ≠ p))
    (hW : W = 0 ∨ W = turnSign (p' - M') (s' - M')) :
    W + (rise (s - M) + rise (M - p) - rise (s - p)) = 0 ∨
      W + (rise (s - M) + rise (M - p) - rise (s - p)) = turnSign (p - M) (s - M) := by
  unfold rise turnSign at *; split_ifs at * <;> omega

/-! ### Lists -/

theorem exists_max_mem : ∀ l : List ℤ, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, x ≤ m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm, hle⟩ := exists_max_mem (b :: t) (by simp)
    by_cases ha : m ≤ a
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact (hle x hx).trans ha
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact hle x hx

theorem chain_head {R : ℤ → ℤ → Prop} {a b : ℤ} {l : List ℤ} (h : List.IsChain R (a :: l))
    (hb : l.head? = some b) : R a b := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hb
  exact (List.isChain_cons_cons.1 h).1

theorem chain_last {R : ℤ → ℤ → Prop} {a b : ℤ} {l : List ℤ} (h : List.IsChain R (l ++ [a]))
    (hb : l.getLast? = some b) : R b a := by
  obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 hb
  rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at h
  exact h.2.1

theorem head?_append_left {B A : List ℤ} (h : B ≠ []) : (B ++ A).head? = B.head? := by
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil h; rfl

theorem getLast?_append_right {B A : List ℤ} (h : A ≠ []) :
    (B ++ A).getLast? = A.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]; rfl

theorem head_ne_last {l : List ℤ} (hl : l.Nodup) (h2 : 2 ≤ l.length) {s p : ℤ}
    (hs : l.head? = some s) (hp : l.getLast? = some p) : s ≠ p := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hs
  have ht : t ≠ [] := by rintro rfl; simp at h2
  have hpt : p ∈ t := by
    rw [List.getLast?_cons, List.getLast?_eq_some_getLast ht] at hp
    simp only [Option.getD_some, Option.some.injEq] at hp
    exact hp ▸ List.getLast_mem ht
  rintro rfl
  exact (List.nodup_cons.1 hl).1 hpt

/-! ### Closed paths turn at most once -/

/-- **The turn of a closed path is read off its top.** A closed path `M, r, M` with `M` above
all of `r` (at least two values), passing no value twice: it turns `0` times or once, in the
sense `turnSign` gives from the last value `p` and the first value `s` of `r`. -/
theorem wind : ∀ (n : ℕ) (M : ℤ) (r : List ℤ) (s p : ℤ), r.length = n + 2 →
    r.head? = some s → r.getLast? = some p → (M :: r).Nodup → (∀ x ∈ r, x < M) →
    List.IsChain Step (M :: r ++ [M]) →
    csum (M :: r ++ [M]) = 0 ∨ csum (M :: r ++ [M]) = turnSign (p - M) (s - M) := by
  intro n
  induction n with
  | zero =>
    intro M r s p hlen hs hp hnd hlt hch
    match r, hlen with
    | [a, b], _ =>
      simp only [List.head?_cons, Option.some.injEq] at hs
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hp
      subst hs hp
      have h1 := hlt a (by simp)
      have h2 := hlt b (by simp)
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
      have := base_step (M := M) ⟨by have := hch.1; unfold Step at this; omega, h1⟩
        ⟨by have := hch.2.2.1; unfold Step at this; omega, h2⟩
      simpa [csum_cons_cons] using this
  | succ n ih =>
    intro M r s p hlen hs hp hnd hlt hch
    have hr0 : r ≠ [] := by rintro rfl; simp at hlen
    obtain ⟨M', hM'r, hM'max⟩ := exists_max_mem r hr0
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hM'r
    have hndr : (A ++ M' :: B).Nodup := (List.nodup_cons.1 hnd).2
    have hnd' : (M' :: (B ++ A)).Nodup :=
      hndr.perm (List.perm_middle.trans (List.Perm.cons _ List.perm_append_comm))
    have hM'notin : M' ∉ B ++ A := (List.nodup_cons.1 hnd').1
    have hlen' : (B ++ A).length = n + 2 := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hr'0 : B ++ A ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
    obtain ⟨s', hs'⟩ : ∃ s', (B ++ A).head? = some s' := by
      cases h : (B ++ A) with
      | nil => exact absurd h hr'0
      | cons a t => exact ⟨a, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', (B ++ A).getLast? = some p' := by
      cases h : (B ++ A).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 h) hr'0
      | some a => exact ⟨a, rfl⟩
    have hlt' : ∀ x ∈ B ++ A, x < M' := by
      intro x hx
      have hxr : x ∈ A ++ M' :: B := by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
      have := hM'max x hxr
      have hne : x ≠ M' := by rintro rfl; exact hM'notin hx
      omega
    -- the chain of the long path, cut at `M'`
    have hch1 : List.IsChain Step (M :: A ++ [M']) := by
      have := hch
      rw [show M :: (A ++ M' :: B) ++ [M] = (M :: A) ++ M' :: (B ++ [M]) by simp] at this
      exact (List.isChain_split.1 this).1
    have hch2 : List.IsChain Step (M' :: B ++ [M]) := by
      have := hch
      rw [show M :: (A ++ M' :: B) ++ [M] = (M :: A) ++ M' :: (B ++ [M]) by simp] at this
      simpa using (List.isChain_split.1 this).2
    -- `s` and `p` are the neighbours of `M`, within three of it
    have hMs : Step M s := chain_head (l := (A ++ M' :: B) ++ [M]) hch
      (by rw [List.head?_append, hs]; rfl)
    have hpM : Step p M := chain_last (l := M :: (A ++ M' :: B)) hch
      (by rw [List.getLast?_cons, hp]; rfl)
    have hsr : s ∈ A ++ M' :: B := List.mem_of_head? hs
    have hpr : p ∈ A ++ M' :: B := List.mem_of_getLast? hp
    have hsM := hlt s hsr
    have hpM' := hlt p hpr
    have hsp : s ≠ p := head_ne_last hndr (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega) hs hp
    -- the chain of the short path `M', B ++ A, M'`
    have hsp_step : Step p s := by unfold Step at hMs hpM ⊢; omega
    -- write `M' :: B` as `X ++ [p]` and `A ++ [M']` as `s :: Y`
    obtain ⟨X, hX⟩ : ∃ X, M' :: B = X ++ [p] := by
      cases B with
      | nil =>
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq] at hp
        exact ⟨[], by simp [hp]⟩
      | cons b B =>
        have : (b :: B).getLast? = some p := by
          rw [List.getLast?_append] at hp
          simpa [List.getLast?_cons] using hp
        obtain ⟨Z, hZ⟩ := List.getLast?_eq_some_iff.1 this
        exact ⟨M' :: Z, by rw [hZ]; simp⟩
    obtain ⟨Y, hY⟩ : ∃ Y, A ++ [M'] = s :: Y := by
      cases A with
      | nil => simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hs; exact ⟨[], by simp [hs]⟩
      | cons a A =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hs
        exact ⟨A ++ [M'], by simp [hs]⟩
    have hch' : List.IsChain Step (M' :: (B ++ A) ++ [M']) := by
      have e : M' :: (B ++ A) ++ [M'] = X ++ p :: s :: Y := by
        rw [show X ++ p :: s :: Y = (X ++ [p]) ++ (s :: Y) by simp, ← hX, ← hY]; simp
      rw [e, List.isChain_append_cons_cons]
      refine ⟨?_, hsp_step, ?_⟩
      · have h2 : List.IsChain Step (X ++ p :: [M]) := by
          rw [show X ++ p :: [M] = (X ++ [p]) ++ [M] by simp, ← hX]; exact hch2
        exact (List.isChain_split.1 h2).1
      · have h1 : List.IsChain Step (M :: s :: Y) := by rw [← hY]; simpa using hch1
        exact (List.isChain_cons_cons.1 h1).2
    have hW := ih M' (B ++ A) s' p' hlen' hs' hp' hnd' hlt' hch'
    -- the two sums
    have hsum : csum (M :: (A ++ M' :: B) ++ [M]) =
        csum (M' :: (B ++ A) ++ [M']) + (rise (s - M) + rise (M - p) - rise (s - p)) := by
      have e1 : M :: (A ++ M' :: B) ++ [M] = (M :: A) ++ M' :: (B ++ [M]) := by simp
      have e2 : M :: A ++ [M'] = M :: s :: Y := by rw [List.cons_append, hY]
      have e3 : M' :: (B ++ [M]) = X ++ p :: [M] := by
        rw [show X ++ p :: [M] = (X ++ [p]) ++ [M] by simp, ← hX]; rfl
      have e4 : M' :: (B ++ A) ++ [M'] = X ++ p :: s :: Y := by
        rw [show X ++ p :: s :: Y = (X ++ [p]) ++ (s :: Y) by simp, ← hX, ← hY]; simp
      rw [e1, csum_split, e2, e3, e4, csum_split, csum_split X (s :: Y) p,
        csum_cons_cons, csum_cons_cons, csum_cons_cons]
      simp only [csum_singleton]
      ring
    -- the neighbours of `M'` in the short path
    have hs'r : s' ∈ B ++ A := List.mem_of_head? hs'
    have hp'r : p' ∈ B ++ A := List.mem_of_getLast? hp'
    have hMs' : Step M' s' := chain_head (l := (B ++ A) ++ [M']) hch' (by rw [List.head?_append, hs']; rfl)
    have hp'M : Step p' M' := chain_last (l := M' :: (B ++ A)) hch'
      (by rw [List.getLast?_cons, hp']; rfl)
    have hsp' : s' ≠ p' := head_ne_last (List.nodup_cons.1 hnd').2 (by omega) hs' hp'
    have hM'M := hlt M' (by simp)
    have hs'M' := hlt' s' hs'r
    have hp'M' := hlt' p' hp'r
    have hsM'' := hM'max s hsr
    have hpM'' := hM'max p hpr
    have hcase : (M' = s ∧ p' = p) ∨ (M' = p ∧ s' = s) ∨
        (M' ≠ s ∧ M' ≠ p ∧ s' ≠ s ∧ p' ≠ p) := by
      by_cases hA : A = []
      · subst hA
        have hB : B ≠ [] := by rintro rfl; simp at hlen'
        simp only [List.nil_append, List.head?_cons, Option.some.injEq, List.append_nil] at hs hs' hp' hp
        rw [List.getLast?_cons, hp'] at hp
        simp only [Option.getD_some, Option.some.injEq] at hp
        exact Or.inl ⟨hs, hp⟩
      by_cases hB : B = []
      · subst hB
        rw [getLast?_append_right (by simp)] at hp
        simp only [List.getLast?_singleton, Option.some.injEq] at hp
        rw [head?_append_left (by exact hA)] at hs
        simp only [List.nil_append] at hs'
        rw [hs] at hs'
        exact Or.inr (Or.inl ⟨hp, (Option.some.inj hs').symm⟩)
      · rw [head?_append_left hA] at hs
        rw [getLast?_append_right (by simp), List.getLast?_cons,
          List.getLast?_eq_some_getLast hB] at hp
        simp only [Option.getD_some] at hp
        rw [head?_append_left hB] at hs'
        rw [getLast?_append_right hA] at hp'
        have hsA := List.mem_of_head? hs
        have hpB : p ∈ B := Option.some.inj hp ▸ List.getLast_mem hB
        have hs'B := List.mem_of_head? hs'
        have hp'A := List.mem_of_getLast? hp'
        have hdisj := (List.nodup_append.1 (List.nodup_cons.1 hnd').2).2.2
        refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
        · rintro rfl; exact hM'notin (List.mem_append_right _ hsA)
        · rintro rfl; exact hM'notin (List.mem_append_left _ hpB)
        · exact hdisj s' hs'B s hsA
        · exact fun h => hdisj p hpB p' hp'A h.symm
    rw [hsum]
    unfold Step at hMs hpM hMs' hp'M
    exact local_step (by omega) (by omega) hsp hM'M hsM'' hpM'' ⟨by omega, hs'M'⟩
      ⟨by omega, hp'M'⟩ hsp' hcase hW

theorem turnSign_eq (a b : ℤ) : turnSign a b = 1 ∨ turnSign a b = -1 := by
  unfold turnSign; split_ifs <;> simp

/-- A closed path read from another of its values has the same sum. -/
theorem csum_rotate (A B : List ℤ) (x y : ℤ) :
    csum (x :: A ++ y :: B ++ [x]) = csum (y :: B ++ x :: A ++ [y]) := by
  rw [show x :: A ++ y :: B ++ [x] = (x :: A) ++ y :: (B ++ [x]) by simp,
    csum_split (x :: A) (B ++ [x]) y,
    show y :: B ++ x :: A ++ [y] = (y :: B) ++ x :: (A ++ [y]) by simp,
    csum_split (y :: B) (A ++ [y]) x]
  simp only [List.cons_append]
  ring

theorem isChain_rotate {R : ℤ → ℤ → Prop} {A B : List ℤ} {x y : ℤ}
    (h : List.IsChain R (x :: A ++ y :: B ++ [x])) : List.IsChain R (y :: B ++ x :: A ++ [y]) := by
  rw [show x :: A ++ y :: B ++ [x] = (x :: A) ++ y :: (B ++ [x]) by simp, List.isChain_split] at h
  rw [show y :: B ++ x :: A ++ [y] = (y :: B) ++ x :: (A ++ [y]) by simp, List.isChain_split]
  exact ⟨by simpa using h.2, by simpa using h.1⟩

/-- **A closed path goes round at most once.** A closed path `x, l, x` of the graph on `ℤ` with
steps `±1`, `±2`, `±3`, passing no value twice and of at least three values, has `csum` `-1`,
`0` or `1`. -/
theorem csum_closed (x : ℤ) (l : List ℤ) (h2 : 2 ≤ l.length) (hnd : (x :: l).Nodup)
    (hch : List.IsChain Step (x :: l ++ [x])) :
    -1 ≤ csum (x :: l ++ [x]) ∧ csum (x :: l ++ [x]) ≤ 1 := by
  have hl0 : l ≠ [] := by rintro rfl; simp at h2
  have key : ∀ (M : ℤ) (r : List ℤ), 2 ≤ r.length → (M :: r).Nodup → (∀ y ∈ r, y < M) →
      List.IsChain Step (M :: r ++ [M]) →
      -1 ≤ csum (M :: r ++ [M]) ∧ csum (M :: r ++ [M]) ≤ 1 := by
    intro M r hr hndr hlt hchr
    have hr0 : r ≠ [] := by rintro rfl; simp at hr
    obtain ⟨s, hs⟩ : ∃ s, r.head? = some s := by
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hr0; exact ⟨a, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, r.getLast? = some p := ⟨_, List.getLast?_eq_some_getLast hr0⟩
    obtain ⟨n, hn⟩ : ∃ n, r.length = n + 2 := ⟨r.length - 2, by omega⟩
    rcases wind n M r s p hn hs hp hndr hlt hchr with h | h <;>
      rcases turnSign_eq (p - M) (s - M) with h' | h' <;> omega
  obtain ⟨M, hM, hmax⟩ := exists_max_mem (x :: l) (by simp)
  have hlt : ∀ y ∈ x :: l, y ≠ M → y < M := fun y hy hne => lt_of_le_of_ne (hmax y hy) hne
  rcases List.mem_cons.1 hM with rfl | hMl
  · exact key M l h2 hnd (fun y hy => hlt y (List.mem_cons_of_mem _ hy)
      (by rintro rfl; exact (List.nodup_cons.1 hnd).1 hy)) hch
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hMl
    have hperm : (x :: (A ++ M :: B)).Perm (M :: (B ++ x :: A)) :=
      (List.perm_middle (l₁ := x :: A) (l₂ := B)).trans
        (List.Perm.cons _ (by simpa using (List.perm_append_comm (l₁ := x :: A) (l₂ := B))))
    have hnd' := hnd.perm hperm
    rw [show x :: (A ++ M :: B) ++ [x] = x :: A ++ M :: B ++ [x] by simp, csum_rotate]
    rw [show x :: (A ++ M :: B) ++ [x] = x :: A ++ M :: B ++ [x] by simp] at hch
    have hch' := isChain_rotate hch
    rw [show M :: B ++ x :: A ++ [M] = M :: (B ++ x :: A) ++ [M] by simp] at hch' ⊢
    refine key M (B ++ x :: A) (by simp at h2 ⊢; omega) hnd' (fun y hy => ?_) hch'
    exact hlt y (hperm.symm.subset (List.mem_cons_of_mem _ hy))
      (by rintro rfl; exact (List.nodup_cons.1 hnd').1 hy)

/-- **The rows at the two ends of a path.** A path `u, L, w` of the graph on `ℤ` passing no
value twice, with `L` not empty and `w` one step from `u`: the rows change along it as for the
step from `u` to `w`, or one turn more or less. -/
theorem csum_path (u w : ℤ) (L : List ℤ) (hL : L ≠ []) (hnd : (u :: L ++ [w]).Nodup)
    (hch : List.IsChain Step (u :: L ++ [w])) (hwu : Step w u) :
    -1 ≤ csum (u :: L ++ [w]) - rise (w - u) ∧ csum (u :: L ++ [w]) - rise (w - u) ≤ 1 := by
  have hsum : csum (u :: (L ++ [w]) ++ [u]) = csum (u :: L ++ [w]) - rise (w - u) := by
    rw [show u :: (L ++ [w]) ++ [u] = (u :: L) ++ w :: [u] by simp, csum_split, csum_cons_cons,
      csum_singleton, show u - w = -(w - u) by ring, rise_neg]
    simp only [List.cons_append]; ring
  have hch' : List.IsChain Step (u :: (L ++ [w]) ++ [u]) := by
    rw [show u :: (L ++ [w]) ++ [u] = (u :: L) ++ w :: [u] by simp, List.isChain_split]
    exact ⟨by simpa using hch, List.isChain_pair.2 hwu⟩
  have h2 : 2 ≤ (L ++ [w]).length := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hL; simp
  have := csum_closed u (L ++ [w]) h2 (by simpa using hnd) hch'
  rw [hsum] at this
  exact this

end HexOneTwo
