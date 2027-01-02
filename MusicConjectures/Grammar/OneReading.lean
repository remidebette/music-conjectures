module

public import MusicConjectures.Grammar.GreedyParse
public import Mathlib.Logic.Relation
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Push

/-!
# When a progression has only one reading

`Ambiguity.lean` counts the ways of hearing which chord waits for which in a progression. This file
says when there is only one, for any relation of waiting.

**Readings.** In a reading each chord but the last is linked to a later chord that it may wait for,
and the links do not cross. Chords are numbered from the end: the last one is `0`, the one before
it `1`, and so on, so a chord keeps its number when chords are added in front. `p : List ℕ` gives
for each chord, first to last, the number of the chord it waits for. What the chord before a
progression can be linked to without crossing is its `spine`: the first chord, the chord that one
waits for, and so on to the last. `IsReading waits w p` says that each link goes to a chord of the
spine after it that may settle it.

**The earliest reading** (`earliest`) links each chord to the first chord of the spine that may
settle it.

## Statements

* `exists_isReading_iff`: a progression has a reading exactly when the head-final grammar derives it
  (`Pile.Derives`).
* `IsReading.earliest`, `IsReading.forall₂_le`: if there is a reading, the earliest one is a
  reading, and in every other reading each chord waits for the same chord or for a later one.
* `reflTransGen_sooner`: every reading goes to the earliest one by moving **one link at a time**,
  each time to an earlier chord, through readings only.
* **`unique_iff`**: so the earliest reading is the only one exactly when none of its links can move
  to a later chord with all the other links left in place.

* **`earliest_append`**: a phrase that has a reading of its own keeps its earliest reading whatever
  follows, so a repeated section is read the same way each time.

For IV–V–I with the pop rules, IV waits for V in the earliest reading and can wait for I instead
(`Progression.two_readings`).

Ours: the statements and the proofs. Grammars of harmony give many trees for one progression: M.
Granroth-Wilding and M. Steedman, "A robust parser-interpreter for jazz chord sequences", *J. New
Music Research* 43(4) (2014) 355–374. Repeats inside such trees: Z. Ren, Y. Rammos, M. Rohrmeier,
"Formal modeling of structural repetition using tree compression", *Proc. ISMIR* (2024), p. 53.
-/

@[expose] public section

namespace Pile

variable {α : Type} (waits : α → α → Bool)

/-- The chords that a chord put in front of `w` can be linked to without crossing the links `p`,
each with its number from the end: the first chord of `w`, the chord it waits for, and so on. -/
def spine : List α → List ℕ → List (ℕ × α)
  | [h], [] => [(0, h)]
  | y :: w, q :: p => (w.length, y) :: (spine w p).filter (·.1 ≤ q)
  | _, _ => []

/-- `p` is a reading of `w`: each chord but the last is linked to a chord of the spine after it that
may settle it. -/
def IsReading : List α → List ℕ → Prop
  | [_], [] => True
  | y :: w, q :: p => IsReading w p ∧ ∃ x, (q, x) ∈ spine w p ∧ waits y x = true
  | _, _ => False

/-- The reading that links each chord to the first chord of the spine that may settle it (`0` stands
for a link that cannot be made). -/
def earliest : List α → List ℕ
  | [] => []
  | [_] => []
  | y :: z :: w =>
    (((spine (z :: w) (earliest (z :: w))).find? fun c => waits y c.2).elim 0 Prod.fst) ::
      earliest (z :: w)

/-- `Sooner waits w p p'`: two readings of `w` that differ by one link, which goes to an earlier
chord in `p'` (a greater number from the end). -/
def Sooner (w : List α) (p p' : List ℕ) : Prop :=
  IsReading waits w p ∧ IsReading waits w p' ∧
    ∃ a q q' b, p = a ++ q :: b ∧ p' = a ++ q' :: b ∧ q < q'

variable {waits}

theorem spine_lt : ∀ {w : List α} {p : List ℕ} {c : ℕ × α}, c ∈ spine w p → c.1 < w.length
  | [h], [], c, hc => by simp_all [spine]
  | y :: w, q :: p, c, hc => by
    simp only [spine, List.mem_cons, List.mem_filter] at hc
    rcases hc with rfl | ⟨hc, -⟩
    · simp
    · have := spine_lt hc
      simp only [List.length_cons]
      omega
  | [], [], _, hc => by simp [spine] at hc
  | [], _ :: _, _, hc => by simp [spine] at hc
  | _ :: _ :: _, [], _, hc => by simp [spine] at hc

/-- The spine goes from the first chord to the last. -/
theorem pairwise_spine : ∀ (w : List α) (p : List ℕ), (spine w p).Pairwise fun c d => d.1 < c.1
  | [h], [] => by simp [spine]
  | y :: w, q :: p => by
    simp only [spine, List.pairwise_cons]
    exact ⟨fun c hc => spine_lt (List.mem_filter.1 hc).1, (pairwise_spine w p).filter _⟩
  | [], [] => by simp [spine]
  | [], _ :: _ => by simp [spine]
  | _ :: _ :: _, [] => by simp [spine]

/-- A link to an earlier chord leaves more chords on the spine. -/
theorem spine_cons_subset {y : α} {w : List α} {p p' : List ℕ} {q q' : ℕ}
    (h : spine w p ⊆ spine w p') (hq : q ≤ q') :
    spine (y :: w) (q :: p) ⊆ spine (y :: w) (q' :: p') := by
  intro c hc
  simp only [spine, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hc ⊢
  rcases hc with hc | ⟨hc, hl⟩
  · exact .inl hc
  · exact .inr ⟨h hc, hl.trans hq⟩

theorem IsReading.exists_cons {y z : α} {w : List α} {p : List ℕ}
    (h : IsReading waits (y :: z :: w) p) : ∃ q p', p = q :: p' ∧ IsReading waits (z :: w) p' ∧
      ∃ x, (q, x) ∈ spine (z :: w) p' ∧ waits y x = true := by
  rcases p with _ | ⟨q, p'⟩
  · exact h.elim
  · exact ⟨q, p', rfl, h⟩

theorem IsReading.eq_nil {y : α} {p : List ℕ} (h : IsReading waits [y] p) : p = [] := by
  rcases p with _ | ⟨q, p'⟩
  · rfl
  · exact h.1.elim

/-- The earliest reading is one, its spine holds every other spine, and its links are the
earliest. -/
theorem IsReading.main : ∀ {w : List α} {p : List ℕ}, IsReading waits w p →
    IsReading waits w (earliest waits w) ∧ spine w p ⊆ spine w (earliest waits w) ∧
      List.Forall₂ (· ≤ ·) p (earliest waits w)
  | [], p, h => by cases p <;> exact h.elim
  | [y], p, h => by
    obtain rfl := h.eq_nil
    exact ⟨trivial, List.Subset.refl _, .nil⟩
  | y :: z :: w, p, h => by
    obtain ⟨q, p', rfl, hp, x, hx, hyx⟩ := h.exists_cons
    obtain ⟨h1, h2, h3⟩ := hp.main
    have hs : ((spine (z :: w) (earliest waits (z :: w))).find? fun c => waits y c.2).isSome :=
      List.find?_isSome.2 ⟨_, h2 hx, hyx⟩
    obtain ⟨⟨g, x'⟩, hg⟩ := Option.isSome_iff_exists.1 hs
    have he : earliest waits (y :: z :: w) = g :: earliest waits (z :: w) := by
      simp [earliest, hg]
    have hle : q ≤ g := by
      obtain ⟨-, l, r, hlr, hl⟩ := List.find?_eq_some_iff_append.1 hg
      have hm := h2 hx
      have hpw := pairwise_spine (z :: w) (earliest waits (z :: w))
      rw [hlr] at hm hpw
      rcases List.mem_append.1 hm with hm | hm
      · have := hl _ hm
        simp [hyx] at this
      · rcases List.mem_cons.1 hm with hm | hm
        · exact (congrArg Prod.fst hm).le
        · exact ((List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 _ hm).le
    rw [he]
    exact ⟨⟨h1, x', List.mem_of_find?_eq_some hg, by simpa using List.find?_some hg⟩,
      spine_cons_subset h2 hle, .cons hle h3⟩

/-- If a progression has a reading, its earliest one is a reading. -/
theorem IsReading.earliest {w : List α} {p : List ℕ} (h : IsReading waits w p) :
    IsReading waits w (earliest waits w) := h.main.1

/-- In every reading, each chord waits for the same chord as in the earliest one, or for a later
one. -/
theorem IsReading.forall₂_le {w : List α} {p : List ℕ} (h : IsReading waits w p) :
    List.Forall₂ (· ≤ ·) p (Pile.earliest waits w) := h.main.2.2

/-- Moving one link to an earlier chord leaves more chords on the spine. -/
theorem Sooner.spine_subset : ∀ {w : List α} {p p' : List ℕ}, Sooner waits w p p' →
    spine w p ⊆ spine w p'
  | [], p, _, h => by cases p <;> exact h.1.elim
  | [y], _, _, ⟨h, h', _⟩ => by rw [h.eq_nil, h'.eq_nil]
  | y :: z :: w, p, p', ⟨h, h', a, q, q', b, e, e', hq⟩ => by
    rcases a with _ | ⟨r, a⟩
    · subst e e'
      exact spine_cons_subset (List.Subset.refl _) hq.le
    · subst e e'
      exact spine_cons_subset (Sooner.spine_subset ⟨h.1, h'.1, a, q, q', b, rfl, rfl, hq⟩) le_rfl

/-- **One link at a time.** Every reading goes to the earliest one by moving one link at a time to
an earlier chord, through readings only. -/
theorem reflTransGen_sooner : ∀ {w : List α} {p : List ℕ}, IsReading waits w p →
    Relation.ReflTransGen (Sooner waits w) p (earliest waits w)
  | [], p, h => by cases p <;> exact h.elim
  | [y], p, h => by rw [h.eq_nil]; exact .refl
  | y :: z :: w, p, h => by
    have hm := h.main
    obtain ⟨q, p', rfl, hp, x, hx, hyx⟩ := h.exists_cons
    have key : ∀ {r}, Relation.ReflTransGen (Sooner waits (z :: w)) p' r →
        (q, x) ∈ spine (z :: w) r ∧
          Relation.ReflTransGen (Sooner waits (y :: z :: w)) (q :: p') (q :: r) := by
      intro r hr
      induction hr with
      | refl => exact ⟨hx, .refl⟩
      | tail _ hs ih =>
        have hx' := hs.spine_subset ih.1
        obtain ⟨h1, h2, a, s, s', b, e, e', hlt⟩ := hs
        exact ⟨hx', ih.2.tail ⟨⟨h1, x, ih.1, hyx⟩, ⟨h2, x, hx', hyx⟩, q :: a, s, s', b,
          by rw [e]; rfl, by rw [e']; rfl, hlt⟩⟩
    obtain ⟨hx', hpath⟩ := key (reflTransGen_sooner hp)
    have hle := hm.2.2
    have h1 := hm.1
    rw [Pile.earliest] at hle h1 ⊢
    rcases (List.forall₂_cons.1 hle).1.eq_or_lt with he | hlt
    · rw [← he]
      exact hpath
    · exact hpath.tail ⟨⟨hp.earliest, x, hx', hyx⟩, h1, [], _, _, _, rfl, rfl, hlt⟩

/-- **When there is only one reading.** The earliest reading is the only one exactly when none of
its links can move to a later chord with all the other links left in place. -/
theorem unique_iff {w : List α} : (∀ p, IsReading waits w p → p = earliest waits w) ↔
    ¬ ∃ p, Sooner waits w p (earliest waits w) := by
  constructor
  · rintro h ⟨p, hp, -, a, q, q', b, e, e', hlt⟩
    have h1 := h p hp
    rw [e', e] at h1
    have := List.append_cancel_left h1
    simp only [List.cons.injEq, and_true] at this
    omega
  · intro h p hp
    rcases Relation.ReflTransGen.cases_tail (reflTransGen_sooner hp) with he | ⟨r, -, hr⟩
    · exact he.symm
    · exact absurd ⟨r, hr⟩ h

/-! ### Readings and derivations -/

variable (waits) in
/-- `Hang waits l w`: `w` is cut into stretches, one for each chord of `l` and derived from it, and
each chord of `l` may wait for the next one. -/
inductive Hang : List α → List α → Prop
  | last {h : α} {u : List α} : Derives waits h u → Hang [h] u
  | cons {x x' : α} {l u w : List α} :
      Derives waits x u → waits x x' = true → Hang (x' :: l) w → Hang (x :: x' :: l) (u ++ w)

theorem Hang.tail {x x' : α} {l w : List α} (h : Hang waits (x :: x' :: l) w) :
    Hang waits (x' :: l) w := by
  cases h with
  | cons du hx h =>
    cases h with
    | last dv => exact .last (.prepare hx du dv)
    | cons dv hx' h => rw [← List.append_assoc]; exact .cons (.prepare hx du dv) hx' h

theorem Hang.drop {l₁ l₂ w : List α} {x : α} (h : Hang waits (l₁ ++ x :: l₂) w) :
    Hang waits (x :: l₂) w := by
  induction l₁ with
  | nil => exact h
  | cons a l₁ ih =>
    rcases l₁ with _ | ⟨b, l₁⟩
    · exact h.tail
    · exact ih h.tail

theorem Hang.exists_derives : ∀ {l w : List α}, Hang waits l w → ∃ h, Derives waits h w
  | [], _, h => by cases h
  | [x], _, h => by
    cases h with
    | last d => exact ⟨x, d⟩
  | _ :: _ :: _, _, h => h.tail.exists_derives

/-- The part of the spine from a link on. -/
theorem exists_spine_eq {w : List α} {p : List ℕ} {q : ℕ} {x : α} (h : (q, x) ∈ spine w p) :
    ∃ l₁ l₂, spine w p = l₁ ++ (q, x) :: l₂ ∧ (spine w p).filter (·.1 ≤ q) = (q, x) :: l₂ := by
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem h
  refine ⟨l₁, l₂, e, ?_⟩
  have hp := pairwise_spine w p
  rw [e, List.pairwise_append, List.pairwise_cons] at hp
  rw [e, List.filter_append, List.filter_cons_of_pos (by simp),
    List.filter_eq_nil_iff.2 fun c hc => by simpa using hp.2.2 c hc _ List.mem_cons_self,
    List.filter_eq_self.2 fun c hc => by simpa using (hp.2.1.1 c hc).le, List.nil_append]

theorem IsReading.hang : ∀ {w : List α} {p : List ℕ}, IsReading waits w p →
    Hang waits ((spine w p).map Prod.snd) w
  | [], p, h => by cases p <;> exact h.elim
  | [y], p, h => by rw [h.eq_nil]; exact .last (.single y)
  | y :: z :: w, p, h => by
    obtain ⟨q, p', rfl, hp, x, hx, hyx⟩ := h.exists_cons
    obtain ⟨l₁, l₂, e, ef⟩ := exists_spine_eq hx
    have hh := hp.hang
    rw [e, List.map_append, List.map_cons] at hh
    rw [spine, ef, List.map_cons, List.map_cons]
    exact .cons (u := [y]) (.single y) hyx hh.drop

/-! ### Readings of a phrase followed by another -/

/-- The spine of a phrase that ends on `t` followed by `v`: the spine of the phrase, then that of
what follows. -/
theorem spine_append (t : α) {v : List α} (hv : v ≠ []) (r : ℕ) (q : List ℕ) :
    ∀ (a : List α) (p : List ℕ), IsReading waits (a ++ [t]) p →
      spine (a ++ t :: v) (p.map (· + v.length) ++ r :: q) =
        (spine (a ++ [t]) p).map (fun c => (c.1 + v.length, c.2)) ++ (spine v q).filter (·.1 ≤ r)
  | [], p, h => by
    rw [IsReading.eq_nil h]
    simp [spine]
  | y :: a, p, h => by
    obtain ⟨s, p', rfl, hp⟩ : ∃ s p', p = s :: p' ∧ IsReading waits (a ++ [t]) p' := by
      rcases a with _ | ⟨z, a⟩ <;> obtain ⟨s, p', e, hp, -⟩ := IsReading.exists_cons h <;>
        exact ⟨s, p', e, hp⟩
    have e1 : ((spine v q).filter (·.1 ≤ r)).filter (·.1 ≤ s + v.length) =
        (spine v q).filter (·.1 ≤ r) := List.filter_eq_self.2 fun c hc => by
      have := spine_lt (List.mem_filter.1 hc).1
      simp only [decide_eq_true_eq]
      omega
    simp only [List.cons_append, List.map_cons, spine, spine_append t hv r q a p' hp,
      List.filter_append, e1, List.filter_map, List.length_append, List.length_cons,
      List.length_nil]
    refine List.cons_eq_cons.2 ⟨Prod.ext (by simp only; omega) rfl, ?_⟩
    refine congrArg (· ++ _) (congrArg (List.map _) (List.filter_congr fun c _ => ?_))
    simp

theorem isReading_cons {y : α} {w : List α} (hw : w ≠ []) {q : ℕ} {p : List ℕ} :
    IsReading waits (y :: w) (q :: p) ↔
      IsReading waits w p ∧ ∃ x, (q, x) ∈ spine w p ∧ waits y x = true := by
  rcases w with _ | ⟨z, w⟩
  · exact absurd rfl hw
  · exact Iff.rfl

theorem isReading_append {t : α} {v : List α} (hv : v ≠ []) {r : ℕ} {q : List ℕ}
    (hq : IsReading waits (t :: v) (r :: q)) :
    ∀ {a : List α} {p : List ℕ}, IsReading waits (a ++ [t]) p →
      IsReading waits (a ++ t :: v) (p.map (· + v.length) ++ r :: q)
  | [], p, h => by
    rw [IsReading.eq_nil h]
    exact hq
  | y :: a, p, h => by
    obtain ⟨s, p', rfl, hp, x, hx, hyx⟩ : ∃ s p', p = s :: p' ∧ IsReading waits (a ++ [t]) p' ∧
        ∃ x, (s, x) ∈ spine (a ++ [t]) p' ∧ waits y x = true := by
      rcases a with _ | ⟨z, a⟩ <;> exact IsReading.exists_cons h
    have hc : IsReading waits (a ++ t :: v) (p'.map (· + v.length) ++ r :: q) ∧
        ∃ x, (s + v.length, x) ∈ spine (a ++ t :: v) (p'.map (· + v.length) ++ r :: q) ∧
          waits y x = true := by
      refine ⟨isReading_append hv hq hp, x, ?_, hyx⟩
      rw [spine_append t hv r q a p' hp]
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, hx, rfl⟩)
    exact (isReading_cons (by simp)).2 hc

/-- The last chord is on every spine. -/
theorem IsReading.last_mem_spine {h : α} : ∀ {a : List α} {p : List ℕ},
    IsReading waits (a ++ [h]) p → (0, h) ∈ spine (a ++ [h]) p
  | [], p, hp => by
    rw [IsReading.eq_nil hp]
    simp [spine]
  | y :: a, p, hp => by
    obtain ⟨s, p', rfl, hp'⟩ : ∃ s p', p = s :: p' ∧ IsReading waits (a ++ [h]) p' := by
      rcases a with _ | ⟨z, a⟩ <;> obtain ⟨s, p', e, hp, -⟩ := IsReading.exists_cons hp <;>
        exact ⟨s, p', e, hp⟩
    have hf : (0, h) ∈ (spine (a ++ [h]) p').filter (·.1 ≤ s) :=
      List.mem_filter.2 ⟨hp'.last_mem_spine, decide_eq_true (Nat.zero_le s)⟩
    simp only [List.cons_append, spine]
    exact List.mem_cons_of_mem _ hf

theorem Derives.exists_isReading {h : α} {w : List α} (d : Derives waits h w) :
    ∃ a p, w = a ++ [h] ∧ IsReading waits w p := by
  induction d with
  | single h => exact ⟨[], [], rfl, trivial⟩
  | @prepare y h u v hyh _ _ ihu ihv =>
    obtain ⟨a, p, rfl, hp⟩ := ihu
    obtain ⟨b, q, rfl, hq⟩ := ihv
    refine ⟨a ++ y :: b, p.map (· + (b ++ [h]).length) ++ 0 :: q, by simp, ?_⟩
    rw [List.append_assoc]
    exact isReading_append (by simp)
      ((isReading_cons (by simp)).2 ⟨hq, h, hq.last_mem_spine, hyh⟩) hp

/-- A progression has a reading exactly when the head-final grammar derives it. -/
theorem exists_isReading_iff {w : List α} :
    (∃ p, IsReading waits w p) ↔ ∃ h, Derives waits h w :=
  ⟨fun ⟨_, hp⟩ => hp.hang.exists_derives, fun ⟨_, d⟩ =>
    let ⟨_, p, _, hp⟩ := d.exists_isReading
    ⟨p, hp⟩⟩

theorem earliest_cons {y : α} {w : List α} (hw : w ≠ []) : earliest waits (y :: w) =
    (((spine w (earliest waits w)).find? fun c => waits y c.2).elim 0 Prod.fst) ::
      earliest waits w := by
  rcases w with _ | ⟨z, w⟩
  · exact absurd rfl hw
  · rfl

/-- **Repeats.** When a phrase that ends on `t` has a reading of its own, the earliest reading keeps
it whatever follows: inside the phrase, the links are those of its own earliest reading. So a
section played again is read again in the same way, and a song made of such sections is read section
by section. -/
theorem earliest_append {t : α} {v : List α} (hv : v ≠ []) : ∀ {a : List α} {p : List ℕ},
    IsReading waits (a ++ [t]) p → earliest waits (a ++ t :: v) =
      (earliest waits (a ++ [t])).map (· + v.length) ++ earliest waits (t :: v)
  | [], _, _ => by simp [earliest]
  | y :: a, p, h => by
    obtain ⟨s, p', rfl, hp, x, hx, hyx⟩ : ∃ s p', p = s :: p' ∧ IsReading waits (a ++ [t]) p' ∧
        ∃ x, (s, x) ∈ spine (a ++ [t]) p' ∧ waits y x = true := by
      rcases a with _ | ⟨z, a⟩ <;> exact IsReading.exists_cons h
    have hs : ((spine (a ++ [t]) (earliest waits (a ++ [t]))).find? fun c => waits y c.2).isSome :=
      List.find?_isSome.2 ⟨_, hp.main.2.1 hx, hyx⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hs
    rw [List.cons_append, List.cons_append, earliest_cons (by simp), earliest_cons (by simp),
      earliest_append hv hp, earliest_cons hv, spine_append t hv _ _ a _ hp.earliest,
      List.find?_append, List.find?_map]
    have hg' : List.find? ((fun c : ℕ × α => waits y c.2) ∘ fun c => (c.1 + v.length, c.2))
        (spine (a ++ [t]) (earliest waits (a ++ [t]))) = some g := hg
    rw [hg', hg]
    simp

end Pile

namespace Progression

/-- IV–V–I has two readings: IV waits for V, or for I with the pop rules. -/
theorem two_readings : Pile.earliest (waits true cMajor) [F, G, C] = [1, 0] ∧
    Pile.Sooner (waits true cMajor) [F, G, C] [0, 0] [1, 0] :=
  ⟨by decide +kernel, ⟨⟨trivial, C, by decide +kernel, by decide +kernel⟩, C, by decide +kernel,
    by decide +kernel⟩, ⟨⟨trivial, C, by decide +kernel, by decide +kernel⟩, G, by decide +kernel,
    by decide +kernel⟩, [], 0, 1, [0], rfl, rfl, by decide⟩

end Progression
