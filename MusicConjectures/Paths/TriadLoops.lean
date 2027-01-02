module

public import MusicConjectures.Paths.ChordLoops
public import Mathlib.Data.ZMod.Units

/-!
# A triad and its mirror: when one line of notes spells them all

A triad with the intervals `a`, `b`, `c` round the octave (`a + b + c = 0` on a note clock of `n`
notes; 4, 3 and 5 for a major triad) has a mirror with the same intervals in the other order (the
minor triad). Is there a closed line of notes that spells both in all keys, each chord once, three
neighbouring notes at a time (`ChordLoops.Spells`)?

* **`exists_spells_iff`**: for three different intervals, there is one exactly when one of the three
  is a unit of `ZMod n`, that is when it has no factor in common with `n`.
* `exists_spells_major_minor`: on 12 notes the fifth does it, and the line is the chain of thirds.
* `not_exists_spells_thirty`: on 30 notes the intervals 2, 3 and 25 give no line.

After two chords the line has no choice. Two neighbouring chords share two notes, and if three steps
in a row were the three intervals, the third step would lead back to the first note and read the
same chord twice. So the steps are two intervals in turn, and the line meets the first kind only at the
multiples of their sum. When one interval is half the octave (the tritone), up and down are the same
for it and the line has a choice; then it is enough that the line can reach every note
(`isUnit_of_half`).

A triad with two equal intervals is its own mirror, and is not treated here.

Ours: the statement and the proof.
-/

@[expose] public section

namespace ChordLoops

variable {n : ℕ}

/-- Three different intervals round the octave. -/
structure Scalene (a b c : ZMod n) : Prop where
  sum : a + b + c = 0
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  c_ne : c ≠ 0

/-- The triad with the steps `a`, `b` from its first note. -/
def triad (a b : ZMod n) : Finset (ZMod n) := {0, a, a + b}

/-- The triad `a`, `b` and its mirror, in all keys. -/
def triadAndMirror (a b : ZMod n) : Set (Finset (ZMod n)) :=
  {t | ∃ r, t = up r (triad a b) ∨ t = up r (triad b a)}

theorem Scalene.neg {a b c : ZMod n} (h : Scalene a b c) : Scalene (-a) (-b) (-c) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> grind

theorem Scalene.rotate {a b c : ZMod n} (h : Scalene a b c) : Scalene b c a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> grind

theorem Scalene.swap {a b c : ZMod n} (h : Scalene a b c) : Scalene b a c := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> grind

theorem mem_up_triad {r a b t : ZMod n} :
    t ∈ up r (triad a b) ↔ t = r ∨ t = a + r ∨ t = a + b + r := by
  simp [up, triad, eq_comm]

/-- A triad with three different intervals is fixed by no transposition. -/
theorem Scalene.up_triad {a b c : ZMod n} (h : Scalene a b c) {r : ZMod n}
    (hr : up r (triad a b) = triad a b) : r = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : r ∈ up 0 (triad a b) := by rw [up_zero, ← hr]; simp [mem_up_triad]
  have e2 : a + r ∈ up 0 (triad a b) := by rw [up_zero, ← hr]; simp [mem_up_triad]
  have e3 : a + b + r ∈ up 0 (triad a b) := by rw [up_zero, ← hr]; simp [mem_up_triad]
  rw [mem_up_triad] at e1 e2 e3
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;>
    rcases e3 with e3 | e3 | e3 <;> grind

/-- Only one interval is half the octave. -/
theorem eq_of_two_mul_eq_zero [NeZero n] {a b : ZMod n} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha2 : 2 * a = 0) (hb2 : 2 * b = 0) : a = b := by
  have key : ∀ t : ZMod n, t ≠ 0 → 2 * t = 0 → 2 * t.val = n := by
    intro t ht h2
    have hd : n ∣ 2 * t.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rwa [ZMod.natCast_zmod_val]
    have hlt := ZMod.val_lt t
    have hpos : t.val ≠ 0 := fun h => ht ((ZMod.val_eq_zero t).1 h)
    obtain ⟨q, hq⟩ := hd
    have : q = 1 := by
      rcases q with _ | _ | q
      · omega
      · rfl
      · rw [Nat.mul_succ, Nat.mul_succ] at hq
        omega
    rw [hq, this, mul_one]
  have h1 := key a ha ha2
  have h2 := key b hb hb2
  exact ZMod.val_injective n (by omega)

/-- It is not a transposition of its mirror. -/
theorem Scalene.up_triad_ne [NeZero n] {a b c : ZMod n} (h : Scalene a b c) (r : ZMod n) :
    up r (triad a b) ≠ triad b a := by
  intro hr
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : r ∈ up 0 (triad b a) := by rw [up_zero, ← hr]; simp [mem_up_triad]
  have e2 : a + r ∈ up 0 (triad b a) := by rw [up_zero, ← hr]; simp [mem_up_triad]
  have e3 : a + b + r ∈ up 0 (triad b a) := by rw [up_zero, ← hr]; simp [mem_up_triad]
  rw [mem_up_triad] at e1 e2 e3
  have h7 := eq_of_two_mul_eq_zero h4 h5
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;>
    rcases e3 with e3 | e3 | e3 <;> grind

theorem triad_rotate {a b c : ZMod n} (h : a + b + c = 0) : up a (triad b c) = triad a b := by
  ext t
  rw [mem_up_triad, ← up_zero (triad a b), mem_up_triad]
  grind

theorem triadAndMirror_rotate {a b c : ZMod n} (h : a + b + c = 0) :
    triadAndMirror a b = triadAndMirror b c := by
  have h1 := triad_rotate h
  have h2 : up c (triad b a) = triad c b := by
    ext t
    rw [mem_up_triad, ← up_zero (triad c b), mem_up_triad]
    grind
  ext t
  constructor
  · rintro ⟨r, rfl | rfl⟩
    · exact ⟨a + r, .inl (by rw [← h1, up_up])⟩
    · exact ⟨r - c, .inr (by rw [← h2, up_up]; congr 1; ring)⟩
  · rintro ⟨r, rfl | rfl⟩
    · exact ⟨r - a, .inl (by rw [← h1, up_up]; congr 1; ring)⟩
    · exact ⟨c + r, .inr (by rw [← h2, up_up])⟩

/-- The chord read at a place, from the note there and the two steps after it. -/
theorem window_three (x : ℕ → ZMod n) (i : ℕ) :
    window x 3 i = up (x i) (triad (x (i + 1) - x i) (x (i + 2) - x (i + 1))) := by
  ext t
  rw [mem_up_triad]
  simp only [window, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  · rintro (h | h | h)
    · exact ⟨0, by omega, by simp [h]⟩
    · exact ⟨1, by omega, by rw [h]; ring⟩
    · exact ⟨2, by omega, by rw [h]; ring⟩

/-- If the sum of two of the intervals is a unit, going up by the two in turn is a loop. -/
theorem Scalene.exists_spells [NeZero n] {a b c : ZMod n} (h : Scalene a b c) (hc : IsUnit c) :
    ∃ x N, Spells x 3 N (triadAndMirror a b) := by
  have hab : a + b = -c := by linear_combination h.sum
  have hx : ∀ i, slide [0, a] (a + b) (i + 2) = slide [0, a] (a + b) i + (a + b) :=
    slide_add_length (l := [0, a]) (by simp) (a + b)
  have w0 : window (slide [0, a] (a + b)) 3 0 = triad a b := by
    rw [window_three]; simp [slide]
  have w1 : window (slide [0, a] (a + b)) 3 1 = up a (triad b a) := by
    rw [window_three]; simp [slide]
  refine ⟨slide [0, a] (a + b), 2 * n, ?_⟩
  have hs := spells_of_slide (k := 3) (by omega) (hab ▸ hc.neg) hx ?_
  · convert hs using 1
    ext t
    constructor
    · rintro ⟨r, rfl | rfl⟩
      · exact ⟨0, by omega, r, by rw [w0]⟩
      · exact ⟨1, by omega, r - a, by rw [w1, up_up]; congr 1; ring⟩
    · rintro ⟨j, hj, r, rfl⟩
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨r, .inl (by rw [w0])⟩
      · exact ⟨a + r, .inr (by rw [w1, up_up])⟩
  · intro i hi j hj r hr
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rw [w0] at hr
      exact ⟨rfl, h.up_triad hr.symm⟩
    · rw [w0, w1, up_up] at hr
      exact absurd hr.symm (h.swap.up_triad_ne _)
    · rw [w0, w1] at hr
      refine absurd ?_ (h.up_triad_ne (r - a))
      apply up_injective a
      rw [up_up, sub_add_cancel, hr]
    · rw [w1, up_up] at hr
      refine ⟨rfl, h.swap.up_triad (up_injective a ?_)⟩
      rw [up_up, add_comm r a, ← hr]

/-- The two steps inside a chord of the family: two different intervals, both up or both down. -/
theorem Scalene.steps {a b c : ZMod n} (h : Scalene a b c) (ha2 : 2 * a ≠ 0) (hb2 : 2 * b ≠ 0)
    (hc2 : 2 * c ≠ 0) {y s t : ZMod n} (hw : up y (triad s t) ∈ triadAndMirror a b) :
    s ≠ t ∧ ((s = a ∨ s = b ∨ s = c) ∧ (t = a ∨ t = b ∨ t = c) ∨
      (-s = a ∨ -s = b ∨ -s = c) ∧ (-t = a ∨ -t = b ∨ -t = c)) := by
  obtain ⟨r, hr⟩ := hw
  have key : ∀ a b c : ZMod n, Scalene a b c → 2 * a ≠ 0 → 2 * b ≠ 0 → 2 * c ≠ 0 →
      up y (triad s t) = up r (triad a b) →
      s ≠ t ∧ ((s = a ∨ s = b ∨ s = c) ∧ (t = a ∨ t = b ∨ t = c) ∨
        (-s = a ∨ -s = b ∨ -s = c) ∧ (-t = a ∨ -t = b ∨ -t = c)) := by
    intro a b c h ha2 hb2 hc2 hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    have e1 : y ∈ up r (triad a b) := by rw [← hr]; simp [mem_up_triad]
    have e2 : s + y ∈ up r (triad a b) := by rw [← hr]; simp [mem_up_triad]
    have e3 : s + t + y ∈ up r (triad a b) := by rw [← hr]; simp [mem_up_triad]
    have f1 : r ∈ up y (triad s t) := by rw [hr]; simp [mem_up_triad]
    have f2 : a + r ∈ up y (triad s t) := by rw [hr]; simp [mem_up_triad]
    have f3 : a + b + r ∈ up y (triad s t) := by rw [hr]; simp [mem_up_triad]
    rw [mem_up_triad] at e1 e2 e3 f1 f2 f3
    rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;>
      rcases e3 with e3 | e3 | e3 <;> grind
  rcases hr with hr | hr
  · exact key a b c h ha2 hb2 hc2 hr
  · have := key b a c h.swap hb2 ha2 hc2 hr
    tauto

/-- A line that spells the family goes from any note to any other by the intervals. -/
theorem Spells.exists_int_combination {a b : ZMod n} {x : ℕ → ZMod n} {N : ℕ}
    (hs : Spells x 3 N (triadAndMirror a b)) : ∃ p q : ℤ, (p : ZMod n) * a + q * b = 1 := by
  have hN : 0 < N := by
    obtain ⟨i, hi, -⟩ := hs.bijOn.surjOn (show triad a b ∈ triadAndMirror a b from
      ⟨0, .inl (by simp)⟩)
    exact lt_of_le_of_lt (Nat.zero_le i) hi
  set H := AddSubgroup.closure {a, b}
  have ha : a ∈ H := AddSubgroup.subset_closure (by simp)
  have hb : b ∈ H := AddSubgroup.subset_closure (by simp)
  have hchord : ∀ S ∈ triadAndMirror a b, ∀ u ∈ S, ∀ v ∈ S, u - v ∈ H := by
    have h0 : ∀ r, ∀ S, S = up r (triad a b) ∨ S = up r (triad b a) → ∀ u ∈ S, u - r ∈ H := by
      rintro r S (rfl | rfl) u hu <;> rw [mem_up_triad] at hu <;> rcases hu with rfl | rfl | rfl
      · simp
      · simpa using ha
      · simpa using H.add_mem ha hb
      · simp
      · simpa using hb
      · simpa using H.add_mem hb ha
    rintro S ⟨r, hr⟩ u hu v hv
    simpa using H.sub_mem (h0 r S hr u hu) (h0 r S hr v hv)
  have hin : ∀ i j, j < 3 → x (i + j) ∈ window x 3 i := fun i j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
  have hx : ∀ i < N, x i - x 0 ∈ H := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h1 := hchord _ (hs.bijOn.mapsTo (show i < N by omega)) _ (hin i 1 (by omega)) _
        (hin i 0 (by omega))
      simpa using H.add_mem h1 (ih (by omega))
  have hmem : up 1 (window x 3 0) ∈ triadAndMirror a b := by
    obtain ⟨r, hr | hr⟩ := hs.bijOn.mapsTo (show 0 < N from hN)
    · exact ⟨r + 1, .inl (by rw [hr, up_up])⟩
    · exact ⟨r + 1, .inr (by rw [hr, up_up])⟩
  obtain ⟨i, hi, hi1⟩ := hs.bijOn.surjOn hmem
  have h1 : x 0 + 1 ∈ window x 3 i := hi1 ▸ Finset.mem_image_of_mem _ (hin 0 0 (by omega))
  have h2 := H.add_mem (hchord _ (hs.bijOn.mapsTo hi) _ h1 _ (hin i 0 (by omega))) (hx i hi)
  have h3 : (1 : ZMod n) ∈ H := by simpa using h2
  obtain ⟨p, q, hpq⟩ := AddSubgroup.mem_closure_pair.1 h3
  exact ⟨p, q, by simpa using hpq⟩

/-- Half the octave times any number is nothing or half the octave. -/
theorem mul_half [NeZero n] {c : ZMod n} (hc : 2 * c = 0) (t : ZMod n) : t * c = 0 ∨ t * c = c := by
  rw [← ZMod.natCast_zmod_val t]
  rcases Nat.even_or_odd' t.val with ⟨k, hk | hk⟩ <;> rw [hk] <;> push_cast
  · exact .inl (by linear_combination (k : ZMod n) * hc)
  · exact .inr (by linear_combination (k : ZMod n) * hc)

/-- When one interval is half the octave, one of the two others is a unit as soon as the three
reach every note. -/
theorem isUnit_of_half [NeZero n] {a b c : ZMod n} (h : a + b + c = 0) (hc : 2 * c = 0)
    {p q : ZMod n} (hpq : p * a + q * b = 1) : IsUnit a ∨ IsUnit b := by
  have hk : (p - q) * a = 1 + q * c := by linear_combination hpq - q * h
  rcases mul_half hc q with hq | hq
  · exact .inl (IsUnit.of_mul_eq_one (p - q) (by linear_combination hk + hq))
  rcases mul_half hc a with ha | ha
  · rcases mul_half hc c with hcc | hcc
    · exact .inl (IsUnit.of_mul_eq_one ((p - q) * (1 + c)) (by
        linear_combination (1 + c) * hk + (1 + c) * hq + hcc + hc))
    · have hb : b * c = c := by linear_combination c * h - ha - hcc - hc
      rcases mul_half hc (p - q) with he | he
      · exact .inr (IsUnit.of_mul_eq_one (-(p - q) + c) (by
          linear_combination hk + hq - (p - q) * h + he + hb + hc))
      · exact .inr (IsUnit.of_mul_eq_one (-(p - q)) (by
          linear_combination hk + hq - (p - q) * h + he + hc))
  · exact .inl (IsUnit.of_mul_eq_one (p - q + c) (by linear_combination hk + hq + ha + hc))

/-- **A triad and its mirror.** For three different intervals round the octave, a closed line of
notes spells the triad and its mirror in all keys, each once, exactly when one of the intervals is a
unit. -/
theorem exists_spells_iff [NeZero n] {a b c : ZMod n} (h : Scalene a b c) :
    (∃ x N, Spells x 3 N (triadAndMirror a b)) ↔ IsUnit a ∨ IsUnit b ∨ IsUnit c := by
  constructor
  · rintro ⟨x, N, hs⟩
    obtain ⟨p, q, hpq⟩ := hs.exists_int_combination
    by_cases hc2 : 2 * c = 0
    · exact (isUnit_of_half h.sum hc2 hpq).imp_right .inl
    by_cases ha2 : 2 * a = 0
    · have h1 : (q - p : ZMod n) * b + (-p) * c = 1 := by linear_combination hpq - p * h.sum
      exact .inr (isUnit_of_half h.rotate.sum ha2 h1)
    by_cases hb2 : 2 * b = 0
    · have h1 : (-q : ZMod n) * c + (p - q) * a = 1 := by linear_combination hpq - q * h.sum
      exact (isUnit_of_half h.rotate.rotate.sum hb2 h1).symm.imp_right .inr
    set s : ℕ → ZMod n := fun i => x (i + 1) - x i with hsdef
    have hw : ∀ i, window x 3 i = up (x i) (triad (s i) (s (i + 1))) := window_three x
    have hst : ∀ i < N, _ := fun i hi => h.steps ha2 hb2 hc2 (hw i ▸ hs.bijOn.mapsTo hi)
    have halt : ∀ i, i + 1 < N → s (i + 2) = s i := by
      intro i hi
      by_contra hne
      have h1 := hst i (by omega)
      have h2 := hst (i + 1) hi
      have hsum : s i + s (i + 1) + s (i + 2) = 0 := by
        obtain ⟨h0, h3, h4, h5, h6, h7, h8⟩ := h
        change s (i + 1) ≠ s (i + 2) ∧ ((s (i + 1) = a ∨ s (i + 1) = b ∨ s (i + 1) = c) ∧
          (s (i + 2) = a ∨ s (i + 2) = b ∨ s (i + 2) = c) ∨
          (-s (i + 1) = a ∨ -s (i + 1) = b ∨ -s (i + 1) = c) ∧
          (-s (i + 2) = a ∨ -s (i + 2) = b ∨ -s (i + 2) = c)) at h2
        generalize s i = p at *
        generalize s (i + 1) = q at *
        generalize s (i + 2) = r at *
        grind
      have hx3 : x (i + 3) = x i := by
        simp only [hsdef] at hsum
        linear_combination hsum
      have : window x 3 i = window x 3 (i + 1) := by
        ext t
        rw [hw, hw, mem_up_triad, mem_up_triad]
        simp only [hsdef, sub_add_cancel]
        have e : i + 1 + 1 + 1 = i + 3 := rfl
        rw [e, hx3]
        grind
      have := hs.bijOn.injOn (show i < N by omega) hi this
      omega
    have hN : 0 < N := by
      obtain ⟨i, hi, -⟩ := hs.bijOn.surjOn (show triad a b ∈ triadAndMirror a b from
        ⟨0, .inl (by simp)⟩)
      exact lt_of_le_of_lt (Nat.zero_le i) hi
    have hst0 := hst 0 hN
    -- the steps are two intervals in turn
    have hstep : ∀ q, (2 * q < N → s (2 * q) = s 0 ∧ s (2 * q + 1) = s 1 ∧
        x (2 * q) = x 0 + q * (s 0 + s 1)) := by
      intro q
      induction q with
      | zero => intro _; simp
      | succ q ih =>
        intro hq
        obtain ⟨i1, i2, i3⟩ := ih (by omega)
        refine ⟨(halt (2 * q) (by omega)).trans i1, (halt (2 * q + 1) (by omega)).trans i2, ?_⟩
        have e1 : x (2 * q + 1) - x (2 * q) = s 0 := i1
        have e2 : x (2 * q + 2) - x (2 * q + 1) = s 1 := i2
        change x (2 * q + 2) = _
        push_cast
        linear_combination e1 + e2 + i3
    -- the two intervals with the third one
    obtain ⟨d, hd, hdu⟩ : ∃ d, Scalene (s 0) (s 1) d ∧
        (IsUnit d → IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
      have g := h
      obtain ⟨h0, h3, h4, h5, h6, h7, h8⟩ := g
      change s 0 ≠ s 1 ∧ ((s 0 = a ∨ s 0 = b ∨ s 0 = c) ∧ (s 1 = a ∨ s 1 = b ∨ s 1 = c) ∨
        (-s 0 = a ∨ -s 0 = b ∨ -s 0 = c) ∧ (-s 1 = a ∨ -s 1 = b ∨ -s 1 = c)) at hst0
      refine ⟨-(s 0 + s 1), by constructor <;> grind, fun hu => ?_⟩
      have : -(s 0 + s 1) = a ∨ -(s 0 + s 1) = b ∨ -(s 0 + s 1) = c ∨
          -(-(s 0 + s 1)) = a ∨ -(-(s 0 + s 1)) = b ∨ -(-(s 0 + s 1)) = c := by grind
      rcases this with e | e | e | e | e | e
      · exact .inl (e ▸ hu)
      · exact .inr (.inl (e ▸ hu))
      · exact .inr (.inr (e ▸ hu))
      · exact .inl (e ▸ hu.neg)
      · exact .inr (.inl (e ▸ hu.neg))
      · exact .inr (.inr (e ▸ hu.neg))
    apply hdu
    -- the first chord moved up by one is read somewhere
    have hmem : up 1 (window x 3 0) ∈ triadAndMirror a b := by
      obtain ⟨r, hr | hr⟩ := hs.bijOn.mapsTo (show 0 < N from hN)
      · exact ⟨r + 1, .inl (by rw [hr, up_up])⟩
      · exact ⟨r + 1, .inr (by rw [hr, up_up])⟩
    obtain ⟨i, hi, hi1⟩ := hs.bijOn.surjOn hmem
    have hi' : i < N := hi
    obtain ⟨i1, i2, i3⟩ := hstep (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
    · have e : i = 2 * (i / 2) := by omega
      rw [e, hw, hw, i1, i2, i3, up_up] at hi1
      have hr := hd.up_triad (r := ((i / 2 : ℕ) : ZMod n) * (s 0 + s 1) - 1) (by
        apply up_injective (x 0 + 1)
        rw [up_up]
        convert hi1 using 2
        ring)
      refine IsUnit.of_mul_eq_one (-((i / 2 : ℕ) : ZMod n)) ?_
      linear_combination hr - ((i / 2 : ℕ) : ZMod n) * hd.sum
    · exfalso
      have e : i = 2 * (i / 2) + 1 := by omega
      have i4 : s (2 * (i / 2) + 2) = s 0 := (halt (2 * (i / 2)) (by omega)).trans i1
      rw [e, hw, hw, i2, up_up] at hi1
      change up _ (triad (s 1) (s (2 * (i / 2) + 2))) = _ at hi1
      rw [i4] at hi1
      refine hd.swap.up_triad_ne (x (2 * (i / 2) + 1) - (x 0 + 1)) ?_
      apply up_injective (x 0 + 1)
      rw [up_up, sub_add_cancel]
      exact hi1
  · rintro (ha | hb | hc)
    · rw [triadAndMirror_rotate h.sum]
      exact h.rotate.exists_spells ha
    · rw [triadAndMirror_rotate h.sum, triadAndMirror_rotate h.rotate.sum]
      exact h.rotate.rotate.exists_spells hb
    · exact h.exists_spells hc

/-- On 12 notes one line spells every major and every minor triad once. -/
theorem exists_spells_major_minor : ∃ x N, Spells (n := 12) x 3 N (triadAndMirror 4 3) :=
  (exists_spells_iff (c := 5) (by constructor <;> decide)).2 (.inr (.inr (by decide)))

/-- On 30 notes no line spells the triad of the intervals 2, 3, 25 and its mirror: each of them has
a factor in common with 30. -/
theorem not_exists_spells_thirty : ¬ ∃ x N, Spells (n := 30) x 3 N (triadAndMirror 2 3) := by
  rw [exists_spells_iff (c := 25) (by constructor <;> decide)]
  decide

end ChordLoops
