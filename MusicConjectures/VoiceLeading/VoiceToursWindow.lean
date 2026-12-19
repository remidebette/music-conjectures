module

public import MusicConjectures.VoiceLeading.VoiceToursEnns
public import MusicConjectures.VoiceLeading.VoiceToursLift

/-!
# Two more notes: one note of the note clock becomes three

The geometry of Enns's step from `m` notes to `m + 2` (T. C. Enns, *Discrete Math.* 122 (1993)
153–165, Lemmas 3 and 4 pp. 155–157): the top note `m - 1` of the small note clock is widened into
the three notes `m - 1`, `m`, `m + 1` of the big note clock, the *window*; every other note keeps its
number.

* **`emb r`** puts a note of the small note clock on the big one, the top note on window note `r`
  (`0`, `1` or `2`); **`cell x r`** is the chord `x` so placed. A chord without the top note has
  one place; a chord with it is *blown up* into three, a column of `TourLift`.
* **`cell_adj_cell`**, **`cell_adj_up`**, **`cell_exit`**: the moves of the big note clock between
  cells, the hypotheses of `TourLift.lift_cchain`. The voice on the top note leaves the window
  downwards from row `0` (to `m - 2`) or upwards from row `2` (to `0`, past `m + 1`): `side`.
* **`cell_inj`**, **`exists_fib`**: every chord of the big note clock with at most one note in
  the window is exactly one cell; **`co`**, the notes a chord leaves out, takes the others to
  chords with at most one window note (`oneWindow_co`).

The window counts in vals (`ZMod.val`), so that each fact is arithmetic on numbers below `m + 2`.
-/

@[expose] public section

namespace VoiceTours.Window

open Finset SimpleGraph

/-! ### Moves in numbers -/

/-- Two numbers below `n` a half step apart on the `n`-note clock. -/
def VAdj (n a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a + 1 = n ∧ b = 0) ∨ (b + 1 = n ∧ a = 0)

theorem VAdj.symm {n a b : ℕ} (h : VAdj n a b) : VAdj n b a := by
  unfold VAdj at *; omega

theorem eq_add_one_iff_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) {u v : ZMod n} :
    v = u + 1 ↔ u.val + 1 = v.val ∨ (u.val + 1 = n ∧ v.val = 0) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hu := u.val_lt
  have hv := v.val_lt
  rw [← (ZMod.val_injective n).eq_iff, ZMod.val_add, ZMod.val_one]
  rcases Nat.lt_or_ge (u.val + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : u.val + 1 = n := by omega
    rw [this, Nat.mod_self]; omega

theorem eq_sub_one_iff_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) {u v : ZMod n} :
    v = u - 1 ↔ v.val + 1 = u.val ∨ (v.val + 1 = n ∧ u.val = 0) := by
  rw [eq_sub_iff_add_eq, eq_comm, eq_add_one_iff_val hn]

/-- **A move, in numbers**: one note `u` of `s` goes to a neighbour `v` not in `s`. -/
theorem adj_iff {n k : ℕ} [NeZero n] (hn : 3 ≤ n) {s t : Chord n k} :
    (voiceGraph n k).Adj s t ↔
      ∃ u ∈ s.1, ∃ v, v ∉ s.1 ∧ VAdj n u.val v.val ∧ t.1 = insert v (s.1.erase u) := by
  rw [voiceGraph_adj_iff]
  constructor
  · rintro ⟨-, x, hx, ⟨hx1, ht⟩ | ⟨hx1, ht⟩⟩
    · refine ⟨x, hx, x + 1, hx1, ?_, ht⟩
      have := (eq_add_one_iff_val (by omega) (u := x) (v := x + 1)).1 rfl
      unfold VAdj; omega
    · refine ⟨x, hx, x - 1, hx1, ?_, ht⟩
      have := (eq_sub_one_iff_val (by omega) (u := x) (v := x - 1)).1 rfl
      unfold VAdj; omega
  · rintro ⟨u, hu, v, hv, huv, ht⟩
    refine ⟨fun h => hv ?_, u, hu, ?_⟩
    · rw [h, ht]; exact mem_insert_self _ _
    · have hu' := u.val_lt
      have hv' := v.val_lt
      unfold VAdj at huv
      by_cases h : u.val + 1 = v.val ∨ (u.val + 1 = n ∧ v.val = 0)
      · have := (eq_add_one_iff_val (by omega)).2 h
        subst this; exact Or.inl ⟨hv, ht⟩
      · have := (eq_sub_one_iff_val (u := u) (v := v) (by omega)).2 (by omega)
        subst this; exact Or.inr ⟨hv, ht⟩

theorem adj_of_move {n k : ℕ} [NeZero n] (hn : 3 ≤ n) {s t : Chord n k} {u v : ZMod n}
    (hu : u ∈ s.1) (hv : v ∉ s.1) (huv : VAdj n u.val v.val)
    (ht : t.1 = insert v (s.1.erase u)) : (voiceGraph n k).Adj s t :=
  (adj_iff hn).2 ⟨u, hu, v, hv, huv, ht⟩

/-! ### Chords and the notes they leave out -/

/-- **The notes a chord leaves out**, a chord of `n - K` notes. -/
def co {n K k' : ℕ} (c : Chord n K) (h : K + k' = n) [NeZero n] : Chord n k' :=
  ⟨univ \ c.1, by rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, c.2]; omega⟩

theorem co_injective {n K k' : ℕ} [NeZero n] (h : K + k' = n) :
    Function.Injective fun c : Chord n K => co c h := by
  intro c d hcd
  apply Subtype.ext
  have := congrArg Subtype.val hcd
  simp only [co] at this
  ext b
  have := congrArg (b ∈ ·) this
  simp only [mem_sdiff, mem_univ, true_and, eq_iff_iff] at this
  tauto

theorem co_adj {n K k' : ℕ} [NeZero n] (hn : 3 ≤ n) (h : K + k' = n) {c d : Chord n K}
    (hcd : (voiceGraph n K).Adj c d) : (voiceGraph n k').Adj (co c h) (co d h) := by
  obtain ⟨u, hu, v, hv, huv, hd⟩ := (adj_iff hn).1 hcd
  refine adj_of_move hn (u := v) (v := u) (by simp [co, hv]) (by simp [co, hu]) huv.symm ?_
  simp only [co, hd]
  ext b
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]
  by_cases hbu : b = u
  · subst hbu; have : b ≠ v := fun h' => hv (h' ▸ hu)
    simp [this]
  · by_cases hbv : b = v
    · subst hbv; simp [hbu]
    · simp [hbu, hbv]

theorem co_co {n K k' : ℕ} [NeZero n] (h : K + k' = n) (h' : k' + K = n) (c : Chord n K) :
    co (co c h) h' = c := by
  apply Subtype.ext; simp [co]

/-! ### The window -/

variable {m : ℕ}

/-- The top note `m - 1` of the small note clock, the one widened into the window. -/
def top (m : ℕ) : ZMod m := ((m - 1 : ℕ) : ZMod m)

/-- The note `m - 2`, below the top one. -/
def low (m : ℕ) : ZMod m := ((m - 2 : ℕ) : ZMod m)

variable [NeZero m]

theorem pos_m : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)

theorem val_top : (top m).val = m - 1 :=
  ZMod.val_cast_of_lt (by have := pos_m (m := m); omega)

theorem val_low : (low m).val = m - 2 :=
  ZMod.val_cast_of_lt (by have := pos_m (m := m); omega)

theorem val_eq_iff {n : ℕ} [NeZero n] {a b : ZMod n} : a = b ↔ a.val = b.val :=
  (ZMod.val_injective n).eq_iff.symm

/-- The number of a note placed on the big note clock, the top one on window note `r`. -/
def embV (r : Fin 3) (a : ZMod m) : ℕ := if a.val = m - 1 then m - 1 + r.val else a.val

/-- **A note placed on the big note clock**, the top note on window note `r`. -/
def emb (r : Fin 3) (a : ZMod m) : ZMod (m + 2) := (embV r a : ZMod (m + 2))

/-- **Back to the small note clock**: the window to the top note, every other note to itself. -/
def proj (b : ZMod (m + 2)) : ZMod m := ((min b.val (m - 1) : ℕ) : ZMod m)

theorem embV_lt (r : Fin 3) (a : ZMod m) : embV r a < m + 2 := by
  have := a.val_lt; have := r.isLt; unfold embV; split_ifs <;> omega

theorem val_emb (r : Fin 3) (a : ZMod m) : (emb r a).val = embV r a :=
  ZMod.val_cast_of_lt (embV_lt r a)

theorem val_proj (b : ZMod (m + 2)) : (proj b).val = min b.val (m - 1) :=
  ZMod.val_cast_of_lt (by have := pos_m (m := m); omega)

theorem proj_emb (r : Fin 3) (a : ZMod m) : proj (emb r a) = a := by
  rw [val_eq_iff, val_proj, val_emb]
  have := a.val_lt
  unfold embV; split_ifs <;> omega

theorem emb_injective (r : Fin 3) : Function.Injective (emb (m := m) r) :=
  Function.LeftInverse.injective (proj_emb r)

/-- **Which notes of the big note clock are in a placed chord**: those whose note on the small
note clock is in it, a window note only on row `r`. -/
theorem mem_image_emb {x : Finset (ZMod m)} {r : Fin 3} {b : ZMod (m + 2)} :
    b ∈ x.image (emb r) ↔ proj b ∈ x ∧ (m - 1 ≤ b.val → b.val = m - 1 + r.val) := by
  constructor
  · rintro hb
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    refine ⟨by rwa [proj_emb], fun h => ?_⟩
    have := a.val_lt
    rw [val_emb] at h ⊢; unfold embV at h ⊢; split_ifs at h ⊢ <;> omega
  · rintro ⟨hb, hw⟩
    refine mem_image.2 ⟨proj b, hb, ?_⟩
    rw [val_eq_iff, val_emb]
    unfold embV
    rw [val_proj]
    have := b.val_lt
    split_ifs with h <;> omega

theorem emb_of_ne_top {a : ZMod m} (ha : a ≠ top m) (r s : Fin 3) : emb r a = emb s a := by
  rw [val_eq_iff, val_emb, val_emb]
  rw [Ne, val_eq_iff, val_top] at ha
  unfold embV; simp [ha]

theorem val_emb_top (r : Fin 3) : (emb r (top m)).val = m - 1 + r.val := by
  rw [val_emb]; unfold embV; simp [val_top]

theorem val_emb_of_ne_top {a : ZMod m} (ha : a ≠ top m) (r : Fin 3) :
    (emb r a).val = a.val ∧ a.val + 2 ≤ m := by
  rw [Ne, val_eq_iff, val_top] at ha
  have := a.val_lt
  refine ⟨?_, by omega⟩
  rw [val_emb]; unfold embV; simp [ha]

/-! ### Cells -/

variable {k : ℕ}

/-- **The chord `x` placed on the big note clock**, its top note (if any) on window note `r`. -/
def cell (x : Chord m k) (r : Fin 3) : Chord (m + 2) k :=
  ⟨x.1.image (emb r), by rw [card_image_of_injective _ (emb_injective r), x.2]⟩

/-- A chord is **blown up** when it holds the top note. -/
def blown (x : Chord m k) : Bool := decide (top m ∈ x.1)

/-- **Where the top voice leaves the window**: row `0` when it goes down to `m - 2`, row `2` when
it goes up to `0`. -/
def side (x y : Chord m k) : Fin 3 := if low m ∈ y.1 ∧ low m ∉ x.1 then 0 else 2

omit [NeZero m] in
theorem side_ne_one (x y : Chord m k) : side x y ≠ 1 := by
  unfold side; split_ifs <;> decide

/-- **A move carries over to every row**: the image of a move by `emb r`. -/
theorem cell_move {x y : Chord m k} {u v : ZMod m} (hy : y.1 = insert v (x.1.erase u))
    (r : Fin 3) : (cell y r).1 = insert (emb r v) ((cell x r).1.erase (emb r u)) := by
  simp only [cell, hy, image_insert, image_erase (emb_injective r)]

variable (hm : 3 ≤ m)
include hm

/-- **A move away from the top note is a move on every row.** -/
theorem cell_adj_cell {x y : Chord m k} (h : (voiceGraph m k).Adj x y)
    (hb : blown x = blown y) (r : Fin 3) : (voiceGraph (m + 2) k).Adj (cell x r) (cell y r) := by
  obtain ⟨u, hu, v, hv, huv, hy⟩ := (adj_iff hm).1 h
  have hut : u ≠ top m := by
    rintro rfl
    have : top m ∈ y.1 := by
      have := hb; simp only [blown, decide_eq_decide] at this; exact this.1 hu
    rw [hy, mem_insert, mem_erase] at this
    rcases this with h' | h'
    · exact hv (h' ▸ hu)
    · exact h'.1 rfl
  have hvt : v ≠ top m := by
    rintro rfl
    have : top m ∈ y.1 := by rw [hy]; exact mem_insert_self _ _
    have := hb; simp only [blown, decide_eq_decide] at this
    exact hv (this.2 (by assumption))
  obtain ⟨hu1, hu2⟩ := val_emb_of_ne_top hut r
  obtain ⟨hv1, hv2⟩ := val_emb_of_ne_top hvt r
  refine adj_of_move (by omega) (u := emb r u) (v := emb r v) (mem_image_of_mem _ hu)
    (fun h' => hv ?_) ?_ (cell_move hy r)
  · obtain ⟨a, ha, he⟩ := mem_image.1 h'
    rwa [← emb_injective r he]
  · rw [hu1, hv1]; unfold VAdj at huv ⊢; omega

/-- **Up the window**: a blown-up chord goes from row `r` to row `r + 1`. -/
theorem cell_adj_up {x : Chord m k} (hx : blown x = true) {r s : Fin 3}
    (hrs : r.val + 1 = s.val) : (voiceGraph (m + 2) k).Adj (cell x r) (cell x s) := by
  simp only [blown, decide_eq_true_eq] at hx
  refine adj_of_move (by omega) (u := emb r (top m)) (v := emb s (top m))
    (mem_image_of_mem _ hx) ?_ ?_ ?_
  · intro h'
    have := (mem_image_emb.1 h').2
    rw [val_emb_top] at this; omega
  · rw [val_emb_top, val_emb_top]; unfold VAdj; omega
  · ext b
    simp only [cell, mem_insert, mem_erase, mem_image_emb, val_eq_iff, val_emb_top]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hb : m - 1 ≤ b.val
      · left; exact h2 hb
      · right; exact ⟨fun h => hb (by rw [h, val_emb_top]; omega), h1, fun h => absurd h hb⟩
    · rintro (h | ⟨h0, h1, h2⟩)
      · have hp : proj b = top m := by rw [val_eq_iff, val_proj, val_top]; omega
        exact ⟨hp ▸ hx, fun _ => h⟩
      · exact ⟨h1, fun h => absurd (by rw [val_eq_iff, val_emb_top]; exact h2 h) h0⟩

/-- **How a blown-up chord leaves the window**: its top voice goes down to `m - 2` (side `0`) or
up to `0` (side `2`), and the chord after is determined by the side. -/
theorem exit_cases {x y : Chord m k} (h : (voiceGraph m k).Adj x y) (hx : blown x = true)
    (hy : blown y = false) :
    (y.1 = insert (low m) (x.1.erase (top m)) ∧ low m ∉ x.1 ∧ side x y = 0) ∨
      (y.1 = insert 0 (x.1.erase (top m)) ∧ (0 : ZMod m) ∉ x.1 ∧ side x y = 2) := by
  simp only [blown, decide_eq_true_eq, decide_eq_false_iff_not] at hx hy
  obtain ⟨u, hu, v, hv, huv, hy'⟩ := (adj_iff hm).1 h
  have hut : u = top m := by
    by_contra hne
    exact hy (by rw [hy']; exact mem_insert_of_mem (mem_erase.2 ⟨Ne.symm hne, hx⟩))
  subst hut
  have hvl := v.val_lt
  have hvt : v ≠ top m := fun h' => hv (h' ▸ hx)
  rw [Ne, val_eq_iff, val_top] at hvt
  rw [val_top] at huv
  unfold VAdj at huv
  have hlow0 : low m ≠ 0 := by rw [Ne, val_eq_iff, val_low, ZMod.val_zero]; omega
  have hlowt : low m ≠ top m := by rw [Ne, val_eq_iff, val_low, val_top]; omega
  rcases (show v.val = m - 2 ∨ v.val = 0 by omega) with h2 | h0
  · have hv' : v = low m := by rw [val_eq_iff, val_low, h2]
    subst hv'
    left
    refine ⟨hy', hv, ?_⟩
    simp [side, hy', hv]
  · have hv' : v = 0 := by rw [val_eq_iff, h0, ZMod.val_zero]
    subst hv'
    right
    refine ⟨hy', hv, ?_⟩
    simp only [side, hy', mem_insert, mem_erase, hlow0, false_or, ne_eq, hlowt, not_false_eq_true,
      true_and]
    simp

theorem cell_exit {x y : Chord m k} (h : (voiceGraph m k).Adj x y) (hx : blown x = true)
    (hy : blown y = false) : (voiceGraph (m + 2) k).Adj (cell x (side x y)) (cell y 0) := by
  have hxt : top m ∈ x.1 := by simpa [blown] using hx
  rcases exit_cases hm h hx hy with ⟨hy', hl, hs⟩ | ⟨hy', h0, hs⟩
  · rw [hs]
    refine adj_of_move (by omega) (u := emb 0 (top m)) (v := emb 0 (low m))
      (mem_image_of_mem _ hxt) (fun h' => hl ?_) ?_ (cell_move hy' 0)
    · obtain ⟨a, ha, he⟩ := mem_image.1 h'; rwa [← emb_injective 0 he]
    · have hlt : low m ≠ top m := by rw [Ne, val_eq_iff, val_low, val_top]; omega
      rw [val_emb_top, (val_emb_of_ne_top hlt 0).1, val_low]; unfold VAdj; simp; omega
  · rw [hs]
    have h0t : (0 : ZMod m) ≠ top m := by rw [Ne, val_eq_iff, ZMod.val_zero, val_top]; omega
    have hc : cell y 0 = cell y 2 := by
      apply Subtype.ext
      simp only [cell]
      refine image_congr fun a ha => emb_of_ne_top (fun h' => ?_) 0 2
      have : top m ∉ y.1 := by simpa [blown] using hy
      exact this (h' ▸ ha)
    rw [hc]
    refine adj_of_move (by omega) (u := emb 2 (top m)) (v := emb 2 0)
      (mem_image_of_mem _ hxt) (fun h' => h0 ?_) ?_ (cell_move hy' 2)
    · obtain ⟨a, ha, he⟩ := mem_image.1 h'; rwa [← emb_injective 2 he]
    · rw [val_emb_top, (val_emb_of_ne_top h0t 2).1, ZMod.val_zero]; unfold VAdj; simp; omega

theorem side_inj {x y z : Chord m k} (hy : (voiceGraph m k).Adj x y)
    (hz : (voiceGraph m k).Adj x z) (hx : blown x = true) (hyb : blown y = false)
    (hzb : blown z = false) (hs : side x y = side x z) : y = z := by
  apply Subtype.ext
  rcases exit_cases hm hy hx hyb with ⟨hy', -, hsy⟩ | ⟨hy', -, hsy⟩ <;>
    rcases exit_cases hm hz hx hzb with ⟨hz', -, hsz⟩ | ⟨hz', -, hsz⟩ <;>
    first | (rw [hsy, hsz] at hs; exact absurd hs (by decide)) | rw [hy', hz']

omit hm

/-! ### Every chord of the big note clock, once -/

/-- At most one note of the chord in the window. -/
def OneWindow (c : Finset (ZMod (m + 2))) : Prop :=
  ∀ b₁ ∈ c, ∀ b₂ ∈ c, m - 1 ≤ b₁.val → m - 1 ≤ b₂.val → b₁ = b₂

theorem oneWindow_cell (x : Chord m k) (r : Fin 3) : OneWindow (m := m) (cell x r).1 := by
  intro b₁ h₁ b₂ h₂ hb₁ hb₂
  have e₁ := (mem_image_emb.1 h₁).2 hb₁
  have e₂ := (mem_image_emb.1 h₂).2 hb₂
  rw [val_eq_iff]; omega

theorem cell_val (x : Chord m k) (r : Fin 3) : (cell x r).1.image proj = x.1 := by
  simp only [cell, image_image]
  conv_rhs => rw [← image_id (s := x.1)]
  exact image_congr fun a _ => proj_emb r a

theorem cell_inj {x y : Chord m k} {r s : Fin 3} (h : cell x r = cell y s) : x = y := by
  apply Subtype.ext; rw [← cell_val x r, ← cell_val y s, h]

theorem cell_row_inj {x : Chord m k} (hx : blown x = true) {r s : Fin 3}
    (h : cell x r = cell x s) : r = s := by
  simp only [blown, decide_eq_true_eq] at hx
  have h1 : emb r (top m) ∈ (cell x s).1 := h ▸ mem_image_of_mem _ hx
  have := (mem_image_emb.1 h1).2 (by rw [val_emb_top]; omega)
  rw [val_emb_top] at this
  exact Fin.ext (by omega)

/-- The cells of a chord, as in `TourLift.fibre`. -/
abbrev fib (x : Chord m k) : List (Chord (m + 2) k) :=
  TourLift.fibre blown cell (fun y => cell y 0) x

theorem mem_fib {x : Chord m k} {c : Chord (m + 2) k} (h : c ∈ fib x) : ∃ r, c = cell x r := by
  unfold fib TourLift.fibre at h
  split_ifs at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨0, h⟩

theorem nodup_flatMap_fib {Q : List (Chord m k)} (hQ : Q.Nodup) : (Q.flatMap fib).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => ?_, hQ.imp fun {x y} hxy => ?_⟩
  · unfold fib TourLift.fibre
    split_ifs with hx
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨?_, fun h => absurd (cell_row_inj hx h) (by decide)⟩
      rintro (h | h) <;> exact absurd (cell_row_inj hx h) (by decide)
    · simp
  · rw [Function.onFun, List.disjoint_left]
    intro c hcx hcy
    obtain ⟨r, rfl⟩ := mem_fib hcx
    obtain ⟨s, hs⟩ := mem_fib hcy
    exact hxy (cell_inj hs)

/-- **Every chord of the big note clock with at most one note in the window is a cell.** -/
theorem exists_fib (c : Chord (m + 2) k) (hc : OneWindow (m := m) c.1) :
    ∃ x : Chord m k, c ∈ fib x := by
  have hinj : Set.InjOn proj (c.1 : Set (ZMod (m + 2))) := by
    intro b₁ h₁ b₂ h₂ he
    rw [val_eq_iff, val_proj, val_proj] at he
    by_cases hw : m - 1 ≤ b₁.val ∧ m - 1 ≤ b₂.val
    · exact hc b₁ h₁ b₂ h₂ hw.1 hw.2
    · rw [val_eq_iff]; omega
  let x : Chord m k := ⟨c.1.image proj, by rw [card_image_of_injOn hinj, c.2]⟩
  classical
  obtain ⟨r, hr⟩ : ∃ r : Fin 3, ∀ b ∈ c.1, m - 1 ≤ b.val → b.val = m - 1 + r.val := by
    by_cases hw : ∃ b ∈ c.1, m - 1 ≤ b.val
    · obtain ⟨b, hb, hbw⟩ := hw
      have := b.val_lt
      refine ⟨⟨b.val - (m - 1), by omega⟩, fun b' hb' hb'w => ?_⟩
      rw [hc b' hb' b hb hb'w hbw]; simp only; omega
    · push Not at hw
      exact ⟨0, fun b hb hbw => absurd hbw (by have := hw b hb; omega)⟩
  have hcx : c = cell x r := by
    apply Subtype.ext
    ext b
    simp only [cell, x, mem_image_emb]
    constructor
    · intro hb; exact ⟨mem_image_of_mem _ hb, hr b hb⟩
    · rintro ⟨hb, hw⟩
      obtain ⟨b', hb', he⟩ := mem_image.1 hb
      rw [val_eq_iff, val_proj, val_proj] at he
      by_cases hbw : m - 1 ≤ b.val
      · have h1 := hw hbw
        have h2 : m - 1 ≤ b'.val := by omega
        have h3 := hr b' hb' h2
        have : b = b' := by rw [val_eq_iff]; omega
        exact this ▸ hb'
      · have : b = b' := by rw [val_eq_iff]; omega
        exact this ▸ hb'
  refine ⟨x, ?_⟩
  unfold fib TourLift.fibre
  split_ifs with hx
  · rw [hcx]; fin_cases r <;> simp
  · have : r = 0 ∨ ∀ b ∈ c.1, b.val < m - 1 := by
      by_contra hne
      push Not at hne
      obtain ⟨-, b, hb, hbw⟩ := hne
      have : proj b = top m := by rw [val_eq_iff, val_proj, val_top]; omega
      simp only [blown, decide_eq_true_eq] at hx
      exact hx (this ▸ mem_image_of_mem proj hb)
    rcases this with rfl | hall
    · simp [hcx]
    · simp only [List.mem_singleton]
      rw [hcx]; apply Subtype.ext
      simp only [cell]
      refine image_congr fun a ha => emb_of_ne_top (fun h => hx ?_) r 0
      simp only [blown, decide_eq_true_eq]; exact h ▸ ha

omit [NeZero m] in
/-- **Two window notes or more in the chord, at most one in the notes it leaves out.** -/
theorem oneWindow_co {K k' : ℕ} (h : K + k' = m + 2) (c : Chord (m + 2) K)
    (hc : ¬ OneWindow (m := m) c.1) : OneWindow (m := m) (co c h).1 := by
  unfold OneWindow at hc
  push Not at hc
  obtain ⟨b₁, h₁, b₂, h₂, hw₁, hw₂, hne⟩ := hc
  intro a₁ ha₁ a₂ ha₂ hwa₁ hwa₂
  simp only [co, mem_sdiff, mem_univ, true_and] at ha₁ ha₂
  have hab : ∀ a b, a ∉ c.1 → b ∈ c.1 → a.val ≠ b.val := fun a b ha hb he =>
    ha ((val_eq_iff.2 he) ▸ hb)
  have := hab a₁ b₁ ha₁ h₁; have := hab a₁ b₂ ha₁ h₂
  have := hab a₂ b₁ ha₂ h₁; have := hab a₂ b₂ ha₂ h₂
  have := a₁.val_lt; have := a₂.val_lt; have := b₁.val_lt; have := b₂.val_lt
  rw [Ne, val_eq_iff] at hne
  rw [val_eq_iff]; omega

omit [NeZero m] in
theorem not_oneWindow_co {K k' : ℕ} (h : K + k' = m + 2) (c : Chord (m + 2) K)
    (hc : OneWindow (m := m) c.1) (hm : 1 ≤ m) : ¬ OneWindow (m := m) (co c h).1 := by
  intro hco
  -- the three window notes: at most one in `c`, at most one outside it
  let w : Fin 3 → ZMod (m + 2) := fun r => ((m - 1 + r.val : ℕ) : ZMod (m + 2))
  have hw : ∀ r, (w r).val = m - 1 + r.val := fun r =>
    ZMod.val_cast_of_lt (by have := r.isLt; omega)
  have key : ∀ r s : Fin 3, r ≠ s → w r ∈ c.1 ∨ w s ∈ c.1 := by
    intro r s hrs
    by_contra hh
    push Not at hh
    have := hco (w r) (by simp [co, hh.1]) (w s) (by simp [co, hh.2]) (by rw [hw]; omega)
      (by rw [hw]; omega)
    rw [val_eq_iff, hw, hw] at this
    exact hrs (Fin.ext (by omega))
  rcases key 0 1 (by decide) with h0 | h1
  · rcases key 1 2 (by decide) with h1 | h2
    · have := hc _ h0 _ h1 (by rw [hw]; omega) (by rw [hw]; omega)
      rw [val_eq_iff, hw, hw] at this; simp at this
    · have := hc _ h0 _ h2 (by rw [hw]; omega) (by rw [hw]; omega)
      rw [val_eq_iff, hw, hw] at this; simp at this
  · rcases key 0 2 (by decide) with h0 | h2
    · have := hc _ h0 _ h1 (by rw [hw]; omega) (by rw [hw]; omega)
      rw [val_eq_iff, hw, hw] at this; simp at this
    · have := hc _ h1 _ h2 (by rw [hw]; omega) (by rw [hw]; omega)
      rw [val_eq_iff, hw, hw] at this; simp at this

end VoiceTours.Window
