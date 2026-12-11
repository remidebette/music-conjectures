import MusicConjectures.MetreByOrder
import MusicConjectures.FormClock
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The form examples on every note clock

`FormClock.formHolds g` gathers 25 examples on a note clock with generator `g`: slash chords and
the cadential six-four, pedals, the weight of a tonic by its inversion, pivot chords, a piece in
sections, the implied home, the timed home, the four cadences, the period, and where a loop rests.
They hold on 12, 19 and 31 notes (`form_twelve`, …). This file proves them on **every** clock
whose generator goes round in at least 9 moves (`form_of_order`); below 9 moves some fail.

The argument reads a small clock inside the clock of `g`.

* **A faithful map** (`Faithful`): an additive map `φ` from the clock of `a` notes (generator `1`)
  into the clock of `g`, with `φ 1 = g`, that sends no nonzero integer up to 45 to `0`. Every
  test the functions make compares two places within 45 of each other, so through `φ` they all
  give the same answers (`dep_via`, `closes_via`, `reading_via`, `pivots_via`, `cadenceOf_via`,
  `restsOn_via`, `homeScore_via`, …), as long as the chords lie within 12 places of the tonic
  `0` and the keys within 18 (`NearC`, `NearK`). The pile only ever compares chords it was given
  (`Pile.pileOf_map_mem`).
* **Keys far from the chords lose** (`Far`): a key with no chord root in its scale scores at most
  `2` in each of the three best-key searches. Every key of the clock of `g` is either the image
  of a key within 18 places or such a far key (`near_or_far`), so a strict win among the
  `37 × 6` near keys of the small clock is a win on the clock of `g` (`best_via`).
* **Two small clocks.** If `g` goes round in `m` moves, the chain of `g` is a copy of the clock
  of `m` notes (`chainMap`, faithful for every `m`); if `m ≥ 46`, the integers themselves (the
  clock of `0` notes, `intMap`) are faithful. So everything rests on one finite check
  (`formChecks`) on the clocks of 9 to 45 notes and on the integers.
-/

noncomputable section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

section faithful

variable {a n : ℕ} {g : ZMod n} {φ : ZMod a →+ ZMod n}

/-- A place `x` of the clock with `|x| ≤ r`. -/
def Near (r : ℤ) (u : ZMod a) : Prop := ∃ x : ℤ, -r ≤ x ∧ x ≤ r ∧ u = x

/-- `φ` reads the chain of `1` as the chain of `g` and sends no nonzero integer up to 45 to `0`. -/
structure Faithful (φ : ZMod a →+ ZMod n) (g : ZMod n) : Prop where
  one : φ 1 = g
  zero : ∀ w : ℤ, -45 ≤ w → w ≤ 45 → φ w = 0 → (w : ZMod a) = 0

theorem Faithful.map_iv (hf : Faithful φ g) (p : ℤ) : φ (iv 1 p) = iv g p := by
  have e : (p : ZMod a) = p • (1 : ZMod a) := by simp
  rw [iv, iv, mul_one, e, map_zsmul, hf.one, zsmul_eq_mul]

theorem Faithful.sub_eq (hf : Faithful φ g) {u v : ZMod a} {x y : ℤ} (hu : u = x) (hv : v = y)
    (p : ℤ) (h1 : -45 ≤ x - y - p) (h2 : x - y - p ≤ 45) :
    φ u - φ v = iv g p ↔ u - v = iv 1 p := by
  have e : φ u - φ v - iv g p = φ ((x - y - p : ℤ) : ZMod a) := by
    rw [← hf.map_iv, ← map_sub, ← map_sub, hu, hv]; congr 1; simp [iv]
  constructor
  · intro h
    have := hf.zero _ h1 h2 (by rw [← e, h, sub_self])
    rw [hu, hv]; simp only [iv, mul_one]; push_cast at this; linear_combination this
  · intro h
    rw [← sub_eq_zero, e]
    have : ((x - y - p : ℤ) : ZMod a) = 0 := by
      rw [hu, hv] at h; simp only [iv, mul_one] at h; push_cast; linear_combination h
    rw [this, map_zero]

theorem Faithful.sub_eq_near (hf : Faithful φ g) {u v : ZMod a} {r s : ℤ} (hu : Near r u)
    (hv : Near s v) (p : ℤ) (hb : r + s + |p| ≤ 45) :
    φ u - φ v = iv g p ↔ u - v = iv 1 p := by
  obtain ⟨x, hx1, hx2, rfl⟩ := hu; obtain ⟨y, hy1, hy2, rfl⟩ := hv
  have := abs_le.1 (le_refl |p|)
  exact hf.sub_eq rfl rfl p (by omega) (by omega)

theorem Faithful.eq_near (hf : Faithful φ g) {u v : ZMod a} {r s : ℤ} (hu : Near r u)
    (hv : Near s v) (hb : r + s ≤ 45) : φ u = φ v ↔ u = v := by
  have := hf.sub_eq_near hu hv 0 (by simpa using hb)
  simpa [iv, sub_eq_zero] using this

theorem near_mono {r s : ℤ} {u : ZMod a} (h : Near r u) (hrs : r ≤ s) : Near s u := by
  obtain ⟨x, h1, h2, rfl⟩ := h; exact ⟨x, by omega, by omega, rfl⟩

theorem near_add {r s : ℤ} {u v : ZMod a} (hu : Near r u) (hv : Near s v) : Near (r + s) (u + v) := by
  obtain ⟨x, h1, h2, rfl⟩ := hu; obtain ⟨y, h3, h4, rfl⟩ := hv
  exact ⟨x + y, by omega, by omega, by push_cast; rfl⟩

theorem near_iv (p : ℤ) : Near |p| (iv (1 : ZMod a) p) :=
  ⟨p, neg_abs_le p, le_abs_self p, by simp [iv]⟩

theorem near_zero : Near 0 (0 : ZMod a) := ⟨0, le_rfl, le_rfl, by simp⟩

theorem near_sub {r s : ℤ} {u v : ZMod a} (hu : Near r u) (hv : Near s v) : Near (r + s) (u - v) := by
  obtain ⟨x, h1, h2, rfl⟩ := hu; obtain ⟨y, h3, h4, rfl⟩ := hv
  exact ⟨x - y, by omega, by omega, by push_cast; rfl⟩

theorem Faithful.eq_iv (hf : Faithful φ g) {u : ZMod a} {r : ℤ} (hu : Near r u) (p : ℤ)
    (hb : r + |p| ≤ 45) : φ u = iv g p ↔ u = iv 1 p := by
  have := hf.sub_eq_near hu near_zero p (by omega)
  simpa using this

/-- A chord or key read through `φ`. -/
def Chord.via (φ : ZMod a →+ ZMod n) (c : Chord a) : Chord n := ⟨φ c.root, c.q⟩
def Key.via (φ : ZMod a →+ ZMod n) (k : Key a) : Key n := ⟨φ k.tonic, k.mode⟩

theorem Faithful.via_eq (hf : Faithful φ g) {c c' : Chord a} (hc : Near 22 c.root)
    (hc' : Near 22 c'.root) : Chord.via φ c = Chord.via φ c' ↔ c = c' := by
  obtain ⟨r, q⟩ := c; obtain ⟨r', q'⟩ := c'
  simp only [Chord.via, Chord.mk.injEq, hf.eq_near hc hc' (by norm_num)]

theorem tonicChord_via (k : Key a) : (Key.via φ k).tonicChord = Chord.via φ k.tonicChord := rfl

theorem Faithful.inScale_via (hf : Faithful φ g) (m : Mode) {x : ZMod a} (hx : Near 30 x)
    (q : Quality) : inScale g m (φ x) q = inScale 1 m x q := by
  rw [Bool.eq_iff_iff]
  simp only [inScale, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.contains_iff_mem]
  apply forall₂_congr
  intro i hi
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  have hib := quality_chain_bound q i hi
  have hjb := (mode_chain_bound m j hj)
  rw [eq_comm, ← eq_sub_iff_add_eq, iv_sub', eq_comm (a := iv 1 j), ← eq_sub_iff_add_eq, iv_sub']
  have : |j - i| ≤ 15 := abs_le.2 ⟨by omega, by omega⟩
  exact hf.eq_iv hx _ (by omega)

theorem Faithful.depRel_via (hf : Faithful φ g) (pop : Bool) (m : Mode) {d ry rx : ZMod a}
    (hd : Near 30 d) (hy : Near 30 ry) (hx : Near 30 rx) (qy qx : Quality) :
    depRel g pop m (φ d) (φ ry) (φ rx) qy qx = depRel 1 pop m d ry rx qy qx := by
  have e_d_0 := hf.eq_iv hd (0) (by norm_num)
  have e_d_1 := hf.eq_iv hd (1) (by norm_num)
  have e_d_5 := hf.eq_iv hd (5) (by norm_num)
  have e_d_m5 := hf.eq_iv hd (-5) (by norm_num)
  have e_ry_m1 := hf.eq_iv hy (-1) (by norm_num)
  have e_ry_m4 := hf.eq_iv hy (-4) (by norm_num)
  have e_ry_2 := hf.eq_iv hy (2) (by norm_num)
  have e_ry_m2 := hf.eq_iv hy (-2) (by norm_num)
  have e_ry_m5 := hf.eq_iv hy (-5) (by norm_num)
  have e_ry_1 := hf.eq_iv hy (1) (by norm_num)
  have e_rx_1 := hf.eq_iv hx (1) (by norm_num)
  have e_rx_0 := hf.eq_iv hx (0) (by norm_num)
  have e_rx_m2 := hf.eq_iv hx (-2) (by norm_num)
  have e_rx_m1 := hf.eq_iv hx (-1) (by norm_num)
  simp only [depRel, hf.inScale_via _ hy, hf.inScale_via _ hx, e_d_0, e_d_1, e_d_5, e_d_m5, e_ry_m1, e_ry_m4, e_ry_2, e_ry_m2, e_ry_m5, e_ry_1, e_rx_1, e_rx_0, e_rx_m2, e_rx_m1]

/-- Chords within `12` places of `0`, keys within `18`. -/
def NearC (c : Chord a) : Prop := Near 12 c.root
def NearK (k : Key a) : Prop := Near 18 k.tonic

theorem Faithful.dep_via (hf : Faithful φ g) (pop : Bool) {k : Key a} {y x : Chord a}
    (hk : NearK k) (hy : NearC y) (hx : NearC x) :
    dep g pop (Key.via φ k) (Chord.via φ y) (Chord.via φ x) = dep 1 pop k y x := by
  simp only [dep, Key.via, Chord.via, ← map_sub]
  exact hf.depRel_via pop k.mode (near_mono (near_sub hy hx) (by norm_num))
    (near_mono (near_sub hy hk) (by norm_num)) (near_mono (near_sub hx hk) (by norm_num)) _ _

end faithful

/-! ## The pile, renamed on the chords it meets -/

end ProgressionClock

namespace Pile

variable {α β : Type} (w : α → α → Bool) (w' : β → β → Bool) (f : α → β) (S : α → Prop)

theorem mem_settle {x : α} {st : List α} {s : α} (h : s ∈ settle w x st) : s ∈ st := by
  induction st with
  | nil => simp [settle] at h
  | cons t st ih =>
    simp only [settle] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h

theorem settle_map_mem (hf : ∀ y x, S y → S x → w' (f y) (f x) = w y x) (x : α) (hx : S x)
    (st : List α) (hst : ∀ s ∈ st, S s) : settle w' (f x) (st.map f) = (settle w x st).map f := by
  induction st with
  | nil => rfl
  | cons s st ih =>
    simp only [List.map_cons, settle, hf s x (hst s (by simp)) hx]
    split
    · exact ih (fun s hs => hst s (by simp [hs]))
    · rfl

theorem pileOf_map_mem (hf : ∀ y x, S y → S x → w' (f y) (f x) = w y x) (prog : List α)
    (hp : ∀ x ∈ prog, S x) : pileOf w' (prog.map f) = (pileOf w prog).map f := by
  suffices h : ∀ st : List α, (∀ s ∈ st, S s) → (prog.map f).foldl (step w') (st.map f) =
      (prog.foldl (step w) st).map f from h [] (by simp)
  induction prog with
  | nil => intro st _; rfl
  | cons x prog ih =>
    intro st hst
    simp only [List.map_cons, List.foldl_cons]
    have hx := hp x (by simp)
    have e : step w' (st.map f) (f x) = (step w st x).map f := by
      simp [step, settle_map_mem w w' f S hf x hx st hst]
    rw [e, ih (fun y hy => hp y (by simp [hy]))]
    intro s hs
    simp only [step, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hx
    · exact hst s (mem_settle w hs)

theorem mem_pileOf {prog : List α} {s : α} (h : s ∈ pileOf w prog) : s ∈ prog := by
  suffices H : ∀ st : List α, s ∈ prog.foldl (step w) st → s ∈ st ∨ s ∈ prog from
    (H [] h).resolve_left (by simp)
  clear h
  induction prog with
  | nil => intro st h; exact Or.inl h
  | cons x prog ih =>
    intro st h
    rw [List.foldl_cons] at h
    rcases ih _ h with h | h
    · simp only [step, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr (by simp)
      · exact Or.inl (mem_settle w h)
    · exact Or.inr (List.mem_cons_of_mem _ h)

end Pile

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

theorem map_eq_map_iff {α β : Type} {f : α → β} (S : α → Prop)
    (hf : ∀ x y, S x → S y → (f x = f y ↔ x = y)) :
    ∀ L1 L2 : List α, (∀ x ∈ L1, S x) → (∀ x ∈ L2, S x) → (L1.map f = L2.map f ↔ L1 = L2)
  | [], [], _, _ => by simp
  | [], _ :: _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | x :: L1, y :: L2, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq]
    rw [hf x y (h1 x (by simp)) (h2 y (by simp)),
      map_eq_map_iff S hf L1 L2 (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz]))]

/-! ## The functions of the form examples, read through a faithful map -/

section via

variable {a n : ℕ} {g : ZMod n} {φ : ZMod a →+ ZMod n}

theorem idxOf?_map_of {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (b : α) : ∀ L : List α, (∀ x ∈ L, f x = f b ↔ x = b) → (L.map f).idxOf? (f b) = L.idxOf? b
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.map_cons, List.idxOf?_cons, beq_iff_eq, h x (by simp),
      idxOf?_map_of f b L (fun y hy => h y (by simp [hy]))]

theorem near_root_mem {L : List (Chord a)} (hL : ∀ c ∈ L, NearC c) {c : Chord a} (hc : c ∈ L) :
    Near 22 c.root := near_mono (hL c hc) (by norm_num)

theorem Faithful.mem_via (hf : Faithful φ g) {L : List (Chord a)} (hL : ∀ c ∈ L, Near 22 c.root)
    {c : Chord a} (hc : Near 22 c.root) : Chord.via φ c ∈ L.map (Chord.via φ) ↔ c ∈ L := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, e⟩; rwa [← (hf.via_eq (hL x hx) hc).1 e]
  · intro h; exact ⟨c, h, rfl⟩

theorem Faithful.pileOf_via (hf : Faithful φ g) (pop : Bool) {k : Key a} (hk : NearK k)
    (l : List (Chord a)) (hl : ∀ c ∈ l, NearC c) :
    pileOf g pop (Key.via φ k) (l.map (Chord.via φ)) = (pileOf 1 pop k l).map (Chord.via φ) :=
  Pile.pileOf_map_mem _ _ _ NearC (fun y x hy hx => by simp only [waits, hf.dep_via pop hk hy hx])
    l hl

theorem Faithful.closes_via (hf : Faithful φ g) (pop : Bool) {k : Key a} (hk : NearK k)
    (hk' : NearC k.tonicChord) (l : List (Chord a)) (hl : ∀ c ∈ l, NearC c) :
    Closes g pop (Key.via φ k) (l.map (Chord.via φ)) ↔ Closes 1 pop k l := by
  unfold Closes
  rw [hf.pileOf_via pop hk l hl, tonicChord_via]
  exact map_eq_map_iff NearC (fun x y hx hy => hf.via_eq (near_mono hx (by norm_num))
    (near_mono hy (by norm_num))) _ [k.tonicChord]
    (fun x hx => hl x (Pile.mem_pileOf _ hx)) (by simpa using hk')

theorem Faithful.leftOpen_via (hf : Faithful φ g) (pop : Bool) {k : Key a} (hk : NearK k)
    (hk' : NearC k.tonicChord) (l : List (Chord a)) (hl : ∀ c ∈ l, NearC c) :
    leftOpen g pop (Key.via φ k) (l.map (Chord.via φ)) = (leftOpen 1 pop k l).map (Chord.via φ) := by
  unfold leftOpen
  rw [hf.pileOf_via pop hk l hl, tonicChord_via, List.filter_map]
  congr 1
  apply List.filter_congr
  intro c hc
  have hc' := hl c (Pile.mem_pileOf _ hc)
  simp only [Function.comp, ne_eq, decide_not,
    hf.via_eq (near_mono hc' (by norm_num)) (near_mono hk' (by norm_num))]

theorem near_leftOpen {pop : Bool} {k : Key a} {l : List (Chord a)} (hl : ∀ c ∈ l, NearC c) :
    ∀ c ∈ leftOpen 1 pop k l, NearC c := fun c hc =>
  hl c (Pile.mem_pileOf _ (List.mem_filter.1 hc).1)

/-! ### Bass -/

def SlashChord.via (φ : ZMod a →+ ZMod n) (s : SlashChord a) : SlashChord n :=
  ⟨Chord.via φ s.chord, φ s.bass⟩

def NearS (s : SlashChord a) : Prop := NearC s.chord ∧ Near 12 s.bass

theorem Faithful.inversion_via (hf : Faithful φ g) {s : SlashChord a} (hs : NearS s) :
    (SlashChord.via φ s).inversion g = s.inversion 1 := by
  unfold SlashChord.inversion
  have e : ((Quality.chain s.chord.q).map fun p => φ s.chord.root + iv g p) =
      ((Quality.chain s.chord.q).map fun p => s.chord.root + iv 1 p).map φ := by
    simp [Function.comp_def, map_add, hf.map_iv]
  simp only [SlashChord.via, Chord.via, e]
  apply idxOf?_map_of
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hb := quality_chain_bound _ p hp
  exact hf.eq_near (near_add hs.1 (near_iv p)) hs.2
    (by have : |p| ≤ 9 := abs_le.2 ⟨by omega, by omega⟩; omega)

theorem Faithful.eq_add_iv (hf : Faithful φ g) {u v : ZMod a} {r s : ℤ} (hu : Near r u)
    (hv : Near s v) (p : ℤ) (hb : r + s + |p| ≤ 45) : φ u = φ v + iv g p ↔ u = v + iv 1 p := by
  rw [← sub_eq_iff_eq_add', ← sub_eq_iff_eq_add']
  exact hf.sub_eq_near hu hv p hb

theorem Faithful.cadential_via (hf : Faithful φ g) {s : SlashChord a} (hs : NearS s)
    {x : Chord a} (hx : NearC x) :
    isCadentialSixFour g (SlashChord.via φ s) (Chord.via φ x) = isCadentialSixFour 1 s x := by
  unfold isCadentialSixFour
  rw [hf.inversion_via hs]
  simp only [SlashChord.via, Chord.via, hf.eq_near hx hs.2 (by norm_num),
    hf.eq_add_iv hx hs.1 1 (by norm_num)]
  rfl

theorem Faithful.reading_via (hf : Faithful φ g) :
    ∀ S : List (SlashChord a), (∀ s ∈ S, NearS s) →
      reading g (S.map (SlashChord.via φ)) = (reading 1 S).map (Chord.via φ)
  | [], _ => rfl
  | [_], _ => rfl
  | s :: t :: rest, h => by
    have e1 := hf.cadential_via (h s (by simp)) (h t (by simp)).1
    have e2 := hf.reading_via (t :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons] at e2
    simp only [List.map_cons, reading]
    change (if isCadentialSixFour g (SlashChord.via φ s) (Chord.via φ t.chord) = true
      then Chord.via φ t.chord else Chord.via φ s.chord) ::
      reading g (SlashChord.via φ t :: rest.map (SlashChord.via φ)) = _
    rw [e1, e2]
    split <;> rfl

theorem Faithful.overPedal_via (hf : Faithful φ g) {p : ZMod a} (hp : Near 12 p) (pc : Chord a)
    (S : List (SlashChord a)) (hS : ∀ s ∈ S, NearS s) :
    overPedal (φ p) (Chord.via φ pc) (S.map (SlashChord.via φ)) =
      (overPedal p pc S).map (Chord.via φ) := by
  unfold overPedal
  simp only [List.map_map]
  apply List.map_congr_left
  intro s hs
  simp only [Function.comp, SlashChord.via, hf.eq_near (hS s hs).2 hp (by norm_num)]
  split <;> rfl

theorem Faithful.tonicWeight_via (hf : Faithful φ g) {k : Key a} (hk' : NearC k.tonicChord)
    {s : SlashChord a} (hs : NearS s) :
    tonicWeight g (Key.via φ k) (SlashChord.via φ s) = tonicWeight 1 k s := by
  unfold tonicWeight
  rw [hf.inversion_via hs, tonicChord_via]
  simp only [SlashChord.via, ne_eq, hf.via_eq (near_mono hs.1 (by norm_num))
    (near_mono hk' (by norm_num))]

/-! ### Sections -/

theorem Faithful.triads_via (hf : Faithful φ g) (k : Key a) :
    Key.triads g (Key.via φ k) = (Key.triads 1 k).map (Chord.via φ) := by
  unfold Key.triads
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  cases h : triadFamily k.mode i <;> simp [h, Key.via, Chord.via, map_add, hf.map_iv]

theorem near_triads {k : Key a} (hk : Near 6 k.tonic) : ∀ c ∈ Key.triads 1 k, NearC c := by
  intro c hc
  simp only [Key.triads, List.mem_filterMap, List.mem_range] at hc
  obtain ⟨i, hi, e⟩ := hc
  cases h : triadFamily k.mode i <;> rw [h] at e <;> simp only [Option.map_none, Option.map_some,
    reduceCtorEq, Option.some.injEq] at e
  subst e
  have hm : ∀ j ∈ Mode.chain k.mode, -6 ≤ j ∧ j ≤ 6 := mode_chain_bound _
  have hj : -6 ≤ (Mode.chain k.mode).getD i 0 ∧ (Mode.chain k.mode).getD i 0 ≤ 6 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : (Mode.chain k.mode)[i]? with
    | none => simp
    | some j => simpa using hm j (List.mem_of_getElem? e)
  have := near_add hk (near_iv ((Mode.chain k.mode).getD i 0))
  exact near_mono this (by have : |(Mode.chain k.mode).getD i 0| ≤ 6 := abs_le.2 hj; omega)

theorem Faithful.pivots_via (hf : Faithful φ g) {k k' : Key a} (hk : Near 6 k.tonic)
    (hk' : Near 6 k'.tonic) :
    pivots g (Key.via φ k) (Key.via φ k') = (pivots 1 k k').map (Chord.via φ) := by
  unfold pivots
  rw [hf.triads_via, hf.triads_via, List.filter_map]
  congr 1
  apply List.filter_congr
  intro c hc
  simp only [Function.comp, hf.mem_via (fun x hx => near_mono (near_triads hk' x hx) (by norm_num))
    (near_mono (near_triads hk c hc) (by norm_num))]

/-- A piece in sections read through `φ`. -/
def sectionsVia (φ : ZMod a →+ ZMod n) (P : List (Key a × List (Chord a))) :
    List (Key n × List (Chord n)) :=
  P.map fun p => (Key.via φ p.1, p.2.map (Chord.via φ))

theorem Faithful.closesBySections_via (hf : Faithful φ g) (pop : Bool) :
    ∀ P : List (Key a × List (Chord a)),
      (∀ p ∈ P, Near 6 p.1.tonic ∧ (∀ c ∈ p.2, NearC c)) →
      closesBySections g pop (sectionsVia φ P) = closesBySections 1 pop P
  | [], _ => rfl
  | [(k, l)], h => by
    have hk := (h (k, l) (by simp))
    simp only [sectionsVia, List.map_cons, List.map_nil, closesBySections]
    rw [decide_eq_decide]
    exact hf.closes_via pop (near_mono hk.1 (by norm_num)) (near_mono hk.1 (by norm_num)) l hk.2
  | (k, l) :: (k', l') :: rest, h => by
    have hk := (h (k, l) (by simp))
    have hk' := (h (k', l') (by simp))
    have ih := hf.closesBySections_via pop ((k', l') :: rest)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hall : (leftOpen g pop (Key.via φ k) (l.map (Chord.via φ))).all
        (· ∈ pivots g (Key.via φ k) (Key.via φ k')) =
        (leftOpen 1 pop k l).all (· ∈ pivots 1 k k') := by
      rw [hf.leftOpen_via pop (near_mono hk.1 (by norm_num)) (near_mono hk.1 (by norm_num)) l hk.2,
        hf.pivots_via hk.1 hk'.1, List.all_map, Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      apply forall₂_congr
      intro c hc
      simp only [Function.comp, decide_eq_true_eq]
      exact hf.mem_via (fun x hx => near_mono (near_triads hk.1 x (List.mem_filter.1 hx).1)
        (by norm_num)) (near_root_mem hk.2 (Pile.mem_pileOf _ (List.mem_filter.1 hc).1))
    simp only [sectionsVia, List.map_cons] at ih ⊢
    simp only [closesBySections, ih, hall]

/-! ### Phrase endings -/

theorem Faithful.isTonicLike_via (hf : Faithful φ g) {k : Key a} (hk : NearK k) {c : Chord a}
    (hc : NearC c) : (Key.via φ k).isTonicLike (Chord.via φ c) = k.isTonicLike c := by
  simp only [Key.isTonicLike, Key.via, Chord.via, hf.eq_near hc hk (by norm_num)]
  rfl

theorem Faithful.cadenceOf_via (hf : Faithful φ g) {k : Key a} (hk : NearK k)
    (l : List (Chord a)) (hl : ∀ c ∈ l, NearC c) :
    cadenceOf g (Key.via φ k) (l.map (Chord.via φ)) = cadenceOf 1 k l := by
  unfold cadenceOf
  rw [← List.map_reverse]
  have hr : ∀ c ∈ l.reverse, NearC c := fun c hc => hl c (List.mem_reverse.1 hc)
  generalize l.reverse = L at hr
  have e : ∀ {c : Chord a}, NearC c → ∀ p : ℤ, |p| ≤ 5 →
      ((Chord.via φ c).root - (Key.via φ k).tonic = iv g p ↔ c.root - k.tonic = iv 1 p) :=
    fun hc p hp => hf.sub_eq_near hc hk p (by omega)
  rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · have hx := hr x (by simp)
    simp only [List.map_cons, List.map_nil, e hx 1 (by norm_num)]
    rfl
  · have hx := hr x (by simp)
    have hy := hr y (by simp)
    simp only [List.map_cons, hf.isTonicLike_via hk hx, e hx 1 (by norm_num), e hy 1 (by norm_num),
      e hy (-1) (by norm_num), e hx 3 (by norm_num), e hx (-4) (by norm_num)]
    rfl

theorem Faithful.isPeriod_via (hf : Faithful φ g) {k : Key a} (hk : NearK k)
    (hk' : NearC k.tonicChord) (l l' : List (Chord a)) (hl : ∀ c ∈ l, NearC c)
    (hl' : ∀ c ∈ l', NearC c) :
    IsPeriod g (Key.via φ k) (l.map (Chord.via φ)) (l'.map (Chord.via φ)) ↔ IsPeriod 1 k l l' := by
  unfold IsPeriod
  rw [hf.cadenceOf_via hk l hl, hf.cadenceOf_via hk l' hl', hf.closes_via false hk hk' l' hl']

/-! ### Loop readings -/

theorem Faithful.strong_via (hf : Faithful φ g) {u v : ZMod a} (hu : Near 12 u) (hv : Near 12 v) :
    strong g (φ u) (φ v) = strong 1 u v := by
  rw [Bool.eq_iff_iff]
  simp only [strong, List.contains_iff_mem, List.mem_map]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [eq_comm, eq_comm (a := iv 1 p)]
  exact hf.sub_eq_near hv hu p (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem near_getD {L : List (Chord a)} (hL : ∀ c ∈ L, NearC c) (i : ℕ) :
    NearC (L.getD i ⟨0, .maj⟩) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : L[i]? with
  | none => exact near_mono near_zero (by norm_num)
  | some c => exact hL c (List.mem_of_getElem? e)

theorem list_getD_map {α β : Type} (f : α → β) (L : List α) (i : ℕ) (d : α) :
    (L.map f).getD i (f d) = f (L.getD i d) := by
  simp [List.getD_eq_getElem?_getD]

theorem Faithful.restsOn_via (hf : Faithful φ g) (l : List (Chord a)) (hl : ∀ c ∈ l, NearC c) :
    restsOn g (l.map (Chord.via φ)) = (restsOn 1 l).map (Chord.via φ) := by
  unfold restsOn
  have d : (⟨0, .maj⟩ : Chord n) = Chord.via φ ⟨0, .maj⟩ := by simp [Chord.via]
  simp only [List.length_map, d, list_getD_map]
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  have e := fun i j => hf.strong_via (near_getD hl i) (near_getD hl j)
  simp only [Chord.via] at e ⊢
  simp only [e]
  split <;> simp [Chord.via]

/-! ### The scores of the best-key searches -/

theorem Faithful.via_eq' (hf : Faithful φ g) {c c' : Chord a} {r s : ℤ} (hc : Near r c.root)
    (hc' : Near s c'.root) (hb : r + s ≤ 45) : Chord.via φ c = Chord.via φ c' ↔ c = c' := by
  obtain ⟨r, q⟩ := c; obtain ⟨r', q'⟩ := c'
  simp only [Chord.via, Chord.mk.injEq, hf.eq_near hc hc' hb]

theorem Faithful.via_eq_tonic (hf : Faithful φ g) {k : Key a} (hk : NearK k) {c : Chord a}
    (hc : NearC c) : Chord.via φ c = (Key.via φ k).tonicChord ↔ c = k.tonicChord := by
  rw [tonicChord_via]; exact hf.via_eq' hc hk (by norm_num)

theorem Faithful.dep_tonic_via (hf : Faithful φ g) {k : Key a} (hk : NearK k) {c : Chord a}
    (hc : NearC c) :
    dep g true (Key.via φ k) (Chord.via φ c) (Key.via φ k).tonicChord =
      dep 1 true k c k.tonicChord := by
  simp only [dep, Key.tonicChord, Key.via, Chord.via, sub_self, ← map_sub]
  rw [← map_zero φ]
  exact hf.depRel_via true k.mode (near_mono (near_sub hc hk) (by norm_num))
    (near_mono (near_sub hc hk) (by norm_num)) (near_mono near_zero (by norm_num)) _ _

theorem Faithful.homeScoreCore_via (hf : Faithful φ g) {k : Key a} (hk : NearK k)
    (l : List (Chord a)) (hl : ∀ c ∈ l, NearC c) :
    homeScoreCore g (Key.via φ k) (l.map (Chord.via φ)) = homeScoreCore 1 k l := by
  apply homeScoreCore_map 1 g (Chord.via φ) k (Key.via φ k) l
  · intro c hc c' hc'; exact hf.dep_via true (near_mono hk le_rfl) (hl c hc) (hl c' hc')
  · intro c hc c' hc'; exact hf.via_eq (near_root_mem hl hc) (near_root_mem hl hc')
  · intro c hc; exact hf.eq_near (hl c hc) hk (by norm_num)
  · intro c _; rfl
  · rfl
  · intro c hc; exact hf.via_eq_tonic hk (hl c hc)
  · intro c hc
    simp only [Chord.via, Key.via, ← map_sub]
    exact hf.inScale_via _ (near_mono (near_sub (hl c hc) hk) (by norm_num)) _

theorem Faithful.homeScore_via (hf : Faithful φ g) {k : Key a} (hk : NearK k)
    (l : List (Chord a)) (hl : ∀ c ∈ l, NearC c) :
    homeScore g (Key.via φ k) (l.map (Chord.via φ)) = homeScore 1 k l := by
  unfold homeScore
  rw [hf.homeScoreCore_via hk l hl, List.getLast?_map]
  congr 1
  cases e : l.getLast? with
  | none => rfl
  | some c =>
    have hc := hl c (List.mem_of_getLast? e)
    simp only [Option.map_some, ne_eq, hf.via_eq_tonic hk hc, hf.dep_tonic_via hk hc]

/-- A timed loop read through `φ`. -/
def timedVia (φ : ZMod a →+ ZMod n) (L : List (Chord a × ℕ)) : List (Chord n × ℕ) :=
  L.map fun p => (Chord.via φ p.1, p.2)

theorem timedVia_fst (L : List (Chord a × ℕ)) :
    (timedVia φ L).map Prod.fst = (L.map Prod.fst).map (Chord.via φ) := by
  simp [timedVia]

theorem near_fst {L : List (Chord a × ℕ)} (hL : ∀ p ∈ L, NearC p.1) :
    ∀ c ∈ L.map Prod.fst, NearC c := by
  intro c hc; simp only [List.mem_map] at hc; obtain ⟨p, hp, rfl⟩ := hc; exact hL p hp

theorem Faithful.timedHomeScore_via (hf : Faithful φ g) (b : ℕ) {k : Key a} (hk : NearK k)
    (L : List (Chord a × ℕ)) (hL : ∀ p ∈ L, NearC p.1) :
    timedHomeScore g b (Key.via φ k) (timedVia φ L) = timedHomeScore 1 b k L := by
  unfold timedHomeScore
  rw [timedVia_fst, hf.homeScoreCore_via hk _ (near_fst hL)]
  congr 1
  · congr 1
    simp only [timedVia, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp, hf.via_eq_tonic hk (hL p hp)]
  · cases L with
    | nil => rfl
    | cons p L =>
      simp only [timedVia, List.map_cons, List.head?_cons, hf.via_eq_tonic hk (hL p (by simp))]

theorem Faithful.orderedScore_via (hf : Faithful φ g) {k : Key a} (hk : NearK k)
    (L : List (Chord a × ℕ)) (hL : ∀ p ∈ L, NearC p.1) :
    orderedScore g (Key.via φ k) (timedVia φ L) = orderedScore 1 k L := by
  unfold orderedScore
  rw [timedVia_fst, hf.homeScoreCore_via hk _ (near_fst hL)]
  have hc : cyclicPairs ((L.map Prod.fst).map (Chord.via φ)) =
      (cyclicPairs (L.map Prod.fst)).map fun p => (Chord.via φ p.1, Chord.via φ p.2) := by
    simp only [cyclicPairs, ← List.map_rotate, List.zip_map]
    rfl
  have hl := near_fst hL
  have lasts : (((timedVia φ L).filter (·.1 = (Key.via φ k).tonicChord)).map
      (fun x => (x.2 : ℤ))).sum = ((L.filter (·.1 = k.tonicChord)).map (fun x => (x.2 : ℤ))).sum := by
    simp only [timedVia, List.filter_map, List.map_map]
    congr 2
    apply List.filter_congr
    intro p hp
    simp only [Function.comp, hf.via_eq_tonic hk (hL p hp)]
  have arrivals : ((cyclicPairs ((L.map Prod.fst).map (Chord.via φ))).filter fun p =>
      p.2 = (Key.via φ k).tonicChord ∧ (p.1.root - p.2.root = iv g (-1) ∨
        (p.1.root - p.2.root = iv g 1 ∧ p.1.q.family = .major))).length =
      ((cyclicPairs (L.map Prod.fst)).filter fun p =>
      p.2 = k.tonicChord ∧ (p.1.root - p.2.root = iv 1 (-1) ∨
        (p.1.root - p.2.root = iv 1 1 ∧ p.1.q.family = .major))).length := by
    rw [hc, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro p hp
    have h1 := hl p.1 (List.of_mem_zip hp).1
    have h2 := hl p.2 (List.mem_rotate.1 (List.of_mem_zip hp).2)
    simp only [Function.comp, hf.via_eq_tonic hk h2]
    simp only [Chord.via, hf.sub_eq_near h1 h2 (-1) (by norm_num),
      hf.sub_eq_near h1 h2 1 (by norm_num)]
  simp only [lasts, arrivals]
  cases L with
  | nil => rfl
  | cons p L =>
    simp only [timedVia, List.map_cons, List.head?_cons, hf.via_eq_tonic hk (hL p (by simp))]

end via

/-! ## Keys far from every chord lose -/

section far

variable {n : ℕ} (g : ZMod n)

/-- No chord of `l` has its root in the scale of `k`. -/
def Far (k : Key n) (l : List (Chord n)) : Prop :=
  ∀ c ∈ l, ∀ j ∈ Mode.chain k.mode, c.root - k.tonic ≠ iv g j

theorem zero_mem_quality (q : Quality) : (0 : ℤ) ∈ Quality.chain q := by cases q <;> decide
theorem zero_mem_mode (m : Mode) : (0 : ℤ) ∈ Mode.chain m := by cases m <;> decide

variable {g}

theorem Far.root_ne {k : Key n} {l : List (Chord n)} (h : Far g k l) {c : Chord n} (hc : c ∈ l) :
    c.root ≠ k.tonic := by
  intro e; apply h c hc 0 (zero_mem_mode _); rw [e, sub_self]; simp [iv]

theorem Far.inScale_false {k : Key n} {l : List (Chord n)} (h : Far g k l) {c : Chord n} (hc : c ∈ l) :
    ProgressionClock.inScale g k.mode (c.root - k.tonic) c.q = false := by
  rw [Bool.eq_false_iff]
  intro hs
  simp only [inScale, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.contains_iff_mem] at hs
  obtain ⟨j, hj, e⟩ := hs 0 (zero_mem_quality _)
  apply h c hc j hj
  rw [e]; simp [iv]

theorem Far.homeScoreCore_le {k : Key n} {l : List (Chord n)} (h : Far g k l) :
    homeScoreCore g k l ≤ 0 := by
  unfold homeScoreCore
  have e : (cyclicPairs l).length = l.length := by simp [cyclicPairs]
  have h2 : (l.map fun c => (if ProgressionClock.inScale g k.mode (c.root - k.tonic) c.q then 1
      else -2) + (if c = k.tonicChord then 1 else (0 : ℤ))) = l.map fun _ => (-2 : ℤ) := by
    apply List.map_congr_left
    intro c hc
    have : c ≠ k.tonicChord := fun e => h.root_ne hc (by rw [e]; rfl)
    simp [h.inScale_false hc, this]
  rw [h2]
  refine le_trans (add_le_add (add_le_add (sum_map_le _ _ 2 ?_) le_rfl) (?_ : _ ≤ (0 : ℤ))) ?_
  · intro p hp
    have hp2 : p.2 ∈ l := List.mem_rotate.1 (List.of_mem_zip hp).2
    split
    · split_ifs with a b
      · norm_num
      · exact absurd b.1 (h.root_ne hp2)
      · norm_num
    · norm_num
  · split_ifs <;> norm_num
  · rw [e]; simp

theorem Far.homeScore_le {k : Key n} {l : List (Chord n)} (h : Far g k l) :
    homeScore g k l ≤ 2 := by
  unfold homeScore
  have := h.homeScoreCore_le
  split
  · split_ifs <;> linarith
  · linarith

theorem Far.timedHomeScore_le (b : ℕ) {k : Key n} {L : List (Chord n × ℕ)}
    (h : Far g k (L.map Prod.fst)) : timedHomeScore g b k L ≤ 0 := by
  unfold timedHomeScore
  have h1 := h.homeScoreCore_le
  have ne : ∀ p ∈ L, p.1 ≠ k.tonicChord := fun p hp e =>
    h.root_ne (List.mem_map_of_mem hp) (by rw [e]; rfl)
  have h2 : (L.map fun p => if p.1 = k.tonicChord then ((2 * p.2 / b : ℕ) : ℤ) else 0) =
      L.map fun _ => 0 := List.map_congr_left (fun p hp => by simp [ne p hp])
  rw [h2]
  have h3 : (match L.head? with | some p => if p.1 = k.tonicChord then (2 : ℤ) else 0 | none => 0) = 0 := by
    cases L with
    | nil => rfl
    | cons p L => simp [ne p (by simp)]
  simp only [List.map_const', List.sum_replicate, smul_zero, add_zero]
  cases L with
  | nil => simpa using h1
  | cons p L => simpa [ne p (by simp)] using h1

theorem Far.orderedScore_le {k : Key n} {L : List (Chord n × ℕ)}
    (h : Far g k (L.map Prod.fst)) : orderedScore g k L ≤ 0 := by
  unfold orderedScore
  have h1 := h.homeScoreCore_le
  have ne : ∀ p ∈ L, p.1 ≠ k.tonicChord := fun p hp e =>
    h.root_ne (List.mem_map_of_mem hp) (by rw [e]; rfl)
  have hl : L.filter (·.1 = k.tonicChord) = [] :=
    List.filter_eq_nil_iff.2 (fun p hp => by simp [ne p hp])
  have ha : ((cyclicPairs (L.map Prod.fst)).filter fun p =>
      p.2 = k.tonicChord ∧ (p.1.root - p.2.root = iv g (-1) ∨
        (p.1.root - p.2.root = iv g 1 ∧ p.1.q.family = .major))) = [] := by
    apply List.filter_eq_nil_iff.2
    intro p hp
    have hp2 := List.mem_rotate.1 (List.of_mem_zip hp).2
    have : p.2 ≠ k.tonicChord := fun e => h.root_ne hp2 (by rw [e]; rfl)
    simp [this]
  simp only [hl, ha, List.map_nil, List.sum_nil, List.length_nil]
  cases L with
  | nil => simpa using h1
  | cons p L => simpa [ne p (by simp)] using h1

end far

/-! ## The best key, through a faithful map -/

section best

variable {a n : ℕ} {g : ZMod n} {φ : ZMod a →+ ZMod n}

/-- A key of the clock of `n` is the image of a key within `18` places, or no chord within `12`
places has its root in its scale. -/
theorem Faithful.near_or_far (hf : Faithful φ g) (k' : Key n) (l : List (Chord a))
    (hl : ∀ c ∈ l, NearC c) :
    (∃ w : ℤ, -18 ≤ w ∧ w ≤ 18 ∧ k' = Key.via φ ⟨(w : ZMod a), k'.mode⟩) ∨
      Far g k' (l.map (Chord.via φ)) := by
  by_cases h : ∃ w : ℤ, -18 ≤ w ∧ w ≤ 18 ∧ k'.tonic = φ w
  · obtain ⟨w, h1, h2, e⟩ := h
    exact Or.inl ⟨w, h1, h2, by obtain ⟨t, m⟩ := k'; simp only at e; simp [Key.via, e]⟩
  · right
    intro c hc j hj e
    simp only [List.mem_map] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    obtain ⟨x, hx1, hx2, hx⟩ := hl c hc
    have hjb := mode_chain_bound _ j hj
    apply h
    refine ⟨x - j, by omega, by omega, ?_⟩
    have : k'.tonic = φ c.root - iv g j := by rw [← e]; simp [Chord.via]
    rw [this, hx, ← hf.map_iv, ← map_sub]
    congr 1; simp [iv]

/-- **The best key through `φ`.** If `k0` scores above `2` and strictly above every other key
within `18` places, its image scores strictly above every other key of the clock of `n`, as soon
as the scores agree through `φ` and keys far from the chords score at most `2`. -/
theorem Faithful.best_via (hf : Faithful φ g) (l : List (Chord a)) (hl : ∀ c ∈ l, NearC c)
    (S : Key n → ℤ) (S1 : Key a → ℤ) (k0 : Key a)
    (hS : ∀ k, NearK k → S (Key.via φ k) = S1 k)
    (hfar : ∀ k', Far g k' (l.map (Chord.via φ)) → S k' ≤ 2) (hk0 : NearK k0) (hwin : 2 < S1 k0)
    (hstrict : ∀ w : ℤ, -18 ≤ w → w ≤ 18 → ∀ mo, (⟨w, mo⟩ : Key a) = k0 ∨ S1 ⟨w, mo⟩ < S1 k0) :
    ∀ k', k' ≠ Key.via φ k0 → S k' < S (Key.via φ k0) := by
  intro k' hne
  rw [hS k0 hk0]
  rcases hf.near_or_far k' l hl with ⟨w, h1, h2, e⟩ | hfar'
  · rcases hstrict w h1 h2 k'.mode with h | h
    · exact absurd (by rw [e, h]) hne
    · rw [e, hS _ ⟨w, h1, h2, rfl⟩]; exact h
  · exact lt_of_le_of_lt (hfar k' hfar') hwin

/-- The check on the source: `k0` scores above `2` and strictly above every other key within `18`
places. -/
def bestCheck (S1 : Key a → ℤ) (k0 : Key a) : Bool :=
  decide (2 < S1 k0) && (List.range 37).all fun i => allModes.all fun mo =>
    decide ((⟨(((i : ℤ) - 18 : ℤ) : ZMod a), mo⟩ : Key a) = k0) ||
      decide (S1 ⟨(((i : ℤ) - 18 : ℤ) : ZMod a), mo⟩ < S1 k0)

theorem bestCheck_spec {S1 : Key a → ℤ} {k0 : Key a} (h : bestCheck S1 k0 = true) :
    2 < S1 k0 ∧ ∀ w : ℤ, -18 ≤ w → w ≤ 18 → ∀ mo,
      (⟨w, mo⟩ : Key a) = k0 ∨ S1 ⟨w, mo⟩ < S1 k0 := by
  simp only [bestCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  refine ⟨h.1, fun w h1 h2 mo => ?_⟩
  have := h.2 (w + 18).toNat (by omega) mo (by cases mo <;> simp [allModes])
  have e : (((w + 18).toNat : ℕ) : ℤ) - 18 = w := by omega
  rw [e] at this
  exact this

theorem foldl_best_keys [NeZero n] (s : Key n → ℤ) (k : Key n)
    (h : ∀ k', k' ≠ k → s k' < s k) :
    (allKeys n).foldl (fun best x => match best with
      | none => some x
      | some bx => if s bx < s x then some x else some bx) none = some k :=
  by
  have := foldl_best s k _ none (by simp) (Or.inl (mem_allKeys k)) (fun x _ hx => h x hx)
  convert this using 2
  funext best x
  cases best <;> rfl

end best

/-! ## The checks on the source clock -/

variable {n : ℕ}

/-- The examples of `formHolds` that are not a search for the best key. -/
def formCore (g : ZMod n) : Prop :=
  let C := ch g 0 .maj; let F := ch g (-1) .maj; let G := ch g 1 .maj; let G7 := ch g 1 .dom7
  let Am := ch g 3 .min; let Em := ch g 4 .min; let Dm7 := ch g 2 .min7
  let Am7 := ch g 3 .min7; let D7 := ch g 2 .dom7; let Dm := ch g 2 .min
  let cM : Key n := ⟨0, .major⟩; let gM : Key n := ⟨iv g 1, .major⟩
  let aM : Key n := ⟨iv g 3, .minor⟩
  reading g [C.root', F.root', ⟨C, iv g 1⟩, G7.root', C.root'] = [C, F, G7, G7, C] ∧
    Closes g false cM (reading g [C.root', F.root', ⟨C, iv g 1⟩, G7.root', C.root']) ∧
    Closes g false cM (overPedal 0 C [C.root', ⟨F, 0⟩, ⟨G, 0⟩, C.root']) ∧
    tonicWeight g cM C.root' = 2 ∧ tonicWeight g cM ⟨C, iv g 4⟩ = 1 ∧
    tonicWeight g cM ⟨C, iv g 1⟩ = 0 ∧
    ((List.range 4).map fun t => (pivots g cM ⟨iv g t, .major⟩).length) = [7, 4, 2, 0] ∧
    (pivots g cM aM).length = 7 ∧ pivots g cM gM = [C, Em, G, Am] ∧
    closesBySections g false [(cM, [C, Am, Dm7, G7, C, Em]), (gM, [Em, Am7, D7, G])] = true ∧
    cadenceOf g cM [C, F, G7, C] = .authentic ∧ cadenceOf g cM [C, F, C] = .plagal ∧
    cadenceOf g cM [C, F, G] = .half ∧ cadenceOf g cM [C, F, G7, Am] = .deceptive ∧
    G7 ∈ leftOpen g false cM [C, F, G7, Am] ∧
    IsPeriod g cM [C, F, G] [C, F, G7, C] ∧ ¬ IsPeriod g cM [C, F, G7, C] [C, F, G] ∧
    restsOn g [C, Am, F, G] = [C] ∧ restsOn g [F, Dm, Am, G] = [F]

instance (g : ZMod n) : Decidable (formCore g) := by unfold formCore; infer_instance

/-- The timed loops of the best-key searches, as (place, quality, beats). -/
def timedLoop (g : ZMod n) (P : List (ℤ × Quality × ℕ)) : List (Chord n × ℕ) :=
  P.map fun x => (ch g x.1 x.2.1, x.2.2)

/-- Everything checked on the clock of `a` notes with generator `1`. -/
def formChecks (a : ℕ) : Bool :=
  let one : ZMod a := 1
  decide (formCore one) &&
    bestCheck (fun k => homeScore one k [ch one 3 .min, ch one (-1) .maj, ch one 1 .maj, ch one 3 .min])
      ⟨iv one 3, .minor⟩ &&
    bestCheck (fun k => timedHomeScore one 4 k (timedLoop one [(0, .maj, 4), (-2, .maj, 4)]))
      ⟨0, .mixolydian⟩ &&
    bestCheck (fun k => timedHomeScore one 4 k
      (timedLoop one [(-2, .maj, 4), (-1, .maj, 4), (0, .maj, 8)])) ⟨0, .mixolydian⟩ &&
    bestCheck (fun k => orderedScore one k
      (timedLoop one [(0, .maj, 4), (3, .min, 4), (-1, .maj, 4), (1, .maj, 4)])) ⟨0, .major⟩ &&
    bestCheck (fun k => orderedScore one k
      (timedLoop one [(-1, .maj, 4), (2, .min, 4), (3, .min, 4), (1, .maj, 4)])) ⟨iv one (-1), .lydian⟩ &&
    bestCheck (fun k => orderedScore one k
      (timedLoop one [(-2, .maj, 4), (-1, .maj, 4), (0, .maj, 8)])) ⟨iv one (-2), .lydian⟩

/-! ## From the checks to the examples -/

section assemble

variable {a : ℕ} {g : ZMod n} {φ : ZMod a →+ ZMod n}

theorem Faithful.ch_via (hf : Faithful φ g) (p : ℤ) (q : Quality) :
    Chord.via φ (ch 1 p q) = ch g p q := by
  simp [Chord.via, ch, hf.map_iv]

theorem root'_via (c : Chord a) : SlashChord.via φ c.root' = (Chord.via φ c).root' := rfl
theorem slash_via (c : Chord a) (b : ZMod a) :
    SlashChord.via φ ⟨c, b⟩ = ⟨Chord.via φ c, φ b⟩ := rfl
theorem key_via_zero (m : Mode) : Key.via φ ⟨0, m⟩ = ⟨0, m⟩ := by simp [Key.via]
theorem Faithful.key_via_iv (hf : Faithful φ g) (p : ℤ) (m : Mode) :
    Key.via φ ⟨iv 1 p, m⟩ = ⟨iv g p, m⟩ := by simp [Key.via, hf.map_iv]

theorem timedLoop_via (hf : Faithful φ g) (P : List (ℤ × Quality × ℕ)) :
    timedLoop g P = timedVia φ (timedLoop 1 P) := by
  simp [timedLoop, timedVia, hf.ch_via]

theorem near_ch_true (p : ℤ) (q : Quality) (h : -12 ≤ p ∧ p ≤ 12) :
    NearC (ch (1 : ZMod a) p q) ↔ True :=
  iff_true_intro ⟨p, h.1, h.2, by simp [ch, iv]⟩

theorem near_iv_true (r p : ℤ) (h : -r ≤ p ∧ p ≤ r) : Near r (iv (1 : ZMod a) p) ↔ True :=
  iff_true_intro ⟨p, h.1, h.2, by simp [iv]⟩

theorem near6_iv (p : ℤ) (h : -6 ≤ p ∧ p ≤ 6) : Near 6 (iv (1 : ZMod a) p) :=
  ⟨p, h.1, h.2, by simp [iv]⟩

theorem nearK_iv (p : ℤ) (m : Mode) (h : -12 ≤ p ∧ p ≤ 12) : NearK (⟨iv (1 : ZMod a) p, m⟩ : Key a) :=
  ⟨p, by omega, by omega, by simp [iv]⟩

theorem nearK_zero (m : Mode) : NearK (⟨0, m⟩ : Key a) := near_mono near_zero (by norm_num)

theorem nearC_tonic {k : Key a} (h : Near 12 k.tonic) : NearC k.tonicChord := h

theorem near_overPedal {p : ZMod a} {pc : Chord a} (hpc : NearC pc) {S : List (SlashChord a)}
    (hS : ∀ s ∈ S, NearS s) : ∀ c ∈ overPedal p pc S, NearC c := by
  intro c hc
  simp only [overPedal, List.mem_map] at hc
  obtain ⟨s, hs, rfl⟩ := hc
  split
  · exact hpc
  · exact (hS s hs).1

theorem ch_root (g : ZMod n) (p : ℤ) (q : Quality) : (ch g p q).root = iv g p := rfl

theorem near_zero_true (r : ℤ) (h : 0 ≤ r) : Near r (0 : ZMod a) ↔ True :=
  iff_true_intro (near_mono near_zero h)

/-- Discharges `∀ c ∈ [...], NearC c` and the like for the chords of the examples. -/
macro "near_tac" : tactic => `(tactic| (simp (disch := norm_num) only [List.forall_mem_cons,
  List.not_mem_nil, IsEmpty.forall_iff, implies_true, forall_const, NearS, Chord.root', ch_root,
  near_ch_true, near_iv_true, near_zero_true, and_true, true_and, and_self, Prod.fst, Prod.snd,
  timedLoop, List.map_cons, List.map_nil]))

/-- **The checks on the source clock give the form examples** on the clock of `g`. -/
theorem Faithful.formHolds_of_checks [NeZero n] (hf : Faithful φ g) (h : formChecks a = true) :
    formHolds g := by
  simp only [formChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := h
  simp only [formCore] at hc
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19⟩ := hc
  simp only [formHolds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have := hf.reading_via [(ch (1 : ZMod a) (0) .maj).root', (ch (1 : ZMod a) (-1) .maj).root', ⟨(ch (1 : ZMod a) (0) .maj), iv (1 : ZMod a) 1⟩, (ch (1 : ZMod a) (1) .dom7).root', (ch (1 : ZMod a) (0) .maj).root'] (by near_tac)
    rw [r1] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have e := hf.reading_via [(ch (1 : ZMod a) (0) .maj).root', (ch (1 : ZMod a) (-1) .maj).root', ⟨(ch (1 : ZMod a) (0) .maj), iv (1 : ZMod a) 1⟩, (ch (1 : ZMod a) (1) .dom7).root', (ch (1 : ZMod a) (0) .maj).root'] (by near_tac)
    rw [r1] at e
    simp only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] at e
    rw [e]
    have := (hf.closes_via false (nearK_zero _) (nearC_tonic (near_mono near_zero (by norm_num))) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (0) .maj)] (by near_tac)).2 (by rw [← r1]; exact r2)
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have e := hf.overPedal_via (near_mono near_zero (by norm_num)) (ch (1 : ZMod a) (0) .maj) [(ch (1 : ZMod a) (0) .maj).root', ⟨(ch (1 : ZMod a) (-1) .maj), 0⟩, ⟨(ch (1 : ZMod a) (1) .maj), 0⟩, (ch (1 : ZMod a) (0) .maj).root'] (by near_tac)
    have := (hf.closes_via false (nearK_zero _) (nearC_tonic (near_mono near_zero (by norm_num))) _
      (near_overPedal (by near_tac) (by near_tac))).2 r3
    rw [← e] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.tonicWeight_via (k := (⟨0, .major⟩ : Key a)) (nearC_tonic (near_mono near_zero (by norm_num))) (s := (ch (1 : ZMod a) (0) .maj).root') (by near_tac)
    rw [r4] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.tonicWeight_via (k := (⟨0, .major⟩ : Key a)) (nearC_tonic (near_mono near_zero (by norm_num))) (s := ⟨(ch (1 : ZMod a) (0) .maj), iv (1 : ZMod a) 4⟩) (by near_tac)
    rw [r5] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.tonicWeight_via (k := (⟨0, .major⟩ : Key a)) (nearC_tonic (near_mono near_zero (by norm_num))) (s := ⟨(ch (1 : ZMod a) (0) .maj), iv (1 : ZMod a) 1⟩) (by near_tac)
    rw [r6] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · rw [← r7]
    apply List.map_congr_left
    intro t ht
    have ht' : 0 ≤ t ∧ t < 4 := by
      simp at ht; obtain ⟨b, hb, rfl⟩ := ht; omega
    have := hf.pivots_via (k := (⟨0, .major⟩ : Key a)) (k' := ⟨iv (1 : ZMod a) t, .major⟩) (near_mono near_zero (by norm_num))
      (near6_iv _ ⟨by omega, by omega⟩)
    simp only [key_via_zero, hf.key_via_iv] at this
    rw [this, List.length_map]
  · have := hf.pivots_via (k := (⟨0, .major⟩ : Key a)) (k' := (⟨iv (1 : ZMod a) 3, .minor⟩ : Key a)) (near_mono near_zero (by norm_num))
      (near6_iv _ (by norm_num))
    simp only [key_via_zero, hf.key_via_iv] at this
    rw [this, List.length_map, r8]
  · have := hf.pivots_via (k := (⟨0, .major⟩ : Key a)) (k' := (⟨iv (1 : ZMod a) 1, .major⟩ : Key a)) (near_mono near_zero (by norm_num))
      (near6_iv _ (by norm_num))
    rw [r9] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.closesBySections_via false [((⟨0, .major⟩ : Key a), [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (3) .min), (ch (1 : ZMod a) (2) .min7), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (4) .min)]), ((⟨iv (1 : ZMod a) 1, .major⟩ : Key a), [(ch (1 : ZMod a) (4) .min), (ch (1 : ZMod a) (3) .min7), (ch (1 : ZMod a) (2) .dom7), (ch (1 : ZMod a) (1) .maj)])]
      (by near_tac)
    rw [r10] at this
    simpa only [sectionsVia, List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have hl : ∀ c ∈ [ch (1 : ZMod a) 3 .min, ch (1 : ZMod a) (-1) .maj, ch (1 : ZMod a) 1 .maj, ch (1 : ZMod a) 3 .min], NearC c := by
      near_tac
    have bc := bestCheck_spec b1
    have key := hf.best_via _ hl (fun k => homeScore g k ([ch (1 : ZMod a) 3 .min, ch (1 : ZMod a) (-1) .maj,
      ch (1 : ZMod a) 1 .maj, ch (1 : ZMod a) 3 .min].map (Chord.via φ))) _ (⟨iv (1 : ZMod a) 3, .minor⟩ : Key a)
      (fun k hk => hf.homeScore_via hk _ hl) (fun k' hk' => hk'.homeScore_le)
      (nearK_iv _ _ (by norm_num)) bc.1 bc.2
    simp only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv, key_via_zero, timedVia, timedLoop] at key
    unfold impliedHome
    have := foldl_best_keys _ _ key
    convert this using 2
  · have hL : ∀ p ∈ timedLoop (1 : ZMod a) [(0, .maj, 4), (-2, .maj, 4)], NearC p.1 := by near_tac
    have bc := bestCheck_spec b2
    have key := hf.best_via _ (near_fst hL) (fun k => timedHomeScore g 4 k (timedVia φ (timedLoop (1 : ZMod a) [(0, .maj, 4), (-2, .maj, 4)]))) _ (⟨0, .mixolydian⟩ : Key a)
      (fun k hk => hf.timedHomeScore_via 4 hk _ hL) (fun k' hk' => le_trans (Far.timedHomeScore_le 4 (by rw [timedVia_fst]; exact hk')) (by norm_num)) (nearK_zero _) bc.1 bc.2
    simp only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv, key_via_zero, timedVia, timedLoop] at key
    unfold timedHome
    have := foldl_best_keys _ _ key
    convert this using 2
  · have hL : ∀ p ∈ timedLoop (1 : ZMod a) [(-2, .maj, 4), (-1, .maj, 4), (0, .maj, 8)], NearC p.1 := by near_tac
    have bc := bestCheck_spec b3
    have key := hf.best_via _ (near_fst hL) (fun k => timedHomeScore g 4 k (timedVia φ (timedLoop (1 : ZMod a) [(-2, .maj, 4), (-1, .maj, 4), (0, .maj, 8)]))) _ (⟨0, .mixolydian⟩ : Key a)
      (fun k hk => hf.timedHomeScore_via 4 hk _ hL) (fun k' hk' => le_trans (Far.timedHomeScore_le 4 (by rw [timedVia_fst]; exact hk')) (by norm_num)) (nearK_zero _) bc.1 bc.2
    simp only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv, key_via_zero, timedVia, timedLoop] at key
    unfold timedHome
    have := foldl_best_keys _ _ key
    convert this using 2
  · have := hf.cadenceOf_via (nearK_zero (a := a) .major) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (0) .maj)] (by near_tac)
    rw [r11] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.cadenceOf_via (nearK_zero (a := a) .major) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (0) .maj)] (by near_tac)
    rw [r12] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.cadenceOf_via (nearK_zero (a := a) .major) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .maj)] (by near_tac)
    rw [r13] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.cadenceOf_via (nearK_zero (a := a) .major) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (3) .min)] (by near_tac)
    rw [r14] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.leftOpen_via false (nearK_zero (a := a) .major) (nearC_tonic (near_mono near_zero (by norm_num))) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (3) .min)]
      (by near_tac)
    have m := (hf.mem_via (L := leftOpen 1 false (⟨0, .major⟩ : Key a) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (3) .min)])
      (fun c hc => near_mono (near_leftOpen (by near_tac) c hc) (by norm_num))
      (c := (ch (1 : ZMod a) (1) .dom7)) (by near_tac)).2 r15
    rw [← this] at m
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using m
  · have := (hf.isPeriod_via (nearK_zero (a := a) .major) (nearC_tonic (near_mono near_zero (by norm_num))) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .maj)] [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (0) .maj)]
      (by near_tac) (by near_tac)).2 r16
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := (hf.isPeriod_via (nearK_zero (a := a) .major) (nearC_tonic (near_mono near_zero (by norm_num))) [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .dom7), (ch (1 : ZMod a) (0) .maj)] [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .maj)]
      (by near_tac) (by near_tac))
    rw [← not_iff_not] at this
    have := this.2 r17
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have := hf.restsOn_via [(ch (1 : ZMod a) (0) .maj), (ch (1 : ZMod a) (3) .min), (ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (1) .maj)] (by near_tac)
    rw [r18] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have hL : ∀ p ∈ timedLoop (1 : ZMod a) [(0, .maj, 4), (3, .min, 4), (-1, .maj, 4), (1, .maj, 4)], NearC p.1 := by near_tac
    have bc := bestCheck_spec b4
    have key := hf.best_via _ (near_fst hL) (fun k => orderedScore g k (timedVia φ (timedLoop (1 : ZMod a) [(0, .maj, 4), (3, .min, 4), (-1, .maj, 4), (1, .maj, 4)]))) _ (⟨0, .major⟩ : Key a)
      (fun k hk => hf.orderedScore_via hk _ hL) (fun k' hk' => le_trans (Far.orderedScore_le (by rw [timedVia_fst]; exact hk')) (by norm_num)) (nearK_zero _) bc.1 bc.2
    simp only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv, key_via_zero, timedVia, timedLoop] at key
    unfold orderedHome
    have := foldl_best_keys _ _ key
    convert this using 2
  · have := hf.restsOn_via [(ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (2) .min), (ch (1 : ZMod a) (3) .min), (ch (1 : ZMod a) (1) .maj)] (by near_tac)
    rw [r19] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · have hL : ∀ p ∈ timedLoop (1 : ZMod a) [(-1, .maj, 4), (2, .min, 4), (3, .min, 4), (1, .maj, 4)], NearC p.1 := by near_tac
    have bc := bestCheck_spec b5
    have key := hf.best_via _ (near_fst hL) (fun k => orderedScore g k (timedVia φ (timedLoop (1 : ZMod a) [(-1, .maj, 4), (2, .min, 4), (3, .min, 4), (1, .maj, 4)]))) _ (⟨iv (1 : ZMod a) (-1), .lydian⟩ : Key a)
      (fun k hk => hf.orderedScore_via hk _ hL) (fun k' hk' => le_trans (Far.orderedScore_le (by rw [timedVia_fst]; exact hk')) (by norm_num)) (nearK_iv _ _ (by norm_num)) bc.1 bc.2
    simp only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv, key_via_zero, timedVia, timedLoop] at key
    unfold orderedHome
    have := foldl_best_keys _ _ key
    convert this using 2
  · have hL : ∀ p ∈ timedLoop (1 : ZMod a) [(-2, .maj, 4), (-1, .maj, 4), (0, .maj, 8)], NearC p.1 := by near_tac
    have bc := bestCheck_spec b6
    have key := hf.best_via _ (near_fst hL) (fun k => orderedScore g k (timedVia φ (timedLoop (1 : ZMod a) [(-2, .maj, 4), (-1, .maj, 4), (0, .maj, 8)]))) _ (⟨iv (1 : ZMod a) (-2), .lydian⟩ : Key a)
      (fun k hk => hf.orderedScore_via hk _ hL) (fun k' hk' => le_trans (Far.orderedScore_le (by rw [timedVia_fst]; exact hk')) (by norm_num)) (nearK_iv _ _ (by norm_num)) bc.1 bc.2
    simp only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv, key_via_zero, timedVia, timedLoop] at key
    unfold orderedHome
    have := foldl_best_keys _ _ key
    convert this using 2

end assemble

/-! ## Every clock -/

theorem faithful_chainMap (g : ZMod n) : Faithful (chainMap g) g where
  one := by simpa [iv] using chainMap_iv g 1
  zero := fun w _ _ h => chainMap_injective g (by rw [h, map_zero])

/-- The integers (the clock of `0` notes) read along the chain of `g`: `w ↦ w • g`. -/
def intMap (g : ZMod n) : ZMod 0 →+ ZMod n where
  toFun x := iv g (x : ℤ)
  map_zero' := by show iv g 0 = 0; simp [iv]
  map_add' x y := by
    show iv g ((x : ℤ) + (y : ℤ)) = iv g x + iv g y
    exact (iv_add' g (x : ℤ) (y : ℤ)).symm

/-- On a clock where `g` takes at least 46 moves to go round, the integers are read faithfully. -/
theorem faithful_int (g : ZMod n) (h : 46 ≤ addOrderOf g) : Faithful (intMap g) g where
  one := by show iv g 1 = g; simp [iv]
  zero := fun w h1 h2 hw => by
    change iv g w = 0 at hw
    show w = 0
    rw [iv_eq_zero] at hw
    exact Int.eq_zero_of_abs_lt_dvd hw (by rw [abs_lt]; constructor <;> omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The check on the integers. -/
theorem formChecks_int : formChecks 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The check on every clock of 9 to 45 notes. -/
theorem formChecks_small (m : ℕ) (h1 : 9 ≤ m) (h2 : m ≤ 45) : formChecks m = true := by
  interval_cases m <;> decide +kernel

/-- **The form examples on every clock**: on any note clock and with any generator going round in
at least 9 moves, the bass, sections, phrase endings and loop readings of `formHolds` come out as
on 12 notes. -/
theorem form_of_order [NeZero n] (g : ZMod n) (h : 9 ≤ addOrderOf g) : formHolds g := by
  by_cases hl : 46 ≤ addOrderOf g
  · exact (faithful_int g hl).formHolds_of_checks formChecks_int
  · exact (faithful_chainMap g).formHolds_of_checks (formChecks_small _ h (by omega))

end ProgressionClock

end
