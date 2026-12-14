module

public import MusicConjectures.Harmony.HarmonyClock
public import MusicConjectures.Harmony.EndingsByOrder
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.ZMod.ValMinAbs


/-!
# The metre-weighted homes on every note clock

`HarmonyClock.metreHome` picks, among all `6 n` keys of a clock of `n` notes, the key with the best
metre-weighted score (`Form.lean`: the metric mass of the tonic chord, then the home score). On 12,
19 and 31 notes it finds the same home for six loops (`metreHome_twelve`, …). This file proves it
for every clock and every generator that goes round in at least 8 moves
(`metreHomes_of_order`). Below 8 moves some of the six loops find another home (computed, not
stated here).

The argument has four steps.

* **A strict best key wins** (`metreHome_eq`). A key with no chord of the loop on its tonic has
  no metric mass and scores at most 8 per chord (`score_le_of_no_root`); so it is enough to
  compare the winner with the keys on the roots of the chords, at most 6 per chord.
* **The chain of the generator is a clock of its own** (`chainMap`): `x ↦ x • g` from
  `ZMod (addOrderOf g)` (generator 1) into `ZMod n` is injective and sends places to places, so
  every rule of the pile, every scale test and the whole score are the same on both sides
  (`dep_along`, `score_along`). Keys off the chain never hold a chord root.
* **Large orders read like 61** (`metreCheck_cast`): on a clock of order at least 61 with
  generator 1, every test compares integers between −30 and 30, so it has the same answer on the
  clock of 61.
* **Each order from 8 to 61 is computed** (`metreChecks`).
-/

@[expose] public section

noncomputable section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

variable {n : ℕ} (g : ZMod n)

/-- The chain of `g` as a copy of the clock of its order: `x ↦ x • g`, from `ZMod (addOrderOf g)`
(with generator 1) into `ZMod n`. -/
def chainMap : ZMod (addOrderOf g) →+ ZMod n :=
  ZMod.lift _ ⟨zmultiplesHom _ g, by simp; rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero g⟩

theorem chainMap_iv (p : ℤ) : chainMap g (iv 1 p) = iv g p := by
  simp [chainMap, iv]

theorem chainMap_injective : Function.Injective (chainMap g) := by
  rw [chainMap, ZMod.lift_injective]
  intro m hm
  simp only [zmultiplesHom_apply] at hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm

/-- A chord carried along the map. -/
def Chord.along (c : Chord (addOrderOf g)) : Chord n := ⟨chainMap g c.root, c.q⟩
def Key.along (k : Key (addOrderOf g)) : Key n := ⟨chainMap g k.tonic, k.mode⟩

theorem ch_along (p : ℤ) (q : Quality) : Chord.along g (ch 1 p q) = ch g p q := by
  simp [Chord.along, ch, chainMap_iv]

variable {g}

theorem along_eq_iff {a b : ZMod (addOrderOf g)} : chainMap g a = chainMap g b ↔ a = b :=
  (chainMap_injective g).eq_iff

theorem contains_along (L : List ℤ) (x : ZMod (addOrderOf g)) :
    (L.map (iv g)).contains (chainMap g x) = (L.map (iv 1)).contains x := by
  have e : ∀ p, iv g p = chainMap g (iv 1 p) := fun p => (chainMap_iv g p).symm
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  simp only [List.mem_map, e, along_eq_iff]

theorem inScale_along (m : Mode) (a : ZMod (addOrderOf g)) (q : Quality) :
    inScale g m (chainMap g a) q = inScale 1 m a q := by
  have e : ∀ p, iv g p = chainMap g (iv 1 p) := fun p => (chainMap_iv g p).symm
  simp only [inScale, List.all_map]
  congr 1
  funext i
  simp only [Function.comp, e, ← map_add, contains_along]

theorem depRel_along (pop : Bool) (m : Mode) (d ry rx : ZMod (addOrderOf g)) (qy qx : Quality) :
    depRel g pop m (chainMap g d) (chainMap g ry) (chainMap g rx) qy qx =
      depRel 1 pop m d ry rx qy qx := by
  have e : ∀ p, iv g p = chainMap g (iv 1 p) := fun p => (chainMap_iv g p).symm
  simp only [depRel, inScale_along, e, along_eq_iff]

theorem dep_along (pop : Bool) (k : Key (addOrderOf g)) (y x : Chord (addOrderOf g)) :
    dep g pop (Key.along g k) (Chord.along g y) (Chord.along g x) = dep 1 pop k y x := by
  simp only [dep, Key.along, Chord.along, ← map_sub, depRel_along]

/-! ## The key the metre picks: a strict best key wins -/

variable (g)

theorem mem_allKeys [NeZero n] (k : Key n) : k ∈ allKeys n := by
  obtain ⟨t, m⟩ := k
  simp only [allKeys, List.mem_flatMap]
  refine ⟨t, ?_, by cases m <;> simp⟩
  simpa using ⟨t.val, ZMod.val_lt t, (ZMod.natCast_zmod_val t).symm⟩

theorem foldl_best {α : Type} (s : α → ℤ) (k : α) (L : List α) (b : Option α)
    (hb : ∀ x, b = some x → x ≠ k → s x < s k) (hk : k ∈ L ∨ b = some k)
    (hL : ∀ x ∈ L, x ≠ k → s x < s k) :
    L.foldl (fun best x => match best with
      | none => some x
      | some bx => if s bx < s x then some x else some bx) b = some k := by
  induction L generalizing b with
  | nil => simpa using hk
  | cons y L ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro x hx hxk
      rcases b with _ | bx
      · simp only [Option.some.injEq] at hx; subst hx; exact hL _ (by simp) hxk
      · simp only at hx
        split_ifs at hx with h
        · simp only [Option.some.injEq] at hx; subst hx; exact hL _ (by simp) hxk
        · simp only [Option.some.injEq] at hx; subst hx; exact hb _ rfl hxk
    · rcases hk with hk | hk
      · rcases List.mem_cons.1 hk with rfl | hk
        · right
          rcases b with _ | bx
          · rfl
          · by_cases hbk : bx = k
            · subst hbk; simp
            · simp [hb bx rfl hbk]
        · exact Or.inl hk
      · subst hk
        simp only
        by_cases hyk : y = k
        · subst hyk; simp
        · right; simp [not_lt.2 (le_of_lt (hL y (by simp) hyk))]
    · intro x hx hxk; exact hL x (List.mem_cons_of_mem _ hx) hxk

theorem sum_map_le {α : Type} (L : List α) (f : α → ℤ) (c : ℤ) (h : ∀ x ∈ L, f x ≤ c) :
    (L.map f).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h x (by simp)
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    push_cast; linarith

/-- The home score is at most 8 per chord: 6 per step of the loop and 2 per chord. -/
theorem homeScoreCore_le (k : Key n) (l : List (Chord n)) :
    homeScoreCore g k l ≤ 8 * l.length := by
  unfold homeScoreCore
  have e : (cyclicPairs l).length = l.length := by simp [cyclicPairs]
  refine le_trans (add_le_add (add_le_add (sum_map_le _ _ 6 ?_) (sum_map_le _ _ 2 ?_))
    (?_ : _ ≤ (0 : ℤ))) ?_
  · intro p _
    split
    · split_ifs <;> norm_num
    · norm_num
  · intro c _
    split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · rw [e]; linarith

/-- **A key without any chord on its tonic scores at most `8` per chord**: it has no metric mass. -/
theorem score_le_of_no_root (b : ℕ) (k : Key n) (l : List (Chord n × ℕ))
    (h : ∀ p ∈ l, p.1.root ≠ k.tonic) : metreHomeScore g b k l ≤ 8 * l.length := by
  have hm : metricMass b k l = 0 := by
    unfold metricMass
    rw [List.filter_eq_nil_iff.2]
    · rfl
    · intro p hp
      have := h p.1 (List.of_mem_zip hp).1
      simp [Key.isTonicLike, this]
  unfold metreHomeScore
  rw [hm]
  have := homeScoreCore_le g k (l.map Prod.fst)
  simpa using this

/-- **The metre picks `k`** when `k` scores more than 8 per chord and more than every other key
with a chord on its tonic. -/
theorem metreHome_eq [NeZero n] (b : ℕ) (l : List (Chord n × ℕ)) (k : Key n)
    (hW : 8 * (l.length : ℤ) < metreHomeScore g b k l)
    (hk : ∀ k' : Key n, k' ≠ k → (∃ p ∈ l, p.1.root = k'.tonic) →
      metreHomeScore g b k' l < metreHomeScore g b k l) :
    metreHome g b l = some k := by
  unfold metreHome
  have hL : ∀ x ∈ allKeys n, x ≠ k → metreHomeScore g b x l < metreHomeScore g b k l := by
    intro x _ hxk
    by_cases hr : ∃ p ∈ l, p.1.root = x.tonic
    · exact hk x hxk hr
    · simp only [not_exists, not_and] at hr
      exact lt_of_le_of_lt (score_le_of_no_root g b x l hr) hW
  have := foldl_best (fun k => metreHomeScore g b k l) k _ none (by simp)
    (Or.inl (mem_allKeys k)) hL
  convert this using 2
  funext best x
  cases best <;> rfl

/-! ## Carrying the score along a map of chords -/

variable {g}

section map

variable {M N : ℕ} (gM : ZMod M) (gN : ZMod N) (f : Chord M → Chord N) (k : Key M) (k' : Key N)

theorem metricMass_map (b : ℕ) (L : List (Chord M × ℕ))
    (hroot : ∀ c ∈ L, (f c.1).root = k'.tonic ↔ c.1.root = k.tonic)
    (hq : ∀ c ∈ L, (f c.1).q = c.1.q) (hmode : k'.mode = k.mode) :
    metricMass b k' (L.map fun p => (f p.1, p.2)) = metricMass b k L := by
  unfold metricMass
  have : (L.map fun p => (f p.1, p.2)).map Prod.snd = L.map Prod.snd := by simp
  rw [this]
  clear this
  generalize Metre.onsets 0 (L.map Prod.snd) = os
  induction L generalizing os with
  | nil => simp
  | cons p L ih =>
    cases os with
    | nil => simp
    | cons o os =>
      simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
      have hr := hroot p (by simp)
      have hq1 := hq p (by simp)
      have e : k'.isTonicLike (f p.1) = k.isTonicLike p.1 := by
        simp only [Key.isTonicLike, hq1, hmode]
        by_cases h : p.1.root = k.tonic
        · simp [h, hr.2 h]
        · simp [h, mt hr.1 h]
      have ih' := ih (fun c hc => hroot c (by simp [hc])) (fun c hc => hq c (by simp [hc])) os
      rw [e]
      split <;> simp_all

theorem homeScoreCore_map (L : List (Chord M))
    (hdep : ∀ c ∈ L, ∀ c' ∈ L, dep gN true k' (f c) (f c') = dep gM true k c c')
    (heq : ∀ c ∈ L, ∀ c' ∈ L, f c = f c' ↔ c = c')
    (hroot : ∀ c ∈ L, (f c).root = k'.tonic ↔ c.root = k.tonic)
    (hq : ∀ c ∈ L, (f c).q = c.q) (hmode : k'.mode = k.mode)
    (hton : ∀ c ∈ L, f c = k'.tonicChord ↔ c = k.tonicChord)
    (hscale : ∀ c ∈ L, inScale gN k'.mode ((f c).root - k'.tonic) (f c).q =
      inScale gM k.mode (c.root - k.tonic) c.q) :
    homeScoreCore gN k' (L.map f) = homeScoreCore gM k L := by
  unfold homeScoreCore
  have hc : cyclicPairs (L.map f) = (cyclicPairs L).map fun p => (f p.1, f p.2) := by
    simp only [cyclicPairs, ← List.map_rotate, List.zip_map]
    rfl
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg List.sum ?_) (congrArg List.sum ?_)) ?_
  · rw [hc, List.map_map]
    apply List.map_congr_left
    intro p hp
    have hp1 : p.1 ∈ L := (List.of_mem_zip hp).1
    have hp2 : p.2 ∈ L := List.mem_rotate.1 (List.of_mem_zip hp).2
    simp only [Function.comp, hdep p.1 hp1 p.2 hp2]
    have h1 := heq p.1 hp1 p.2 hp2
    have h2 := hroot p.2 hp2
    have h3 := hq p.2 hp2
    split
    · simp only [h3, hmode]
      by_cases a : p.1 = p.2
      · simp [a]
      · have a' : f p.1 ≠ f p.2 := mt h1.1 a
        by_cases b2 : p.2.root = k.tonic
        · simp [a, a', b2, h2.2 b2]
        · simp [a, a', b2, mt h2.1 b2]
    · rfl
  · rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp, hscale c hc]
    have := hton c hc
    by_cases a : c = k.tonicChord
    · rw [ite_eq_left a, ite_eq_left (this.2 a)]
    · rw [ite_eq_right a, ite_eq_right (mt this.1 a)]
  · simp only [hmode]

end map

theorem metreHomeScore_map {M N : ℕ} (gM : ZMod M) (gN : ZMod N) (f : Chord M → Chord N)
    (k : Key M) (k' : Key N) (b : ℕ) (L : List (Chord M × ℕ))
    (hdep : ∀ c ∈ L, ∀ c' ∈ L, dep gN true k' (f c.1) (f c'.1) = dep gM true k c.1 c'.1)
    (heq : ∀ c ∈ L, ∀ c' ∈ L, f c.1 = f c'.1 ↔ c.1 = c'.1)
    (hroot : ∀ c ∈ L, (f c.1).root = k'.tonic ↔ c.1.root = k.tonic)
    (hq : ∀ c ∈ L, (f c.1).q = c.1.q) (hmode : k'.mode = k.mode)
    (hton : ∀ c ∈ L, f c.1 = k'.tonicChord ↔ c.1 = k.tonicChord)
    (hscale : ∀ c ∈ L, inScale gN k'.mode ((f c.1).root - k'.tonic) (f c.1).q =
      inScale gM k.mode (c.1.root - k.tonic) c.1.q) :
    metreHomeScore gN b k' (L.map fun p => (f p.1, p.2)) = metreHomeScore gM b k L := by
  unfold metreHomeScore
  rw [metricMass_map f k k' b L hroot hq hmode]
  have e : (L.map fun p => (f p.1, p.2)).map Prod.fst = (L.map Prod.fst).map f := by simp
  rw [e, homeScoreCore_map gM gN f k k' (L.map Prod.fst)]
  all_goals first
    | (intro c hc c' hc'; simp only [List.mem_map] at hc hc'
       obtain ⟨p, hp, rfl⟩ := hc; obtain ⟨p', hp', rfl⟩ := hc'
       first | exact hdep p hp p' hp' | exact heq p hp p' hp')
    | (intro c hc; simp only [List.mem_map] at hc; obtain ⟨p, hp, rfl⟩ := hc
       first | exact hroot p hp | exact hq p hp | exact hton p hp | exact hscale p hp)
    | exact hmode

/-! ## The examples as data -/

/-- A loop given by places on the chain, qualities and durations. -/
def loopOf (g : ZMod n) (P : List (ℤ × Quality × ℕ)) : List (Chord n × ℕ) :=
  P.map fun x => (ch g x.1 x.2.1, x.2.2)

/-- The six modes. -/
def allModes : List Mode := [.major, .minor, .mixolydian, .dorian, .lydian, .phrygian]

/-- The finite check on a clock: the key on place `a` in mode `m` scores more than 8 per chord
and more than every other key on the root of a chord of the loop. -/
def metreCheck (g : ZMod n) (b : ℕ) (P : List (ℤ × Quality × ℕ)) (a : ℤ) (m : Mode) : Bool :=
  decide (8 * (P.length : ℤ) < metreHomeScore g b ⟨iv g a, m⟩ (loopOf g P)) &&
    P.all fun x => allModes.all fun mo =>
      decide ((⟨iv g x.1, mo⟩ : Key n) = ⟨iv g a, m⟩) ||
        decide (metreHomeScore g b ⟨iv g x.1, mo⟩ (loopOf g P) <
          metreHomeScore g b ⟨iv g a, m⟩ (loopOf g P))

/-! ## From the check on the clock of the order to the clock itself -/

theorem along_inj (a b : Chord (addOrderOf g)) : Chord.along g a = Chord.along g b ↔ a = b := by
  obtain ⟨r, q⟩ := a; obtain ⟨r', q'⟩ := b
  simp [Chord.along, along_eq_iff]

variable (g) in
theorem score_along (k : Key (addOrderOf g)) (b : ℕ) (L : List (Chord (addOrderOf g) × ℕ)) :
    metreHomeScore g b (Key.along g k) (L.map fun p => (Chord.along g p.1, p.2)) =
      metreHomeScore 1 b k L := by
  apply metreHomeScore_map
  · intro c _ c' _; exact dep_along true k c.1 c'.1
  · intro c _ c' _; exact along_inj _ _
  · intro c _; exact along_eq_iff
  · intro c _; rfl
  · rfl
  · intro c _
    have e : (Key.along g k).tonicChord = Chord.along g k.tonicChord := rfl
    rw [e]; exact along_inj _ _
  · intro c _
    simp only [Chord.along, Key.along, ← map_sub, inScale_along]

theorem loopOf_along (P : List (ℤ × Quality × ℕ)) :
    loopOf g P = (loopOf (1 : ZMod (addOrderOf g)) P).map fun p => (Chord.along g p.1, p.2) := by
  simp [loopOf, ch_along]

/-- **The check on the clock of the order of `g`, with generator 1, gives the metre's key on the
clock of `g`.** -/
theorem metreHome_of_check [NeZero n] (b : ℕ) (P : List (ℤ × Quality × ℕ)) (a : ℤ) (m : Mode)
    [NeZero (addOrderOf g)] (hc : metreCheck (1 : ZMod (addOrderOf g)) b P a m = true) :
    metreHome g b (loopOf g P) = some ⟨iv g a, m⟩ := by
  have ek : (⟨iv g a, m⟩ : Key n) = Key.along g ⟨iv 1 a, m⟩ := by
    simp [Key.along, chainMap_iv]
  simp only [metreCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hc
  obtain ⟨hW, hk⟩ := hc
  rw [ek]
  apply metreHome_eq
  · rw [loopOf_along, score_along]
    simpa [loopOf] using hW
  · intro k' hne hr
    obtain ⟨p, hp, hpr⟩ := hr
    simp only [loopOf, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have ek' : k' = Key.along g ⟨iv 1 x.1, k'.mode⟩ := by
      obtain ⟨t, mo⟩ := k'
      simp only [ch] at hpr
      simp [Key.along, chainMap_iv, ← hpr]
    rw [ek', loopOf_along, score_along, score_along]
    have := hk x hx k'.mode (by cases h : k'.mode <;> simp [allModes])
    rcases this with h | h
    · exfalso; apply hne; rw [ek', h]
    · exact h

/-! ## Large orders: every clock of order at least 61 reads like the clock of 61 -/

section cast

variable {M : ℕ}

theorem cast_eq_small (hM : 61 ≤ M) {x y : ℤ} (hx : -30 ≤ x) (hx' : x ≤ 30) (hy : -30 ≤ y)
    (hy' : y ≤ 30) : ((x : ZMod M) = (y : ZMod M)) ↔ x = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro h; rw [h, sub_self]; exact dvd_zero _

theorem iv_one (p : ℤ) : iv (1 : ZMod M) p = (p : ZMod M) := by simp [iv]

theorem quality_chain_bound (q : Quality) : ∀ i ∈ Quality.chain q, -9 ≤ i ∧ i ≤ 5 := by
  intro i hi; cases q <;> simp [Quality.chain] at hi <;> omega

theorem mode_chain_bound (m : Mode) : ∀ j ∈ Mode.chain m, -6 ≤ j ∧ j ≤ 6 := by
  intro j hj; cases m <;> simp [Mode.chain] at hj <;> omega

/-- The scale test on a large clock is the test on the chain. -/
theorem inScale_cast (hM : 61 ≤ M) (m : Mode) (x : ℤ) (hx : -12 ≤ x ∧ x ≤ 12) (q : Quality) :
    inScale (1 : ZMod M) m (x : ZMod M) q =
      (Quality.chain q).all fun i => (Mode.chain m).contains (x + i) := by
  rw [Bool.eq_iff_iff]
  simp only [inScale, List.all_eq_true, List.mem_map, List.contains_iff_mem, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, iv_one]
  apply forall₂_congr
  intro i hi
  have hib := quality_chain_bound q i hi
  constructor
  · rintro ⟨j, hj, e⟩
    have hjb := mode_chain_bound m j hj
    rw [← Int.cast_add, cast_eq_small hM (by omega) (by omega) (by omega) (by omega)] at e
    rw [← e]; exact hj
  · intro h; exact ⟨x + i, h, by rw [Int.cast_add]⟩

theorem depRel_cast {M' : ℕ} (hM : 61 ≤ M) (hM' : 61 ≤ M') (pop : Bool) (m : Mode)
    (d ry rx : ℤ) (hd : -12 ≤ d ∧ d ≤ 12) (hy : -12 ≤ ry ∧ ry ≤ 12) (hx : -12 ≤ rx ∧ rx ≤ 12)
    (qy qx : Quality) :
    depRel (1 : ZMod M) pop m (d : ZMod M) (ry : ZMod M) (rx : ZMod M) qy qx =
      depRel (1 : ZMod M') pop m (d : ZMod M') (ry : ZMod M') (rx : ZMod M') qy qx := by
  obtain ⟨hd1, hd2⟩ := hd; obtain ⟨hy1, hy2⟩ := hy; obtain ⟨hx1, hx2⟩ := hx
  have e_d_M_0 : ((d : ZMod M) = ((0 : ℤ) : ZMod M)) ↔ d = 0 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_d_M_1 : ((d : ZMod M) = ((1 : ℤ) : ZMod M)) ↔ d = 1 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_d_M_5 : ((d : ZMod M) = ((5 : ℤ) : ZMod M)) ↔ d = 5 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_d_M_m5 : ((d : ZMod M) = ((-5 : ℤ) : ZMod M)) ↔ d = -5 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_rx_M_1 : ((rx : ZMod M) = ((1 : ℤ) : ZMod M)) ↔ rx = 1 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_rx_M_0 : ((rx : ZMod M) = ((0 : ℤ) : ZMod M)) ↔ rx = 0 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_rx_M_m2 : ((rx : ZMod M) = ((-2 : ℤ) : ZMod M)) ↔ rx = -2 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_rx_M_m1 : ((rx : ZMod M) = ((-1 : ℤ) : ZMod M)) ↔ rx = -1 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_ry_M_m1 : ((ry : ZMod M) = ((-1 : ℤ) : ZMod M)) ↔ ry = -1 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_ry_M_m4 : ((ry : ZMod M) = ((-4 : ℤ) : ZMod M)) ↔ ry = -4 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_ry_M_2 : ((ry : ZMod M) = ((2 : ℤ) : ZMod M)) ↔ ry = 2 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_ry_M_m2 : ((ry : ZMod M) = ((-2 : ℤ) : ZMod M)) ↔ ry = -2 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_ry_M_m5 : ((ry : ZMod M) = ((-5 : ℤ) : ZMod M)) ↔ ry = -5 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_ry_M_1 : ((ry : ZMod M) = ((1 : ℤ) : ZMod M)) ↔ ry = 1 :=
    cast_eq_small hM (by omega) (by omega) (by omega) (by omega)
  have e_d_Mp_0 : ((d : ZMod M') = ((0 : ℤ) : ZMod M')) ↔ d = 0 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_d_Mp_1 : ((d : ZMod M') = ((1 : ℤ) : ZMod M')) ↔ d = 1 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_d_Mp_5 : ((d : ZMod M') = ((5 : ℤ) : ZMod M')) ↔ d = 5 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_d_Mp_m5 : ((d : ZMod M') = ((-5 : ℤ) : ZMod M')) ↔ d = -5 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_rx_Mp_1 : ((rx : ZMod M') = ((1 : ℤ) : ZMod M')) ↔ rx = 1 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_rx_Mp_0 : ((rx : ZMod M') = ((0 : ℤ) : ZMod M')) ↔ rx = 0 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_rx_Mp_m2 : ((rx : ZMod M') = ((-2 : ℤ) : ZMod M')) ↔ rx = -2 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_rx_Mp_m1 : ((rx : ZMod M') = ((-1 : ℤ) : ZMod M')) ↔ rx = -1 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_ry_Mp_m1 : ((ry : ZMod M') = ((-1 : ℤ) : ZMod M')) ↔ ry = -1 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_ry_Mp_m4 : ((ry : ZMod M') = ((-4 : ℤ) : ZMod M')) ↔ ry = -4 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_ry_Mp_2 : ((ry : ZMod M') = ((2 : ℤ) : ZMod M')) ↔ ry = 2 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_ry_Mp_m2 : ((ry : ZMod M') = ((-2 : ℤ) : ZMod M')) ↔ ry = -2 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_ry_Mp_m5 : ((ry : ZMod M') = ((-5 : ℤ) : ZMod M')) ↔ ry = -5 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  have e_ry_Mp_1 : ((ry : ZMod M') = ((1 : ℤ) : ZMod M')) ↔ ry = 1 :=
    cast_eq_small hM' (by omega) (by omega) (by omega) (by omega)
  simp only [depRel, iv_one, inScale_cast hM m ry ⟨hy1, hy2⟩, inScale_cast hM m rx ⟨hx1, hx2⟩,
    inScale_cast hM' m ry ⟨hy1, hy2⟩, inScale_cast hM' m rx ⟨hx1, hx2⟩, e_d_M_0, e_d_M_1, e_d_M_5, e_d_M_m5, e_rx_M_1, e_rx_M_0, e_rx_M_m2, e_rx_M_m1, e_ry_M_m1, e_ry_M_m4, e_ry_M_2, e_ry_M_m2, e_ry_M_m5, e_ry_M_1, e_d_Mp_0, e_d_Mp_1, e_d_Mp_5, e_d_Mp_m5, e_rx_Mp_1, e_rx_Mp_0, e_rx_Mp_m2, e_rx_Mp_m1, e_ry_Mp_m1, e_ry_Mp_m4, e_ry_Mp_2, e_ry_Mp_m2, e_ry_Mp_m5, e_ry_Mp_1]

theorem valMinAbs_sixtyOne (p : ℤ) (h1 : -30 ≤ p) (h2 : p ≤ 30) :
    ZMod.valMinAbs (p : ZMod 61) = p := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> omega

/-- Reading a chord of the clock of 61 on a larger clock, by its signed place. -/
def fromSixtyOne (c : Chord 61) : Chord M := ⟨(ZMod.valMinAbs c.root : ZMod M), c.q⟩

theorem dep_cast (hM : 61 ≤ M) (mo : Mode) (a x y : ℤ) (ha : -4 ≤ a ∧ a ≤ 4)
    (hx : -4 ≤ x ∧ x ≤ 4) (hy : -4 ≤ y ∧ y ≤ 4) (qx qy : Quality) :
    dep (1 : ZMod M) true ⟨(a : ZMod M), mo⟩ ⟨(x : ZMod M), qx⟩ ⟨(y : ZMod M), qy⟩ =
      dep (1 : ZMod 61) true ⟨(a : ZMod 61), mo⟩ ⟨(x : ZMod 61), qx⟩ ⟨(y : ZMod 61), qy⟩ := by
  simp only [dep, ← Int.cast_sub]
  exact depRel_cast hM le_rfl true mo _ _ _ (by omega) (by omega) (by omega) qx qy

theorem score_cast [NeZero M] (hM : 61 ≤ M) (b : ℕ) (P : List (ℤ × Quality × ℕ))
    (hP : ∀ x ∈ P, -4 ≤ x.1 ∧ x.1 ≤ 4) (a : ℤ) (ha : -4 ≤ a ∧ a ≤ 4) (mo : Mode) :
    metreHomeScore (1 : ZMod M) b ⟨iv 1 a, mo⟩ (loopOf 1 P) =
      metreHomeScore (1 : ZMod 61) b ⟨iv 1 a, mo⟩ (loopOf 1 P) := by
  have hl : loopOf (1 : ZMod M) P =
      (loopOf (1 : ZMod 61) P).map fun p => (fromSixtyOne p.1, p.2) := by
    simp only [loopOf, List.map_map]
    apply List.map_congr_left
    intro x hx
    have := hP x hx
    simp [fromSixtyOne, ch, iv_one, valMinAbs_sixtyOne x.1 (by omega) (by omega)]
  have mem : ∀ c ∈ loopOf (1 : ZMod 61) P, ∃ x ∈ P, c = (ch 1 x.1 x.2.1, x.2.2) := by
    intro c hc; simp only [loopOf, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc; exact ⟨x, hx, rfl⟩
  have fr : ∀ x ∈ P, fromSixtyOne (ch (1 : ZMod 61) x.1 x.2.1) = (⟨(x.1 : ZMod M), x.2.1⟩ : Chord M) := by
    intro x hx
    have := hP x hx
    simp [fromSixtyOne, ch, iv_one, valMinAbs_sixtyOne x.1 (by omega) (by omega)]
  have ce : ∀ u v : ℤ, -8 ≤ u → u ≤ 8 → -8 ≤ v → v ≤ 8 →
      (((u : ZMod M) = (v : ZMod M)) ↔ ((u : ZMod 61) = (v : ZMod 61))) := by
    intro u v h1 h2 h3 h4
    rw [cast_eq_small hM (by omega) (by omega) (by omega) (by omega),
      cast_eq_small le_rfl (by omega) (by omega) (by omega) (by omega)]
  rw [hl]
  obtain ⟨ha1, ha2⟩ := ha
  apply metreHomeScore_map
  · intro c hc c' hc'
    obtain ⟨x, hx, rfl⟩ := mem c hc; obtain ⟨y, hy, rfl⟩ := mem c' hc'
    rw [fr x hx, fr y hy]
    simp only [ch, iv_one]
    exact dep_cast hM mo a x.1 y.1 ⟨ha1, ha2⟩ (hP x hx) (hP y hy) _ _
  · intro c hc c' hc'
    obtain ⟨x, hx, rfl⟩ := mem c hc; obtain ⟨y, hy, rfl⟩ := mem c' hc'
    rw [fr x hx, fr y hy]
    have := hP x hx; have := hP y hy
    simp only [ch, iv_one, Chord.mk.injEq]
    rw [ce x.1 y.1 (by omega) (by omega) (by omega) (by omega)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := mem c hc
    rw [fr x hx]
    have := hP x hx
    simp only [ch, iv_one]
    exact ce x.1 a (by omega) (by omega) (by omega) (by omega)
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := mem c hc
    rw [fr x hx]; rfl
  · rfl
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := mem c hc
    rw [fr x hx]
    have := hP x hx
    simp only [ch, iv_one, Key.tonicChord, Chord.mk.injEq]
    rw [ce x.1 a (by omega) (by omega) (by omega) (by omega)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := mem c hc
    rw [fr x hx]
    have := hP x hx
    simp only [ch, iv_one, ← Int.cast_sub]
    rw [inScale_cast hM mo _ (by omega), inScale_cast le_rfl mo _ (by omega)]

/-- **On a clock of order at least 61 the check is the check on 61.** -/
theorem metreCheck_cast [NeZero M] (hM : 61 ≤ M) (b : ℕ) (P : List (ℤ × Quality × ℕ))
    (hP : ∀ x ∈ P, -4 ≤ x.1 ∧ x.1 ≤ 4) (a : ℤ) (ha : -4 ≤ a ∧ a ≤ 4) (m : Mode) :
    metreCheck (1 : ZMod M) b P a m = metreCheck (1 : ZMod 61) b P a m := by
  unfold metreCheck
  rw [score_cast hM b P hP a ha m]
  refine congrArg₂ (· && ·) rfl ?_
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  apply forall₂_congr
  intro x hx
  apply forall₂_congr
  intro mo _
  rw [score_cast hM b P hP x.1 (hP x hx) mo]
  have := hP x hx
  have e : ((⟨iv 1 x.1, mo⟩ : Key M) = ⟨iv 1 a, m⟩) ↔ ((⟨iv 1 x.1, mo⟩ : Key 61) = ⟨iv 1 a, m⟩) := by
    simp only [Key.mk.injEq, iv_one]
    rw [cast_eq_small hM (by omega) (by omega) (by omega) (by omega),
      cast_eq_small le_rfl (by omega) (by omega) (by omega) (by omega)]
  simp only [Bool.or_eq_true, decide_eq_true_eq, e]

end cast

/-! ## The metre-weighted homes on every clock -/

/-- The six loops of `metreHomesHold`: beats per bar, chords (place, quality, beats), and the
home found (place of the tonic, mode). -/
def metreExamples : List (ℕ × List (ℤ × Quality × ℕ) × ℤ × Mode) :=
  [(3, [(0, .maj, 4), (-2, .maj, 4)], 0, .mixolydian),
   (4, [(-2, .maj, 4), (-1, .maj, 4), (0, .maj, 8)], 0, .mixolydian),
   (3, [(2, .min7, 2), (1, .dom7, 2), (0, .maj7, 4)], 0, .major),
   (4, [(0, .maj, 4), (3, .min, 4), (-1, .maj, 4), (1, .maj, 4)], 0, .major),
   (4, [(3, .min, 4), (-1, .maj, 4), (0, .maj, 4), (1, .maj, 4)], 3, .minor),
   (4, [(0, .min, 4), (-2, .maj, 4), (-4, .maj, 4), (1, .maj, 4)], 0, .minor)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
/-- **The check holds on every clock of order at least 8**, generator 1: each order up to 60 is
computed, and from 61 on the clock reads like the clock of 61. -/
theorem metreChecks (m : ℕ) [NeZero m] (h : 8 ≤ m) :
    ∀ e ∈ metreExamples, metreCheck (1 : ZMod m) e.1 e.2.1 e.2.2.1 e.2.2.2 = true := by
  by_cases hl : 61 ≤ m
  · intro e he
    have hb : ∀ e ∈ metreExamples, (∀ x ∈ e.2.1, -4 ≤ x.1 ∧ x.1 ≤ 4) ∧
        (-4 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 4) := by decide
    rw [metreCheck_cast hl _ _ (hb e he).1 _ (hb e he).2]
    revert e
    decide +kernel
  · interval_cases m <;> decide +kernel

/-- **The metre-weighted homes on every clock**: on any note clock and with any generator going
round in at least 8 moves, the six loops find the same homes as on 12 notes. -/
theorem metreHomes_of_order [NeZero n] (h : 8 ≤ addOrderOf g) : metreHomesHold g := by
  have : NeZero (addOrderOf g) := ⟨by omega⟩
  have c := metreChecks (addOrderOf g) h
  rw [metreExamples] at c
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := List.forall_mem_cons.1 c |>.imp_right
    (fun c => List.forall_mem_cons.1 c |>.imp_right (fun c => List.forall_mem_cons.1 c |>.imp_right
    (fun c => List.forall_mem_cons.1 c |>.imp_right (fun c => List.forall_mem_cons.1 c |>.imp_right
    (fun c => List.forall_mem_cons.1 c)))))
  have e1 := metreHome_of_check (g := g) _ _ _ _ c1
  have e2 := metreHome_of_check (g := g) _ _ _ _ c2
  have e3 := metreHome_of_check (g := g) _ _ _ _ c3
  have e4 := metreHome_of_check (g := g) _ _ _ _ c4
  have e5 := metreHome_of_check (g := g) _ _ _ _ c5
  have e6 := metreHome_of_check (g := g) _ _ _ _ c6
  simp only [iv_zero'] at e1 e2 e3 e4 e6
  exact ⟨e1, e2, e3, e4, e5, e6⟩

end ProgressionClock

end
