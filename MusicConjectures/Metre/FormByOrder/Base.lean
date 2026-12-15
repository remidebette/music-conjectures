module

public import MusicConjectures.Metre.FormByOrder.Transfer
public import Mathlib.Tactic.LinearCombination

/-!
# The form examples on every note clock: the checks and assembly

Everything of `FormByOrder` except the faithful-map transfer library (`FormByOrder.Transfer`) and
the finite checks (`FormByOrder.Checks0` … `FormByOrder.Checks3`): the checks `formCore` and
`formChecks`, their assembly (`Faithful.formHolds_of_checks`), and the faithful maps `chainMap`
and `intMap` for every note clock.
-/

@[expose] public section

noncomputable section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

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

private theorem Faithful.impliedHome_of_bestCheck [NeZero n] (hf : Faithful φ g)
    {l : List (Chord a)} (hl : ∀ c ∈ l, NearC c) {k0 : Key a} (hk0 : NearK k0)
    (hb : bestCheck (fun k => homeScore 1 k l) k0 = true) :
    impliedHome g (l.map (Chord.via φ)) = some (Key.via φ k0) := by
  have bc := bestCheck_spec hb
  have key := hf.best_via l hl (fun k => homeScore g k (l.map (Chord.via φ))) _ k0
    (fun k hk => hf.homeScore_via hk l hl) (fun _ hk' => hk'.homeScore_le) hk0 bc.1 bc.2
  unfold impliedHome
  have := foldl_best_keys _ _ key
  convert this using 2

private theorem Faithful.timedHome_of_bestCheck [NeZero n] (hf : Faithful φ g) (b : ℕ)
    {L : List (Chord a × ℕ)} (hL : ∀ p ∈ L, NearC p.1) {k0 : Key a} (hk0 : NearK k0)
    (hb : bestCheck (fun k => timedHomeScore 1 b k L) k0 = true) :
    timedHome g b (timedVia φ L) = some (Key.via φ k0) := by
  have bc := bestCheck_spec hb
  have key := hf.best_via _ (near_fst hL) (fun k => timedHomeScore g b k (timedVia φ L)) _ k0
    (fun k hk => hf.timedHomeScore_via b hk L hL)
    (fun _ hk' => le_trans (Far.timedHomeScore_le b (by rw [timedVia_fst]; exact hk'))
      (by norm_num))
    hk0 bc.1 bc.2
  unfold timedHome
  have := foldl_best_keys _ _ key
  convert this using 2

private theorem Faithful.orderedHome_of_bestCheck [NeZero n] (hf : Faithful φ g)
    {L : List (Chord a × ℕ)} (hL : ∀ p ∈ L, NearC p.1) {k0 : Key a} (hk0 : NearK k0)
    (hb : bestCheck (fun k => orderedScore 1 k L) k0 = true) :
    orderedHome g (timedVia φ L) = some (Key.via φ k0) := by
  have bc := bestCheck_spec hb
  have key := hf.best_via _ (near_fst hL) (fun k => orderedScore g k (timedVia φ L)) _ k0
    (fun k hk => hf.orderedScore_via hk L hL)
    (fun _ hk' => le_trans (Far.orderedScore_le (by rw [timedVia_fst]; exact hk')) (by norm_num))
    hk0 bc.1 bc.2
  unfold orderedHome
  have := foldl_best_keys _ _ key
  convert this using 2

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
    simp only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, hf.map_iv] at e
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
  · simpa only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv] using
      hf.impliedHome_of_bestCheck (by near_tac) (nearK_iv _ _ (by norm_num)) b1
  · simpa only [List.map_cons, List.map_nil, hf.ch_via, key_via_zero, timedVia, timedLoop] using
      hf.timedHome_of_bestCheck 4 (by near_tac) (nearK_zero _) b2
  · simpa only [List.map_cons, List.map_nil, hf.ch_via, key_via_zero, timedVia, timedLoop] using
      hf.timedHome_of_bestCheck 4 (by near_tac) (nearK_zero _) b3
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
  · simpa only [List.map_cons, List.map_nil, hf.ch_via, key_via_zero, timedVia, timedLoop] using
      hf.orderedHome_of_bestCheck (by near_tac) (nearK_zero _) b4
  · have := hf.restsOn_via [(ch (1 : ZMod a) (-1) .maj), (ch (1 : ZMod a) (2) .min), (ch (1 : ZMod a) (3) .min), (ch (1 : ZMod a) (1) .maj)] (by near_tac)
    rw [r19] at this
    simpa only [List.map_cons, List.map_nil, root'_via, slash_via, hf.ch_via, key_via_zero, hf.key_via_iv, map_zero, hf.map_iv, tonicChord_via, List.length_map] using this
  · simpa only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv, timedVia, timedLoop] using
      hf.orderedHome_of_bestCheck (by near_tac) (nearK_iv _ _ (by norm_num)) b5
  · simpa only [List.map_cons, List.map_nil, hf.ch_via, hf.key_via_iv, timedVia, timedLoop] using
      hf.orderedHome_of_bestCheck (by near_tac) (nearK_iv _ _ (by norm_num)) b6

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

end ProgressionClock

end
