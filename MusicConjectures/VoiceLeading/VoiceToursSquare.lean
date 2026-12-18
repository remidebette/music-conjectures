module

public import MusicConjectures.VoiceLeading.VoiceToursWindow

/-!
# Two closed tours on `m` notes make one on `m + 2`

**`hasClosedTour_add_two`**: if the `k`-note chords on `m` notes have a closed tour, and so do
the `(k - 2)`-note ones (equivalently the `(m + 2 - k)`-note ones, their complements), then the
`k`-note chords on `m + 2` notes have one, for `3 ≤ k ≤ m - 2`.

The proof widens the top note of the small note clock into a window of three notes (`VoiceToursWindow`)
and lifts each closed tour run by run (`TourLift`):

* the chords of `m + 2` notes with at most one note in the window are the cells of the
  `k`-note chords of `m` notes: lift a closed tour of those;
* the others leave out at most one window note: they are the complements of the cells of the
  `(m + 2 - k)`-note chords. Lift a closed tour of those and take complements.

Two lifted tours are joined by one square of moves: the block of `k` consecutive notes ending on
the top note, `x = {m - k, …, m - 1}`, and the block of `m + 2 - k` notes around it,
`z = {m - 2, m - 1, 0, …, m - k - 1}`, are each a chord with only two moves (a *cluster*), so a
closed tour must take both, which puts their columns whole in the lifts (`TourLift.lift_full_*`).
Their rows `1` and `2` give the square: `x` on rows `1` and `2` is
`{m - k, …, m - 2, m}` and `{m - k, …, m - 2, m + 1}`, the complements of `z` on rows `2` and
`1` are `{m - k, …, m - 3, m - 1, m}` and `{m - k, …, m - 3, m - 1, m + 1}`: the voice on `m - 2`
steps to `m - 1` across.

The join itself, `hasClosedTour_add_two_of_path`, takes any path through the complements from
row `2` of `z` to its row `1`: the lift of one closed tour here, of several joined ones for the
four-note chords (`VoiceToursFour`).

Enns (*Discrete Math.* 122 (1993) 153–165) joins the two lifted tours through his "Property C"
(p. 157) and builds the base cases `G(n, 4)` separately (Lemma 6 pp. 158–160); this way of joining
at clusters, which needs no property carried along the induction, is ours.
-/

@[expose] public section

namespace VoiceTours.Window

open Finset SimpleGraph TourLift

/-! ### A closed tour as a list -/

theorem exists_cchain {n k : ℕ} (h : HasClosedTour n k) :
    ∃ Q : List (Chord n k), CChain (voiceGraph n k).Adj Q ∧ Q.Nodup ∧ (∀ c, c ∈ Q) ∧
      3 ≤ Q.length := by
  obtain ⟨a, p, hp⟩ := h
  have hnil : ¬ p.Nil := fun h' => hp.isCycle.not_nil h'
  have hH := hp.isHamiltonian_dropLast
  have hs : p.dropLast.support = p.support.dropLast := Walk.support_dropLast hnil
  have hcat := p.dropLast_support_concat
  have hlen3 := hp.isCycle.three_le_length
  obtain ⟨t, ht⟩ : ∃ t, p.support.dropLast = a :: t := by
    rcases hd : p.support.dropLast with _ | ⟨b, t⟩
    · rw [hd] at hcat
      have := congrArg List.length hcat
      simp only [List.nil_append, List.length_singleton, Walk.length_support] at this; omega
    · have h1 : (b :: t ++ [a]).head? = p.support.head? := by rw [← hd, hcat]
      rw [List.head?_eq_some_head (Walk.support_ne_nil p), Walk.head_support] at h1
      simp at h1; exact ⟨t, by rw [h1]⟩
  refine ⟨a :: t, ?_, ?_, ?_, ?_⟩
  · show List.IsChain _ (a :: t ++ [a])
    rw [← ht, hcat]; exact p.isChain_adj_support
  · rw [← ht, ← hs]; exact hH.isPath.support_nodup
  · intro c; rw [← ht, ← hs]; exact hH.mem_support c
  · have h1 := hp.isCycle.three_le_length
    have h2 := congrArg List.length hcat
    rw [Walk.length_support, List.length_append, ht] at h2
    simp only [List.length_cons, List.length_nil] at h2 ⊢; omega

/-! ### Chords given by their numbers -/

variable {m : ℕ} [NeZero m]

theorem card_filter_val {n : ℕ} [NeZero n] (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun a : ZMod n => P a.val).card = ((range n).filter P).card := by
  have : (range n).filter P = (univ.filter fun a : ZMod n => P a.val).image ZMod.val := by
    ext i
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hi, hP⟩
      exact ⟨(i : ZMod n), by rwa [ZMod.val_cast_of_lt hi], ZMod.val_cast_of_lt hi⟩
    · rintro ⟨a, hP, rfl⟩; exact ⟨a.val_lt, hP⟩
  rw [this, card_image_of_injective _ (ZMod.val_injective n)]

theorem mem_cell_iff {k : ℕ} {x : Chord m k} {P : ℕ → Prop} [DecidablePred P]
    (hx : x.1 = univ.filter fun a : ZMod m => P a.val) (r : Fin 3) (b : ZMod (m + 2)) :
    b ∈ (cell x r).1 ↔ P (min b.val (m - 1)) ∧ (m - 1 ≤ b.val → b.val = m - 1 + r.val) := by
  simp only [cell, mem_image_emb, hx, mem_filter, mem_univ, true_and, val_proj]

theorem top_mem_iff {P : ℕ → Prop} [DecidablePred P] :
    top m ∈ (univ.filter fun a : ZMod m => P a.val) ↔ P (m - 1) := by
  simp [val_top]

/-- A move of a chord given by its numbers, as numbers. -/
theorem move_filter {n k : ℕ} [NeZero n] {s : Chord n k} {P : ℕ → Prop} [DecidablePred P]
    (hs : s.1 = univ.filter fun a : ZMod n => P a.val) {u v : ZMod n} (b : ZMod n) :
    b ∈ insert v (s.1.erase u) ↔ b.val = v.val ∨ (b.val ≠ u.val ∧ P b.val) := by
  simp [hs, val_eq_iff]

/-! ### The two clusters -/

variable {k : ℕ}

/-- `x = {m - k, …, m - 1}`, the `k` notes ending on the top note. -/
def xSet (m k : ℕ) [NeZero m] : Finset (ZMod m) := univ.filter fun a => m - k ≤ a.val

/-- `z = {m - 2, m - 1, 0, …, K - 3}`, the `K` notes around the top note. -/
def zSet (m K : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun a => m - 2 ≤ a.val ∨ a.val + 3 ≤ K

theorem card_xSet (hk : k ≤ m) : (xSet m k).card = k := by
  rw [xSet, card_filter_val (fun i => m - k ≤ i)]
  have : (range m).filter (fun i => m - k ≤ i) = Ico (m - k) m := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem card_zSet {K : ℕ} (h3 : 3 ≤ K) (hK : K + 1 ≤ m) : (zSet m K).card = K := by
  rw [zSet, card_filter_val (fun i => m - 2 ≤ i ∨ i + 3 ≤ K)]
  have : (range m).filter (fun i => m - 2 ≤ i ∨ i + 3 ≤ K) = Ico (m - 2) m ∪ range (K - 2) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico, mem_union]; omega
  rw [this, card_union_of_disjoint, Nat.card_Ico, card_range]
  · omega
  · rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_Ico, mem_range] at h1 h2; omega

/-- **The cluster `x` has two moves**: its bottom note down, or its top note round to `0`. -/
theorem x_adj (hm : 3 ≤ m) (h2 : 2 ≤ k) (hk : k + 1 ≤ m) {x c : Chord m k} (hx : x.1 = xSet m k)
    (h : (voiceGraph m k).Adj x c) :
    c.1 = (univ.filter fun a : ZMod m => a.val = 0 ∨ (m - k ≤ a.val ∧ a.val ≤ m - 2)) ∨
      c.1 = (univ.filter fun a : ZMod m => a.val + 1 = m - k ∨ m - k + 1 ≤ a.val) := by
  obtain ⟨u, hu, v, hv, huv, hc⟩ := (adj_iff hm).1 h
  rw [hx, xSet] at hu hv hc
  simp only [mem_filter, mem_univ, true_and, not_le] at hu hv
  have := u.val_lt; have := v.val_lt
  unfold VAdj at huv
  rcases (show (u.val + 1 = m ∧ v.val = 0) ∨ (v.val + 1 = u.val ∧ u.val = m - k) by omega)
    with ⟨h1, h0⟩ | ⟨h1, h0⟩
  · left; rw [hc]; ext b; have := b.val_lt
    simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and, ne_eq, val_eq_iff, h0]; omega
  · right; rw [hc]; ext b; have := b.val_lt
    simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and, ne_eq, val_eq_iff]; omega

/-- **The cluster `z` has two moves**: the note `m - 2` down, or the note `K - 3` up. -/
theorem z_adj (hm : 3 ≤ m) {K : ℕ} (h4 : 4 ≤ K) (hK : K + 1 ≤ m) {z c : Chord m K}
    (hz : z.1 = zSet m K) (h : (voiceGraph m K).Adj z c) :
    c.1 = (univ.filter fun a : ZMod m => a.val + 3 = m ∨ a.val + 1 = m ∨ a.val + 3 ≤ K) ∨
      c.1 = (univ.filter fun a : ZMod m => m - 2 ≤ a.val ∨ a.val + 4 ≤ K ∨ a.val + 2 = K) := by
  obtain ⟨u, hu, v, hv, huv, hc⟩ := (adj_iff hm).1 h
  rw [hz, zSet] at hu hv hc
  simp only [mem_filter, mem_univ, true_and, not_or, not_le] at hu hv
  have := u.val_lt; have := v.val_lt
  unfold VAdj at huv
  rcases (show (v.val + 1 = u.val ∧ u.val = m - 2) ∨ (u.val + 1 = v.val ∧ u.val + 3 = K) by
    omega) with ⟨h1, h0⟩ | ⟨h1, h0⟩
  · left; rw [hc]; ext b; have := b.val_lt
    simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and, ne_eq, val_eq_iff]; omega
  · right; rw [hc]; ext b; have := b.val_lt
    simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and, ne_eq, val_eq_iff]; omega

/-- **The neighbour `{m - 2, m - 1, 0, …, K - 4, K - 2}` of `z` cannot leave the window**: its
top note has both neighbours taken. -/
theorem z₂_adj_blown (hm : 3 ≤ m) {K : ℕ} (h4 : 4 ≤ K) {w c : Chord m K}
    (hw : w.1 = univ.filter fun a : ZMod m => m - 2 ≤ a.val ∨ a.val + 4 ≤ K ∨ a.val + 2 = K)
    (h : (voiceGraph m K).Adj w c) : blown c = true := by
  obtain ⟨u, hu, v, hv, huv, hc⟩ := (adj_iff hm).1 h
  rw [hw] at hu hv
  simp only [mem_filter, mem_univ, true_and, not_or, not_le] at hu hv
  have := u.val_lt; have := v.val_lt
  simp only [blown, decide_eq_true_eq, hc, hw, mem_insert, mem_erase, mem_filter, mem_univ,
    true_and, ne_eq, val_eq_iff, val_top]
  unfold VAdj at huv
  omega

/-! ### The square -/

omit [NeZero m] in
theorem val_nat_big {a : ℕ} (h : a < m + 2) : ((a : ℕ) : ZMod (m + 2)).val = a :=
  ZMod.val_cast_of_lt h

/-- **Across the square, row `1` of `x` to row `2` of the complement of `z`**: the voice on
`m - 2` steps up to `m - 1`. -/
theorem cross₁ (hm : 3 ≤ m) {K : ℕ} (hKk : K + k = m + 2) (h3 : 3 ≤ k) (h4 : 4 ≤ K)
    {x : Chord m k} {z : Chord m K} (hx : x.1 = xSet m k) (hz : z.1 = zSet m K) :
    (voiceGraph (m + 2) k).Adj (cell x 1) (co (cell z 2) hKk) := by
  have hu := val_nat_big (m := m) (a := m - 2) (by omega)
  have hv := val_nat_big (m := m) (a := m - 1) (by omega)
  refine adj_of_move (by omega) (u := ((m - 2 : ℕ) : ZMod (m + 2)))
    (v := ((m - 1 : ℕ) : ZMod (m + 2))) ?_ ?_ ?_ ?_
  · rw [mem_cell_iff (P := fun i => m - k ≤ i) hx, hu]; simp only [Fin.val_one]; omega
  · rw [mem_cell_iff (P := fun i => m - k ≤ i) hx, hv]; simp only [Fin.val_one]; omega
  · rw [hu, hv]; unfold VAdj; omega
  · ext b
    have := b.val_lt
    simp only [co, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, ne_eq, val_eq_iff,
      hu, hv, mem_cell_iff (P := fun i => m - 2 ≤ i ∨ i + 3 ≤ K) hz, mem_cell_iff (P := fun i => m - k ≤ i) hx, Fin.val_one, Fin.val_two]
    omega

/-- **Across the square, row `1` of the complement of `z` to row `2` of `x`.** -/
theorem cross₂ (hm : 3 ≤ m) {K : ℕ} (hKk : K + k = m + 2) (h3 : 3 ≤ k) (h4 : 4 ≤ K)
    {x : Chord m k} {z : Chord m K} (hx : x.1 = xSet m k) (hz : z.1 = zSet m K) :
    (voiceGraph (m + 2) k).Adj (cell x 2) (co (cell z 1) hKk) := by
  have hu := val_nat_big (m := m) (a := m - 2) (by omega)
  have hv := val_nat_big (m := m) (a := m - 1) (by omega)
  refine adj_of_move (by omega) (u := ((m - 2 : ℕ) : ZMod (m + 2)))
    (v := ((m - 1 : ℕ) : ZMod (m + 2))) ?_ ?_ ?_ ?_
  · rw [mem_cell_iff (P := fun i => m - k ≤ i) hx, hu]; simp only [Fin.val_two]; omega
  · rw [mem_cell_iff (P := fun i => m - k ≤ i) hx, hv]; simp only [Fin.val_two]; omega
  · rw [hu, hv]; unfold VAdj; omega
  · ext b
    have := b.val_lt
    simp only [co, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, ne_eq, val_eq_iff,
      hu, hv, mem_cell_iff (P := fun i => m - 2 ≤ i ∨ i + 3 ≤ K) hz, mem_cell_iff (P := fun i => m - k ≤ i) hx, Fin.val_one, Fin.val_two]
    omega

/-! ### Lifting a closed tour -/

section Lift

variable (hm : 3 ≤ m)
include hm

/-- **The lift of a closed tour that starts on a chord without the top note is a closed tour of
its cells**, every cell once. -/
theorem lift_facts {K : ℕ} {p : Chord m K} (hp : blown p = false) {t : List (Chord m K)}
    (hQ : CChain (voiceGraph m K).Adj (p :: t)) (hnd : (p :: t).Nodup) (h2 : 2 ≤ t.length) :
    CChain (voiceGraph (m + 2) K).Adj (lift blown cell (fun y => cell y 0) side (p :: t)) ∧
      List.Perm (lift blown cell (fun y => cell y 0) side (p :: t)) ((p :: t).flatMap fib) :=
  ⟨lift_cchain blown cell (fun y => cell y 0) side _ _ (fun _ _ h => h.symm) (fun _ _ h => h.symm)
    (fun _ _ h ha hb r => cell_adj_cell hm h (ha.trans hb.symm) r)
    (fun _ ha => cell_adj_up hm ha (r := 0) (s := 1) rfl)
    (fun _ ha => cell_adj_up hm ha (r := 1) (s := 2) rfl)
    (fun _ _ h ha hb => cell_adj_cell hm h (ha.trans hb.symm) 0)
    (fun _ _ h ha hb => cell_exit hm h ha hb)
    (fun _ _ _ h₁ h₂ ha hb hc hs => side_inj hm h₁ h₂ ha hb hc hs)
    side_ne_one hp hQ hnd h2,
    lift_perm blown cell (fun y => cell y 0) side side_ne_one hp t⟩

end Lift

/-- **A lifted closed tour and a path through the complements make a closed tour.** A closed
tour of the `k`-note chords on `m` notes, and a path of moves through the cells of every
`K`-note chord (`K = m + 2 - k`) from row `2` of the chord `z` to its row `1`, give a closed tour
of the `k`-note chords on `m + 2` notes: lift the first, take complements of the second, and
join them at the square of `x` and `z`. The path is the lift of one closed tour in
`hasClosedTour_add_two`, and of several joined ones for the four-note chords
(`VoiceToursFour`). -/
theorem hasClosedTour_add_two_of_path {K : ℕ} (hk3 : 3 ≤ k) (hkm : k + 2 ≤ m)
    (hKk : K + k = m + 2) (hA : HasClosedTour m k) {QB : List (Chord m K)} (hndB : QB.Nodup)
    (hcovB : ∀ c, c ∈ QB) {z : Chord m K} (hz : z.1 = zSet m K) {PU : List (Chord (m + 2) K)}
    (hPUc : List.IsChain (voiceGraph (m + 2) K).Adj (cell z 2 :: PU ++ [cell z 1]))
    (hBp : List.Perm (cell z 2 :: PU ++ [cell z 1]) (QB.flatMap fib)) :
    HasClosedTour (m + 2) k := by
  have hm : 3 ≤ m := by omega
  have hkK : k + K = m + 2 := by omega
  have hK4 : 4 ≤ K := by omega
  have symm : ∀ {n j : ℕ} (a b : Chord n j), (voiceGraph n j).Adj a b →
      (voiceGraph n j).Adj b a := fun _ _ h => h.symm
  let x : Chord m k := ⟨xSet m k, card_xSet (by omega)⟩
  have hxb : blown x = true := by simp [x, blown, xSet, val_top]; omega
  -- the `k`-note chords: their tour read as `u, …, v, x`
  obtain ⟨QA, hQA, hndA, hcovA, h3A⟩ := exists_cchain hA
  obtain ⟨u, v, M, hu, hv, hQ, hperm⟩ := hQA.orient symm hndA h3A (hcovA x)
    (P := fun c => c.1 = univ.filter fun a : ZMod m => a.val = 0 ∨ (m - k ≤ a.val ∧ a.val ≤ m - 2))
    (P' := fun c => c.1 = univ.filter fun a : ZMod m => a.val + 1 = m - k ∨ m - k + 1 ≤ a.val)
    (fun a b ha hb => Subtype.ext (ha.trans hb.symm))
    (fun a b ha hb => Subtype.ext (ha.trans hb.symm))
    (fun c hc => x_adj hm (by omega) (by omega) rfl hc)
  have hub : blown u = false := by
    simp only [blown, hu, decide_eq_false_iff_not, mem_filter, mem_univ, true_and, val_top]; omega
  have hvb : blown v = true := by
    simp only [blown, hv, decide_eq_true_eq, mem_filter, mem_univ, true_and, val_top]; omega
  have hside : ∀ u', blown u' = false → side v u' = side x u := by
    intro u' _
    have h1 : low m ∈ v.1 := by
      simp only [hv, mem_filter, mem_univ, true_and, val_low]; omega
    have h2 : low m ∈ x.1 := by
      simp only [x, xSet, mem_filter, mem_univ, true_and, val_low]; omega
    simp [side, h1, h2]
  have hndQ : (u :: M ++ [v, x]).Nodup := hperm.nodup_iff.2 hndA
  obtain ⟨hLc, hLp⟩ := lift_facts hm hub (t := M ++ [v, x]) hQ hndQ (by simp)
  obtain ⟨Q₁, Q₂, e, he, hLeq⟩ := lift_full_of_two blown cell (fun y => cell y 0) side
    side_ne_one (p := u) hub (A := M) hvb hxb hside
  obtain ⟨PL, hPLc, hPLp⟩ := path_of_full symm hLc he (f := cell x) (by simpa using hLeq)
  -- the square
  have hPU' : List.IsChain (voiceGraph (m + 2) k).Adj
      (co (cell z 2) hKk :: PU.map (fun c => co c hKk) ++ [co (cell z 1) hKk]) := by
    have := (List.isChain_map (fun c => co c hKk)).2
      (hPUc.imp fun a b h => co_adj (by omega) hKk h)
    simpa using this
  have hF := CChain.join hPLc hPU' (cross₁ hm hKk hk3 hK4 rfl hz)
    (symm _ _ (cross₂ hm hKk hk3 hK4 rfl hz))
  -- every chord once
  set A := cell x 2 :: PL ++ [cell x 1] with hA'
  set B := (cell z 2 :: PU ++ [cell z 1]).map (fun c => co c hKk) with hB'
  have hFAB : cell x 2 :: PL ++ [cell x 1] ++ co (cell z 2) hKk :: PU.map (fun c => co c hKk) ++
      [co (cell z 1) hKk] = A ++ B := by simp [hA', hB']
  rw [hFAB] at hF
  have hAp : List.Perm A (QA.flatMap fib) := (hPLp.trans hLp).trans (hperm.flatMap_right _)
  have hmemA : ∀ c ∈ A, OneWindow (m := m) c.1 := by
    intro c hc
    obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 (hAp.subset hc)
    obtain ⟨r, rfl⟩ := mem_fib hy
    exact oneWindow_cell y r
  have hmemB : ∀ c ∈ B, ¬ OneWindow (m := m) c.1 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 (hBp.subset hd)
    obtain ⟨r, rfl⟩ := mem_fib hy
    exact not_oneWindow_co hKk _ (oneWindow_cell y r) (by omega)
  have hnd : (A ++ B).Nodup := by
    rw [List.nodup_append]
    refine ⟨hAp.nodup_iff.2 (nodup_flatMap_fib hndA),
      ((hBp.nodup_iff.2 (nodup_flatMap_fib hndB)).map (co_injective hKk)), ?_⟩
    rintro a ha b hb rfl
    exact hmemB a hb (hmemA a ha)
  have hcov : ∀ c, c ∈ A ++ B := by
    intro c
    by_cases hc : OneWindow (m := m) c.1
    · obtain ⟨y, hy⟩ := exists_fib c hc
      exact List.mem_append_left _ (hAp.symm.subset (List.mem_flatMap.2 ⟨y, hcovA y, hy⟩))
    · have hd := oneWindow_co hkK c hc
      obtain ⟨y, hy⟩ := exists_fib (co c hkK) hd
      have := hBp.symm.subset (List.mem_flatMap.2 ⟨y, hcovB y, hy⟩)
      refine List.mem_append_right _ (List.mem_map.2 ⟨_, this, ?_⟩)
      exact co_co hkK hKk c
  have hne := hF.ne_nil
  refine hasClosedTour_of_list (A ++ B) hne hnd ?_ ?_ hF.isChain (hF.getLast_head hne)
  · have : (A ++ B).toFinset = univ := eq_univ_of_forall fun c => List.mem_toFinset.2 (hcov c)
    rw [← List.toFinset_card_of_nodup hnd, this, card_univ]
  · simp [hA', hB']; omega

/-- **Enns's step from `m` notes to `m + 2`**, by two lifted closed tours joined at one square:
closed tours of the `k`-note and of the `(m + 2 - k)`-note chords on `m` notes give one of the
`k`-note chords on `m + 2` notes, for `3 ≤ k ≤ m - 2`. -/
theorem hasClosedTour_add_two (hk3 : 3 ≤ k) (hkm : k + 2 ≤ m) (hA : HasClosedTour m k)
    (hB : HasClosedTour m (m + 2 - k)) : HasClosedTour (m + 2) k := by
  have hm : 3 ≤ m := by omega
  obtain ⟨K, hK⟩ : ∃ K, K = m + 2 - k := ⟨_, rfl⟩
  rw [← hK] at hB
  have hKk : K + k = m + 2 := by omega
  have hK4 : 4 ≤ K := by omega
  have hK1 : K + 1 ≤ m := by omega
  have symm : ∀ {n j : ℕ} (a b : Chord n j), (voiceGraph n j).Adj a b →
      (voiceGraph n j).Adj b a := fun _ _ h => h.symm
  let z : Chord m K := ⟨zSet m K, card_zSet (by omega) hK1⟩
  have hzb : blown z = true := by simp [z, blown, zSet, val_top]; omega
  -- the `K`-note chords: their tour read as `p, …, q, w, z, …`
  obtain ⟨QB, hQB, hndB, hcovB, h3B⟩ := exists_cchain hB
  obtain ⟨u', v', M', hu', hv', hQ', hperm'⟩ := hQB.orient symm hndB h3B (hcovB z)
    (P := fun c => c.1 = univ.filter fun a : ZMod m => a.val + 3 = m ∨ a.val + 1 = m ∨
      a.val + 3 ≤ K)
    (P' := fun c => c.1 = univ.filter fun a : ZMod m => m - 2 ≤ a.val ∨ a.val + 4 ≤ K ∨
      a.val + 2 = K)
    (fun a b ha hb => Subtype.ext (ha.trans hb.symm))
    (fun a b ha hb => Subtype.ext (ha.trans hb.symm))
    (fun c hc => z_adj hm hK4 hK1 rfl hc)
  have hu'b : blown u' = true := by
    simp only [blown, hu', decide_eq_true_eq, mem_filter, mem_univ, true_and, val_top]; omega
  have hv'b : blown v' = true := by
    simp only [blown, hv', decide_eq_true_eq, mem_filter, mem_univ, true_and, val_top]; omega
  -- a chord without the top note: `u'` with its top note moved down
  have htu' : top m ∈ u'.1 := by simpa [blown] using hu'b
  have hlu' : low m ∉ u'.1 := by
    simp only [hu', mem_filter, mem_univ, true_and, val_low]; omega
  have hlt : low m ≠ top m := by rw [Ne, val_eq_iff, val_low, val_top]; omega
  let p0 : Chord m K := ⟨insert (low m) (u'.1.erase (top m)), by
    rw [card_insert_of_notMem (fun h => hlu' (mem_of_mem_erase h)), card_erase_of_mem htu', u'.2]
    omega⟩
  have hp0b : blown p0 = false := by
    simp [p0, blown, Ne.symm hlt]
  have hp0M : p0 ∈ M' := by
    have := hperm'.symm.subset (hcovB p0)
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at this
    rcases this with h | h | h | h
    · rw [h] at hp0b; simp [hu'b] at hp0b
    · exact h
    · rw [h] at hp0b; simp [hv'b] at hp0b
    · rw [h] at hp0b; simp [hzb] at hp0b
  obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hp0M
  have hrot : CChain (voiceGraph m K).Adj (p0 :: (M₂ ++ [v', z]) ++ (u' :: M₁)) :=
    (show CChain _ ((u' :: M₁) ++ p0 :: (M₂ ++ [v', z])) by simpa using hQ').rotate
  have hrotp : List.Perm (p0 :: (M₂ ++ [v', z]) ++ (u' :: M₁)) QB := by
    refine List.Perm.trans ?_ hperm'
    simpa using List.perm_append_comm (l₁ := p0 :: (M₂ ++ [v', z])) (l₂ := u' :: M₁)
  -- the chord before `v'` is blown up too
  obtain ⟨M₃, q, rfl, hqb⟩ : ∃ M₃ q, M₂ = M₃ ++ [q] ∧ blown q = true := by
    rcases List.eq_nil_or_concat M₂ with rfl | ⟨M₃, q, rfl⟩
    · have hc := hrot.isChain
      have : (voiceGraph m K).Adj p0 v' := by
        simp only [List.nil_append, List.cons_append] at hc
        exact (List.isChain_cons_cons.1 hc).1
      have := z₂_adj_blown hm hK4 hv' this.symm
      rw [hp0b] at this; exact absurd this (by decide)
    · refine ⟨M₃, q, by simp, ?_⟩
      have hc := hrot.isChain
      have : (voiceGraph m K).Adj q v' := by
        have hc' : List.IsChain (voiceGraph m K).Adj
            ((p0 :: M₃) ++ q :: v' :: (z :: u' :: M₁)) := by simpa using hc
        exact (List.isChain_append_cons_cons.1 hc').2.1
      exact z₂_adj_blown hm hK4 hv' this.symm
  have hlist : p0 :: (M₃ ++ [q] ++ [v', z]) ++ (u' :: M₁) =
      p0 :: M₃ ++ q :: v' :: z :: (u' :: M₁) := by simp
  rw [hlist] at hrot hrotp
  have hndR : (p0 :: M₃ ++ q :: v' :: z :: (u' :: M₁)).Nodup := hrotp.nodup_iff.2 hndB
  obtain ⟨hUc, hUp⟩ := lift_facts hm hp0b (t := M₃ ++ q :: v' :: z :: (u' :: M₁)) hrot hndR
    (by simp; omega)
  obtain ⟨R₁, R₂, e', he', hUeq⟩ := lift_full_of_three blown cell (fun y => cell y 0) side
    side_ne_one (p := p0) (A := M₃) (B := u' :: M₁) hqb hv'b hzb
  obtain ⟨PU, hPUc, hPUp⟩ := path_of_full symm hUc he' (f := cell z) (by simpa using hUeq)
  exact hasClosedTour_add_two_of_path hk3 hkm hKk hA hndB hcovB (z := z) rfl hPUc
    ((hPUp.trans hUp).trans (hrotp.flatMap_right _))

end VoiceTours.Window
