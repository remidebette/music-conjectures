module

public import MusicConjectures.Regions.HexOneTwoTrack

/-!
# Hexagonal pads, steps 1 and 2: the regions are counted by `hexCount`

These are the regions of the hexagonal pads (`Regions.Periodic.hexGrid`) whose cell `(a, b)`
carries the note `a + 2b` of an `m`-note clock: connected sets of cells with each note once
(`NoteGrid.IsDomainOf hexGrid m 1 2`, `HexRegion`).

**Theorem** (`card_hexClass`). Up to translation (`HexClass`) the regions number `hexCount m`.
So for `m ≥ 4` they number `hexA m - lucas m + hexC m` (`card_hexClass_formula`), and on 12
notes 3320 (`card_hexClass_twelve`). This is the theorem of `notes/problems/mo-92966.md`,
section "Hexagonal pads, steps 1 and 2".

The proof has three steps.
1. Each class has exactly one region whose lowest value is at the cell `0`
   (`HexDom`, `card_hexClass_eq`).
2. Such a region is read value by value, from `0` to `3 m - 1` (`lt_three_mul`). Each value
   gives one letter (`encodeLetter`):
   - no cell;
   - the first cell;
   - or a cell at place `0`, `1` or `2`, counted from where it would touch the last cell before
     it.
   The key lemma `turn_le` shows that one of these three places is always the right one.
3. The word gives the region back: the cells are `cellSet`, the rows `rowFnW`
   (`rowAt_encodeWord`). A good word is the word of its cells (`getElem?_eq_encodeLetter`). The
   machine accepts exactly the connected words (`accepts_iff_good`). "Each note once" is "one
   cell among `r`, `m + r`, `2 m + r` for each `r`" (`oneEach_iff`). So regions moved to `0` and
   the words counted by `hexCount m` correspond one to one (`card_hexDom`).

A check against the enumerator: swapping `a` and `b` turns the note `2a + b` of `SevenHex` into
`a + 2b` (`hexClassSwap`), so the 96 regions that `SevenHex.count_seven_hex` lists on 7 notes are
also given by the formula (`card_hexClassOf_seven_two_one`).
-/

@[expose] public section

namespace HexOneTwo

open StepsOneTwo FundamentalDomains NoteGrid Regions.Periodic

/-! ### The rows a word gives -/

theorem lastCell_eq_of {l : List Letter} {v L : ℕ} (hv : v ≤ l.length) (hL : L < v)
    (hLc : IsCell l L) (hgap : ∀ u, L < u → u < v → ¬IsCell l u) :
    lastCell (l.take v) = some (L, rowAt l L) := by
  obtain ⟨h1, h2⟩ := lastCell_take l v hv
  cases h : lastCell (l.take v) with
  | none => exact absurd hLc (h1.1 h L hL)
  | some Lr =>
    obtain ⟨L', r'⟩ := Lr
    obtain ⟨hL'v, hL'c, hgap', rfl⟩ := h2 L' r' h
    have : L' = L := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hgap' L hlt hL hLc
      · exact hgap L' hgt hL'v hL'c
    subst this; rfl

theorem rowAt_first {l : List Letter} {v : ℕ} {p : Fin 3} (hv : l[v]? = some (some p))
    (hfirst : ∀ u < v, ¬IsCell l u) : rowAt l v = 0 := by
  have hvl : v < l.length := IsCell.lt (w := l) ⟨p, hv⟩
  rw [rowAt_cell hv, ((lastCell_take l v hvl.le).1).2 hfirst]
  rfl

theorem rowAt_next {l : List Letter} {v : ℕ} {p : Fin 3} (hv : l[v]? = some (some p)) {L : ℕ}
    (hL : L < v) (hLc : IsCell l L) (hgap : ∀ u, L < u → u < v → ¬IsCell l u) :
    rowAt l v = rowAt l L + rowsApart (v - L) + ((p : ℤ) - 1) := by
  have hvl : v < l.length := IsCell.lt (w := l) ⟨p, hv⟩
  rw [rowAt_cell hv, lastCell_eq_of hvl.le hL hLc hgap]
  rfl

/-! ### The letters of a set of cells -/

/-- A whole number put in `0, 1, 2`. -/
def toFin3 (z : ℤ) : Fin 3 := ⟨(max 0 (min 2 z)).toNat, by omega⟩

theorem toFin3_val {z : ℤ} (h0 : 0 ≤ z) (h2 : z ≤ 2) : (((toFin3 z : Fin 3) : ℕ) : ℤ) = z := by
  simp only [toFin3]; omega

theorem toFin3_natCast (p : Fin 3) : toFin3 ((p : ℕ) : ℤ) = p := by
  apply Fin.ext; simp only [toFin3]; have := p.isLt; omega

open Classical in
/-- The letter of the value `v` for the cells `F` with rows `β`: no cell, the first cell (place
`0`), or a cell at place `β v - β L - rowsApart (v - L)` from where it would touch the last cell
`L` before it. -/
noncomputable def encodeLetter (F : Finset ℤ) (β : ℤ → ℤ) (v : ℤ) : Letter :=
  if v ∈ F then
    if h : (F.filter (· < v)).Nonempty then
      some (toFin3 (β v - β ((F.filter (· < v)).max' h) -
        rowsApart (v - (F.filter (· < v)).max' h).toNat + 1))
    else some 1
  else none

theorem encodeLetter_congr {F : Finset ℤ} {β β' : ℤ → ℤ} (h : ∀ v ∈ F, β v = β' v) (v : ℤ) :
    encodeLetter F β v = encodeLetter F β' v := by
  unfold encodeLetter
  split_ifs with hv hne
  · rw [h v hv, h _ (Finset.mem_filter.1 ((F.filter (· < v)).max'_mem hne)).1]
  · rfl
  · rfl

theorem rise_eq_rowsApart_of {d : ℤ} (h1 : 1 ≤ d) (h3 : d ≤ 3) : rise d = rowsApart d.toNat := by
  unfold rise rowsApart; split_ifs <;> omega

/-! ### A word is read back from its cells and rows -/

/-- **Each letter of a word is the letter of its cells and rows**, when the first cell has the
letter of place `0`. -/
theorem getElem?_eq_encodeLetter {l : List Letter} (hf : FirstOK l) {v : ℕ} (hv : v < l.length) :
    l[v]? = some (encodeLetter (cellSet l) (rowFnW l) v) := by
  rw [List.getElem?_eq_getElem hv]
  congr 1
  unfold encodeLetter
  rcases hx : l[v] with _ | p
  · have : (v : ℤ) ∉ cellSet l := by
      rw [natCast_mem_cellSet]; rintro ⟨q, hq⟩
      rw [List.getElem?_eq_getElem hv, hx] at hq; cases hq
    rw [ite_eq_right this]
  · have hx' : l[v]? = some (some p) := by rw [List.getElem?_eq_getElem hv, hx]
    rw [ite_eq_left (natCast_mem_cellSet.2 ⟨p, hx'⟩)]
    split_ifs with hne
    · set M := ((cellSet l).filter (· < (v : ℤ))).max' hne with hM
      have hMm := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      rw [← hM] at hMm
      obtain ⟨hM0, hMc⟩ := mem_cellSet.1 hMm.1
      have hgap : ∀ u, M.toNat < u → u < v → ¬IsCell l u := by
        intro u h1 h2 hu
        have : (u : ℤ) ≤ M := Finset.le_max' _ _ (Finset.mem_filter.2
          ⟨natCast_mem_cellSet.2 hu, by exact_mod_cast h2⟩)
        omega
      have hr := rowAt_next hx' (L := M.toNat) (by omega) hMc hgap
      have e1 : rowFnW l (v : ℤ) = rowAt l v := by simp [rowFnW]
      have e2 : rowFnW l M = rowAt l M.toNat := rfl
      have e3 : ((v : ℤ) - M).toNat = v - M.toNat := by omega
      rw [e1, e2, e3, hr]
      congr 1
      rw [show rowAt l M.toNat + rowsApart (v - M.toNat) + ((p : ℕ) - 1 : ℤ) - rowAt l M.toNat -
        rowsApart (v - M.toNat) + 1 = ((p : ℕ) : ℤ) by ring, toFin3_natCast]
    · have hfirst : ∀ u < v, ¬IsCell l u := by
        intro u hu hc
        exact hne ⟨u, Finset.mem_filter.2 ⟨natCast_mem_cellSet.2 hc, by exact_mod_cast hu⟩⟩
      rw [hf v p hx' hfirst]

/-! ### The word of a set of cells -/

section Encode

variable {F : Finset ℤ} {β : ℤ → ℤ}

/-- The word of length `n` of the values `F` with rows `β`. -/
noncomputable def encodeWord (F : Finset ℤ) (β : ℤ → ℤ) (n : ℕ) : List Letter :=
  List.ofFn fun i : Fin n => encodeLetter F β i

theorem encodeWord_getElem? {n v : ℕ} :
    (encodeWord F β n)[v]? = if v < n then some (encodeLetter F β v) else none := by
  unfold encodeWord
  split_ifs with h
  · simp [h]
  · simp [h]

theorem length_encodeWord (n : ℕ) : (encodeWord F β n).length = n := by simp [encodeWord]

theorem isCell_encodeWord {n : ℕ} (hF : ∀ v ∈ F, v < n) {v : ℕ} :
    IsCell (encodeWord F β n) v ↔ (v : ℤ) ∈ F := by
  unfold IsCell
  rw [encodeWord_getElem?]
  constructor
  · rintro ⟨p, hp⟩
    split_ifs at hp with h
    · unfold encodeLetter at hp
      split_ifs at hp with h1
      · exact h1
      · exact h1
      · cases hp
  · intro hv
    have hvn : v < n := by have := hF _ hv; omega
    rw [ite_eq_left hvn]
    unfold encodeLetter
    rw [ite_eq_left hv]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem cellSet_encodeWord {n : ℕ} (hF : ∀ v ∈ F, v < n) (hnn : ∀ v ∈ F, 0 ≤ v) :
    cellSet (encodeWord F β n) = F := by
  ext z
  rw [mem_cellSet]
  constructor
  · rintro ⟨h0, hc⟩
    have := (isCell_encodeWord hF).1 hc
    rwa [Int.toNat_of_nonneg h0] at this
  · intro hz
    refine ⟨hnn z hz, (isCell_encodeWord hF).2 ?_⟩
    rwa [Int.toNat_of_nonneg (hnn z hz)]

variable (hc : ((hGraph β).induce (F : Set ℤ)).Connected) (h0 : (0 : ℤ) ∈ F)
  (hnn : ∀ v ∈ F, 0 ≤ v) (hβ : β 0 = 0)
include hc h0 hnn hβ

/-- **The rows read back from the word are the rows.** -/
theorem rowAt_encodeWord {n : ℕ} (hF : ∀ v ∈ F, v < n) :
    ∀ v : ℕ, (v : ℤ) ∈ F → rowAt (encodeWord F β n) v = β v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  set l := encodeWord F β n
  have hvn : v < n := by have := hF _ hv; omega
  rcases Nat.eq_zero_or_pos v with rfl | hpos
  · have hc0 : IsCell l 0 := (isCell_encodeWord hF).2 hv
    obtain ⟨p, hp⟩ := hc0
    rw [rowAt_first hp (fun u hu => absurd hu (Nat.not_lt_zero _))]
    simpa using hβ.symm
  · have hne : (F.filter (· < (v : ℤ))).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, by omega⟩⟩
    set M := (F.filter (· < (v : ℤ))).max' hne with hM
    have hMm := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    rw [← hM] at hMm
    have hM0 := hnn M hMm.1
    have hMv := hMm.2
    -- the gap below `v` is at most `3`
    have hgap3 : (v : ℤ) ≤ M + 3 := by
      obtain ⟨u, hu, h1, h2⟩ := exists_mem_cut hc (Finset.mem_coe.2 hMm.1) (Finset.mem_coe.2 hv)
        (t := M + 1) (by omega) (by omega)
      by_contra hlt
      have : u ≤ M := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hu, by omega⟩)
      omega
    have hturn := turn_le hc (Finset.mem_coe.2 hMm.1) (Finset.mem_coe.2 hv)
      (show Step M v by unfold Step; omega)
    rw [rise_eq_rowsApart_of (by omega) (by omega), abs_le] at hturn
    set p := toFin3 (β v - β M - rowsApart ((v : ℤ) - M).toNat + 1) with hp
    have hpv : (((p : Fin 3) : ℕ) : ℤ) = β v - β M - rowsApart ((v : ℤ) - M).toNat + 1 :=
      toFin3_val (by omega) (by omega)
    have hlv : l[v]? = some (some p) := by
      rw [encodeWord_getElem?, ite_eq_left hvn]
      unfold encodeLetter
      rw [ite_eq_left hv, dite_eq_left hne]
    have hMc : IsCell l M.toNat := (isCell_encodeWord hF).2 (by rw [Int.toNat_of_nonneg hM0]; exact hMm.1)
    have hgap : ∀ u, M.toNat < u → u < v → ¬IsCell l u := by
      intro u h1 h2 hu
      have : (u : ℤ) ≤ M := Finset.le_max' _ _ (Finset.mem_filter.2
        ⟨(isCell_encodeWord hF).1 hu, by exact_mod_cast h2⟩)
      omega
    rw [rowAt_next hlv (by omega) hMc hgap, ih M.toNat (by omega)
      (by rw [Int.toNat_of_nonneg hM0]; exact hMm.1), Int.toNat_of_nonneg hM0, hpv,
      show ((v : ℤ) - M).toNat = v - M.toNat by omega]
    ring

end Encode

/-! ### One cell for each note -/

section Notes

variable {m : ℕ}

theorem card_filter_eq_one_iff_existsUnique {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] : (Finset.univ.filter P).card = 1 ↔ ∃! a, P a := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hP : ∀ b, P b ↔ b = a := fun b => by
      have := congrArg (b ∈ ·) ha
      simpa using this
    exact ⟨a, (hP a).2 rfl, fun b hb => (hP b).1 hb⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, by ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]; exact ⟨hu b, fun h => h ▸ ha⟩⟩

theorem pos_val (k : Fin 3) (r : Fin m) : ((pos k r : ℕ) : ℤ) = (k : ℕ) * m + (r : ℕ) := by
  simp [pos]

theorem pos_emod (k : Fin 3) (r : Fin m) : ((pos k r : ℕ) : ℤ) % m = (r : ℕ) := by
  rw [pos_val, add_comm, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by have := r.isLt; omega)

theorem pos_inj {k k' : Fin 3} {r r' : Fin m}
    (h : ((pos k r : ℕ) : ℤ) = ((pos k' r' : ℕ) : ℤ)) : k = k' ∧ r = r' := by
  have hr : r = r' := by
    have := congrArg (· % (m : ℤ)) h
    simp only [pos_emod] at this
    exact Fin.ext (by exact_mod_cast this)
  subst hr
  refine ⟨Fin.ext ?_, rfl⟩
  rw [pos_val, pos_val] at h
  have hm : (0 : ℤ) < m := by have := r.isLt; omega
  have : ((k : ℕ) : ℤ) * m = ((k' : ℕ) : ℤ) * m := by linarith
  exact_mod_cast mul_right_cancel₀ hm.ne' this

theorem exists_pos {v : ℤ} (h0 : 0 ≤ v) (h3 : v < 3 * m) :
    ∃ k : Fin 3, ∃ r : Fin m, v = ((pos k r : ℕ) : ℤ) := by
  obtain ⟨k, r, h⟩ := pos_surj (m := m) ⟨v.toNat, by omega⟩
  exact ⟨k, r, by rw [← h]; simp; omega⟩

/-- **One cell for each note.** For values in `[0, 3 m)`: one value among `r`, `m + r`, `2 m + r`
for each `r < m` exactly when there are `m` values with different notes. -/
theorem oneEach_iff [NeZero m] {F : Finset ℤ} (hlo : ∀ v ∈ F, 0 ≤ v) (hhi : ∀ v ∈ F, v < 3 * m) :
    (∀ r : Fin m, (Finset.univ.filter fun k : Fin 3 => ((pos k r : ℕ) : ℤ) ∈ F).card = 1) ↔
      F.card = m ∧ Set.InjOn (fun v : ℤ => (v : ZMod m)) F := by
  simp only [card_filter_eq_one_iff_existsUnique]
  constructor
  · intro h
    choose k hk hu using h
    constructor
    · rw [show m = (Finset.univ : Finset (Fin m)).card by simp]
      symm
      refine Finset.card_bij (fun r _ => ((pos (k r) r : ℕ) : ℤ)) (fun r _ => hk r)
        (fun r _ r' _ e => (pos_inj e).2) fun v hv => ?_
      obtain ⟨k', r, rfl⟩ := exists_pos (hlo v hv) (hhi v hv)
      exact ⟨r, Finset.mem_univ _, by rw [hu r k' hv]⟩
    · intro v hv v' hv' e
      simp only [ZMod.intCast_eq_intCast_iff'] at e
      obtain ⟨a, r, rfl⟩ := exists_pos (hlo v hv) (hhi v hv)
      obtain ⟨a', r', rfl⟩ := exists_pos (hlo v' hv') (hhi v' hv')
      rw [pos_emod, pos_emod] at e
      have hr : r = r' := Fin.ext (by exact_mod_cast e)
      subst hr
      rw [hu r a hv, hu r a' hv']
  · rintro ⟨hcard, hinj⟩ r
    have hm : (0 : ℤ) < m := by have := r.isLt; omega
    let f : ∀ v ∈ F, Fin m := fun v _ => ⟨(v % m).toNat, by
      have := Int.emod_lt_of_pos v hm; have := Int.emod_nonneg v hm.ne'; omega⟩
    have hf : ∀ (k : Fin 3) (r : Fin m) (h), f ((pos k r : ℕ) : ℤ) h = r := by
      intro k r h; apply Fin.ext; simp only [f, pos_emod]; simp
    have hres : ∀ v (hv : v ∈ F), (v : ZMod m) = (((f v hv : ℕ) : ℤ) : ZMod m) := by
      intro v hv
      rw [ZMod.intCast_eq_intCast_iff']
      simp only [f]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg v hm.ne'), Int.emod_emod_of_dvd _ dvd_rfl]
    obtain ⟨v, hv, hrv⟩ := Finset.surj_on_of_inj_on_of_card_le f (fun v hv => Finset.mem_univ _)
      (fun v v' hv hv' e => hinj hv hv' (by simp only; rw [hres v hv, hres v' hv', e]))
      (by rw [Finset.card_univ, Fintype.card_fin, hcard]) r (Finset.mem_univ _)
    obtain ⟨k, r', rfl⟩ := exists_pos (hlo v hv) (hhi v hv)
    rw [hf _ _ hv] at hrv
    subst hrv
    refine ⟨k, hv, fun k' hk' => ?_⟩
    have := hinj hk' hv (by
      simp only [ZMod.intCast_eq_intCast_iff', pos_emod])
    exact (pos_inj this).1

end Notes

/-! ### Good words -/

theorem connected_congr {β β' : ℤ → ℤ} {F : Finset ℤ} (h : ∀ v ∈ F, β v = β' v) :
    ((hGraph β).induce (F : Set ℤ)).Connected ↔ ((hGraph β').induce (F : Set ℤ)).Connected := by
  rw [← hex_connected_cells_iff, ← hex_connected_cells_iff,
    show cells β F = cells β' F from Finset.image_congr fun v hv => cell_congr (h v hv)]

theorem good_encodeWord {F : Finset ℤ} {β : ℤ → ℤ}
    (hc : ((hGraph β).induce (F : Set ℤ)).Connected) (h0 : (0 : ℤ) ∈ F)
    (hnn : ∀ v ∈ F, 0 ≤ v) (hβ : β 0 = 0) {n : ℕ} (hF : ∀ v ∈ F, v < n) :
    Good (encodeWord F β n) := by
  have hcs := cellSet_encodeWord (β := β) hF hnn
  refine ⟨by rw [hcs]; exact ⟨0, h0⟩, ?_, ?_⟩
  · rw [hcs]
    refine (connected_congr fun v hv => ?_).1 hc
    have := rowAt_encodeWord hc h0 hnn hβ hF v.toNat (by rwa [Int.toNat_of_nonneg (hnn v hv)])
    rw [rowFnW, this, Int.toNat_of_nonneg (hnn v hv)]
  · intro v p hv hfirst
    have hvn : v < n := by
      have := IsCell.lt (w := encodeWord F β n) ⟨p, hv⟩; rwa [length_encodeWord] at this
    rw [encodeWord_getElem?, ite_eq_left hvn] at hv
    unfold encodeLetter at hv
    split_ifs at hv with h1 h2
    · exfalso
      obtain ⟨u, hu⟩ := h2
      rw [Finset.mem_filter] at hu
      have hu0 := hnn u hu.1
      exact hfirst u.toNat (by omega)
        ((isCell_encodeWord hF).2 (by rw [Int.toNat_of_nonneg hu0]; exact hu.1))
    · exact (Option.some.inj (Option.some.inj hv)).symm
    · cases hv

theorem isSome_iff_mem_cellSet {n : ℕ} (w : Fin n → Letter) (i : Fin n) :
    (w i).isSome ↔ ((i : ℕ) : ℤ) ∈ cellSet (List.ofFn w) := by
  rw [natCast_mem_cellSet, IsCell, List.getElem?_ofFn]
  simp [Option.isSome_iff_exists]

/-- The conditions of `hexCount`, said with the cells of the word. -/
theorem hexCount_cond_iff {m : ℕ} [NeZero m] (w : Fin (3 * m) → Letter) :
    ((∀ h : 0 < 3 * m, (w ⟨0, h⟩).isSome) ∧
      (∀ r : Fin m, (Finset.univ.filter fun k : Fin 3 => (w (pos k r)).isSome).card = 1) ∧
      machine.eval (List.ofFn w) ∈ machine.accept) ↔
    (Good (List.ofFn w) ∧ (0 : ℤ) ∈ cellSet (List.ofFn w) ∧ (cellSet (List.ofFn w)).card = m ∧
      Set.InjOn (fun v : ℤ => (v : ZMod m)) (cellSet (List.ofFn w))) := by
  have hm : 0 < 3 * m := by have := NeZero.pos m; omega
  have hlo : ∀ v ∈ cellSet (List.ofFn w), 0 ≤ v := fun v hv => nonneg_of_mem hv
  have hhi : ∀ v ∈ cellSet (List.ofFn w), v < 3 * m := fun v hv => by
    have := (mem_cellSet.1 hv)
    have := this.2.lt
    simp at this; omega
  simp only [isSome_iff_mem_cellSet]
  rw [oneEach_iff hlo hhi, machine_accepts_iff, accepts_iff_good]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h2, by simpa using h0 hm, h1⟩
  · rintro ⟨h2, h0, h1⟩
    exact ⟨fun _ => by simpa using h0, h1, h2⟩

/-! ### Regions moved to `0` -/

/-- The regions of the hexagonal pads whose cell `(a, b)` carries the note `a + 2b` of an
`m`-note clock, moved so that their lowest value is at the cell `0`. -/
def HexDom (m : ℕ) : Type :=
  {D : Finset (Fin 2 → ℤ) // IsDomainOf hexGrid m 1 2 D ∧ (0 : Fin 2 → ℤ) ∈ D ∧ ∀ x ∈ D, 0 ≤ val x}

theorem isDomainOf_hex_iff {m : ℕ} [NeZero m] (D : Finset (Fin 2 → ℤ)) :
    IsDomainOf hexGrid m 1 2 D ↔ D.card = m ∧ GoodOf hexGrid m 1 2 D := by
  rw [IsDomainOf, noteLattice, isFundamentalDomain_ker_iff _ (noteHom_one_two_surjective m),
    ZMod.card, GoodOf]
  tauto

section Dom

variable {m : ℕ} [NeZero m]

theorem hexDom_injOn (D : HexDom m) : Set.InjOn val (D.1 : Set (Fin 2 → ℤ)) := by
  have := (((isDomainOf_hex_iff D.1).1 D.2.1).2).2
  exact fun x hx y hy hxy => this hx hy (by rw [noteHom_eq, noteHom_eq, hxy])

/-- The values of a region. -/
noncomputable def domVals (D : HexDom m) : Finset ℤ := D.1.image val

theorem domVals_spec (D : HexDom m) :
    ((hGraph (rowFn D.1)).induce (domVals D : Set ℤ)).Connected ∧ (0 : ℤ) ∈ domVals D ∧
      (∀ v ∈ domVals D, 0 ≤ v) ∧ rowFn D.1 0 = 0 ∧ (domVals D).card = m ∧
      Set.InjOn (fun v : ℤ => (v : ZMod m)) (domVals D) ∧ ∀ v ∈ domVals D, v < 3 * m := by
  obtain ⟨hdom, h0, hnn⟩ := D.2
  obtain ⟨hcard, hconn, hnote⟩ := (isDomainOf_hex_iff D.1).1 hdom
  have hinj := hexDom_injOn D
  have hD := eq_cells hinj
  have hc : ((hGraph (rowFn D.1)).induce (domVals D : Set ℤ)).Connected := by
    rw [← hex_connected_cells_iff, domVals, ← hD]; exact hconn
  have hv0 : val (0 : Fin 2 → ℤ) = 0 := by simp [val]
  have hz : (0 : ℤ) ∈ domVals D := Finset.mem_image.2 ⟨0, h0, hv0⟩
  have hcardF : (domVals D).card = m := by rw [domVals, Finset.card_image_of_injOn hinj, hcard]
  refine ⟨hc, hz, ?_, ?_, hcardF, ?_, fun v hv => hcardF ▸ lt_three_mul hc hz hv⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    exact hnn x hx
  · have := rowFn_spec hinj h0; rwa [hv0] at this
  · rintro _ hv _ hv' e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv')
    rw [hnote hx hy (by simp only at e; rw [noteHom_eq, noteHom_eq, e])]

/-- The word of a region. -/
noncomputable def domWord (D : HexDom m) : Fin (3 * m) → Letter :=
  fun i => encodeLetter (domVals D) (rowFn D.1) (i : ℕ)

omit [NeZero m] in
theorem ofFn_domWord (D : HexDom m) :
    List.ofFn (domWord D) = encodeWord (domVals D) (rowFn D.1) (3 * m) := rfl

theorem domWord_cond (D : HexDom m) :
    Good (List.ofFn (domWord D)) ∧ (0 : ℤ) ∈ cellSet (List.ofFn (domWord D)) ∧
      (cellSet (List.ofFn (domWord D))).card = m ∧
      Set.InjOn (fun v : ℤ => (v : ZMod m)) (cellSet (List.ofFn (domWord D))) := by
  obtain ⟨hc, h0, hnn, hβ, hcard, hinj, hhi⟩ := domVals_spec D
  rw [ofFn_domWord, cellSet_encodeWord (by exact_mod_cast hhi) hnn]
  exact ⟨good_encodeWord hc h0 hnn hβ (by exact_mod_cast hhi), h0, hcard, hinj⟩

theorem domWord_injective : Function.Injective (domWord (m := m)) := by
  intro D D' h
  have hl := congrArg List.ofFn h
  rw [ofFn_domWord, ofFn_domWord] at hl
  obtain ⟨hc, h0, hnn, hβ, -, -, hhi⟩ := domVals_spec D
  obtain ⟨hc', h0', hnn', hβ', -, -, hhi'⟩ := domVals_spec D'
  have hF : domVals D = domVals D' := by
    rw [← cellSet_encodeWord (β := rowFn D.1) (n := 3 * m) (by exact_mod_cast hhi) hnn,
      ← cellSet_encodeWord (β := rowFn D'.1) (n := 3 * m) (by exact_mod_cast hhi') hnn', hl]
  have hβeq : ∀ v ∈ domVals D, rowFn D.1 v = rowFn D'.1 v := by
    intro v hv
    have hv' : v ∈ domVals D' := hF ▸ hv
    have e1 := rowAt_encodeWord hc h0 hnn hβ (n := 3 * m) (by exact_mod_cast hhi) v.toNat
      (by rwa [Int.toNat_of_nonneg (hnn v hv)])
    have e2 := rowAt_encodeWord hc' h0' hnn' hβ' (n := 3 * m) (by exact_mod_cast hhi') v.toNat
      (by rwa [Int.toNat_of_nonneg (hnn v hv)])
    rw [hl, e2, Int.toNat_of_nonneg (hnn v hv)] at e1
    exact e1.symm
  apply Subtype.ext
  rw [eq_cells (hexDom_injOn D), eq_cells (hexDom_injOn D')]
  change cells (rowFn D.1) (domVals D) = cells (rowFn D'.1) (domVals D')
  rw [← hF]
  exact Finset.image_congr fun v hv => cell_congr (hβeq v hv)

/-- The region of a word: its cells in their rows. -/
noncomputable def wordCells (l : List Letter) : Finset (Fin 2 → ℤ) := cells (rowFnW l) (cellSet l)

theorem cell_injective (β : ℤ → ℤ) : Function.Injective (cell β) :=
  Function.LeftInverse.injective (g := val) fun v => val_cell β v

/-- **Every good word with one cell for each note is the word of a region.** -/
theorem exists_domWord {w : Fin (3 * m) → Letter}
    (h : Good (List.ofFn w) ∧ (0 : ℤ) ∈ cellSet (List.ofFn w) ∧ (cellSet (List.ofFn w)).card = m ∧
      Set.InjOn (fun v : ℤ => (v : ZMod m)) (cellSet (List.ofFn w))) :
    ∃ D : HexDom m, domWord D = w := by
  obtain ⟨hg, h0, hcard, hinj⟩ := h
  set l := List.ofFn w with hl
  set F := cellSet l
  set β := rowFnW l
  have hβ0 : β 0 = 0 := by
    obtain ⟨p, hp⟩ := (natCast_mem_cellSet (v := 0)).1 h0
    exact rowAt_first hp fun u hu => absurd hu (Nat.not_lt_zero _)
  have hcell0 : cell β 0 = 0 := by funext i; fin_cases i <;> simp [cell, hβ0]
  have hinjc : Set.InjOn val (cells β F : Set (Fin 2 → ℤ)) := by
    rintro _ hx _ hy e
    obtain ⟨v, -, rfl⟩ := mem_cells.1 (Finset.mem_coe.1 hx)
    obtain ⟨u, -, rfl⟩ := mem_cells.1 (Finset.mem_coe.1 hy)
    rw [val_cell, val_cell] at e; rw [e]
  have hdom : IsDomainOf hexGrid m 1 2 (cells β F) := by
    rw [isDomainOf_hex_iff]
    refine ⟨by rw [cells, Finset.card_image_of_injective _ (cell_injective β), hcard],
      (hex_connected_cells_iff β F).2 hg.2.1, ?_⟩
    rintro _ hx _ hy e
    obtain ⟨v, hv, rfl⟩ := mem_cells.1 (Finset.mem_coe.1 hx)
    obtain ⟨u, hu, rfl⟩ := mem_cells.1 (Finset.mem_coe.1 hy)
    rw [noteHom_eq, noteHom_eq, val_cell, val_cell] at e
    rw [hinj hv hu e]
  let D : HexDom m := ⟨cells β F, hdom, mem_cells.2 ⟨0, h0, hcell0⟩, fun x hx => by
    obtain ⟨v, hv, rfl⟩ := mem_cells.1 hx
    rw [val_cell]; exact nonneg_of_mem hv⟩
  refine ⟨D, funext fun i => ?_⟩
  have hvals : domVals D = F := by
    simp only [domVals, D, cells, Finset.image_image, Function.comp_def, val_cell, Finset.image_id']
  have hrows : ∀ v ∈ F, rowFn D.1 v = β v := by
    intro v hv
    have := rowFn_spec hinjc (mem_cells.2 ⟨v, hv, rfl⟩)
    rwa [val_cell, cell_apply_one] at this
  have hi : l[(i : ℕ)]? = some (w i) := by simp [hl]
  rw [getElem?_eq_encodeLetter hg.2.2 (by simp [hl])] at hi
  rw [domWord, hvals, encodeLetter_congr (F := F) hrows]
  exact (Option.some.inj hi)

/-- **The regions moved to `0` are counted by `hexCount`.** -/
theorem card_hexDom : Nat.card (HexDom m) = hexCount m := by
  unfold hexCount
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun D => ⟨domWord D, ?_⟩) ⟨fun D D' h => ?_, fun w => ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hexCount_cond_iff _).2 (domWord_cond D)⟩
  · exact domWord_injective (congrArg Subtype.val h)
  · obtain ⟨D, hD⟩ := exists_domWord ((hexCount_cond_iff w.1).1
      (Finset.mem_filter.1 w.2).2)
    exact ⟨D, Subtype.ext hD⟩

end Dom

/-! ### Regions up to translation -/

open scoped Pointwise

/-- The regions of the hexagonal pads for the note `sa a + sb b` of an `m`-note clock: connected
fundamental domains of `noteLattice m sa sb` in `hexGrid`. -/
abbrev HexRegionOf (m : ℕ) (sa sb : ℤ) : Type :=
  {D : Finset (Fin 2 → ℤ) // IsDomainOf hexGrid m sa sb D}

/-- Two regions are translates of each other. -/
def hexTransSetoid (m : ℕ) (sa sb : ℤ) : Setoid (HexRegionOf m sa sb) where
  r D E := ∃ p : Fin 2 → ℤ, E.1 = p +ᵥ D.1
  iseqv := {
    refl := fun D => ⟨0, (zero_vadd _ _).symm⟩
    symm := fun {D E} ⟨p, h⟩ => ⟨-p, by rw [h, neg_vadd_vadd]⟩
    trans := fun {D E F} ⟨p, h⟩ ⟨q, h'⟩ => ⟨q + p, by rw [h', h, vadd_vadd]⟩ }

/-- The regions up to translation. -/
def HexClassOf (m : ℕ) (sa sb : ℤ) : Type := Quotient (hexTransSetoid m sa sb)

/-- The regions for the note `a + 2b`. -/
abbrev HexRegion (m : ℕ) : Type := HexRegionOf m 1 2

/-- The regions for the note `a + 2b`, up to translation. -/
abbrev HexClass (m : ℕ) : Type := HexClassOf m 1 2

theorem isDomainOf_hex_vadd {m : ℕ} [NeZero m] {D : Finset (Fin 2 → ℤ)}
    (h : IsDomainOf hexGrid m 1 2 D) (a : Fin 2 → ℤ) : IsDomainOf hexGrid m 1 2 (a +ᵥ D) := by
  rw [isDomainOf_hex_iff] at h ⊢
  exact ⟨by rw [Finset.card_vadd_finset, h.1], h.2.vadd transInv_hex a⟩

/-- **One region moved to `0` in each class up to translation.** -/
theorem card_hexClass_eq (m : ℕ) [NeZero m] : Nat.card (HexClass m) = Nat.card (HexDom m) := by
  let ι : HexDom m → HexClass m := fun D => Quotient.mk (hexTransSetoid m 1 2) ⟨D.1, D.2.1⟩
  symm
  refine Nat.card_eq_of_bijective ι ⟨fun D D' h => ?_, fun x => ?_⟩
  · obtain ⟨p, hp⟩ := Quotient.exact h
    have hp : D'.1 = p +ᵥ D.1 := hp
    have hpD' : p ∈ D'.1 := by rw [hp]; exact Finset.mem_vadd_finset.2 ⟨0, D.2.2.1, add_zero p⟩
    have hnD : -p ∈ D.1 := by
      have : (0 : Fin 2 → ℤ) ∈ p +ᵥ D.1 := hp ▸ D'.2.2.1
      obtain ⟨y, hy, e⟩ := Finset.mem_vadd_finset.1 this
      have hy' : y = -p := by rw [vadd_eq_add] at e; exact eq_neg_of_add_eq_zero_right e
      exact hy' ▸ hy
    have h1 := D'.2.2.2 p hpD'
    have h2 := D.2.2.2 _ hnD
    rw [val_neg] at h2
    have hp0 : p = 0 := hexDom_injOn D' hpD' D'.2.2.1 (by simp [val] at h1 h2 ⊢; omega)
    subst hp0
    rw [zero_vadd] at hp
    exact Subtype.ext hp.symm
  · induction x using Quotient.inductionOn with
    | h E =>
      have hne : E.1.Nonempty := by
        rw [← Finset.card_pos, ((isDomainOf_hex_iff E.1).1 E.2).1]; exact NeZero.pos m
      obtain ⟨c, hc, hcmin⟩ := Finset.exists_min_image E.1 val hne
      refine ⟨⟨-c +ᵥ E.1, isDomainOf_hex_vadd E.2 (-c),
        Finset.mem_vadd_finset.2 ⟨c, hc, neg_add_cancel c⟩, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.1 hx
        rw [vadd_eq_add, add_comm, val_add, val_neg]
        have := hcmin y hy
        omega
      · apply Quotient.sound
        exact ⟨c, by show E.1 = c +ᵥ (-c +ᵥ E.1); rw [vadd_neg_vadd]⟩

/-- **Hexagonal pads, steps 1 and 2: the regions up to translation are counted by `hexCount`.**
On the hexagonal pads whose cell `(a, b)` carries the note `a + 2b` of an `m`-note clock, the
connected fundamental domains up to translation number `hexCount m`. -/
theorem card_hexClass (m : ℕ) [NeZero m] : Nat.card (HexClass m) = hexCount m := by
  rw [card_hexClass_eq, card_hexDom]

/-- **The formula.** For `m ≥ 4` the regions up to translation number
`hexA m - lucas m + hexC m`: 10, 21, 36, ... and 3320 on 12 notes. -/
theorem card_hexClass_formula {m : ℕ} (hm : 4 ≤ m) :
    (Nat.card (HexClass m) : ℤ) = hexA m - lucas m + hexC m := by
  have : NeZero m := ⟨by omega⟩
  rw [card_hexClass, hexCount_eq hm]

theorem card_hexClass_twelve : Nat.card (HexClass 12) = 3320 := by
  rw [card_hexClass, hexCount_twelve]

/-! ### A check against the enumerator: the 7-note clock of `SevenHex` -/

/-- The swap of the two coordinates. -/
def swapV (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![x 1, x 0]

@[simp] theorem swapV_swapV (x : Fin 2 → ℤ) : swapV (swapV x) = x := by
  funext i; fin_cases i <;> rfl

theorem swapV_add (x y : Fin 2 → ℤ) : swapV (x + y) = swapV x + swapV y := by
  funext i; fin_cases i <;> rfl

theorem swapV_injective : Function.Injective swapV :=
  Function.LeftInverse.injective swapV_swapV

/-- The swap keeps the hexagonal touching (the diagonal is `±(1, 1)`). -/
def swapHom : hexGrid →g hexGrid where
  toFun := swapV
  map_rel' {x y} h := by
    rw [hexGrid_adj_iff] at h ⊢
    simp only [swapV, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

theorem noteHom_swapV (m : ℕ) (sa sb : ℤ) (x : Fin 2 → ℤ) :
    noteHom m sb sa (swapV x) = noteHom m sa sb x := by
  simp only [noteHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, swapV, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast; ring

theorem isDomainOf_swap {m : ℕ} [NeZero m] {sa sb : ℤ} (hs : Function.Surjective (noteHom m sa sb))
    (hs' : Function.Surjective (noteHom m sb sa)) {D : Finset (Fin 2 → ℤ)}
    (h : IsDomainOf hexGrid m sa sb D) : IsDomainOf hexGrid m sb sa (D.image swapV) := by
  rw [IsDomainOf, noteLattice, isFundamentalDomain_ker_iff _ hs] at h
  rw [IsDomainOf, noteLattice, isFundamentalDomain_ker_iff _ hs']
  obtain ⟨⟨hinj, hcard⟩, hc⟩ := h
  refine ⟨⟨?_, by rw [Finset.card_image_of_injective _ swapV_injective, hcard]⟩, ?_⟩
  · rintro _ hx _ hy e
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [noteHom_swapV, noteHom_swapV] at e
    rw [hinj (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy') e]
  · refine hc.map (SimpleGraph.induceHom swapHom fun x hx => ?_) ?_
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx))
    · rintro ⟨_, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨⟨x, hx⟩, rfl⟩

theorem image_swapV_swapV (D : Finset (Fin 2 → ℤ)) : (D.image swapV).image swapV = D := by
  rw [Finset.image_image]
  simp [Function.comp_def]

theorem image_swapV_vadd (p : Fin 2 → ℤ) (D : Finset (Fin 2 → ℤ)) :
    (p +ᵥ D).image swapV = swapV p +ᵥ D.image swapV := by
  ext x
  simp only [Finset.mem_image, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨swapV y, ⟨y, hy, rfl⟩, (swapV_add p y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨p + y, ⟨y, hy, rfl⟩, swapV_add p y⟩

/-- Swapping the coordinates turns the regions for `sa a + sb b` into those for `sb a + sa b`,
translates into translates. -/
def hexClassSwap {m : ℕ} [NeZero m] {sa sb : ℤ} (hs : Function.Surjective (noteHom m sa sb))
    (hs' : Function.Surjective (noteHom m sb sa)) : HexClassOf m sa sb ≃ HexClassOf m sb sa :=
  Quotient.congr
    { toFun := fun D => ⟨D.1.image swapV, isDomainOf_swap hs hs' D.2⟩
      invFun := fun D => ⟨D.1.image swapV, isDomainOf_swap hs' hs D.2⟩
      left_inv := fun D => Subtype.ext (image_swapV_swapV D.1)
      right_inv := fun D => Subtype.ext (image_swapV_swapV D.1) }
    fun D E => by
      show (∃ p, E.1 = p +ᵥ D.1) ↔ ∃ p, E.1.image swapV = p +ᵥ D.1.image swapV
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨swapV p, by rw [hp, image_swapV_vadd]⟩
      · rintro ⟨p, hp⟩
        refine ⟨swapV p, ?_⟩
        have := congrArg (Finset.image swapV) hp
        rwa [image_swapV_swapV, image_swapV_vadd, image_swapV_swapV] at this

theorem noteHom_two_one_surjective (m : ℕ) [NeZero m] : Function.Surjective (noteHom m 2 1) := by
  intro z
  refine ⟨![0, (z.val : ℤ)], ?_⟩
  simp [noteHom]

/-- **A check against the enumerator.** On the hexagonal pads whose cell `(a, b)` carries the
note `2a + b` of the 7-note clock (`SevenHex`), swapping `a` and `b` gives the note `a + 2b`, so
`card_hexClass_formula` counts their regions: 96 up to translation, as `SevenHex.count_seven_hex`
finds by listing them. -/
theorem card_hexClassOf_seven_two_one : Nat.card (HexClassOf 7 2 1) = 96 := by
  rw [← Nat.card_congr (hexClassSwap (noteHom_one_two_surjective 7) (noteHom_two_one_surjective 7))]
  have h := card_hexClass_formula (m := 7) (by norm_num)
  have e : hexA 7 - (lucas 7 : ℤ) + hexC 7 = 96 := by decide
  exact_mod_cast h.trans e

end HexOneTwo
