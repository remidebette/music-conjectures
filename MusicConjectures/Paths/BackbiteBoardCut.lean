module

public import MusicConjectures.Paths.BackbiteBoards

/-!
# The no-two-note-cut condition on boards of tiles is necessary

`BackbiteBoards.backbiteLinked_of_noGap` proves that backbites link all Hamiltonian paths (rows)
of any finite board of four-cycle tiles with no two-note cut (`NoGap`). This leaves the question
(`notes/problems/arxiv-2610.05068.md`): *is the condition on cuts needed?*

This file proves that **yes, it is needed**, by constructing an explicit connected finite board
`b4Tile` of **14 tiles on 28 notes** (`b4_isBoard`, `b4_connected`) whose rows are **not** linked
by backbites (`not_backbiteLinked_b4`).

The proof works for any four-gadget graph (`not_backbiteLinked_of_inv`): partition the vertices
into four blocks `V₀, V₁, V₂, V₃` with distinct vertices `eᵢ, fᵢ, mᵢ ∈ Vᵢ`, whose only inter-block
edges are the two 4-cycles `e₀–e₁–e₂–e₃–e₀` and `f₀–f₁–f₂–f₃–f₀`. Let
- `S = {e₀e₁, e₂e₃, f₁f₂, f₃f₀}` (the edges of the settled closed row `r₀₁`), and
- `T = {e₁e₂, e₃e₀, f₀f₁, f₂f₃}` (the edges of the settled closed row `r₁₀`).

Every Hamiltonian path reachable from `r₀₁` satisfies an invariant `Inv`:
1. All four edges of `S` appear in `l`, and both endpoints lie in the same block `Vᵢ`; or
2. Exactly one of `e₀e₁, e₂e₃` is missing from `l`, and one endpoint lies in `V₀ ∪ V₃` while the
   other lies in `V₁ ∪ V₂`; or
3. Exactly one of `f₁f₂, f₃f₀` is missing from `l`, and one endpoint lies in `V₀ ∪ V₁` while the
   other lies in `V₂ ∪ V₃`.

Because `r₀₁` satisfies `Inv` while `r₁₀` contains no edge of `S`, backbites can never link them.
-/

@[expose] public section

namespace Backbite.Tiles

open SimpleGraph List

/-! ### Part 1: Edge and crossing helpers on lists -/

section ListHelpers

variable {V : Type*}

/-- Two consecutive elements in `l` form the unordered edge `{x, y}`. -/
def HasEdge (l : List V) (x y : V) : Prop :=
  ∃ i : ℕ, ∃ h : i + 1 < l.length,
    (l[i] = x ∧ l[i + 1] = y) ∨ (l[i] = y ∧ l[i + 1] = x)

theorem hasEdge_symm {l : List V} {x y : V} : HasEdge l x y ↔ HasEdge l y x := by
  constructor <;> rintro ⟨i, h, p | p⟩ <;> exact ⟨i, h, by tauto⟩

theorem hasEdge_reverse {l : List V} {x y : V} : HasEdge l.reverse x y ↔ HasEdge l x y := by
  constructor
  · rintro ⟨i, h, hp⟩
    have hl : i + 1 < l.length := by simpa using h
    refine ⟨l.length - 2 - i, by omega, ?_⟩
    have e1 : l.reverse[i] = l[l.length - 1 - i]'(by omega) := by simp
    have e2 : l.reverse[i + 1] = l[l.length - 2 - i]'(by omega) := by
      simp [show l.length - 1 - (i + 1) = l.length - 2 - i by omega]
    have hidx : l.length - 2 - i + 1 = l.length - 1 - i := by omega
    rw [e1, e2] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, by simpa [hidx] using h1⟩
    · exact Or.inl ⟨h2, by simpa [hidx] using h1⟩
  · rintro ⟨i, h, hp⟩
    refine ⟨l.length - 2 - i, by simp; omega, ?_⟩
    have e1 : l.reverse[l.length - 2 - i]'(by simp; omega) = l[i + 1] := by
      simp [show l.length - 1 - (l.length - 2 - i) = i + 1 by omega]
    have e2 : l.reverse[l.length - 2 - i + 1]'(by simp; omega) = l[i] := by
      simp [show l.length - 1 - (l.length - 2 - i + 1) = i by omega]
    rw [e1, e2]
    exact hp.symm.imp And.symm And.symm

private theorem getElem_inj {l : List V} (hnd : l.Nodup) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : l[a] = l[b]) : a = b :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)

/-- `HasEdge` after a backbite: removes `{l[j - 1], l[j]}` and adds `{l[0], l[j]}`. -/
theorem hasEdge_backbite_iff {l : List V} (hnd : l.Nodup) {j : ℕ} (hj2 : 2 ≤ j) (hj : j < l.length)
    {x y : V} :
    HasEdge ((l.take j).reverse ++ l.drop j) x y ↔
      (HasEdge l x y ∧ ¬((x = l[j - 1] ∧ y = l[j]) ∨ (x = l[j] ∧ y = l[j - 1]))) ∨
      ((x = l[0]'(by omega) ∧ y = l[j]) ∨ (x = l[j] ∧ y = l[0]'(by omega))) := by
  have hlen : ((l.take j).reverse ++ l.drop j).length = l.length := by
    simp only [length_append, length_reverse, length_take, length_drop]; omega
  have get_lo : ∀ k (hk : k < j),
      ((l.take j).reverse ++ l.drop j)[k]'(by omega) = l[j - 1 - k]'(by omega) := fun k hk => by
    have hlt : k < (l.take j).reverse.length := by simp; omega
    simp only [getElem_append_left hlt, getElem_reverse, getElem_take,
      show (l.take j).length - 1 - k = j - 1 - k by simp; omega]
  have get_hi : ∀ k (hk1 : j ≤ k) (hk2 : k < l.length),
      ((l.take j).reverse ++ l.drop j)[k]'(by omega) = l[k] := fun k hk1 hk2 => by
    have hge : (l.take j).reverse.length ≤ k := by simp; omega
    simp only [getElem_append_right hge, getElem_drop,
      show (l.take j).reverse.length = j by simp; omega,
      show j + (k - j) = k by omega]
  constructor
  · rintro ⟨k, hk, hxy⟩
    have hk' : k + 1 < l.length := by rw [hlen] at hk; exact hk
    by_cases h1 : k + 1 < j
    · rw [get_lo k (by omega), get_lo (k + 1) h1] at hxy
      have hidx : j - 1 - (k + 1) + 1 = j - 1 - k := by omega
      left
      refine ⟨⟨j - 1 - (k + 1), by omega, ?_⟩, ?_⟩
      · rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr ⟨b, by simpa [hidx] using a⟩
        · exact Or.inl ⟨b, by simpa [hidx] using a⟩
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
        · have := getElem_inj hnd (by omega) hj (b.trans hy); omega
        · have := getElem_inj hnd (by omega) hj (a.trans hy); omega
        · have := getElem_inj hnd (by omega) hj (a.trans hx); omega
        · have := getElem_inj hnd (by omega) hj (b.trans hx); omega
    · by_cases h2 : k + 1 = j
      · have hk_eq : k = j - 1 := by omega
        rw [get_lo k (by omega), get_hi (k + 1) (by omega) hk'] at hxy
        have e0 : j - 1 - k = 0 := by omega
        simp only [e0, h2] at hxy
        rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr (Or.inl ⟨a.symm, b.symm⟩)
        · exact Or.inr (Or.inr ⟨b.symm, a.symm⟩)
      · rw [get_hi k (by omega) (by omega), get_hi (k + 1) (by omega) hk'] at hxy
        left; refine ⟨⟨k, hk', hxy⟩, ?_⟩
        rintro (⟨hx, _⟩ | ⟨_, hy⟩) <;> rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
        · have := getElem_inj hnd (by omega) (by omega) (a.trans hx); omega
        · have := getElem_inj hnd (by omega) (by omega) (b.trans hx); omega
        · have := getElem_inj hnd (by omega) (by omega) (b.trans hy); omega
        · have := getElem_inj hnd (by omega) (by omega) (a.trans hy); omega
  · rintro (⟨⟨k, hk, hxy⟩, hne_cut⟩ | hadd)
    · by_cases h1 : k + 1 < j
      · refine ⟨j - 2 - k, by rw [hlen]; omega, ?_⟩
        rw [get_lo (j - 2 - k) (by omega), get_lo (j - 2 - k + 1) (by omega)]
        have e1 : j - 1 - (j - 2 - k) = k + 1 := by omega
        have e2 : j - 1 - (j - 2 - k + 1) = k := by omega
        rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inr ⟨by simpa [e1] using b, by simpa [e2] using a⟩
        · exact Or.inl ⟨by simpa [e1] using b, by simpa [e2] using a⟩
      · by_cases h2 : k + 1 = j
        · exfalso
          have hk_eq : k = j - 1 := by omega
          have hk_succ : k + 1 = j := h2
          rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
          · exact hne_cut (Or.inl ⟨by simpa [hk_eq] using a.symm, by simpa [hk_succ] using b.symm⟩)
          · exact hne_cut (Or.inr ⟨by simpa [hk_succ] using b.symm, by simpa [hk_eq] using a.symm⟩)
        · refine ⟨k, by rw [hlen]; omega, ?_⟩
          rw [get_hi k (by omega) (by omega), get_hi (k + 1) (by omega) hk]
          exact hxy
    · refine ⟨j - 1, by rw [hlen]; omega, ?_⟩
      rw [get_lo (j - 1) (by omega), get_hi (j - 1 + 1) (by omega) (by omega)]
      have e0 : j - 1 - (j - 1) = 0 := by omega
      have ej : j - 1 + 1 = j := by omega
      simp only [e0, ej]
      rcases hadd with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a.symm, b.symm⟩
      · exact Or.inr ⟨b.symm, a.symm⟩

/-- Number of consecutive pairs in `l` crossing a Boolean predicate `P`. -/
def crossCount (P : V → Bool) (l : List V) : ℕ :=
  (List.range (l.length - 1)).countP fun i =>
    if h : i + 1 < l.length then P l[i] != P l[i + 1] else false

/-- The parity of `crossCount P l` equals `P (head) != P (getLast)`. -/
theorem crossCount_mod_two (P : V → Bool) (l : List V) (hl : l ≠ []) :
    crossCount P l % 2 = if (P (l.head hl) != P (l.getLast hl)) then 1 else 0 := by
  unfold crossCount
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have ht : b :: t' ≠ [] := cons_ne_nil _ _
      have hih := ih ht
      have hrange : (a :: b :: t').length - 1 = (b :: t').length := by simp
      rw [hrange]
      have hsplit : (List.range (b :: t').length).countP (fun i =>
          if h : i + 1 < (a :: b :: t').length then
            P (a :: b :: t')[i] != P (a :: b :: t')[i + 1]
          else false) =
        (if P a != P b then 1 else 0) +
        (List.range ((b :: t').length - 1)).countP (fun i =>
          if h : i + 1 < (b :: t').length then P (b :: t')[i] != P (b :: t')[i + 1] else false) := by
        have : (b :: t').length = ((b :: t').length - 1) + 1 := by simp
        conv_lhs => rw [this, List.range_succ_eq_map, List.countP_cons, List.countP_map]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ,
          show 0 + 1 < (a :: b :: t').length by simp, dite_true]
        have hcomp : ∀ i, (if h : (i + 1) + 1 < (a :: b :: t').length then
            P (a :: b :: t')[i + 1] != P (a :: b :: t')[i + 2] else false) =
            (if h : i + 1 < (b :: t').length then P (b :: t')[i] != P (b :: t')[i + 1] else false) :=
          fun i => by
            by_cases h : i + 1 < (b :: t').length
            · have h2 : i + 1 + 1 < (a :: b :: t').length := by simp only [length_cons] at h ⊢; omega
              simp only [h, h2, dite_true, getElem_cons_succ]
            · have h2 : ¬(i + 1 + 1 < (a :: b :: t').length) := by simp only [length_cons] at h ⊢; omega
              simp only [h, h2, dite_false]
        have heq := List.countP_congr (l := List.range ((b :: t').length - 1))
          (p := (fun i => if h : i + 1 < (a :: b :: t').length then
            P (a :: b :: t')[i] != P (a :: b :: t')[i + 1] else false) ∘ Nat.succ)
          (q := fun i => if h : i + 1 < (b :: t').length then
            P (b :: t')[i] != P (b :: t')[i + 1] else false)
          fun i _ => Bool.eq_iff_iff.mp (hcomp i)
        simpa [add_comm] using heq
      rw [hsplit]
      have hhd : (a :: b :: t').head hl = a := rfl
      have hhd' : (b :: t').head ht = b := rfl
      have hlst : (a :: b :: t').getLast hl = (b :: t').getLast ht := getLast_cons ht
      rw [hhd, hlst]; rw [hhd'] at hih
      rw [Nat.add_mod, hih]
      cases P a <;> cases P b <;> cases P ((b :: t').getLast ht) <;> decide

private theorem hasEdge_pos {l : List V} {x y : V} (he : HasEdge l x y) :
    ∃ ix iy, ∃ (hx : ix < l.length) (hy : iy < l.length),
      l[ix] = x ∧ l[iy] = y ∧ (iy = ix + 1 ∨ ix = iy + 1) := by
  obtain ⟨i, h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := he
  · exact ⟨i, i + 1, by omega, h, h1, h2, Or.inl rfl⟩
  · exact ⟨i + 1, i, h, by omega, h2, h1, Or.inr rfl⟩

private theorem no_four_cycle {l : List V} (hnd : l.Nodup) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (e1 : HasEdge l a b) (e2 : HasEdge l b c) (e3 : HasEdge l c d) (e4 : HasEdge l d a) :
    False := by
  obtain ⟨ia, ib, ha, hb, hxa, hxb, dab⟩ := hasEdge_pos e1
  obtain ⟨ib', ic, hb', hc, hxb', hxc, dbc⟩ := hasEdge_pos e2
  obtain ⟨ic', id, hc', hd, hxc', hxd, dcd⟩ := hasEdge_pos e3
  obtain ⟨id', ia', hd', ha', hxd', hxa', dda⟩ := hasEdge_pos e4
  have eb : ib' = ib := getElem_inj hnd hb' hb (hxb'.trans hxb.symm)
  have ec : ic' = ic := getElem_inj hnd hc' hc (hxc'.trans hxc.symm)
  have ed : id' = id := getElem_inj hnd hd' hd (hxd'.trans hxd.symm)
  have ea : ia' = ia := getElem_inj hnd ha' ha (hxa'.trans hxa.symm)
  have h1 : ia ≠ ic := fun e => hac (by rw [← hxa, ← hxc]; congr 1)
  have h2 : ib ≠ id := fun e => hbd (by rw [← hxb, ← hxd]; congr 1)
  subst eb; subst ec; subst ed; subst ea
  omega

private theorem edge_at_head_eq {l : List V} (hnd : l.Nodup) {y : V} (hl : 0 < l.length)
    (he : HasEdge l (l[0]'hl) y) : ∃ h1 : 1 < l.length, l[1] = y := by
  obtain ⟨i, h, ⟨h1, h2⟩ | ⟨_, h2⟩⟩ := he
  · have hi0 : i = 0 := getElem_inj hnd (by omega) hl h1
    subst hi0; exact ⟨h, h2⟩
  · have := getElem_inj hnd h hl h2; omega

private theorem edge_at_pos {l : List V} (hnd : l.Nodup) {j : ℕ} (hj : j < l.length)
    {y : V} (he : HasEdge l l[j] y) :
    (0 < j ∧ l[j - 1]'(by omega) = y) ∨ (∃ h1 : j + 1 < l.length, l[j + 1] = y) := by
  obtain ⟨i, h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := he
  · have hij : i = j := getElem_inj hnd (by omega) hj h1
    subst hij; exact Or.inr ⟨h, h2⟩
  · have hij : i + 1 = j := getElem_inj hnd h hj h2
    exact Or.inl ⟨by omega, by simpa [show j - 1 = i by omega] using h1⟩

private theorem exists_crossing_range (P : V → Bool) {l : List V} {a b : ℕ}
    (hab : a ≤ b) (hb : b < l.length) (hne : P l[a] ≠ P l[b]) :
    ∃ i : ℕ, a ≤ i ∧ ∃ hi : i + 1 ≤ b, P l[i] ≠ P l[i + 1] := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact absurd rfl hne
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact absurd rfl hne
    · by_cases hlast : P l[b] = P l[b + 1]
      · obtain ⟨i, h1, h2, hcr⟩ := ih (by omega) (by omega) (by rwa [hlast])
        exact ⟨i, h1, by omega, hcr⟩
      · exact ⟨b, by omega, le_refl _, hlast⟩

private theorem exists_crossing_before {l : List V} (A : V → Bool) {m : V}
    (hm : A m = true) {b : ℕ} (hb : b < l.length) (hmb : l[b] = m)
    (h0 : A (l[0]'(by omega)) = false) :
    ∃ i : ℕ, i < b ∧ ∃ hi : i + 1 < l.length,
      (A l[i] = true ∧ A l[i + 1] = false) ∨ (A l[i] = false ∧ A l[i + 1] = true) := by
  obtain ⟨i, -, h2, hcr⟩ := exists_crossing_range A (Nat.zero_le b) hb (by rw [h0, hmb, hm]; decide)
  refine ⟨i, by omega, by omega, ?_⟩
  cases h1 : A l[i] <;> cases h3 : A l[i + 1] <;> simp_all

private theorem crossCount_le_card_edges [DecidableEq V] (P : V → Bool) {l : List V}
    (hnd : l.Nodup) (E : Finset (Sym2 V))
    (hsub : ∀ i (hi : i + 1 < l.length), P l[i] ≠ P l[i + 1] → s(l[i], l[i + 1]) ∈ E) :
    crossCount P l ≤ E.card := by
  unfold crossCount
  by_cases hne : l = []
  · subst hne; simp
  have hlpos : 0 < l.length := length_pos_of_ne_nil hne
  let idxs := ((List.range (l.length - 1)).filter fun i =>
    if h : i + 1 < l.length then P l[i] != P l[i + 1] else false).toFinset
  have hcard : (List.range (l.length - 1)).countP (fun i =>
      if h : i + 1 < l.length then P l[i] != P l[i + 1] else false) = idxs.card := by
    rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rw [hcard]
  let g : ℕ → Sym2 V := fun i =>
    if h : i + 1 < l.length then s(l[i], l[i + 1]) else s(l[0], l[0])
  have himg : idxs.image g ⊆ E := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    have hil : i + 1 < l.length := by omega
    simp only [g, hil, dite_true]; apply hsub i hil
    simp only [hil, dite_true] at hi
    cases h1 : P l[i] <;> cases h2 : P l[i + 1] <;> simp_all
  have hinj : Set.InjOn g idxs := by
    intro a ha b hb hab
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at ha hb
    have hal : a + 1 < l.length := by omega
    have hbl : b + 1 < l.length := by omega
    simp only [g, hal, hbl, dite_true, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact getElem_inj hnd (by omega) (by omega) h1
    · have e1 := getElem_inj hnd (by omega) hbl h1
      have e2 := getElem_inj hnd hal (by omega) h2; omega
  calc idxs.card = (idxs.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ E.card := Finset.card_le_card himg

private theorem hasEdge_of_crossCount_eq [DecidableEq V] (P : V → Bool) {l : List V} (hl0 : l ≠ [])
    (hnd : l.Nodup) (E : Finset (Sym2 V))
    (hsub : ∀ i (hi : i + 1 < l.length), P l[i] ≠ P l[i + 1] → s(l[i], l[i + 1]) ∈ E)
    (heq : crossCount P l = E.card) {u v : V} (hmem : s(u, v) ∈ E) : HasEdge l u v := by
  have hlpos : 0 < l.length := length_pos_of_ne_nil hl0
  let idxs := ((List.range (l.length - 1)).filter fun i =>
    if h : i + 1 < l.length then P l[i] != P l[i + 1] else false).toFinset
  let g : ℕ → Sym2 V := fun i =>
    if h : i + 1 < l.length then s(l[i], l[i + 1]) else s(l[0], l[0])
  have himg : idxs.image g ⊆ E := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    have hil : i + 1 < l.length := by omega
    simp only [g, hil, dite_true]; apply hsub i hil
    simp only [hil, dite_true] at hi
    cases h1 : P l[i] <;> cases h2 : P l[i + 1] <;> simp_all
  have hinj : Set.InjOn g idxs := by
    intro a ha b hb hab
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at ha hb
    have hal : a + 1 < l.length := by omega
    have hbl : b + 1 < l.length := by omega
    simp only [g, hal, hbl, dite_true, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact getElem_inj hnd (by omega) (by omega) h1
    · have e1 := getElem_inj hnd (by omega) hbl h1
      have e2 := getElem_inj hnd hal (by omega) h2; omega
  have hcard : idxs.card = E.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_range.filter _), ← List.countP_eq_length_filter]
    exact heq
  have heq_s : idxs.image g = E := Finset.eq_of_subset_of_card_le himg
    (by rw [Finset.card_image_of_injOn hinj, hcard])
  rw [← heq_s] at hmem
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hmem
  rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
  have hil : i + 1 < l.length := by omega
  simp only [g, hil, dite_true] at hix
  exact ⟨i, hil, Sym2.eq_iff.mp hix⟩

private theorem hasEdge_mem_cross {l : List V} {P : V → Bool} {x y : V}
    (he : HasEdge l x y) (hcr : P x ≠ P y) :
    ∃ i : ℕ, i < l.length - 1 ∧ ∃ hi : i + 1 < l.length,
      P l[i] ≠ P l[i + 1] ∧ s(l[i], l[i + 1]) = s(x, y) := by
  obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := he
  · exact ⟨i, by omega, hi, by rwa [h1, h2], by rw [h1, h2]⟩
  · exact ⟨i, by omega, hi, by rwa [h1, h2, ne_comm], by rw [h1, h2, Sym2.eq_swap]⟩

end ListHelpers

/-! ### Part 2: The four-gadget obstruction -/

section FourGadgets

variable {V : Type*} [DecidableEq V]

/-- Every edge of `G` either stays inside one block `blk v` or lies on one of the two 4-cycles
`e₀–e₁–e₂–e₃–e₀` and `f₀–f₁–f₂–f₃–f₀`. -/
structure FourGadgets (G : SimpleGraph V) (blk : V → Fin 4) (e f : Fin 4 → V) : Prop where
  be : ∀ i, blk (e i) = i
  bf : ∀ i, blk (f i) = i
  ne_ef : ∀ i, e i ≠ f i
  has_mid : ∀ i, ∃ m, blk m = i ∧ m ≠ e i ∧ m ≠ f i
  adj_inter : ∀ {x y}, G.Adj x y → blk x ≠ blk y →
    ∃ i : Fin 4, (x = e i ∧ y = e (i + 1)) ∨ (y = e i ∧ x = e (i + 1)) ∨
                 (x = f i ∧ y = f (i + 1)) ∨ (y = f i ∧ x = f (i + 1))

/-- The four `S`-edges: `e₀e₁`, `e₂e₃`, `f₁f₂`, `f₃f₀`. -/
def inS (l : List V) (e f : Fin 4 → V) (k : Fin 4) : Prop :=
  match k with
  | 0 => HasEdge l (e 0) (e 1)
  | 1 => HasEdge l (e 2) (e 3)
  | 2 => HasEdge l (f 1) (f 2)
  | 3 => HasEdge l (f 3) (f 0)

/-- The invariant `Inv` separating `r₀₁` from `r₁₀` in any four-gadget graph. -/
def Inv (blk : V → Fin 4) (e f : Fin 4 → V) (l : List V) : Prop :=
  ∃ hl : l ≠ [],
    let b1 := blk (l.head hl)
    let b2 := blk (l.getLast hl)
    ((∀ k : Fin 4, inS l e f k) ∧ b1 = b2) ∨
    (∃ s : Fin 4, (s = 0 ∨ s = 1) ∧ (∀ k : Fin 4, inS l e f k ↔ k ≠ s) ∧
      (((b1 = 0 ∨ b1 = 3) ∧ (b2 = 1 ∨ b2 = 2)) ∨ ((b1 = 1 ∨ b1 = 2) ∧ (b2 = 0 ∨ b2 = 3)))) ∨
    (∃ s : Fin 4, (s = 2 ∨ s = 3) ∧ (∀ k : Fin 4, inS l e f k ↔ k ≠ s) ∧
      (((b1 = 0 ∨ b1 = 1) ∧ (b2 = 2 ∨ b2 = 3)) ∨ ((b1 = 2 ∨ b1 = 3) ∧ (b2 = 0 ∨ b2 = 1))))

omit [DecidableEq V] in
private theorem FourGadgets.ne_e_f {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) (i j : Fin 4) : e i ≠ f j := fun h => by
  by_cases hij : i = j
  · subst hij; exact hFG.ne_ef i h
  · have := congrArg blk h; rw [hFG.be, hFG.bf] at this; exact hij this

omit [DecidableEq V] in
private theorem FourGadgets.e_inj {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {i j : Fin 4} (h : e i = e j) : i = j := by
  have := congrArg blk h; rwa [hFG.be, hFG.be] at this

omit [DecidableEq V] in
private theorem FourGadgets.f_inj {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {i j : Fin 4} (h : f i = f j) : i = j := by
  have := congrArg blk h; rwa [hFG.bf, hFG.bf] at this

omit [DecidableEq V] in
private theorem inv_reverse {blk : V → Fin 4} {e f : Fin 4 → V} {l : List V}
    (h : Inv blk e f l) : Inv blk e f l.reverse := by
  obtain ⟨hl, body⟩ := h
  refine ⟨reverse_ne_nil_iff.mpr hl, ?_⟩
  have h1 : l.reverse.head (reverse_ne_nil_iff.mpr hl) = l.getLast hl := head_reverse _
  have h2 : l.reverse.getLast (reverse_ne_nil_iff.mpr hl) = l.head hl := getLast_reverse _
  have hs : ∀ k, inS l.reverse e f k ↔ inS l e f k := fun k => by
    fin_cases k <;> exact hasEdge_reverse
  simp only [h1, h2, hs]
  rcases body with ⟨hall, hbeq⟩ | ⟨s, hs0, hiff, hend⟩ | ⟨s, hs0, hiff, hend⟩
  · exact Or.inl ⟨hall, hbeq.symm⟩
  · exact Or.inr (Or.inl ⟨s, hs0, hiff, hend.symm.imp And.symm And.symm⟩)
  · exact Or.inr (Or.inr ⟨s, hs0, hiff, hend.symm.imp And.symm And.symm⟩)

private theorem FourGadgets.perm {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) (σ : Equiv.Perm (Fin 4)) (sw : Bool)
    (hcyc : ∀ i : Fin 4, ∃ j : Fin 4,
      (σ i = j ∧ σ (i + 1) = j + 1) ∨ (σ (i + 1) = j ∧ σ i = j + 1)) :
    FourGadgets G (fun v => σ (blk v))
      (if sw then fun i => f (σ.symm i) else fun i => e (σ.symm i))
      (if sw then fun i => e (σ.symm i) else fun i => f (σ.symm i)) where
  be i := by cases sw <;> simp [hFG.be, hFG.bf]
  bf i := by cases sw <;> simp [hFG.be, hFG.bf]
  ne_ef i := by cases sw <;> [simpa using hFG.ne_ef (σ.symm i); simpa using (hFG.ne_ef (σ.symm i)).symm]
  has_mid i := by
    obtain ⟨m, hm, hme, hmf⟩ := hFG.has_mid (σ.symm i)
    refine ⟨m, by simp [hm], ?_, ?_⟩ <;> cases sw <;> simpa
  adj_inter hadj hne := by
    obtain ⟨i, hi⟩ := hFG.adj_inter hadj fun h => hne (congrArg σ h)
    obtain ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩ := hcyc i
    · have hi1 : σ.symm j = i := by rw [← hj1, Equiv.symm_apply_apply]
      have hi2 : σ.symm (j + 1) = i + 1 := by rw [← hj2, Equiv.symm_apply_apply]
      refine ⟨j, ?_⟩; cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, hi1, hi2] <;> tauto
    · have hi1 : σ.symm j = i + 1 := by rw [← hj1, Equiv.symm_apply_apply]
      have hi2 : σ.symm (j + 1) = i := by rw [← hj2, Equiv.symm_apply_apply]
      refine ⟨j, ?_⟩; cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte, hi1, hi2] <;> tauto

private def isRight (blk : V → Fin 4) (v : V) : Bool := blk v == 1 || blk v == 2
private def isTop (blk : V → Fin 4) (v : V) : Bool := blk v == 2 || blk v == 3

private theorem horiz_cross_edges {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l : List V} (hl : IsHamPath G l) {i : ℕ}
    (hi : i + 1 < l.length) (hcr : isRight blk l[i] ≠ isRight blk l[i + 1]) :
    s(l[i], l[i + 1]) ∈ ({s(e 0, e 1), s(e 2, e 3), s(f 0, f 1), s(f 2, f 3)} : Finset (Sym2 V)) := by
  have hne : blk l[i] ≠ blk l[i + 1] := fun h => hcr (by simp [isRight, h])
  obtain ⟨k, hk⟩ := hFG.adj_inter (List.isChain_iff_getElem.mp hl.2.2 i (by omega)) hne
  rcases hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b] at hcr ⊢
    rcases (by fin_cases k <;> simp_all [isRight, hFG.be] : k = 0 ∨ k = 2) with rfl | rfl <;> simp
  · rw [a, b] at hcr ⊢; rw [Sym2.eq_swap]
    rcases (by fin_cases k <;> simp_all [isRight, hFG.be] : k = 0 ∨ k = 2) with rfl | rfl <;> simp
  · rw [a, b] at hcr ⊢
    rcases (by fin_cases k <;> simp_all [isRight, hFG.bf] : k = 0 ∨ k = 2) with rfl | rfl <;> simp
  · rw [a, b] at hcr ⊢; rw [Sym2.eq_swap]
    rcases (by fin_cases k <;> simp_all [isRight, hFG.bf] : k = 0 ∨ k = 2) with rfl | rfl <;> simp

private theorem vert_cross_edges {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l : List V} (hl : IsHamPath G l) {i : ℕ}
    (hi : i + 1 < l.length) (hcr : isTop blk l[i] ≠ isTop blk l[i + 1]) :
    s(l[i], l[i + 1]) ∈ ({s(e 1, e 2), s(e 3, e 0), s(f 1, f 2), s(f 3, f 0)} : Finset (Sym2 V)) := by
  have hne : blk l[i] ≠ blk l[i + 1] := fun h => hcr (by simp [isTop, h])
  obtain ⟨k, hk⟩ := hFG.adj_inter (List.isChain_iff_getElem.mp hl.2.2 i (by omega)) hne
  rcases hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b] at hcr ⊢
    rcases (by fin_cases k <;> simp_all [isTop, hFG.be] : k = 1 ∨ k = 3) with rfl | rfl <;> simp
  · rw [a, b] at hcr ⊢; rw [Sym2.eq_swap]
    rcases (by fin_cases k <;> simp_all [isTop, hFG.be] : k = 1 ∨ k = 3) with rfl | rfl <;> simp
  · rw [a, b] at hcr ⊢
    rcases (by fin_cases k <;> simp_all [isTop, hFG.bf] : k = 1 ∨ k = 3) with rfl | rfl <;> simp
  · rw [a, b] at hcr ⊢; rw [Sym2.eq_swap]
    rcases (by fin_cases k <;> simp_all [isTop, hFG.bf] : k = 1 ∨ k = 3) with rfl | rfl <;> simp

private theorem no_T_of_four {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l : List V} (hl : IsHamPath G l) (hl0 : l ≠ [])
    (hS : ∀ k : Fin 4, inS l e f k)
    (hb1 : blk (l.head hl0) = 0) (hb2 : blk (l.getLast hl0) = 0) :
    ¬HasEdge l (e 1) (e 2) ∧ ¬HasEdge l (e 3) (e 0) ∧
    ¬HasEdge l (f 0) (f 1) ∧ ¬HasEdge l (f 2) (f 3) := by
  have no_extra : ∀ (P : V → Bool) (a1 b1 a2 b2 x1 y1 x2 y2 : V),
      P (l.head hl0) = false → P (l.getLast hl0) = false →
      (∀ i (hi : i + 1 < l.length), P l[i] ≠ P l[i + 1] →
        s(l[i], l[i + 1]) ∈ ({s(a1, b1), s(a2, b2), s(x1, y1), s(x2, y2)} : Finset (Sym2 V))) →
      HasEdge l a1 b1 → HasEdge l a2 b2 →
      P a1 ≠ P b1 → P a2 ≠ P b2 → P x1 ≠ P y1 → P x2 ≠ P y2 →
      s(a1, b1) ≠ s(a2, b2) →
      s(x1, y1) ∉ ({s(a1, b1), s(a2, b2)} : Finset (Sym2 V)) →
      s(x2, y2) ∉ ({s(a1, b1), s(a2, b2)} : Finset (Sym2 V)) →
      (HasEdge l x1 y1 → HasEdge l x2 y2 → False) →
      ¬HasEdge l x1 y1 ∧ ¬HasEdge l x2 y2 := by
    intro P a1 b1 a2 b2 x1 y1 x2 y2 hp1 hp2 hsub ha hb pca pcb pc1 pc2 hab hn1 hn2 hno
    have hpar := crossCount_mod_two P l hl0
    rw [hp1, hp2] at hpar; simp at hpar
    have hle4 := crossCount_le_card_edges P hl.1 {s(a1, b1), s(a2, b2), s(x1, y1), s(x2, y2)} hsub
    have hcard : ({s(a1, b1), s(a2, b2), s(x1, y1), s(x2, y2)} : Finset (Sym2 V)).card ≤ 4 := by
      have c1 := Finset.card_insert_le s(a1, b1) ({s(a2, b2), s(x1, y1), s(x2, y2)} : Finset (Sym2 V))
      have c2 := Finset.card_insert_le s(a2, b2) ({s(x1, y1), s(x2, y2)} : Finset (Sym2 V))
      have c3 : ({s(x1, y1), s(x2, y2)} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
      omega
    have hge3 : ∀ {x y : V}, HasEdge l x y → P x ≠ P y →
        s(x, y) ∉ ({s(a1, b1), s(a2, b2)} : Finset (Sym2 V)) → 3 ≤ crossCount P l := by
      intro x y hxy pxy hn
      obtain ⟨i1, hi1, hi1', hc1, he1⟩ := hasEdge_mem_cross ha pca
      obtain ⟨i2, hi2, hi2', hc2, he2⟩ := hasEdge_mem_cross hb pcb
      obtain ⟨i3, hi3, hi3', hc3, he3⟩ := hasEdge_mem_cross hxy pxy
      have h12 : i1 ≠ i2 := fun q => hab (he1.symm.trans (q ▸ he2))
      have h13 : i1 ≠ i3 := fun q => hn (by subst q; rw [← he3, he1]; simp)
      have h23 : i2 ≠ i3 := fun q => hn (by subst q; rw [← he3, he2]; simp)
      have hsub3 : ({i1, i2, i3} : Finset ℕ) ⊆ ((List.range (l.length - 1)).filter fun i =>
          if h : i + 1 < l.length then P l[i] != P l[i + 1] else false).toFinset := by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        rcases hi with rfl | rfl | rfl
        · exact ⟨hi1, by simp only [hi1', dite_true]; exact bne_iff_ne.mpr hc1⟩
        · exact ⟨hi2, by simp only [hi2', dite_true]; exact bne_iff_ne.mpr hc2⟩
        · exact ⟨hi3, by simp only [hi3', dite_true]; exact bne_iff_ne.mpr hc3⟩
      have hle := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton,
          List.toFinset_card_of_nodup (List.nodup_range.filter _),
          ← List.countP_eq_length_filter] at hle
      exact hle
    have h4 : crossCount P l = 4 → False := fun hc => by
      have hceq : ({s(a1, b1), s(a2, b2), s(x1, y1), s(x2, y2)} : Finset (Sym2 V)).card = 4 := by
        omega
      have hx1 := hasEdge_of_crossCount_eq P hl0 hl.1 _ hsub (hc.trans hceq.symm) (by simp : s(x1, y1) ∈ _)
      have hx2 := hasEdge_of_crossCount_eq P hl0 hl.1 _ hsub (hc.trans hceq.symm) (by simp : s(x2, y2) ∈ _)
      exact hno hx1 hx2
    exact ⟨fun h1 => h4 (by have := hge3 h1 pc1 hn1; omega),
           fun h2 => h4 (by have := hge3 h2 pc2 hn2; omega)⟩
  have hnot_ef : ∀ (i j a b : Fin 4),
      s(f i, f j) ∉ ({s(e a, e b)} : Finset (Sym2 V)) := by
    intro i j a b h
    rw [Finset.mem_singleton, Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hFG.ne_e_f _ _ h.symm
  have hnot_ef2 : ∀ (i j a b c d : Fin 4),
      s(f i, f j) ∉ ({s(e a, e b), s(e c, e d)} : Finset (Sym2 V)) := by
    intro i j a b c d h
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hnot_ef i j a b (Finset.mem_singleton.mpr h)
    · exact hnot_ef i j c d (Finset.mem_singleton.mpr h)
  have hnot_fe2 : ∀ (i j a b c d : Fin 4),
      s(e i, e j) ∉ ({s(f a, f b), s(f c, f d)} : Finset (Sym2 V)) := by
    intro i j a b c d h
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hFG.ne_e_f _ _ h
  have hno_h := no_extra (isRight blk) (e 0) (e 1) (e 2) (e 3) (f 0) (f 1) (f 2) (f 3)
    (by simp [isRight, hb1]) (by simp [isRight, hb2]) (fun _ => horiz_cross_edges hFG hl)
    (hS 0) (hS 1) (by simp [isRight, hFG.be]) (by simp [isRight, hFG.be])
    (by simp [isRight, hFG.bf]) (by simp [isRight, hFG.bf])
    (fun h => by rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (hFG.e_inj h) (by decide))
    (hnot_ef2 0 1 0 1 2 3) (hnot_ef2 2 3 0 1 2 3)
    (fun h01 h23 => no_four_cycle hl.1
      (fun h => absurd (hFG.f_inj h) (by decide)) (fun h => absurd (hFG.f_inj h) (by decide))
      h01 (hS 2) h23 (hS 3))
  have hno_v := no_extra (isTop blk) (f 1) (f 2) (f 3) (f 0) (e 1) (e 2) (e 3) (e 0)
    (by simp [isTop, hb1]) (by simp [isTop, hb2])
    (fun i hi hcr => by
      have hm := vert_cross_edges hFG hl hi hcr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto)
    (hS 2) (hS 3) (by simp [isTop, hFG.bf]) (by simp [isTop, hFG.bf])
    (by simp [isTop, hFG.be]) (by simp [isTop, hFG.be])
    (fun h => by rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (hFG.f_inj h) (by decide))
    (hnot_fe2 1 2 1 2 3 0) (hnot_fe2 3 0 1 2 3 0)
    (fun h12 h30 => no_four_cycle hl.1
      (fun h => absurd (hFG.e_inj h) (by decide)) (fun h => absurd (hFG.e_inj h) (by decide))
      (hS 0) h12 (hS 1) h30)
  exact ⟨hno_v.1, hno_v.2, hno_h.1, hno_h.2⟩

private theorem no_extra_horiz_of_threeH0 {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l : List V} (hl : IsHamPath G l) (hl0 : l ≠ [])
    (hS1 : HasEdge l (e 2) (e 3)) (hS2 : HasEdge l (f 1) (f 2)) (hS3 : HasEdge l (f 3) (f 0))
    (hnS0 : ¬HasEdge l (e 0) (e 1))
    (hb1 : blk (l.head hl0) = 0 ∨ blk (l.head hl0) = 3)
    (hb2 : blk (l.getLast hl0) = 1 ∨ blk (l.getLast hl0) = 2) :
    ¬HasEdge l (f 0) (f 1) ∧ ¬HasEdge l (f 2) (f 3) := by
  have hpar := crossCount_mod_two (isRight blk) l hl0
  rw [show isRight blk (l.head hl0) = false by rcases hb1 with h | h <;> simp [isRight, h],
      show isRight blk (l.getLast hl0) = true by rcases hb2 with h | h <;> simp [isRight, h]] at hpar
  simp at hpar
  have hsub : ∀ i (hi : i + 1 < l.length), isRight blk l[i] ≠ isRight blk l[i + 1] →
      s(l[i], l[i + 1]) ∈ ({s(e 2, e 3), s(f 0, f 1), s(f 2, f 3)} : Finset (Sym2 V)) := by
    intro i hi hcr
    have hm := horiz_cross_edges hFG hl hi hcr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h
    · exact absurd ⟨i, hi, Sym2.eq_iff.mp h⟩ hnS0
    · exact h
  have hle3 := crossCount_le_card_edges (isRight blk) hl.1 _ hsub
  have hcard : ({s(e 2, e 3), s(f 0, f 1), s(f 2, f 3)} : Finset (Sym2 V)).card ≤ 3 := by
    have c1 := Finset.card_insert_le s(e 2, e 3) ({s(f 0, f 1), s(f 2, f 3)} : Finset (Sym2 V))
    have c2 : ({s(f 0, f 1), s(f 2, f 3)} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
    omega
  have hge2 : ∀ {x y : V}, HasEdge l x y → isRight blk x ≠ isRight blk y →
      s(x, y) ≠ s(e 2, e 3) → 2 ≤ crossCount (isRight blk) l := by
    intro x y hxy hcr hne
    obtain ⟨i1, hi1, hi1', hc1, he1⟩ := hasEdge_mem_cross (P := isRight blk) hS1 (by simp [isRight, hFG.be])
    obtain ⟨i2, hi2, hi2', hc2, he2⟩ := hasEdge_mem_cross (P := isRight blk) hxy hcr
    have h12 : i1 ≠ i2 := fun q => hne (he2.symm.trans (q ▸ he1))
    have hsub2 : ({i1, i2} : Finset ℕ) ⊆ ((List.range (l.length - 1)).filter fun i =>
        if h : i + 1 < l.length then isRight blk l[i] != isRight blk l[i + 1] else false).toFinset := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      rcases hi with rfl | rfl
      · exact ⟨hi1, by simp only [hi1', dite_true]; exact bne_iff_ne.mpr hc1⟩
      · exact ⟨hi2, by simp only [hi2', dite_true]; exact bne_iff_ne.mpr hc2⟩
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_pair h12, List.toFinset_card_of_nodup (List.nodup_range.filter _),
        ← List.countP_eq_length_filter] at hle
    exact hle
  have h3 : crossCount (isRight blk) l = 3 → False := fun hc => by
    have hceq : ({s(e 2, e 3), s(f 0, f 1), s(f 2, f 3)} : Finset (Sym2 V)).card = 3 := by omega
    have hf01 := hasEdge_of_crossCount_eq (isRight blk) hl0 hl.1 _ hsub (hc.trans hceq.symm) (by simp : s(f 0, f 1) ∈ _)
    have hf23 := hasEdge_of_crossCount_eq (isRight blk) hl0 hl.1 _ hsub (hc.trans hceq.symm) (by simp : s(f 2, f 3) ∈ _)
    exact no_four_cycle hl.1 (fun h => absurd (hFG.f_inj h) (by decide))
      (fun h => absurd (hFG.f_inj h) (by decide)) hf01 hS2 hf23 hS3
  have hnef : ∀ a b : Fin 4, s(f a, f b) ≠ s(e 2, e 3) := fun a b h => by
    rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hFG.ne_e_f _ _ h.symm
  exact ⟨fun h1 => h3 (by have := hge2 h1 (by simp [isRight, hFG.bf]) (hnef 0 1); omega),
         fun h2 => h3 (by have := hge2 h2 (by simp [isRight, hFG.bf]) (hnef 2 3); omega)⟩

private theorem step_four {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l l' : List V} (hl : IsHamPath G l) (hl0 : l ≠ [])
    (hS : ∀ k : Fin 4, inS l e f k)
    (hb1 : blk (l.head hl0) = 0) (hb2 : blk (l.getLast hl0) = 0)
    (hbb : BackbiteAt G l l') : Inv blk e f l' := by
  obtain ⟨hne12, hne30, hnf01, hnf23⟩ := no_T_of_four hFG hl hl0 hS hb1 hb2
  obtain ⟨j, hj2, hj, hadj, rfl⟩ := hbb
  have hnd := hl.1
  have hlpos : 0 < l.length := by omega
  have hbu : blk (l[0]'hlpos) = 0 := by rw [← head_eq_getElem_zero hl0, hb1]
  have hlen' : ((l.take j).reverse ++ l.drop j).length = l.length := by
    simp only [length_append, length_reverse, length_take, length_drop]; omega
  have hl' : (l.take j).reverse ++ l.drop j ≠ [] := ne_nil_of_length_pos (by omega)
  have hhd' : ((l.take j).reverse ++ l.drop j).head hl' = l[j - 1]'(by omega) := by
    rw [head_eq_getElem_zero, getElem_append_left (by simp; omega)]
    simp [show min j l.length - 1 = j - 1 by omega]
  have hlst' : ((l.take j).reverse ++ l.drop j).getLast hl' = l.getLast hl0 := by
    rw [getLast_eq_getElem, getLast_eq_getElem, getElem_append_right (by simp; omega)]
    simp only [length_append, length_reverse, length_take, length_drop, getElem_drop]
    congr 1; omega
  have hcut_adj : G.Adj (l[j - 1]'(by omega)) l[j] := by
    simpa [show j - 1 + 1 = j by omega] using List.isChain_iff_getElem.mp hl.2.2 (j - 1) (by omega)
  have hcut_edge : HasEdge l (l[j - 1]'(by omega)) l[j] :=
    ⟨j - 1, by omega, Or.inl ⟨rfl, by simp [show j - 1 + 1 = j by omega]⟩⟩
  have hadd_ne : l[0]'hlpos ≠ l[j] := fun h => by
    have := getElem_inj hnd hlpos hj h; omega
  have hS_keep : ∀ {x y : V}, ¬((x = l[j - 1]'(by omega) ∧ y = l[j]) ∨
      (x = l[j] ∧ y = l[j - 1]'(by omega))) →
      HasEdge l x y → HasEdge ((l.take j).reverse ++ l.drop j) x y := fun kne h => by
    rw [hasEdge_backbite_iff hnd hj2 hj]; exact Or.inl ⟨h, kne⟩
  by_cases hbj : blk l[j] = 0
  · by_cases hcut0 : blk (l[j - 1]'(by omega)) = 0
    · refine ⟨hl', Or.inl ⟨fun k => ?_, by rw [hhd', hlst', hcut0, hb2]⟩⟩
      fin_cases k
      · exact hS_keep (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> [exact absurd (by rw [← h, hFG.be] at hbj; exact hbj) (by decide); exact absurd (by rw [← h, hFG.be] at hcut0; exact hcut0) (by decide)]) (hS 0)
      · exact hS_keep (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact absurd (by rw [← h, hFG.be] at hcut0; exact hcut0) (by decide); exact absurd (by rw [← h, hFG.be] at hbj; exact hbj) (by decide)]) (hS 1)
      · exact hS_keep (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact absurd (by rw [← h, hFG.bf] at hcut0; exact hcut0) (by decide); exact absurd (by rw [← h, hFG.bf] at hbj; exact hbj) (by decide)]) (hS 2)
      · exact hS_keep (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact absurd (by rw [← h, hFG.bf] at hcut0; exact hcut0) (by decide); exact absurd (by rw [← h, hFG.bf] at hbj; exact hbj) (by decide)]) (hS 3)
    · obtain ⟨k, hk⟩ := hFG.adj_inter hcut_adj (by omega)
      have hcases : (l[j - 1]'(by omega) = e 1 ∧ l[j] = e 0) ∨
          (l[j - 1]'(by omega) = f 3 ∧ l[j] = f 0) := by
        rcases hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · fin_cases k
          · simp only [Fin.zero_eta, Fin.isValue] at b; exact absurd (by rw [b, hFG.be] at hbj; exact hbj) (by decide)
          · exact absurd (a ▸ b ▸ hcut_edge) hne12
          · simp only [Fin.reduceFinMk] at b; exact absurd (by rw [b, hFG.be] at hbj; exact hbj) (by decide)
          · exact absurd (a ▸ b ▸ hcut_edge) hne30
        · fin_cases k
          · exact Or.inl ⟨b, a⟩
          · exact absurd (hasEdge_symm.mp (a ▸ b ▸ hcut_edge)) hne12
          · simp only [Fin.reduceFinMk] at a; exact absurd (by rw [a, hFG.be] at hbj; exact hbj) (by decide)
          · exact absurd (hasEdge_symm.mp (a ▸ b ▸ hcut_edge)) hne30
        · fin_cases k
          · exact absurd (a ▸ b ▸ hcut_edge) hnf01
          · simp only [Fin.mk_one, Fin.isValue] at b; exact absurd (by rw [b, hFG.bf] at hbj; exact hbj) (by decide)
          · exact absurd (a ▸ b ▸ hcut_edge) hnf23
          · exact Or.inr ⟨a, b⟩
        · fin_cases k
          · exact absurd (hasEdge_symm.mp (a ▸ b ▸ hcut_edge)) hnf01
          · simp only [Fin.mk_one, Fin.isValue] at a; exact absurd (by rw [a, hFG.bf] at hbj; exact hbj) (by decide)
          · exact absurd (hasEdge_symm.mp (a ▸ b ▸ hcut_edge)) hnf23
          · simp only [Fin.reduceFinMk, Fin.isValue] at a; exact absurd (by rw [a, hFG.bf] at hbj; exact hbj) (by decide)
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine ⟨hl', Or.inr (Or.inl ⟨0, Or.inl rfl, fun k => ?_,
          Or.inr ⟨Or.inl (by rw [hhd', hx, hFG.be]), Or.inl (by rw [hlst', hb2])⟩⟩)⟩
        fin_cases k
        · refine iff_of_false ?_ (by decide)
          change ¬HasEdge _ (e 0) (e 1)
          rw [hasEdge_backbite_iff hnd hj2 hj]
          rintro (⟨_, h⟩ | (⟨_, h⟩ | ⟨_, h⟩))
          · exact h (Or.inr ⟨hy.symm, hx.symm⟩)
          · exact absurd (hFG.e_inj (h.trans hy)) (by decide)
          · exact absurd (by rw [← h, hFG.be] at hbu; exact hbu) (by decide)
        · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd (hFG.e_inj (h.trans hx)) (by decide)) (hS 1)) (by decide)
        · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact hFG.ne_e_f _ _ (h.trans hx).symm) (hS 2)) (by decide)
        · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact hFG.ne_e_f _ _ (h.trans hx).symm) (hS 3)) (by decide)
      · refine ⟨hl', Or.inr (Or.inr ⟨3, Or.inr rfl, fun k => ?_,
          Or.inr ⟨Or.inr (by rw [hhd', hx, hFG.bf]), Or.inl (by rw [hlst', hb2])⟩⟩)⟩
        fin_cases k
        · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact hFG.ne_e_f _ _ (h.trans hx)) (hS 0)) (by decide)
        · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact hFG.ne_e_f _ _ (h.trans hx)) (hS 1)) (by decide)
        · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd (hFG.f_inj (h.trans hx)) (by decide)) (hS 2)) (by decide)
        · refine iff_of_false ?_ (by decide)
          change ¬HasEdge _ (f 3) (f 0)
          rw [hasEdge_backbite_iff hnd hj2 hj]
          rintro (⟨_, h⟩ | (⟨h, _⟩ | ⟨h, _⟩))
          · exact h (Or.inl ⟨hx.symm, hy.symm⟩)
          · exact absurd (by rw [← h, hFG.bf] at hbu; exact hbu) (by decide)
          · exact absurd (hFG.f_inj (h.trans hy)) (by decide)
  · obtain ⟨k, hk⟩ := hFG.adj_inter hadj (by rw [hbu]; omega)
    have hcases : (l[0]'hlpos = e 0 ∧ l[j] = e 3) ∨ (l[0]'hlpos = f 0 ∧ l[j] = f 1) := by
      rcases hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · fin_cases k
        · obtain ⟨h1, h1'⟩ := edge_at_head_eq hnd hlpos (by rw [a]; exact hS 0)
          exact absurd (getElem_inj hnd hj h1 (b.trans h1'.symm)) (by omega)
        · simp only [Fin.mk_one, Fin.isValue] at a; exact absurd (by rw [a, hFG.be] at hbu; exact hbu) (by decide)
        · simp only [Fin.reduceFinMk] at a; exact absurd (by rw [a, hFG.be] at hbu; exact hbu) (by decide)
        · simp only [Fin.reduceFinMk] at a; exact absurd (by rw [a, hFG.be] at hbu; exact hbu) (by decide)
      · fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue] at b; exact absurd (by rw [b, hFG.be] at hbu; exact hbu) (by decide)
        · simp only [Fin.mk_one, Fin.isValue] at b; exact absurd (by rw [b, hFG.be] at hbu; exact hbu) (by decide)
        · simp only [Fin.reduceFinMk] at b; exact absurd (by rw [b, hFG.be] at hbu; exact hbu) (by decide)
        · exact Or.inl ⟨b, a⟩
      · fin_cases k
        · exact Or.inr ⟨a, b⟩
        · simp only [Fin.mk_one, Fin.isValue] at a; exact absurd (by rw [a, hFG.bf] at hbu; exact hbu) (by decide)
        · simp only [Fin.reduceFinMk] at a; exact absurd (by rw [a, hFG.bf] at hbu; exact hbu) (by decide)
        · simp only [Fin.reduceFinMk] at a; exact absurd (by rw [a, hFG.bf] at hbu; exact hbu) (by decide)
      · fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue] at b; exact absurd (by rw [b, hFG.bf] at hbu; exact hbu) (by decide)
        · simp only [Fin.mk_one, Fin.isValue] at b; exact absurd (by rw [b, hFG.bf] at hbu; exact hbu) (by decide)
        · simp only [Fin.reduceFinMk] at b; exact absurd (by rw [b, hFG.bf] at hbu; exact hbu) (by decide)
        · obtain ⟨h1, h1'⟩ := edge_at_head_eq hnd hlpos (by rw [b]; exact hasEdge_symm.mp (hS 3))
          exact absurd (getElem_inj hnd hj h1 (a.trans h1'.symm)) (by omega)
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hpred : l[j - 1]'(by omega) = e 2 := by
        rcases edge_at_pos hnd hj (by rw [hb]; exact hasEdge_symm.mp (hS 1)) with ⟨_, h⟩ | ⟨h1, h1'⟩
        · exact h
        · exfalso
          have hnot_pred : l[j - 1]'(by omega) ≠ e 2 := fun hp => by
            have := getElem_inj hnd (by omega) h1 (hp.trans h1'.symm); omega
          have htk : (l.take (j + 1)).length = j + 1 := by simp only [length_take]; omega
          have hpref_ne : l.take (j + 1) ≠ [] := ne_nil_of_length_pos (by omega)
          have hpar_p := crossCount_mod_two (isRight blk) (l.take (j + 1)) hpref_ne
          rw [show (l.take (j + 1)).head hpref_ne = e 0 by rw [head_eq_getElem_zero]; simpa using ha,
              show (l.take (j + 1)).getLast hpref_ne = e 3 by
                rw [getLast_eq_getElem]; simp [htk, hb],
              show isRight blk (e 0) = false by simp [isRight, hFG.be],
              show isRight blk (e 3) = false by simp [isRight, hFG.be]] at hpar_p
          have hge1 : 1 ≤ crossCount (isRight blk) (l.take (j + 1)) := by
            obtain ⟨_, h1e'⟩ := edge_at_head_eq hnd hlpos (by rw [ha]; exact hS 0)
            unfold crossCount; rw [List.countP_eq_length_filter]
            exact List.length_pos_of_mem (a := 0) (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
              by simp only [show 0 + 1 < (l.take (j + 1)).length by omega, dite_true,
                   getElem_take, ha, h1e', isRight, hFG.be]; decide⟩)
          have hle1 : crossCount (isRight blk) (l.take (j + 1)) ≤ 1 := by
            simpa using crossCount_le_card_edges (isRight blk) hnd.take {s(e 0, e 1)} fun i hi hcr => by
              have hil : i + 1 < l.length := by omega
              have hm := horiz_cross_edges hFG hl hil (by simpa using hcr)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with h | h | h | h
              · simpa using h
              · rcases Sym2.eq_iff.mp h with ⟨ha', hb'⟩ | ⟨ha', _⟩
                · have hij : i + 1 = j := getElem_inj hnd hil hj (hb'.trans hb.symm)
                  have hi_j : i = j - 1 := by omega
                  exact absurd (by simpa [hi_j] using ha') hnot_pred
                · have := getElem_inj hnd (by omega) hj (ha'.trans hb.symm); rw [htk] at hi; omega
              · exact absurd ⟨i, hil, Sym2.eq_iff.mp h⟩ hnf01
              · exact absurd ⟨i, hil, Sym2.eq_iff.mp h⟩ hnf23
          rw [show (if (false != false) = true then 1 else 0) = 0 by decide] at hpar_p; omega
      refine ⟨hl', Or.inr (Or.inl ⟨1, Or.inr rfl, fun k => ?_,
        Or.inr ⟨Or.inr (by rw [hhd', hpred, hFG.be]), Or.inl (by rw [hlst', hb2])⟩⟩)⟩
      fin_cases k
      · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd (hFG.e_inj (h.trans hpred)) (by decide)) (hS 0)) (by decide)
      · refine iff_of_false ?_ (by decide)
        change ¬HasEdge _ (e 2) (e 3)
        rw [hasEdge_backbite_iff hnd hj2 hj]
        rintro (⟨_, h⟩ | (⟨h, _⟩ | ⟨_, h⟩))
        · exact h (Or.inl ⟨hpred.symm, hb.symm⟩)
        · exact absurd (hFG.e_inj (h.trans ha)) (by decide)
        · exact absurd (hFG.e_inj (h.trans ha)) (by decide)
      · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact hFG.ne_e_f _ _ (hpred.symm.trans h.symm)) (hS 2)) (by decide)
      · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact hFG.ne_e_f _ _ (hpred.symm.trans h.symm)) (hS 3)) (by decide)
    · have hpred : l[j - 1]'(by omega) = f 2 := by
        rcases edge_at_pos hnd hj (by rw [hb]; exact hS 2) with ⟨_, h⟩ | ⟨h1, h1'⟩
        · exact h
        · exfalso
          have hnot_pred : l[j - 1]'(by omega) ≠ f 2 := fun hp => by
            have := getElem_inj hnd (by omega) h1 (hp.trans h1'.symm); omega
          have htk : (l.take (j + 1)).length = j + 1 := by simp only [length_take]; omega
          have hpref_ne : l.take (j + 1) ≠ [] := ne_nil_of_length_pos (by omega)
          have hpar_p := crossCount_mod_two (isTop blk) (l.take (j + 1)) hpref_ne
          rw [show (l.take (j + 1)).head hpref_ne = f 0 by rw [head_eq_getElem_zero]; simpa using ha,
              show (l.take (j + 1)).getLast hpref_ne = f 1 by
                rw [getLast_eq_getElem]; simp [htk, hb],
              show isTop blk (f 0) = false by simp [isTop, hFG.bf],
              show isTop blk (f 1) = false by simp [isTop, hFG.bf]] at hpar_p
          have hge1 : 1 ≤ crossCount (isTop blk) (l.take (j + 1)) := by
            obtain ⟨_, h1e'⟩ := edge_at_head_eq hnd hlpos (by rw [ha]; exact hasEdge_symm.mp (hS 3))
            unfold crossCount; rw [List.countP_eq_length_filter]
            exact List.length_pos_of_mem (a := 0) (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
              by simp only [show 0 + 1 < (l.take (j + 1)).length by omega, dite_true,
                   getElem_take, ha, h1e', isTop, hFG.bf]; decide⟩)
          have hle1 : crossCount (isTop blk) (l.take (j + 1)) ≤ 1 := by
            simpa using crossCount_le_card_edges (isTop blk) hnd.take {s(f 3, f 0)} fun i hi hcr => by
              have hil : i + 1 < l.length := by omega
              have hm := vert_cross_edges hFG hl hil (by simpa using hcr)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with h | h | h | h
              · exact absurd ⟨i, hil, Sym2.eq_iff.mp h⟩ hne12
              · exact absurd ⟨i, hil, Sym2.eq_iff.mp h⟩ hne30
              · rcases Sym2.eq_iff.mp h with ⟨ha', _⟩ | ⟨ha', hb'⟩
                · have := getElem_inj hnd (by omega) hj (ha'.trans hb.symm); rw [htk] at hi; omega
                · have hij : i + 1 = j := getElem_inj hnd hil hj (hb'.trans hb.symm)
                  have hi_j : i = j - 1 := by omega
                  exact absurd (by simpa [hi_j] using ha') hnot_pred
              · simpa using h
          rw [show (if (false != false) = true then 1 else 0) = 0 by decide] at hpar_p; omega
      refine ⟨hl', Or.inr (Or.inr ⟨2, Or.inl rfl, fun k => ?_,
        Or.inr ⟨Or.inl (by rw [hhd', hpred, hFG.bf]), Or.inl (by rw [hlst', hb2])⟩⟩)⟩
      fin_cases k
      · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact hFG.ne_e_f _ _ (h.trans hpred)) (hS 0)) (by decide)
      · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact hFG.ne_e_f _ _ (h.trans hpred)) (hS 1)) (by decide)
      · refine iff_of_false ?_ (by decide)
        change ¬HasEdge _ (f 1) (f 2)
        rw [hasEdge_backbite_iff hnd hj2 hj]
        rintro (⟨_, h⟩ | (⟨h, _⟩ | ⟨_, h⟩))
        · exact h (Or.inr ⟨hb.symm, hpred.symm⟩)
        · exact absurd (hFG.f_inj (h.trans ha)) (by decide)
        · exact absurd (hFG.f_inj (h.trans ha)) (by decide)
      · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd (hFG.f_inj (h.trans hpred)) (by decide)) (hS 3)) (by decide)

private theorem threeH0_cross_left {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l : List V} (hl : IsHamPath G l)
    {ic : ℕ} (hleft : ∀ i (hi : i < l.length), i ≤ ic → isRight blk l[i] = false)
    (hic_e : ∃ h : ic < l.length, l[ic]'h = e 3)
    {k : ℕ} (hk : k + 1 < ic) (hkl : k + 1 < l.length)
    (hne : blk l[k] ≠ blk l[k + 1]) :
    (l[k] = f 3 ∧ l[k + 1] = f 0) ∨ (l[k] = f 0 ∧ l[k + 1] = f 3) := by
  obtain ⟨hic_l, hic_val⟩ := hic_e
  have hnd := hl.1
  have hRk := hleft k (by omega) (by omega)
  have hRk1 := hleft (k + 1) hkl (by omega)
  obtain ⟨t, ht⟩ := hFG.adj_inter (List.isChain_iff_getElem.mp hl.2.2 k (by omega)) hne
  rcases ht with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
    · rw [b] at hRk1; simp [isRight, hFG.be] at hRk1
    · rw [a] at hRk; simp [isRight, hFG.be] at hRk
    · rw [a] at hRk; simp [isRight, hFG.be] at hRk
    · have := getElem_inj hnd (by omega) hic_l (a.trans hic_val.symm); omega
  · fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
    · rw [b] at hRk; simp [isRight, hFG.be] at hRk
    · rw [a] at hRk1; simp [isRight, hFG.be] at hRk1
    · rw [a] at hRk1; simp [isRight, hFG.be] at hRk1
    · have := getElem_inj hnd hkl hic_l (a.trans hic_val.symm); omega
  · fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
    · rw [b] at hRk1; simp [isRight, hFG.bf] at hRk1
    · rw [a] at hRk; simp [isRight, hFG.bf] at hRk
    · rw [a] at hRk; simp [isRight, hFG.bf] at hRk
    · exact Or.inl ⟨a, b⟩
  · fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
    · rw [b] at hRk; simp [isRight, hFG.bf] at hRk
    · rw [a] at hRk1; simp [isRight, hFG.bf] at hRk1
    · rw [a] at hRk1; simp [isRight, hFG.bf] at hRk1
    · exact Or.inr ⟨b, a⟩

omit [DecidableEq V] in
private theorem threeH0_cross_right {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l : List V} (hl : IsHamPath G l)
    {ic : ℕ} (hright : ∀ i (hi : i < l.length), ic < i → isRight blk l[i] = true)
    {k : ℕ} (hge : ic + 1 ≤ k) (hk : k + 1 < l.length)
    (hne : blk l[k] ≠ blk l[k + 1]) :
    s(l[k], l[k + 1]) = s(e 1, e 2) ∨ s(l[k], l[k + 1]) = s(f 1, f 2) := by
  have hR1 := hright k (by omega) (by omega)
  have hR2 := hright (k + 1) hk (by omega)
  obtain ⟨t, ht⟩ := hFG.adj_inter (List.isChain_iff_getElem.mp hl.2.2 k (by omega)) hne
  rcases ht with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
    · rw [a] at hR1; simp [isRight, hFG.be] at hR1
    · exact Or.inl (by rw [a, b])
    · rw [b] at hR2; simp [isRight, hFG.be] at hR2
    · rw [a] at hR1; simp [isRight, hFG.be] at hR1
  · fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
    · rw [a] at hR2; simp [isRight, hFG.be] at hR2
    · exact Or.inl (by rw [a, b, Sym2.eq_swap])
    · rw [b] at hR1; simp [isRight, hFG.be] at hR1
    · rw [a] at hR2; simp [isRight, hFG.be] at hR2
  · fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
    · rw [a] at hR1; simp [isRight, hFG.bf] at hR1
    · exact Or.inr (by rw [a, b])
    · rw [b] at hR2; simp [isRight, hFG.bf] at hR2
    · rw [a] at hR1; simp [isRight, hFG.bf] at hR1
  · fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
    · rw [a] at hR2; simp [isRight, hFG.bf] at hR2
    · exact Or.inr (by rw [a, b, Sym2.eq_swap])
    · rw [b] at hR1; simp [isRight, hFG.bf] at hR1
    · rw [a] at hR2; simp [isRight, hFG.bf] at hR2

private theorem threeH0_blk_eq {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l : List V} (hl : IsHamPath G l) (hl0 : l ≠ [])
    (hnd : l.Nodup) (hb2 : blk (l.getLast hl0) = 1 ∨ blk (l.getLast hl0) = 2)
    {ic : ℕ} (hic' : ic + 1 < l.length)
    (hleft : ∀ i (hi : i < l.length), i ≤ ic → isRight blk l[i] = false)
    (hright : ∀ i (hi : i < l.length), ic < i → isRight blk l[i] = true)
    (hic_e2 : l[ic + 1] = e 2)
    {j : ℕ} (hj : j < l.length) (hj_gt : ic + 1 < j) (hej : l[j] = e 1) :
    blk (l[j - 1]'(by omega)) = blk (l.getLast hl0) := by
  have hpred_R := hright (j - 1) (by omega) (by omega)
  have hcross_12 : ∀ k (hk : k + 1 < l.length), ic + 1 ≤ k →
      decide (blk l[k] = 2) ≠ decide (blk l[k + 1] = 2) →
      s(l[k], l[k + 1]) = s(e 1, e 2) ∨ s(l[k], l[k + 1]) = s(f 1, f 2) :=
    fun _ hk hge hcr => threeH0_cross_right hFG hl hright hge hk (fun q => hcr (by simp [q]))
  by_contra hne_bl
  have hbl_cases : (blk (l[j - 1]'(by omega)) = 1 ∧ blk (l.getLast hl0) = 2) ∨
      (blk (l[j - 1]'(by omega)) = 2 ∧ blk (l.getLast hl0) = 1) := by
    simp only [isRight, Bool.or_eq_true, beq_iff_eq] at hpred_R
    rcases hpred_R with h1 | h1 <;> rcases hb2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne_bl
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne_bl
  rcases hbl_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k1, hk1a, hk1b, hcr1⟩ := exists_crossing_range (l := l) (fun v => decide (blk v = 2))
      (show ic + 1 ≤ j - 1 by omega) (by omega) (by rw [hic_e2, hFG.be]; simp [h1])
    obtain ⟨k2, hk2a, hk2b, hcr2⟩ := exists_crossing_range (l := l) (fun v => decide (blk v = 2))
      (show j ≤ l.length - 1 by omega) (by omega) (by rw [hej, ← getLast_eq_getElem hl0, hFG.be]; simp [h2])
    have c1 := hcross_12 k1 (by omega) hk1a hcr1
    have c2 := hcross_12 k2 (by omega) (by omega) hcr2
    have hne_k : k1 ≠ k2 := by omega
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
    · rcases Sym2.eq_iff.mp (c1.trans c2.symm) with ⟨a, _⟩ | ⟨a, b⟩
      · exact hne_k (getElem_inj hnd (by omega) (by omega) a)
      · have := getElem_inj hnd (by omega) (by omega) a; have := getElem_inj hnd (by omega) (by omega) b; omega
    · rcases Sym2.eq_iff.mp c1 with ⟨a, _⟩ | ⟨_, b⟩ <;>
        [have := getElem_inj hnd (by omega) hj (a.trans hej.symm); have := getElem_inj hnd (by omega) hj (b.trans hej.symm)] <;> omega
    · rcases Sym2.eq_iff.mp c2 with ⟨_, b⟩ | ⟨a, _⟩ <;>
        [have := getElem_inj hnd (by omega) hic' (b.trans hic_e2.symm); have := getElem_inj hnd (by omega) hic' (a.trans hic_e2.symm)] <;> omega
    · rcases Sym2.eq_iff.mp (c1.trans c2.symm) with ⟨a, _⟩ | ⟨a, b⟩
      · exact hne_k (getElem_inj hnd (by omega) (by omega) a)
      · have := getElem_inj hnd (by omega) (by omega) a; have := getElem_inj hnd (by omega) (by omega) b; omega
  · obtain ⟨p2, hp2, hp2e⟩ := List.getElem_of_mem (hl.2.1 (f 2))
    have hp2_gt : j < p2 := by
      by_contra hle
      by_cases h1' : p2 ≤ ic
      · have := hleft p2 hp2 h1'; simp [hp2e, isRight, hFG.bf] at this
      · by_cases h2' : p2 = ic + 1
        · subst h2'; exact hFG.ne_e_f 2 2 (hic_e2.symm.trans hp2e)
        · have hp2_lt : p2 < j := by
            by_contra hx; have : p2 = j := by omega
            subst this; exact hFG.ne_e_f 1 2 (hej.symm.trans hp2e)
          have he21 : l[j - 1]'(by omega) = e 2 := by
            have hadj_p : G.Adj (l[j - 1]'(by omega)) (e 1) := by
              simpa [show j - 1 + 1 = j by omega, hej] using List.isChain_iff_getElem.mp hl.2.2 (j - 1) (by omega)
            obtain ⟨t, ht⟩ := hFG.adj_inter hadj_p (by rw [h1, hFG.be]; decide)
            rcases ht with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · have ht0 : t = 0 := by have := hFG.e_inj b; fin_cases t <;> first | rfl | exact absurd this (by decide)
              subst ht0; rw [a, hFG.be] at h1; exact absurd h1 (by decide)
            · have ht1 : t = 1 := by have := hFG.e_inj a; fin_cases t <;> first | rfl | exact absurd this (by decide)
              subst ht1; exact b
            · exact absurd b (hFG.ne_e_f _ _)
            · exact absurd a (hFG.ne_e_f _ _)
          have := getElem_inj hnd (by omega) hic' (he21.trans hic_e2.symm)
          omega
    obtain ⟨k2, hk2a, hk2b, hcr2⟩ := exists_crossing_range (l := l) (fun v => decide (blk v = 2))
      (show j ≤ p2 by omega) hp2 (by rw [hej, hp2e, hFG.be, hFG.bf]; decide)
    obtain ⟨k3, hk3a, hk3b, hcr3⟩ := exists_crossing_range (l := l) (fun v => decide (blk v = 2))
      (show p2 ≤ l.length - 1 by omega) (by omega) (by rw [hp2e, ← getLast_eq_getElem hl0, hFG.bf]; simp [h2])
    have only_f12 : ∀ k (hk : k + 1 < l.length), j ≤ k →
        decide (blk l[k] = 2) ≠ decide (blk l[k + 1] = 2) → s(l[k], l[k + 1]) = s(f 1, f 2) := by
      intro k hk hge hcr
      rcases hcross_12 k hk (by omega) hcr with h | h
      · rcases Sym2.eq_iff.mp h with ⟨_, b⟩ | ⟨a, _⟩ <;>
          [have := getElem_inj hnd hk hic' (b.trans hic_e2.symm); have := getElem_inj hnd (by omega) hic' (a.trans hic_e2.symm)] <;> omega
      · exact h
    have eq1 := only_f12 k2 (by omega) hk2a hcr2
    have eq2 := only_f12 k3 (by omega) (by omega) hcr3
    have hne_k : k2 ≠ k3 := by omega
    rcases Sym2.eq_iff.mp (eq1.trans eq2.symm) with ⟨a, _⟩ | ⟨a, b⟩
    · exact hne_k (getElem_inj hnd (by omega) (by omega) a)
    · have := getElem_inj hnd (by omega) (by omega) a; have := getElem_inj hnd (by omega) (by omega) b; omega

private theorem step_threeH0 {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l l' : List V} (hl : IsHamPath G l) (hl0 : l ≠ [])
    (hS1 : HasEdge l (e 2) (e 3)) (hS2 : HasEdge l (f 1) (f 2)) (hS3 : HasEdge l (f 3) (f 0))
    (hnS0 : ¬HasEdge l (e 0) (e 1))
    (hb1 : blk (l.head hl0) = 0 ∨ blk (l.head hl0) = 3)
    (hb2 : blk (l.getLast hl0) = 1 ∨ blk (l.getLast hl0) = 2)
    (hbb : BackbiteAt G l l') : Inv blk e f l' := by
  have ⟨hnf01, hnf23⟩ := no_extra_horiz_of_threeH0 hFG hl hl0 hS1 hS2 hS3 hnS0 hb1 hb2
  have hnd := hl.1
  have hlpos : 0 < l.length := length_pos_of_ne_nil hl0
  obtain ⟨ic, hic, hic', _, hce⟩ := hasEdge_mem_cross (P := isRight blk) hS1 (by simp [isRight, hFG.be])
  have huniq_cross : ∀ i (hi : i + 1 < l.length), isRight blk l[i] ≠ isRight blk l[i + 1] → i = ic := by
    intro i hi hcr
    have hm := horiz_cross_edges hFG hl hi hcr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have heq : s(l[i], l[i + 1]) = s(e 2, e 3) := by
      rcases hm with h | h | h | h
      · exact absurd ⟨i, hi, Sym2.eq_iff.mp h⟩ hnS0
      · exact h
      · exact absurd ⟨i, hi, Sym2.eq_iff.mp h⟩ hnf01
      · exact absurd ⟨i, hi, Sym2.eq_iff.mp h⟩ hnf23
    rcases Sym2.eq_iff.mp (heq.trans hce.symm) with ⟨a, _⟩ | ⟨a, b⟩
    · exact getElem_inj hnd (by omega) (by omega) a
    · have := getElem_inj hnd (by omega) hic' a; have := getElem_inj hnd hi (by omega) b; omega
  have hleft : ∀ i (hi : i < l.length), i ≤ ic → isRight blk l[i] = false := by
    intro i hi hle; by_contra h
    have ht : isRight blk l[i] = true := by cases h1 : isRight blk l[i] <;> simp_all
    have h0 : isRight blk (l[0]'hlpos) = false := by
      rw [← head_eq_getElem_zero hl0]; rcases hb1 with h' | h' <;> simp [isRight, h']
    obtain ⟨k, _, _, hcr⟩ := exists_crossing_range (isRight blk) (Nat.zero_le i) hi (by rw [h0, ht]; decide)
    have := huniq_cross k (by omega) hcr; omega
  have hright : ∀ i (hi : i < l.length), ic < i → isRight blk l[i] = true := by
    intro i hi hgt; by_contra h
    have hf : isRight blk l[i] = false := by cases h1 : isRight blk l[i] <;> simp_all
    have hl' : isRight blk (l[l.length - 1]'(by omega)) = true := by
      rw [← getLast_eq_getElem hl0]; rcases hb2 with h' | h' <;> simp [isRight, h']
    obtain ⟨k, _, _, hcr⟩ := exists_crossing_range (l := l) (isRight blk) (show i ≤ l.length - 1 by omega)
      (by omega) (by rw [hf, hl']; decide)
    have := huniq_cross k (by omega) hcr; omega
  have hic_e : l[ic]'(by omega) = e 3 ∧ l[ic + 1]'hic' = e 2 := by
    have hL := hleft ic (by omega) le_rfl
    rcases Sym2.eq_iff.mp hce with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a] at hL; simp [isRight, hFG.be] at hL
    · exact ⟨a, b⟩
  have hne_f0 : l[0]'hlpos ≠ f 0 := fun h0 => by
    obtain ⟨m, hm_b, _, hm_f⟩ := hFG.has_mid 0
    obtain ⟨pm, hpm, hmp⟩ := List.getElem_of_mem (hl.2.1 m)
    have hpm_le : pm ≤ ic := by
      by_contra hgt; have := hright pm hpm (by omega); simp [hmp, isRight, hm_b] at this
    let A : V → Bool := fun v => blk v == 0 && v != f 0
    obtain ⟨k, hk_lt, hkl, hcr⟩ := exists_crossing_before A (by simp [A, hm_b, hm_f]) hpm hmp (by simp [A, h0])
    have hadj_k := List.isChain_iff_getElem.mp hl.2.2 k (by omega)
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb_k : blk l[k] = 0 := by simp [A] at h1; exact h1.1
      have hne_f : l[k] ≠ f 0 := by simp [A] at h1; exact h1.2
      have hR1 := hleft (k + 1) hkl (by omega)
      by_cases heq : blk l[k + 1] = 0
      · have hf0 : l[k + 1] = f 0 := by simp [A, heq] at h2; exact h2
        have := getElem_inj hnd hkl hlpos (hf0.trans h0.symm); omega
      · obtain ⟨i, hi⟩ := hFG.adj_inter hadj_k (by rw [hb_k]; exact Ne.symm heq)
        rcases hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · fin_cases i
          · rw [b] at hR1; simp [isRight, hFG.be] at hR1
          · exact absurd (by rw [a, hFG.be] at hb_k; exact hb_k) (by decide)
          · exact absurd (by rw [a, hFG.be] at hb_k; exact hb_k) (by decide)
          · exact absurd (by rw [a, hFG.be] at hb_k; exact hb_k) (by decide)
        · fin_cases i
          · exact absurd (by rw [b, hFG.be] at hb_k; exact hb_k) (by decide)
          · exact absurd (by rw [b, hFG.be] at hb_k; exact hb_k) (by decide)
          · exact absurd (by rw [b, hFG.be] at hb_k; exact hb_k) (by decide)
          · have h1e := (edge_at_head_eq hnd hlpos (by rw [h0]; exact hasEdge_symm.mp hS3)).2
            have hk1_ic : k + 1 = ic := getElem_inj hnd hkl (by omega) (a.trans hic_e.1.symm)
            have hge1 : 1 ≤ k := by
              by_contra h'; have hk0 : k = 0 := by omega
              have h0e : l[0]'hlpos = e 0 := by simpa [hk0] using b
              exact hFG.ne_e_f 0 0 (h0e.symm.trans h0)
            obtain ⟨t, ht1, ht2, hcr'⟩ := exists_crossing_range (l := l) (fun v => decide (blk v = 0)) hge1 (by omega)
              (by rw [h1e, b]; simp [hFG.be, hFG.bf])
            have hne_b : blk l[t] ≠ blk l[t + 1] := fun q => hcr' (by simp [q])
            have hRt := hleft t (by omega) (by omega)
            have hRt1 := hleft (t + 1) (by omega) (by omega)
            have hz : blk l[t] = 0 ∨ blk l[t + 1] = 0 := by by_cases h : blk l[t] = 0 <;> by_cases h' : blk l[t + 1] = 0 <;> simp_all
            obtain ⟨s, hs⟩ := hFG.adj_inter (List.isChain_iff_getElem.mp hl.2.2 t (by omega)) hne_b
            rcases hs with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
            · fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a' b'
              · rw [b'] at hRt1; simp [isRight, hFG.be] at hRt1
              · simp [a', b', hFG.be] at hz
              · simp [a', b', hFG.be] at hz
              · have := getElem_inj hnd (by omega) (by omega) (a'.trans hic_e.1.symm); omega
            · fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a' b'
              · rw [b'] at hRt; simp [isRight, hFG.be] at hRt
              · simp [a', b', hFG.be] at hz
              · simp [a', b', hFG.be] at hz
              · have := getElem_inj hnd (by omega) (by omega) (a'.trans hic_e.1.symm); omega
            · fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a' b'
              · rw [b'] at hRt1; simp [isRight, hFG.bf] at hRt1
              · simp [a', b', hFG.bf] at hz
              · simp [a', b', hFG.bf] at hz
              · have := getElem_inj hnd (by omega) hlpos (b'.trans h0.symm); omega
            · fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a' b'
              · rw [b'] at hRt; simp [isRight, hFG.bf] at hRt
              · simp [a', b', hFG.bf] at hz
              · simp [a', b', hFG.bf] at hz
              · have := getElem_inj hnd (by omega) hlpos (b'.trans h0.symm); omega
        · fin_cases i
          · exact hne_f a
          · exact absurd (by rw [a, hFG.bf] at hb_k; exact hb_k) (by decide)
          · exact absurd (by rw [a, hFG.bf] at hb_k; exact hb_k) (by decide)
          · exact absurd (by rw [a, hFG.bf] at hb_k; exact hb_k) (by decide)
        · fin_cases i
          · exact absurd (by rw [b, hFG.bf] at hb_k; exact hb_k) (by decide)
          · exact absurd (by rw [b, hFG.bf] at hb_k; exact hb_k) (by decide)
          · exact absurd (by rw [b, hFG.bf] at hb_k; exact hb_k) (by decide)
          · exact hne_f b
    · have hb_k1 : blk l[k + 1] = 0 := by simp [A] at h2; exact h2.1
      have hne_f : l[k + 1] ≠ f 0 := by simp [A] at h2; exact h2.2
      have hR0 := hleft k (by omega) (by omega)
      by_cases heq : blk l[k] = 0
      · have hf0 : l[k] = f 0 := by simp [A, heq] at h1; exact h1
        have hk0 : k = 0 := getElem_inj hnd (by omega) hlpos (hf0.trans h0.symm)
        obtain ⟨h1l, h1e⟩ := edge_at_head_eq hnd hlpos (by rw [h0]; exact hasEdge_symm.mp hS3)
        have h3 : blk (l[1]'h1l) = 3 := by rw [h1e, hFG.bf]
        have hk1 : l[k + 1] = l[1]'h1l := by congr 1; omega
        rw [hk1, h3] at hb_k1; exact absurd hb_k1 (by decide)
      · obtain ⟨i, hi⟩ := hFG.adj_inter hadj_k (by rw [hb_k1]; exact heq)
        rcases hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
          · rw [b, hFG.be] at hb_k1; exact absurd hb_k1 (by decide)
          · rw [b, hFG.be] at hb_k1; exact absurd hb_k1 (by decide)
          · rw [b, hFG.be] at hb_k1; exact absurd hb_k1 (by decide)
          · have := getElem_inj hnd (by omega) (by omega) (a.trans hic_e.1.symm); omega
        · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
          · rw [b] at hR0; simp [isRight, hFG.be] at hR0
          · rw [a, hFG.be] at hb_k1; exact absurd hb_k1 (by decide)
          · rw [a, hFG.be] at hb_k1; exact absurd hb_k1 (by decide)
          · rw [a, hFG.be] at hb_k1; exact absurd hb_k1 (by decide)
        · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
          · rw [b, hFG.bf] at hb_k1; exact absurd hb_k1 (by decide)
          · rw [b, hFG.bf] at hb_k1; exact absurd hb_k1 (by decide)
          · rw [b, hFG.bf] at hb_k1; exact absurd hb_k1 (by decide)
          · exact hne_f b
        · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
          · exact hne_f a
          · rw [a, hFG.bf] at hb_k1; exact absurd hb_k1 (by decide)
          · rw [a, hFG.bf] at hb_k1; exact absurd hb_k1 (by decide)
          · rw [a, hFG.bf] at hb_k1; exact absurd hb_k1 (by decide)
  have hne_f3 : l[0]'hlpos ≠ f 3 := fun h0 => by
    obtain ⟨m, hm_b, hm_e, hm_f⟩ := hFG.has_mid 3
    obtain ⟨pm, hpm, hmp⟩ := List.getElem_of_mem (hl.2.1 m)
    have hpm_lt : pm < ic := by
      have hpm_le : pm ≤ ic := by
        by_contra hgt; have := hright pm hpm (by omega); simp [hmp, isRight, hm_b] at this
      have hne_ic : pm ≠ ic := fun q => hm_e (by subst q; exact hmp.symm.trans hic_e.1)
      omega
    let A : V → Bool := fun v => blk v == 3 && v != f 3 && v != e 3
    obtain ⟨k, hk_lt, hkl, hcr⟩ := exists_crossing_before A (by simp [A, hm_b, hm_f, hm_e]) hpm hmp (by simp [A, h0])
    have hadj_k := List.isChain_iff_getElem.mp hl.2.2 k (by omega)
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb_k : blk l[k] = 3 := by simp [A] at h1; exact h1.1.1
      have hne_f : l[k] ≠ f 3 := by simp [A] at h1; exact h1.1.2
      have hne_e : l[k] ≠ e 3 := by simp [A] at h1; exact h1.2
      by_cases heq : blk l[k + 1] = 3
      · simp [A, heq] at h2
        by_cases hf : l[k + 1] = f 3
        · have := getElem_inj hnd hkl hlpos (hf.trans h0.symm); omega
        · have he := h2 hf
          have := getElem_inj hnd hkl (by omega) (he.trans hic_e.1.symm); omega
      · obtain ⟨i, hi⟩ := hFG.adj_inter hadj_k (by rw [hb_k]; exact Ne.symm heq)
        rcases hi with ⟨a, _⟩ | ⟨_, a⟩ | ⟨a, _⟩ | ⟨_, a⟩ <;>
          fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a
        all_goals first
          | exact hne_e a
          | exact hne_f a
          | (rw [a, hFG.be] at hb_k; exact absurd hb_k (by decide))
          | (rw [a, hFG.bf] at hb_k; exact absurd hb_k (by decide))
    · have hb_k1 : blk l[k + 1] = 3 := by simp [A] at h2; exact h2.1.1
      have hne_f : l[k + 1] ≠ f 3 := by simp [A] at h2; exact h2.1.2
      have hne_e : l[k + 1] ≠ e 3 := by simp [A] at h2; exact h2.2
      by_cases heq : blk l[k] = 3
      · simp [A, heq] at h1
        by_cases hf : l[k] = f 3
        · have hk0 : k = 0 := getElem_inj hnd (by omega) hlpos (hf.trans h0.symm)
          obtain ⟨h1l, h1e⟩ := edge_at_head_eq hnd hlpos (by rw [h0]; exact hS3)
          have h0b : blk (l[1]'h1l) = 0 := by rw [h1e, hFG.bf]
          have hk1 : l[k + 1] = l[1]'h1l := by congr 1; omega
          rw [hk1, h0b] at hb_k1; exact absurd hb_k1 (by decide)
        · have he := h1 hf
          have := getElem_inj hnd (by omega) (by omega) (he.trans hic_e.1.symm); omega
      · obtain ⟨i, hi⟩ := hFG.adj_inter hadj_k (by rw [hb_k1]; exact heq)
        rcases hi with ⟨_, b⟩ | ⟨b, _⟩ | ⟨_, b⟩ | ⟨b, _⟩ <;>
          fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at b
        all_goals first
          | exact hne_e b
          | exact hne_f b
          | (rw [b, hFG.be] at hb_k1; exact absurd hb_k1 (by decide))
          | (rw [b, hFG.bf] at hb_k1; exact absurd hb_k1 (by decide))
  obtain ⟨j, hj2, hj, hadj, rfl⟩ := hbb
  have hlen' : ((l.take j).reverse ++ l.drop j).length = l.length := by
    simp only [length_append, length_reverse, length_take, length_drop]; omega
  have hl' : (l.take j).reverse ++ l.drop j ≠ [] := ne_nil_of_length_pos (by omega)
  have hhd' : ((l.take j).reverse ++ l.drop j).head hl' = l[j - 1]'(by omega) := by
    rw [head_eq_getElem_zero, getElem_append_left (by simp; omega)]
    simp [show min j l.length - 1 = j - 1 by omega]
  have hlst' : ((l.take j).reverse ++ l.drop j).getLast hl' = l.getLast hl0 := by
    rw [getLast_eq_getElem, getLast_eq_getElem, getElem_append_right (by simp; omega)]
    simp only [length_append, length_reverse, length_take, length_drop, getElem_drop]
    congr 1; omega
  have hbu : isRight blk (l[0]'hlpos) = false := by
    rw [← head_eq_getElem_zero hl0]; rcases hb1 with h | h <;> simp [isRight, h]
  have hS_keep : ∀ {x y : V}, ¬((x = l[j - 1]'(by omega) ∧ y = l[j]) ∨
      (x = l[j] ∧ y = l[j - 1]'(by omega))) →
      HasEdge l x y → HasEdge ((l.take j).reverse ++ l.drop j) x y := fun kne h => by
    rw [hasEdge_backbite_iff hnd hj2 hj]; exact Or.inl ⟨h, kne⟩
  by_cases hj_L : j ≤ ic
  · have hpred_L := hleft (j - 1) (by omega) (by omega)
    have hj_L' := hleft j hj hj_L
    have hnot_f3f0 : ¬((f 3 = l[j - 1]'(by omega) ∧ f 0 = l[j]) ∨
        (f 3 = l[j] ∧ f 0 = l[j - 1]'(by omega))) := by
      rintro (⟨hf3, hf0⟩ | ⟨hf3, hf0⟩)
      · have hb0 : blk (l[0]'hlpos) = 0 := by
          have : blk (l[0]'hlpos) = 0 ∨ blk (l[0]'hlpos) = 3 := by rw [← head_eq_getElem_zero hl0]; exact hb1
          rcases this with h | h
          · exact h
          · exfalso; obtain ⟨i, hi⟩ := hFG.adj_inter (hf0 ▸ hadj) (by rw [h, hFG.bf]; decide)
            rcases hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact hFG.ne_e_f _ _ (b.symm.trans (by rw [hf0]))
            · exact hFG.ne_e_f _ _ (a.symm.trans (by rw [hf0]))
            · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
              · rw [a, hFG.bf] at h; exact absurd h (by decide)
              · rw [a, hFG.bf] at h; exact absurd h (by decide)
              · rw [a, hFG.bf] at h; exact absurd h (by decide)
              · exact hne_f3 a
            · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
              · rw [b, hFG.bf] at h; exact absurd h (by decide)
              · rw [b, hFG.bf] at h; exact absurd h (by decide)
              · exact hne_f3 b
              · rw [b, hFG.bf] at h; exact absurd h (by decide)
        obtain ⟨k, _, hk2, hcr'⟩ := exists_crossing_range (l := l) (fun v => decide (blk v = 0))
          (Nat.zero_le (j - 1)) (by omega) (by rw [hb0, ← hf3, hFG.bf]; decide)
        rcases threeH0_cross_left hFG hl hleft (ic := ic) ⟨by omega, hic_e.1⟩ (k := k) (by omega) (by omega)
            (fun q => hcr' (by simp [q])) with ⟨_, h2⟩ | ⟨h1, _⟩
        · have := getElem_inj hnd (by omega) hj (h2.trans hf0); omega
        · have := getElem_inj hnd (by omega) hj (h1.trans hf0); omega
      · have hb3 : blk (l[0]'hlpos) = 3 := by
          have : blk (l[0]'hlpos) = 0 ∨ blk (l[0]'hlpos) = 3 := by rw [← head_eq_getElem_zero hl0]; exact hb1
          rcases this with h | h
          · exfalso; obtain ⟨i, hi⟩ := hFG.adj_inter (hf3 ▸ hadj) (by rw [h, hFG.bf]; decide)
            rcases hi with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact hFG.ne_e_f _ _ (b.symm.trans (by rw [hf3]))
            · exact hFG.ne_e_f _ _ (a.symm.trans (by rw [hf3]))
            · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
              · exact hne_f0 a
              · rw [a, hFG.bf] at h; exact absurd h (by decide)
              · rw [a, hFG.bf] at h; exact absurd h (by decide)
              · rw [a, hFG.bf] at h; exact absurd h (by decide)
            · fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
              · rw [b, hFG.bf] at h; exact absurd h (by decide)
              · rw [b, hFG.bf] at h; exact absurd h (by decide)
              · rw [b, hFG.bf] at h; exact absurd h (by decide)
              · exact hne_f0 b
          · exact h
        obtain ⟨k, _, hk2, hcr'⟩ := exists_crossing_range (l := l) (fun v => decide (blk v = 3))
          (Nat.zero_le (j - 1)) (by omega) (by rw [hb3, ← hf0, hFG.bf]; decide)
        rcases threeH0_cross_left hFG hl hleft (ic := ic) ⟨by omega, hic_e.1⟩ (k := k) (by omega) (by omega)
            (fun q => hcr' (by simp [q])) with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := getElem_inj hnd (by omega) hj (h1.trans hf3); omega
        · have := getElem_inj hnd (by omega) hj (h2.trans hf3); omega
    refine ⟨hl', Or.inr (Or.inl ⟨0, Or.inl rfl, fun k => ?_,
      Or.inl ⟨by rw [hhd']; simp [isRight] at hpred_L; omega, by rw [hlst']; exact hb2⟩⟩)⟩
    fin_cases k
    · refine iff_of_false ?_ (by decide)
      change ¬HasEdge _ (e 0) (e 1)
      rw [hasEdge_backbite_iff hnd hj2 hj]
      rintro (⟨h, _⟩ | (⟨_, h⟩ | ⟨_, h⟩))
      · exact hnS0 h
      · rw [← h] at hj_L'; simp [isRight, hFG.be] at hj_L'
      · rw [← h] at hbu; simp [isRight, hFG.be] at hbu
    · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [rw [← h] at hpred_L; rw [← h] at hj_L'] <;> [simp [isRight, hFG.be] at hpred_L; simp [isRight, hFG.be] at hj_L']) hS1) (by decide)
    · exact iff_of_true (hS_keep (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [rw [← h] at hpred_L; rw [← h] at hj_L'] <;> [simp [isRight, hFG.bf] at hpred_L; simp [isRight, hFG.bf] at hj_L']) hS2) (by decide)
    · exact iff_of_true (hS_keep hnot_f3f0 hS3) (by decide)
  · have hj_R := hright j hj (by omega)
    obtain ⟨k, hk⟩ := hFG.adj_inter hadj (fun q => Bool.false_ne_true (by unfold isRight at hbu hj_R; rw [← q] at hj_R; exact hbu.symm.trans hj_R))
    have he01 : l[0]'hlpos = e 0 ∧ l[j] = e 1 := by
      rcases hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
        · exact ⟨a, b⟩
        · rw [a] at hbu; simp [isRight, hFG.be] at hbu
        · rw [a] at hbu; simp [isRight, hFG.be] at hbu
        · rw [b] at hj_R; simp [isRight, hFG.be] at hj_R
      · fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
        · rw [b] at hbu; simp [isRight, hFG.be] at hbu
        · rw [b] at hbu; simp [isRight, hFG.be] at hbu
        · have h0 := getElem_inj hnd hj hic' (a.trans hic_e.2.symm)
          have h1 := getElem_inj hnd hlpos (by omega) (b.trans hic_e.1.symm)
          omega
        · rw [a] at hj_R; simp [isRight, hFG.be] at hj_R
      · fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
        · exact absurd a hne_f0
        · rw [a] at hbu; simp [isRight, hFG.bf] at hbu
        · rw [a] at hbu; simp [isRight, hFG.bf] at hbu
        · exact absurd a hne_f3
      · fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at a b
        · rw [b] at hbu; simp [isRight, hFG.bf] at hbu
        · rw [b] at hbu; simp [isRight, hFG.bf] at hbu
        · exact absurd b hne_f3
        · exact absurd b hne_f0
    have hj_gt : ic + 1 < j := by
      by_contra h; have : j = ic + 1 := by omega
      subst this; exact absurd (hFG.e_inj (he01.2.symm.trans hic_e.2)) (by decide)
    have hblk_eq := threeH0_blk_eq hFG hl hl0 hnd hb2 hic' hleft hright hic_e.2 hj hj_gt he01.2
    refine ⟨hl', Or.inl ⟨fun k => ?_, by rw [hhd', hlst', hblk_eq]⟩⟩
    fin_cases k
    · change HasEdge _ (e 0) (e 1)
      rw [hasEdge_backbite_iff hnd hj2 hj]
      exact Or.inr (Or.inl ⟨he01.1.symm, he01.2.symm⟩)
    · exact hS_keep (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd (hFG.e_inj (h.trans he01.2)) (by decide)) hS1
    · exact hS_keep (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact hFG.ne_e_f _ _ (he01.2.symm.trans h.symm)) hS2
    · exact hS_keep (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact hFG.ne_e_f _ _ (he01.2.symm.trans h.symm)) hS3

/-- Rotation by `+1 mod 4` with `e ↔ f` preserves `FourGadgets`. -/
private theorem FourGadgets.rot90 {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) :
    FourGadgets G (fun v => blk v + 1) (fun i => f (i - 1)) (fun i => e (i - 1)) where
  be i := by rw [hFG.bf]; simp
  bf i := by rw [hFG.be]; simp
  ne_ef i := (hFG.ne_ef (i - 1)).symm
  has_mid i := by
    obtain ⟨m, hm, hme, hmf⟩ := hFG.has_mid (i - 1)
    exact ⟨m, by rw [hm]; simp, hmf, hme⟩
  adj_inter hadj hne := by
    obtain ⟨i, hi⟩ := hFG.adj_inter hadj fun h => hne (by rw [h])
    refine ⟨i + 1, ?_⟩
    have e1 : (i + 1) - 1 = i := by simp
    have e2 : (i + 1 + 1) - 1 = i + 1 := by simp
    simp only [e1, e2]; tauto

/-- Horizontal reflection `i ↦ 1 - i` (fixing `e, f`) preserves `FourGadgets`. -/
private theorem FourGadgets.reflH {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) :
    FourGadgets G (fun v => 1 - blk v) (fun i => e (1 - i)) (fun i => f (1 - i)) where
  be i := by rw [hFG.be]; simp
  bf i := by rw [hFG.bf]; simp
  ne_ef i := hFG.ne_ef (1 - i)
  has_mid i := by
    obtain ⟨m, hm, hme, hmf⟩ := hFG.has_mid (1 - i)
    exact ⟨m, by rw [hm]; simp, hme, hmf⟩
  adj_inter hadj hne := by
    obtain ⟨i, hi⟩ := hFG.adj_inter hadj fun h => hne (by rw [h])
    refine ⟨-i, ?_⟩
    have e1 : 1 - (-i) = i + 1 := by abel
    have e2 : 1 - (-i + 1) = i := by abel
    simp only [e1, e2]; tauto

omit [DecidableEq V] in
private theorem inv_of_rot90 {blk : V → Fin 4} {e f : Fin 4 → V} {l : List V}
    (h : Inv (fun v => blk v + 1) (fun i => f (i - 1)) (fun i => e (i - 1)) l) :
    Inv blk e f l := by
  obtain ⟨hl, body⟩ := h
  refine ⟨hl, ?_⟩
  have hS0 : inS l (fun i => f (i - 1)) (fun i => e (i - 1)) 0 ↔ inS l e f 3 := by
    change HasEdge l (f (0 - 1)) (f (1 - 1)) ↔ HasEdge l (f 3) (f 0); rfl
  have hS1 : inS l (fun i => f (i - 1)) (fun i => e (i - 1)) 1 ↔ inS l e f 2 := by
    change HasEdge l (f (2 - 1)) (f (3 - 1)) ↔ HasEdge l (f 1) (f 2); rfl
  have hS2 : inS l (fun i => f (i - 1)) (fun i => e (i - 1)) 2 ↔ inS l e f 0 := by
    change HasEdge l (e (1 - 1)) (e (2 - 1)) ↔ HasEdge l (e 0) (e 1); rfl
  have hS3 : inS l (fun i => f (i - 1)) (fun i => e (i - 1)) 3 ↔ inS l e f 1 := by
    change HasEdge l (e (3 - 1)) (e (0 - 1)) ↔ HasEdge l (e 2) (e 3); rfl
  have he03 : ∀ v, (blk v + 1 = 0 ∨ blk v + 1 = 3) → blk v = 2 ∨ blk v = 3 := by
    intro v hv; rcases hv with hv | hv <;> have := congrArg (· - 1) hv <;> simp at this <;> [right; left] <;> exact this
  have he12 : ∀ v, (blk v + 1 = 1 ∨ blk v + 1 = 2) → blk v = 0 ∨ blk v = 1 := by
    intro v hv; rcases hv with hv | hv <;> have := congrArg (· - 1) hv <;> simp at this <;> [left; right] <;> exact this
  have he01 : ∀ v, (blk v + 1 = 0 ∨ blk v + 1 = 1) → blk v = 0 ∨ blk v = 3 := by
    intro v hv; rcases hv with hv | hv <;> have := congrArg (· - 1) hv <;> simp at this <;> [right; left] <;> exact this
  have he23 : ∀ v, (blk v + 1 = 2 ∨ blk v + 1 = 3) → blk v = 1 ∨ blk v = 2 := by
    intro v hv; rcases hv with hv | hv <;> have := congrArg (· - 1) hv <;> simp at this <;> [left; right] <;> exact this
  rcases body with ⟨hS, hq⟩ | ⟨s, hss, hiff, hend⟩ | ⟨s, hss, hiff, hend⟩
  · refine Or.inl ⟨fun k => ?_, by have := congrArg (· - 1) hq; simpa using this⟩
    fin_cases k
    · exact hS2.mp (hS 2)
    · exact hS3.mp (hS 3)
    · exact hS1.mp (hS 1)
    · exact hS0.mp (hS 0)
  · rcases hss with rfl | rfl
    · refine Or.inr (Or.inr ⟨3, Or.inr rfl, fun k => ?_,
        hend.symm.imp (fun p => ⟨he12 _ p.1, he03 _ p.2⟩) (fun p => ⟨he03 _ p.1, he12 _ p.2⟩)⟩)
      fin_cases k
      · exact iff_of_true (hS2.mp ((hiff 2).mpr (by decide))) (by decide)
      · exact iff_of_true (hS3.mp ((hiff 3).mpr (by decide))) (by decide)
      · exact iff_of_true (hS1.mp ((hiff 1).mpr (by decide))) (by decide)
      · exact iff_of_false (fun hx => (hiff 0).mp (hS0.mpr hx) rfl) (by decide)
    · refine Or.inr (Or.inr ⟨2, Or.inl rfl, fun k => ?_,
        hend.symm.imp (fun p => ⟨he12 _ p.1, he03 _ p.2⟩) (fun p => ⟨he03 _ p.1, he12 _ p.2⟩)⟩)
      fin_cases k
      · exact iff_of_true (hS2.mp ((hiff 2).mpr (by decide))) (by decide)
      · exact iff_of_true (hS3.mp ((hiff 3).mpr (by decide))) (by decide)
      · exact iff_of_false (fun hx => (hiff 1).mp (hS1.mpr hx) rfl) (by decide)
      · exact iff_of_true (hS0.mp ((hiff 0).mpr (by decide))) (by decide)
  · rcases hss with rfl | rfl
    · refine Or.inr (Or.inl ⟨0, Or.inl rfl, fun k => ?_,
        hend.imp (fun p => ⟨he01 _ p.1, he23 _ p.2⟩) (fun p => ⟨he23 _ p.1, he01 _ p.2⟩)⟩)
      fin_cases k
      · exact iff_of_false (fun hx => (hiff 2).mp (hS2.mpr hx) rfl) (by decide)
      · exact iff_of_true (hS3.mp ((hiff 3).mpr (by decide))) (by decide)
      · exact iff_of_true (hS1.mp ((hiff 1).mpr (by decide))) (by decide)
      · exact iff_of_true (hS0.mp ((hiff 0).mpr (by decide))) (by decide)
    · refine Or.inr (Or.inl ⟨1, Or.inr rfl, fun k => ?_,
        hend.imp (fun p => ⟨he01 _ p.1, he23 _ p.2⟩) (fun p => ⟨he23 _ p.1, he01 _ p.2⟩)⟩)
      fin_cases k
      · exact iff_of_true (hS2.mp ((hiff 2).mpr (by decide))) (by decide)
      · exact iff_of_false (fun hx => (hiff 3).mp (hS3.mpr hx) rfl) (by decide)
      · exact iff_of_true (hS1.mp ((hiff 1).mpr (by decide))) (by decide)
      · exact iff_of_true (hS0.mp ((hiff 0).mpr (by decide))) (by decide)

omit [DecidableEq V] in
private theorem inv_of_reflH {blk : V → Fin 4} {e f : Fin 4 → V} {l : List V}
    (h : Inv (fun v => 1 - blk v) (fun i => e (1 - i)) (fun i => f (1 - i)) l) :
    Inv blk e f l := by
  obtain ⟨hl, body⟩ := h
  refine ⟨hl, ?_⟩
  have hS0 : inS l (fun i => e (1 - i)) (fun i => f (1 - i)) 0 ↔ inS l e f 0 := by
    change HasEdge l (e (1 - 0)) (e (1 - 1)) ↔ HasEdge l (e 0) (e 1); exact hasEdge_symm
  have hS1 : inS l (fun i => e (1 - i)) (fun i => f (1 - i)) 1 ↔ inS l e f 1 := by
    change HasEdge l (e (1 - 2)) (e (1 - 3)) ↔ HasEdge l (e 2) (e 3); exact hasEdge_symm
  have hS2 : inS l (fun i => e (1 - i)) (fun i => f (1 - i)) 2 ↔ inS l e f 3 := by
    change HasEdge l (f (1 - 1)) (f (1 - 2)) ↔ HasEdge l (f 3) (f 0); exact hasEdge_symm
  have hS3 : inS l (fun i => e (1 - i)) (fun i => f (1 - i)) 3 ↔ inS l e f 2 := by
    change HasEdge l (f (1 - 3)) (f (1 - 0)) ↔ HasEdge l (f 1) (f 2); exact hasEdge_symm
  have he03 : ∀ v, (1 - blk v = 0 ∨ 1 - blk v = 3) → blk v = 1 ∨ blk v = 2 := by
    intro v hv; rcases hv with hv | hv <;> have := congrArg (1 - ·) hv <;> simp at this <;> [left; right] <;> exact this
  have he12 : ∀ v, (1 - blk v = 1 ∨ 1 - blk v = 2) → blk v = 0 ∨ blk v = 3 := by
    intro v hv; rcases hv with hv | hv <;> have := congrArg (1 - ·) hv <;> simp at this <;> [left; right] <;> exact this
  have he01 : ∀ v, (1 - blk v = 0 ∨ 1 - blk v = 1) → blk v = 0 ∨ blk v = 1 := by
    intro v hv; rcases hv with hv | hv <;> have := congrArg (1 - ·) hv <;> simp at this <;> [right; left] <;> exact this
  have he23 : ∀ v, (1 - blk v = 2 ∨ 1 - blk v = 3) → blk v = 2 ∨ blk v = 3 := by
    intro v hv; rcases hv with hv | hv <;> have := congrArg (1 - ·) hv <;> simp at this <;> [right; left] <;> exact this
  rcases body with ⟨hS, hq⟩ | ⟨s, hss, hiff, hend⟩ | ⟨s, hss, hiff, hend⟩
  · refine Or.inl ⟨fun k => ?_, by have := congrArg (1 - ·) hq; simpa using this⟩
    fin_cases k
    · exact hS0.mp (hS 0)
    · exact hS1.mp (hS 1)
    · exact hS3.mp (hS 3)
    · exact hS2.mp (hS 2)
  · rcases hss with rfl | rfl
    · refine Or.inr (Or.inl ⟨0, Or.inl rfl, fun k => ?_,
        hend.symm.imp (fun p => ⟨he12 _ p.1, he03 _ p.2⟩) (fun p => ⟨he03 _ p.1, he12 _ p.2⟩)⟩)
      fin_cases k
      · exact iff_of_false (fun hx => (hiff 0).mp (hS0.mpr hx) rfl) (by decide)
      · exact iff_of_true (hS1.mp ((hiff 1).mpr (by decide))) (by decide)
      · exact iff_of_true (hS3.mp ((hiff 3).mpr (by decide))) (by decide)
      · exact iff_of_true (hS2.mp ((hiff 2).mpr (by decide))) (by decide)
    · refine Or.inr (Or.inl ⟨1, Or.inr rfl, fun k => ?_,
        hend.symm.imp (fun p => ⟨he12 _ p.1, he03 _ p.2⟩) (fun p => ⟨he03 _ p.1, he12 _ p.2⟩)⟩)
      fin_cases k
      · exact iff_of_true (hS0.mp ((hiff 0).mpr (by decide))) (by decide)
      · exact iff_of_false (fun hx => (hiff 1).mp (hS1.mpr hx) rfl) (by decide)
      · exact iff_of_true (hS3.mp ((hiff 3).mpr (by decide))) (by decide)
      · exact iff_of_true (hS2.mp ((hiff 2).mpr (by decide))) (by decide)
  · rcases hss with rfl | rfl
    · refine Or.inr (Or.inr ⟨3, Or.inr rfl, fun k => ?_,
        hend.imp (fun p => ⟨he01 _ p.1, he23 _ p.2⟩) (fun p => ⟨he23 _ p.1, he01 _ p.2⟩)⟩)
      fin_cases k
      · exact iff_of_true (hS0.mp ((hiff 0).mpr (by decide))) (by decide)
      · exact iff_of_true (hS1.mp ((hiff 1).mpr (by decide))) (by decide)
      · exact iff_of_true (hS3.mp ((hiff 3).mpr (by decide))) (by decide)
      · exact iff_of_false (fun hx => (hiff 2).mp (hS2.mpr hx) rfl) (by decide)
    · refine Or.inr (Or.inr ⟨2, Or.inl rfl, fun k => ?_,
        hend.imp (fun p => ⟨he01 _ p.1, he23 _ p.2⟩) (fun p => ⟨he23 _ p.1, he01 _ p.2⟩)⟩)
      fin_cases k
      · exact iff_of_true (hS0.mp ((hiff 0).mpr (by decide))) (by decide)
      · exact iff_of_true (hS1.mp ((hiff 1).mpr (by decide))) (by decide)
      · exact iff_of_false (fun hx => (hiff 3).mp (hS3.mpr hx) rfl) (by decide)
      · exact iff_of_true (hS2.mp ((hiff 2).mpr (by decide))) (by decide)

private theorem step_four_any {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l l' : List V} (hl : IsHamPath G l) (hl0 : l ≠ [])
    (hS : ∀ k : Fin 4, inS l e f k) (hbeq : blk (l.head hl0) = blk (l.getLast hl0))
    (hbb : BackbiteAt G l l') : Inv blk e f l' := by
  have hS_rot : ∀ {e' f' : Fin 4 → V}, (∀ k, inS l e' f' k) →
      ∀ k, inS l (fun i => f' (i - 1)) (fun i => e' (i - 1)) k := fun h k => by
    fin_cases k
    · exact h 3
    · exact h 2
    · exact h 0
    · exact h 1
  have hb_cases : blk (l.head hl0) = 0 ∨ blk (l.head hl0) = 1 ∨
      blk (l.head hl0) = 2 ∨ blk (l.head hl0) = 3 := by
    rcases blk (l.head hl0) with ⟨v, hv⟩; omega
  rcases hb_cases with h0 | h1 | h2 | h3
  · exact step_four hFG hl hl0 hS h0 (hbeq.symm.trans h0) hbb
  · exact inv_of_rot90 (inv_of_rot90 (inv_of_rot90 (step_four hFG.rot90.rot90.rot90 hl hl0
      (hS_rot (hS_rot (hS_rot hS))) (by simp [h1]) (by simp [← hbeq, h1]) hbb)))
  · exact inv_of_rot90 (inv_of_rot90 (step_four hFG.rot90.rot90 hl hl0
      (hS_rot (hS_rot hS)) (by simp [h2]) (by simp [← hbeq, h2]) hbb))
  · exact inv_of_rot90 (step_four hFG.rot90 hl hl0
      (hS_rot hS) (by simp [h3]) (by simp [← hbeq, h3]) hbb)

private theorem step_threeH_any {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l l' : List V} (hl : IsHamPath G l) (hl0 : l ≠ [])
    {s : Fin 4} (hs : s = 0 ∨ s = 1) (hiff : ∀ k : Fin 4, inS l e f k ↔ k ≠ s)
    (hend : ((blk (l.head hl0) = 0 ∨ blk (l.head hl0) = 3) ∧
             (blk (l.getLast hl0) = 1 ∨ blk (l.getLast hl0) = 2)) ∨
            ((blk (l.head hl0) = 1 ∨ blk (l.head hl0) = 2) ∧
             (blk (l.getLast hl0) = 0 ∨ blk (l.getLast hl0) = 3)))
    (hbb : BackbiteAt G l l') : Inv blk e f l' := by
  have h01 : ∀ {blk' : V → Fin 4} {e' f' : Fin 4 → V},
      FourGadgets G blk' e' f' →
      HasEdge l (e' 2) (e' 3) → HasEdge l (f' 1) (f' 2) → HasEdge l (f' 3) (f' 0) →
      ¬HasEdge l (e' 0) (e' 1) →
      ((blk' (l.head hl0) = 0 ∨ blk' (l.head hl0) = 3) ∧ (blk' (l.getLast hl0) = 1 ∨ blk' (l.getLast hl0) = 2) ∨
       (blk' (l.head hl0) = 1 ∨ blk' (l.head hl0) = 2) ∧ (blk' (l.getLast hl0) = 0 ∨ blk' (l.getLast hl0) = 3)) →
      Inv blk' e' f' l' := fun hFG' h1 h2 h3 h0 hd => by
    rcases hd with ⟨p, q⟩ | ⟨p, q⟩
    · exact step_threeH0 hFG' hl hl0 h1 h2 h3 h0 p q hbb
    · exact inv_of_reflH (step_threeH0 hFG'.reflH hl hl0
        (hasEdge_symm.mp h1) (hasEdge_symm.mp h3) (hasEdge_symm.mp h2)
        (fun hx => h0 (hasEdge_symm.mp hx))
        (by rcases p with p | p <;> [left; right] <;> simp [p])
        (by rcases q with q | q <;> [left; right] <;> simp [q]) hbb)
  rcases hs with rfl | rfl
  · exact h01 hFG ((hiff 1).mpr (by decide)) ((hiff 2).mpr (by decide))
      ((hiff 3).mpr (by decide)) (by simpa [inS] using hiff 0) hend
  · refine inv_of_rot90 (inv_of_rot90 (h01 hFG.rot90.rot90
      ((hiff 0).mpr (by decide)) ((hiff 3).mpr (by decide))
      ((hiff 2).mpr (by decide)) (fun hx => (hiff 1).mp hx rfl) ?_))
    rcases hend with ⟨p, q⟩ | ⟨p, q⟩ <;> [right; left] <;>
      exact ⟨by rcases p with p | p <;> [right; left] <;> simp [p],
             by rcases q with q | q <;> [right; left] <;> simp [q]⟩

/-- **Main preservation theorem**: every backbite on a `FourGadgets` graph preserves `Inv`. -/
theorem inv_backbite {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {l l' : List V} (hl : IsHamPath G l)
    (hinv : Inv blk e f l) (hbb : BackbiteAt G l l') : Inv blk e f l' := by
  obtain ⟨hl0, body⟩ := hinv
  rcases body with ⟨hS, hbeq⟩ | ⟨s, hs, hiff, hend⟩ | ⟨s, hs, hiff, hend⟩
  · exact step_four_any hFG hl hl0 hS hbeq hbb
  · exact step_threeH_any hFG hl hl0 hs hiff hend hbb
  · refine inv_of_rot90 (step_threeH_any hFG.rot90 hl hl0
      (s := if s = 2 then 1 else 0) (by split_ifs <;> simp) ?_ ?_ hbb)
    · intro k; rcases hs with rfl | rfl <;> fin_cases k
      · exact iff_of_true ((hiff 3).mpr (by decide)) (by decide)
      · exact iff_of_false (fun hx => (hiff 2).mp hx rfl) (by decide)
      · exact iff_of_true ((hiff 0).mpr (by decide)) (by decide)
      · exact iff_of_true ((hiff 1).mpr (by decide)) (by decide)
      · exact iff_of_false (fun hx => (hiff 3).mp hx rfl) (by decide)
      · exact iff_of_true ((hiff 2).mpr (by decide)) (by decide)
      · exact iff_of_true ((hiff 0).mpr (by decide)) (by decide)
      · exact iff_of_true ((hiff 1).mpr (by decide)) (by decide)
    · rcases hend with ⟨p, q⟩ | ⟨p, q⟩
      · right; exact ⟨by rcases p with p | p <;> [left; right] <;> simp [p],
                      by rcases q with q | q <;> [right; left] <;> simp [q]⟩
      · left; exact ⟨by rcases p with p | p <;> [right; left] <;> simp [p],
                     by rcases q with q | q <;> [left; right] <;> simp [q]⟩

/-- **Any four-gadget graph is not backbite-linked**: if `r₀₁` and `r₁₀` are Hamiltonian paths with
`Inv r₀₁` and `¬Inv r₁₀`, then `¬BackbiteLinked G`. -/
theorem not_backbiteLinked_of_inv {G : SimpleGraph V} {blk : V → Fin 4} {e f : Fin 4 → V}
    (hFG : FourGadgets G blk e f) {r₀₁ r₁₀ : List V}
    (h01 : IsHamPath G r₀₁) (h10 : IsHamPath G r₁₀)
    (hi01 : Inv blk e f r₀₁) (hni10 : ¬Inv blk e f r₁₀) :
    ¬BackbiteLinked G := by
  intro hall
  have hpres : ∀ {a b}, Linked G a b → IsHamPath G a → Inv blk e f a →
      IsHamPath G b ∧ Inv blk e f b := by
    intro a b hrel
    induction hrel with
    | refl => exact fun ha hi => ⟨ha, hi⟩
    | @tail x y _ hmv ih =>
      intro ha hia
      obtain ⟨hx, hix⟩ := ih ha hia
      rcases hmv with hbb | rfl
      · exact ⟨hx.backbite hbb, inv_backbite hFG hx hix hbb⟩
      · exact ⟨hx.reverse, inv_reverse hix⟩
  exact hni10 (hpres (hall r₀₁ r₁₀ h01 h10) h01 hi01).2

end FourGadgets

/-! ### Part 3: An explicit 14-tile, 28-note connected board `B4` -/

/-- Vertices of the 28-note board `B4`: four blocks `Fin 4`, each with 7 notes `Fin 7`:
`0 = eᵢ`, `1 = fᵢ`, and `2, 3, 4, 5, 6 = a, b, c, d, e'` (the 3-tile doubled-side triangle). -/
abbrev B4V := Fin 4 × Fin 7

/-- The 14 four-cycle tiles of `B4`: `0` is `e`, `1` is `f`, and `2 + 3i + {0, 1, 2}` are the
three tiles of gadget `Qᵢ`. -/
def b4Tile (t : Fin 14) (m k : Bool) : B4V :=
  let c : Fin 4 :=
    if t.val = 0 then match m, k with | false, false => 0 | false, true => 1 | true, true => 2 | true, false => 3
    else if t.val = 1 then match m, k with | false, false => 0 | false, true => 1 | true, true => 2 | true, false => 3
    else ⟨(t.val - 2) / 3, by omega⟩
  let r : Fin 7 :=
    if t.val = 0 then 0
    else if t.val = 1 then 1
    else match (t.val - 2) % 3, m, k with
      | 0, false, false => 2 | 0, false, true => 4 | 0, true, true => 3 | 0, true, false => 5
      | 1, false, false => 2 | 1, false, true => 6 | 1, true, true => 3 | 1, true, false => 0
      | _, false, false => 4 | _, false, true => 6 | _, true, true => 5 | _, true, false => 1
  (c, r)

theorem b4_isBoard : IsBoard b4Tile where
  inj {t m k m' k'} := by revert t m k m' k'; decide
  two v := by
    let t1 : B4V → Fin 14 := fun w =>
      match w.2.val with
      | 0 => 0 | 1 => 1 | 2 => ⟨2 + 3 * w.1.val, by have := w.1.isLt; omega⟩
      | 3 => ⟨2 + 3 * w.1.val, by have := w.1.isLt; omega⟩
      | 4 => ⟨2 + 3 * w.1.val, by have := w.1.isLt; omega⟩
      | 5 => ⟨2 + 3 * w.1.val, by have := w.1.isLt; omega⟩
      | _ => ⟨2 + 3 * w.1.val + 1, by have := w.1.isLt; omega⟩
    let t2 : B4V → Fin 14 := fun w =>
      match w.2.val with
      | 0 => ⟨2 + 3 * w.1.val + 1, by have := w.1.isLt; omega⟩
      | 1 => ⟨2 + 3 * w.1.val + 2, by have := w.1.isLt; omega⟩
      | 2 => ⟨2 + 3 * w.1.val + 1, by have := w.1.isLt; omega⟩
      | 3 => ⟨2 + 3 * w.1.val + 1, by have := w.1.isLt; omega⟩
      | 4 => ⟨2 + 3 * w.1.val + 2, by have := w.1.isLt; omega⟩
      | 5 => ⟨2 + 3 * w.1.val + 2, by have := w.1.isLt; omega⟩
      | _ => ⟨2 + 3 * w.1.val + 2, by have := w.1.isLt; omega⟩
    let m1 : B4V → Bool := fun w =>
      match w.2.val with
      | 0 | 1 => w.1 == 2 || w.1 == 3
      | 3 | 5 => true | _ => false
    let k1 : B4V → Bool := fun w =>
      match w.2.val with
      | 0 | 1 => w.1 == 1 || w.1 == 2
      | 3 | 4 | 6 => true | _ => false
    let m2 : B4V → Bool := fun w =>
      match w.2.val with
      | 0 | 1 | 3 | 5 => true | _ => false
    let k2 : B4V → Bool := fun w =>
      match w.2.val with
      | 3 | 5 | 6 => true | _ => false
    exact ⟨t1 v, t2 v, m1 v, k1 v, m2 v, k2 v, by revert v; decide⟩
  once {t u m k i j i' j'} := by revert t u m k i j i' j'; decide
  once' {t u m k i j i' j'} := by revert t u m k i j i' j'; decide

theorem b4_fourGadgets : FourGadgets (gridGraph b4Tile) Prod.fst (fun i => (i, 0)) (fun i => (i, 1)) where
  be _ := rfl
  bf _ := rfl
  ne_ef := by decide
  has_mid i := ⟨(i, 2), rfl, by revert i; decide, by revert i; decide⟩
  adj_inter := by
    intro x y ⟨_, t, v, w, m, k, hx, _, he⟩ hne
    have hkey : ∀ (t : Fin 14) (m k m' k' : Bool),
        (m' = !m ∧ k' = k ∨ m' = m ∧ k' = !k) →
        (b4Tile t m k).1 ≠ (b4Tile t m' k').1 →
        ∃ i : Fin 4,
          (b4Tile t m k = (i, 0) ∧ b4Tile t m' k' = (i + 1, 0)) ∨
          (b4Tile t m' k' = (i, 0) ∧ b4Tile t m k = (i + 1, 0)) ∨
          (b4Tile t m k = (i, 1) ∧ b4Tile t m' k' = (i + 1, 1)) ∨
          (b4Tile t m' k' = (i, 1) ∧ b4Tile t m k = (i + 1, 1)) := by decide
    rcases he with ⟨hy, _⟩ | ⟨hy, _⟩
    · rw [hx, hy] at hne ⊢; exact hkey t m k (!m) k (Or.inl ⟨rfl, rfl⟩) hne
    · rw [hx, hy] at hne ⊢; exact hkey t m k m (!k) (Or.inr ⟨rfl, rfl⟩) hne

/-- Decidable adjacency test on `B4`. -/
private def b4Adj (x y : B4V) : Bool :=
  x != y && (List.finRange 14).any fun t =>
    [false, true].any fun m => [false, true].any fun k =>
      b4Tile t m k == x && (b4Tile t (!m) k == y || b4Tile t m (!k) == y)

private theorem b4Adj_sound {x y : B4V} (h : b4Adj x y = true) : (gridGraph b4Tile).Adj x y := by
  simp only [b4Adj, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hne, t, m, -, k, -, hx, hy | hy⟩ := h
  · exact ⟨hne, t, b4Tile t m (!k), b4Tile t (!m) (!k), m, k, hx.symm, rfl, Or.inl ⟨hy.symm, rfl⟩⟩
  · exact ⟨hne, t, b4Tile t (!m) k, b4Tile t (!m) (!k), m, k, hx.symm, rfl, Or.inr ⟨hy.symm, rfl⟩⟩

/-- The settled Hamiltonian path `r₀₁` on `B4`. -/
def b4R01 : List B4V :=
  [(0, 0), (1, 0), (1, 2), (1, 6), (1, 4), (1, 3), (1, 5), (1, 1),
   (2, 1), (2, 5), (2, 3), (2, 4), (2, 6), (2, 2), (2, 0),
   (3, 0), (3, 2), (3, 6), (3, 4), (3, 3), (3, 5), (3, 1),
   (0, 1), (0, 5), (0, 3), (0, 4), (0, 6), (0, 2)]

/-- The settled Hamiltonian path `r₁₀` on `B4`. -/
def b4R10 : List B4V :=
  [(0, 0), (3, 0), (3, 2), (3, 6), (3, 4), (3, 3), (3, 5), (3, 1),
   (2, 1), (2, 5), (2, 3), (2, 4), (2, 6), (2, 2), (2, 0),
   (1, 0), (1, 2), (1, 6), (1, 4), (1, 3), (1, 5), (1, 1),
   (0, 1), (0, 5), (0, 3), (0, 4), (0, 6), (0, 2)]

private theorem b4R01_step : ∀ j : Fin 27, b4Adj
    (b4R01[j.val]'(by have := j.isLt; simp [b4R01]; omega))
    (b4R01[j.val + 1]'(by have := j.isLt; simp [b4R01]; omega)) = true := by decide

private theorem b4R10_step : ∀ j : Fin 27, b4Adj
    (b4R10[j.val]'(by have := j.isLt; simp [b4R10]; omega))
    (b4R10[j.val + 1]'(by have := j.isLt; simp [b4R10]; omega)) = true := by decide

private theorem b4R01_ham : IsHamPath (gridGraph b4Tile) b4R01 := by
  refine ⟨by decide, fun v => by revert v; decide, ?_⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  exact b4Adj_sound (b4R01_step ⟨i, by simp only [b4R01, List.length_cons, List.length_nil] at hi; omega⟩)

private theorem b4R10_ham : IsHamPath (gridGraph b4Tile) b4R10 := by
  refine ⟨by decide, fun v => by revert v; decide, ?_⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  exact b4Adj_sound (b4R10_step ⟨i, by simp only [b4R10, List.length_cons, List.length_nil] at hi; omega⟩)

/-- **The no-two-note-cut condition on boards of tiles is necessary**: `B4` is a connected finite
board of 14 four-cycle tiles on 28 notes whose Hamiltonian paths are not linked by backbites. -/
theorem not_backbiteLinked_b4 : ¬BackbiteLinked (gridGraph b4Tile) := by
  have hi01 : Inv Prod.fst (fun i => (i, 0)) (fun i => (i, 1)) b4R01 := by
    refine ⟨by decide, Or.inl ⟨fun k => ?_, by decide⟩⟩
    fin_cases k
    · exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨14, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨7, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨21, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hni10 : ¬Inv Prod.fst (fun i => (i, 0)) (fun i => (i, 1)) b4R10 := by
    have hno_pair : ∀ (x y : B4V),
        (∀ j : Fin 27, ¬((b4R10[j.val]'(by have := j.isLt; simp [b4R10]; omega) = x ∧
                          b4R10[j.val + 1]'(by have := j.isLt; simp [b4R10]; omega) = y) ∨
                         (b4R10[j.val]'(by have := j.isLt; simp [b4R10]; omega) = y ∧
                          b4R10[j.val + 1]'(by have := j.isLt; simp [b4R10]; omega) = x))) →
        ¬HasEdge b4R10 x y := fun x y h ⟨i, hi, hp⟩ =>
      h ⟨i, by simp only [b4R10, List.length_cons, List.length_nil] at hi; omega⟩ hp
    have hno : ∀ k : Fin 4, ¬inS b4R10 (fun i => (i, 0)) (fun i => (i, 1)) k := fun k => by
      fin_cases k
      · exact hno_pair (0, 0) (1, 0) (by decide)
      · exact hno_pair (2, 0) (3, 0) (by decide)
      · exact hno_pair (1, 1) (2, 1) (by decide)
      · exact hno_pair (3, 1) (0, 1) (by decide)
    rintro ⟨_, ⟨hS, _⟩ | ⟨s, _, hiff, _⟩ | ⟨s, _, hiff, _⟩⟩
    · exact hno 0 (hS 0)
    · exact hno (s + 2) ((hiff (s + 2)).mpr (by fin_cases s <;> decide))
    · exact hno (s + 2) ((hiff (s + 2)).mpr (by fin_cases s <;> decide))
  exact not_backbiteLinked_of_inv b4_fourGadgets b4R01_ham b4R10_ham hi01 hni10

/-- `B4` is connected (since it has a Hamiltonian path `b4R01`). -/
theorem b4_connected : (gridGraph b4Tile).Connected := by
  have : Nonempty B4V := ⟨(0, 0)⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem (b4R01_ham.2.1 u)
  obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem (b4R01_ham.2.1 v)
  have hwalk : ∀ a b (ha : a < b4R01.length) (hb : b < b4R01.length), a ≤ b →
      (gridGraph b4Tile).Reachable b4R01[a] b4R01[b] := by
    intro a b ha hb hle
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      simp [ha0]
    | succ b ih =>
      by_cases hab : a = b + 1
      · subst hab; exact .refl _
      · exact (ih (by omega) (by omega)).trans
          (SimpleGraph.Adj.reachable (List.isChain_iff_getElem.mp b4R01_ham.2.2 b (by omega)))
  rcases Nat.le_total iu iv with h | h
  · exact hwalk iu iv hiu hiv h
  · exact (hwalk iv iu hiv hiu h).symm

end Backbite.Tiles
