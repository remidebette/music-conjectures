module

public import MusicConjectures.Regions.NoteGrid
public import Mathlib.Basic.IsEmpty.Defs
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Tactic.LinearCombination

/-!
# Checking the levels of the region enumerator fast enough for the kernel

`MusicConjectures.NoteGrid` proves that `level m sa sb dirs (m - 1)` lists the connected
fundamental domains of a note grid, up to translation. On the 12-note clock the kernel cannot run
`level` itself: `level` removes repeats by comparing each new region with every region kept so
far, the levels reach a few thousand regions, and each region is moved to the corner by sorting
lists of integers, which the kernel does slowly.

This module checks a level instead of running it. A region whose cells lie in the square
`[0, 16)²` is the number with bit `16 a + b` set for each cell `(a, b)` (`keyB`). A level is a
search tree of these keys (`KTree`), each with a witness (a parent region and the cell that grows
it). Moving a grown region to the corner is then arithmetic on its key (`newKey`), which the
kernel does on numbers with its own fast arithmetic: `canon_cons_props` proves that the key of
`canon (e :: l)` is `newKey (keyB l) e`, and `eq_of_keyB` that two sorted regions with the same
key are equal. Each key's region is read back once (`decodeB`) and checked (`validB`).

Three checks link the trees of consecutive levels:

* `validAll`: every key reads back to a sorted region in the corner, inside `[0, 15)²`;
* `checkA`: every region grown from a region of level `k` (by `extend`, the step of `level`) has
  its key in the tree of level `k + 1`;
* `checkB`: every region of level `k + 1` grows from the parent named by its witness.

`level_step` turns them into an equality of members: what `level` lists at `k + 1` is exactly
what the tree lists. The trees come from outside (`scripts/gen_level_trees.py`); only the checks
matter, so nothing about the trees (order, balance, witnesses) has to be proved.

For counting up to translation, `canon_eq_of_vadd` shows that two regions already in the corner
(`canon r = r`) that are translates of each other are equal, and `count_of_checks` puts it
together: the number of fundamental domains connected in the chosen touching, up to translation,
is the number of keys of the last tree.

Ours (no source): the encoding, the checks and their proofs. Mathlib's `Nat.bitIndices` gives
back the bits of a sum of distinct powers of two (`Nat.bitIndices_sum_map_two_pow`).
-/

@[expose] public section

namespace MusicConjectures.LevelCheck

open MusicConjectures MusicConjectures.NoteGrid Pointwise

/-! ### Search trees of natural numbers -/

/-- A binary tree of keys, each with a witness, searched as a binary search tree. Nothing here
relies on it being ordered: a search that succeeds always finds a key of the tree
(`mem_keys_of_find`). -/
inductive KTree where
  | leaf
  | node (l : KTree) (k w : ℕ) (r : KTree)

namespace KTree

/-- The keys of a tree, left to right. -/
def keys : KTree → List ℕ
  | leaf => []
  | node l k _ r => l.keys ++ k :: r.keys

/-- Search for `x`, going left when `x` is smaller than the key, right when larger. -/
def find (x : ℕ) : KTree → Bool
  | leaf => false
  | node l k _ r =>
    bif Nat.blt x k then find x l else bif Nat.blt k x then find x r else Nat.beq x k

/-- `f` holds at every key and its witness. -/
def all (f : ℕ → ℕ → Bool) : KTree → Bool
  | leaf => true
  | node l k w r => l.all f && f k w && r.all f

theorem mem_keys_of_find {x : ℕ} : ∀ {t : KTree}, find x t = true → x ∈ t.keys
  | leaf, h => by simp [find] at h
  | node l k _ r, h => by
    simp only [find] at h
    simp only [keys, List.mem_append, List.mem_cons]
    cases hxk : Nat.blt x k
    · rw [hxk, Bool.cond_false] at h
      cases hkx : Nat.blt k x
      · rw [hkx, Bool.cond_false] at h
        exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
      · rw [hkx, Bool.cond_true] at h
        exact Or.inr (Or.inr (mem_keys_of_find h))
    · rw [hxk, Bool.cond_true] at h
      exact Or.inl (mem_keys_of_find h)

theorem of_all {f : ℕ → ℕ → Bool} :
    ∀ {t : KTree}, t.all f = true → ∀ x ∈ t.keys, ∃ w, f x w = true
  | leaf, _ => by simp [keys]
  | node l k w r, h => by
    simp only [all, Bool.and_eq_true] at h
    intro x hx
    simp only [keys, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact of_all h.1.1 x hx
    · exact ⟨w, h.1.2⟩
    · exact of_all h.2 x hx

/-- A check over a tree from checks over its parts (to split a long kernel check). -/
theorem all_node_true {f : ℕ → ℕ → Bool} {l r : KTree} {k w : ℕ} (hl : l.all f = true)
    (hk : f k w = true) (hr : r.all f = true) : (node l k w r).all f = true := by
  simp [all, hl, hk, hr]

theorem all_leaf_true (f : ℕ → ℕ → Bool) : leaf.all f = true := rfl

end KTree

/-! ### Regions moved to the corner -/

instance : Std.Total cellLe := ⟨fun x y => by unfold cellLe; omega⟩

instance : IsTrans Cell cellLe := ⟨fun x y z => by unfold cellLe; omega⟩

theorem cellLe_antisymm {x y : Cell} (h1 : cellLe x y) (h2 : cellLe y x) : x = y := by
  unfold cellLe at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- The step of `mins`. -/
def minStep (d acc : Cell) : Cell := (min d.1 acc.1, min d.2 acc.2)

theorem mins_cons (c : Cell) (t : List Cell) : mins (c :: t) = t.foldr minStep c := rfl

theorem foldr_minStep_add (v : Cell) :
    ∀ (t : List Cell) (c : Cell), (t.map (· + v)).foldr minStep (c + v) = t.foldr minStep c + v
  | [], _ => rfl
  | d :: t, c => by
    rw [List.map_cons, List.foldr_cons, List.foldr_cons, foldr_minStep_add v t c]
    simp only [minStep]
    exact Prod.ext (min_add_add_right _ _ _) (min_add_add_right _ _ _)

theorem mins_map_add (c : Cell) (t : List Cell) (v : Cell) :
    mins ((c :: t).map (· + v)) = mins (c :: t) + v := by
  rw [List.map_cons, mins_cons, mins_cons, foldr_minStep_add]

/-- The coordinates of `mins` are below those of every cell. -/
theorem foldr_minStep_le :
    ∀ (t : List Cell) (c : Cell), ∀ d ∈ c :: t,
      (t.foldr minStep c).1 ≤ d.1 ∧ (t.foldr minStep c).2 ≤ d.2
  | [], c, d, hd => by simp only [List.mem_singleton] at hd; subst hd; simp
  | e :: t, c, d, hd => by
    rw [List.foldr_cons]
    simp only [minStep]
    rcases List.mem_cons.mp hd with rfl | hd
    · have := foldr_minStep_le t d d List.mem_cons_self
      exact ⟨min_le_of_right_le this.1, min_le_of_right_le this.2⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨min_le_left _ _, min_le_left _ _⟩
    · have := foldr_minStep_le t c d (List.mem_cons_of_mem _ hd)
      exact ⟨min_le_of_right_le this.1, min_le_of_right_le this.2⟩

/-- Each coordinate of `mins` is a coordinate of some cell. -/
theorem foldr_minStep_mem :
    ∀ (t : List Cell) (c : Cell), (∃ d ∈ c :: t, (t.foldr minStep c).1 = d.1) ∧
      (∃ d ∈ c :: t, (t.foldr minStep c).2 = d.2)
  | [], c => ⟨⟨c, by simp⟩, ⟨c, by simp⟩⟩
  | e :: t, c => by
    obtain ⟨⟨d1, hd1, h1⟩, ⟨d2, hd2, h2⟩⟩ := foldr_minStep_mem t c
    rw [List.foldr_cons]
    simp only [minStep]
    have sub : ∀ d ∈ c :: t, d ∈ c :: e :: t := fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)
    refine ⟨?_, ?_⟩
    · rcases min_choice e.1 (t.foldr minStep c).1 with h | h <;> rw [h]
      · exact ⟨e, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · exact ⟨d1, sub d1 hd1, h1⟩
    · rcases min_choice e.2 (t.foldr minStep c).2 with h | h <;> rw [h]
      · exact ⟨e, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · exact ⟨d2, sub d2 hd2, h2⟩

theorem mins_le {l : List Cell} {d : Cell} (hd : d ∈ l) : (mins l).1 ≤ d.1 ∧ (mins l).2 ≤ d.2 := by
  cases l with
  | nil => simp at hd
  | cons c t => rw [mins_cons]; exact foldr_minStep_le t c d hd

theorem mins_mem {l : List Cell} (hl : l ≠ []) :
    (∃ d ∈ l, (mins l).1 = d.1) ∧ (∃ d ∈ l, (mins l).2 = d.2) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons c t => rw [mins_cons]; exact foldr_minStep_mem t c

/-- `mins` depends only on the cells of the list. -/
theorem mins_congr {l l' : List Cell} (h : ∀ c, c ∈ l ↔ c ∈ l') : mins l = mins l' := by
  cases l with
  | nil =>
    cases l' with
    | nil => rfl
    | cons c' t' => exact absurd ((h c').mpr List.mem_cons_self) (by simp)
  | cons c t =>
    cases l' with
    | nil => exact absurd ((h c).mp List.mem_cons_self) (by simp)
    | cons c' t' =>
      obtain ⟨⟨d1, hd1, h1⟩, ⟨d2, hd2, h2⟩⟩ := mins_mem (l := c :: t) (by simp)
      obtain ⟨⟨d1', hd1', h1'⟩, ⟨d2', hd2', h2'⟩⟩ := mins_mem (l := c' :: t') (by simp)
      have a1 := mins_le ((h d1).mp hd1)
      have a2 := mins_le ((h d2).mp hd2)
      have b1 := mins_le ((h d1').mpr hd1')
      have b2 := mins_le ((h d2').mpr hd2')
      exact Prod.ext (by omega) (by omega)

/-- Adding a cell in front of a nonempty list: `mins` takes the least of the two. -/
theorem mins_cons_of_ne {l : List Cell} (hl : l ≠ []) (e : Cell) :
    mins (e :: l) = (min e.1 (mins l).1, min e.2 (mins l).2) := by
  obtain ⟨⟨d1, hd1, h1⟩, ⟨d2, hd2, h2⟩⟩ := mins_mem hl
  obtain ⟨⟨x1, hx1, g1⟩, ⟨x2, hx2, g2⟩⟩ := mins_mem (l := e :: l) (by simp)
  have he := mins_le (l := e :: l) List.mem_cons_self
  have hd1' := mins_le (l := e :: l) (List.mem_cons_of_mem _ hd1)
  have hd2' := mins_le (l := e :: l) (List.mem_cons_of_mem _ hd2)
  have k1 : (mins l).1 ≤ x1.1 ∨ x1 = e := by
    rcases List.mem_cons.mp hx1 with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (mins_le h).1
  have k2 : (mins l).2 ≤ x2.2 ∨ x2 = e := by
    rcases List.mem_cons.mp hx2 with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (mins_le h).2
  refine Prod.ext ?_ ?_
  · rcases k1 with k1 | rfl <;> simp only <;> omega
  · rcases k2 with k2 | rfl <;> simp only <;> omega

/-- `canon` depends only on the cells of the list, when it has no repeats. -/
theorem canon_congr {l l' : List Cell} (hl : l.Nodup) (hl' : l'.Nodup)
    (h : ∀ c, c ∈ l ↔ c ∈ l') : canon l = canon l' := by
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup hl hl').mpr h
  unfold canon
  rw [mins_congr h]
  refine List.Perm.eq_of_pairwise (le := cellLe) (fun a b _ _ h1 h2 => cellLe_antisymm h1 h2)
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _) ?_
  exact ((List.perm_insertionSort cellLe _).trans (hp.map _)).trans
    (List.perm_insertionSort cellLe _).symm

theorem canon_map_add (l : List Cell) (v : Cell) : canon (l.map (· + v)) = canon l := by
  cases l with
  | nil => rfl
  | cons c t =>
    unfold canon
    rw [mins_map_add, List.map_map]
    congr 2
    funext c
    simp only [Function.comp_apply]
    abel

/-- **Two regions in the corner that are translates of each other are equal.** -/
theorem canon_eq_of_vadd {x y : List Cell} (hx : canon x = x) (hy : canon y = y)
    (hxn : x.Nodup) (hyn : y.Nodup) {w : Fin 2 → ℤ} (h : toSet x = w +ᵥ toSet y) : x = y := by
  have hw : toV (w 0, w 1) = w := toV_surjective w
  rw [← hw, ← toSet_map_add] at h
  have hmem : ∀ c, c ∈ x ↔ c ∈ y.map (· + (w 0, w 1)) := fun c => by
    rw [← toV_mem_toSet, h, toV_mem_toSet]
  have hn : (y.map (· + (w 0, w 1))).Nodup := hyn.map (add_left_injective _)
  rw [← hx, ← hy, canon_congr hxn hn hmem, canon_map_add]

/-- A sorted list in the corner is its own `canon`. -/
theorem canon_eq_self {l : List Cell} (hs : l.Pairwise cellLe) (hm : mins l = (0, 0)) :
    canon l = l := by
  unfold canon
  rw [hm]
  have : l.map (· - ((0, 0) : Cell)) = l := by
    conv_rhs => rw [← List.map_id l]
    congr 1
    funext c
    exact sub_zero c
  rw [this]
  exact hs.insertionSort_eq

/-! ### Regions as numbers: one bit per cell -/

/-- The bit of a cell `(a, b)` of `[0, 16)²`. -/
def pos (c : Cell) : ℕ := 16 * c.1.toNat + c.2.toNat

/-- A region as a number: the sum of the bits of its cells. -/
def keyB (l : List Cell) : ℕ := (l.map fun c => 2 ^ pos c).sum

/-- The cells `(a, j)`, `(a, j + 1)`, … of the set bits of the row `r` (at most `fuel`). -/
def decodeRow (a : ℕ) : ℕ → ℕ → ℕ → List Cell
  | 0, _, _ => []
  | fuel + 1, j, r =>
    bif Nat.beq r 0 then [] else
      bif Nat.beq (r % 2) 1 then ((a : ℤ), (j : ℤ)) :: decodeRow a fuel (j + 1) (r / 2)
      else decodeRow a fuel (j + 1) (r / 2)

/-- The cells of the set bits of `k`, row `a` first (at most `fuel` rows). -/
def decodeRows : ℕ → ℕ → ℕ → List Cell
  | 0, _, _ => []
  | fuel + 1, a, k =>
    bif Nat.beq k 0 then [] else decodeRow a 16 0 (k % 65536) ++ decodeRows fuel (a + 1) (k / 65536)

/-- The region of a key, its cells sorted. Not proved: `validB` checks what is used. -/
def decodeB (k : ℕ) : List Cell := decodeRows 16 0 k

/-- Strict lexicographic order on cells. -/
def cellLt (x y : Cell) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

instance : DecidableRel cellLt := fun _ _ => by unfold cellLt; infer_instance

/-- Each cell is before the next one. -/
def chainB : List Cell → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => decide (cellLt x y) && chainB (y :: t)

theorem pairwise_of_chainB : ∀ {l : List Cell}, chainB l = true → l.Pairwise cellLt
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: t, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_chainB h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · have := List.rel_of_pairwise_cons ih hz
      unfold cellLt at h this ⊢
      omega

/-- The cells lie in `[0, 15)²`. -/
def rangeB (l : List Cell) : Bool :=
  l.all fun c => decide (0 ≤ c.1 ∧ c.1 ≤ 14 ∧ 0 ≤ c.2 ∧ c.2 ≤ 14)

/-- The key reads back to a nonempty region in the corner, sorted, inside `[0, 15)²`, with this
key. -/
def validB (k : ℕ) : Bool :=
  !(decodeB k).isEmpty && chainB (decodeB k) && rangeB (decodeB k) &&
    decide (mins (decodeB k) = (0, 0)) && Nat.beq (keyB (decodeB k)) k

/-- A region that `validB` accepts. -/
structure Valid (l : List Cell) : Prop where
  ne : l ≠ []
  sorted : l.Pairwise cellLe
  nodup : l.Nodup
  range : ∀ c ∈ l, 0 ≤ c.1 ∧ c.1 ≤ 14 ∧ 0 ≤ c.2 ∧ c.2 ≤ 14
  corner : mins l = (0, 0)

theorem valid_of_validB {k : ℕ} (h : validB k = true) :
    Valid (decodeB k) ∧ keyB (decodeB k) = k := by
  simp only [validB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, Nat.beq_eq, rangeB, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hne, hch⟩, hr⟩, hm⟩, hk⟩ := h
  have hp := pairwise_of_chainB hch
  refine ⟨⟨hne, hp.imp fun h => ?_, hp.imp fun h e => ?_, hr, hm⟩, hk⟩
  · unfold cellLt at h; unfold cellLe; omega
  · subst e; unfold cellLt at h; omega

theorem Valid.canon_eq {l : List Cell} (h : Valid l) : canon l = l :=
  canon_eq_self h.sorted h.corner

theorem Valid.range16 {l : List Cell} (h : Valid l) :
    ∀ c ∈ l, 0 ≤ c.1 ∧ c.1 < 16 ∧ 0 ≤ c.2 ∧ c.2 < 16 := fun c hc => by
  have := h.range c hc; omega

/-! ### The key of a grown region -/

theorem keyB_perm {l l' : List Cell} (h : l.Perm l') : keyB l = keyB l' :=
  (h.map _).sum_eq

theorem keyB_cons (c : Cell) (l : List Cell) : keyB (c :: l) = 2 ^ pos c + keyB l := by
  simp [keyB]

/-- The key of `l` grown by `e` and moved to the corner, computed from the key of `l`. -/
def newKey (k : ℕ) (e : Cell) : ℕ :=
  k * 2 ^ pos (-min e.1 0, -min e.2 0) + 2 ^ pos (e.1 - min e.1 0, e.2 - min e.2 0)

theorem pos_sub {c s : Cell} (hc1 : 0 ≤ c.1) (hc2 : 0 ≤ c.2) (hs1 : s.1 ≤ 0) (hs2 : s.2 ≤ 0) :
    pos (c - s) = pos c + pos (-s.1, -s.2) := by
  simp only [pos, Prod.fst_sub, Prod.snd_sub]
  omega

theorem keyB_map_sub {l : List Cell} {s : Cell} (hl : ∀ c ∈ l, 0 ≤ c.1 ∧ 0 ≤ c.2)
    (hs1 : s.1 ≤ 0) (hs2 : s.2 ≤ 0) :
    keyB (l.map (· - s)) = keyB l * 2 ^ pos (-s.1, -s.2) := by
  induction l with
  | nil => simp [keyB]
  | cons c t ih =>
    rw [List.map_cons, keyB_cons, keyB_cons,
      ih fun d hd => hl d (List.mem_cons_of_mem _ hd),
      pos_sub (hl c List.mem_cons_self).1 (hl c List.mem_cons_self).2 hs1 hs2, pow_add]
    ring

/-- **The key of a grown region.** For a valid region `l` and a cell `e` not in it, at most one
step outside `[0, 15)²`, the region `canon (e :: l)` has the key `newKey (keyB l) e`, is sorted,
has no repeats, and lies in `[0, 16)²`. -/
theorem canon_cons_props {l : List Cell} (hl : Valid l) {e : Cell} (he : e ∉ l)
    (he1 : -1 ≤ e.1) (he2 : -1 ≤ e.2) (he1' : e.1 ≤ 15) (he2' : e.2 ≤ 15) :
    keyB (canon (e :: l)) = newKey (keyB l) e ∧ (canon (e :: l)).Pairwise cellLe ∧
      (canon (e :: l)).Nodup ∧
      ∀ c ∈ canon (e :: l), 0 ≤ c.1 ∧ c.1 < 16 ∧ 0 ≤ c.2 ∧ c.2 < 16 := by
  have hm : mins (e :: l) = (min e.1 0, min e.2 0) := by
    rw [mins_cons_of_ne hl.ne, hl.corner]
  have hperm : (canon (e :: l)).Perm ((e :: l).map (· - mins (e :: l))) :=
    List.perm_insertionSort cellLe _
  refine ⟨?_, List.pairwise_insertionSort _ _, ?_, ?_⟩
  · rw [keyB_perm hperm, List.map_cons, keyB_cons, hm,
      keyB_map_sub (fun c hc => ⟨(hl.range c hc).1, (hl.range c hc).2.2.1⟩)
        (min_le_right _ _) (min_le_right _ _), newKey,
      show e - (min e.1 0, min e.2 0) = (e.1 - min e.1 0, e.2 - min e.2 0) from rfl]
    ring
  · exact hperm.nodup_iff.mpr ((List.nodup_cons.mpr ⟨he, hl.nodup⟩).map sub_left_injective)
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hperm.subset hc)
    rw [hm]
    have h1 : (x - (min e.1 0, min e.2 0)).1 = x.1 - min e.1 0 := rfl
    have h2 : (x - (min e.1 0, min e.2 0)).2 = x.2 - min e.2 0 := rfl
    rw [h1, h2]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := hl.range x hx
      omega

/-! ### Equal keys, equal regions -/

theorem pos_inj {c d : Cell} (hc : 0 ≤ c.1 ∧ c.1 < 16 ∧ 0 ≤ c.2 ∧ c.2 < 16)
    (hd : 0 ≤ d.1 ∧ d.1 < 16 ∧ 0 ≤ d.2 ∧ d.2 < 16) (h : pos c = pos d) : c = d := by
  simp only [pos] at h
  exact Prod.ext (by omega) (by omega)

/-- The bits of a sum of distinct powers of two. -/
theorem mem_bitIndices_sum {Q : List ℕ} (hQ : Q.Nodup) (p : ℕ) :
    p ∈ (Q.map (2 ^ ·)).sum.bitIndices ↔ p ∈ Q := by
  have hperm := List.perm_insertionSort (· ≤ ·) Q
  have hs : (Q.insertionSort (· ≤ ·)).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    exact ((List.pairwise_insertionSort (· ≤ ·) Q).and (hperm.nodup_iff.mpr hQ)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  rw [← (hperm.map _).sum_eq, Nat.bitIndices_sum_map_two_pow hs]
  exact hperm.mem_iff

/-- **Equal keys, equal regions**, for sorted regions without repeats in `[0, 16)²`. -/
theorem eq_of_keyB {x y : List Cell} (hxs : x.Pairwise cellLe) (hys : y.Pairwise cellLe)
    (hxn : x.Nodup) (hyn : y.Nodup)
    (hxr : ∀ c ∈ x, 0 ≤ c.1 ∧ c.1 < 16 ∧ 0 ≤ c.2 ∧ c.2 < 16)
    (hyr : ∀ c ∈ y, 0 ≤ c.1 ∧ c.1 < 16 ∧ 0 ≤ c.2 ∧ c.2 < 16) (h : keyB x = keyB y) : x = y := by
  have key : ∀ l : List Cell, keyB l = ((l.map pos).map (2 ^ ·)).sum := fun l => by
    rw [keyB, List.map_map]; rfl
  have hQx : (x.map pos).Nodup := hxn.map_on fun a ha b hb => pos_inj (hxr a ha) (hxr b hb)
  have hQy : (y.map pos).Nodup := hyn.map_on fun a ha b hb => pos_inj (hyr a ha) (hyr b hb)
  have hpos : ∀ p, p ∈ x.map pos ↔ p ∈ y.map pos := fun p => by
    rw [← mem_bitIndices_sum hQx, ← mem_bitIndices_sum hQy, ← key, ← key, h]
  have hmem : ∀ c, c ∈ x ↔ c ∈ y := by
    intro c
    constructor
    · intro hc
      obtain ⟨d, hd, hdc⟩ := List.mem_map.mp ((hpos (pos c)).mp (List.mem_map_of_mem hc))
      rwa [← pos_inj (hyr d hd) (hxr c hc) hdc]
    · intro hc
      obtain ⟨d, hd, hdc⟩ := List.mem_map.mp ((hpos (pos c)).mpr (List.mem_map_of_mem hc))
      rwa [← pos_inj (hxr d hd) (hyr c hc) hdc]
  exact List.Perm.eq_of_pairwise (le := cellLe) (fun a b _ _ h1 h2 => cellLe_antisymm h1 h2)
    hxs hys ((List.perm_ext_iff_of_nodup hxn hyn).mpr hmem)

/-! ### The checks -/

/-- The regions of a tree. -/
def regions (t : KTree) : List (List Cell) := t.keys.map decodeB

/-- Every key of the tree is valid. -/
def validAll (t : KTree) : Bool := t.all fun k _ => validB k

/-- The steps go at most one cell each way. -/
def dirsOK (dirs : List Cell) : Bool :=
  dirs.all fun v => decide (-1 ≤ v.1 ∧ v.1 ≤ 1 ∧ -1 ≤ v.2 ∧ v.2 ≤ 1)

theorem mem_regions_of_find {t : KTree} (ht : validAll t = true) {x : List Cell} {k : ℕ}
    (hf : t.find k = true) (hx : keyB x = k) (hxs : x.Pairwise cellLe) (hxn : x.Nodup)
    (hxr : ∀ c ∈ x, 0 ≤ c.1 ∧ c.1 < 16 ∧ 0 ≤ c.2 ∧ c.2 < 16) : x ∈ regions t := by
  have hk := KTree.mem_keys_of_find hf
  obtain ⟨w, hw⟩ := KTree.of_all ht k hk
  obtain ⟨hv, hkey⟩ := valid_of_validB hw
  have : x = decodeB k :=
    eq_of_keyB hxs hv.sorted hxn hv.nodup hxr hv.range16 (by rw [hx, hkey])
  rw [this]
  exact List.mem_map_of_mem hk

section Checks

variable (m : ℕ) (sa sb : ℤ) (dirs : List Cell)

/-- Every region grown from the region of key `k` has its key in `tB`. -/
def growsB (tB : KTree) (k _w : ℕ) : Bool :=
  (decodeB k).all fun c => dirs.all fun v =>
    decide (noteZ m sa sb (c + v) ∈ (decodeB k).map (noteZ m sa sb)) ||
      tB.find (newKey k (c + v))

/-- Every region grown from a region of `tA` is in `tB`. -/
def checkA (tA tB : KTree) : Bool := tA.all (growsB m sa sb dirs tB)

/-- The cell named by a witness: its low ten bits, each coordinate shifted by one. -/
def wCell (w : ℕ) : Cell := (((w % 1024 / 32 : ℕ) : ℤ) - 1, ((w % 32 : ℕ) : ℤ) - 1)

/-- The witness `w` names a region of `tA` (key `w / 1024`) and a cell (`wCell w`) from which
the region of key `k` grows. -/
def parentOK (tA : KTree) (k w : ℕ) : Bool :=
  tA.find (w / 1024) &&
    decide (noteZ m sa sb (wCell w) ∉ (decodeB (w / 1024)).map (noteZ m sa sb)) &&
    (decodeB (w / 1024)).any (fun c => dirs.any fun v => decide (c + v = wCell w)) &&
    Nat.beq (newKey (w / 1024) (wCell w)) k

/-- Every region of `tB` grows from a region of `tA`. -/
def checkB (tA tB : KTree) : Bool := tB.all (parentOK m sa sb dirs tA)

variable {m sa sb dirs}

theorem bounds_of_dirsOK (hd : dirsOK dirs = true) {v : Cell} (hv : v ∈ dirs) :
    -1 ≤ v.1 ∧ v.1 ≤ 1 ∧ -1 ≤ v.2 ∧ v.2 ≤ 1 := by
  have := List.all_eq_true.mp hd v hv
  simpa using this

/-- Growing a valid region by one step gives a region whose key is `newKey`. -/
theorem grown_props {l : List Cell} (hl : Valid l) (hd : dirsOK dirs = true) {c v : Cell}
    (hc : c ∈ l) (hv : v ∈ dirs) (hn : noteZ m sa sb (c + v) ∉ l.map (noteZ m sa sb)) :
    keyB (canon ((c + v) :: l)) = newKey (keyB l) (c + v) ∧
      (canon ((c + v) :: l)).Pairwise cellLe ∧ (canon ((c + v) :: l)).Nodup ∧
      ∀ x ∈ canon ((c + v) :: l), 0 ≤ x.1 ∧ x.1 < 16 ∧ 0 ≤ x.2 ∧ x.2 < 16 := by
  have hb := bounds_of_dirsOK hd hv
  have hr := hl.range c hc
  have he : c + v ∉ l := fun h => hn (List.mem_map_of_mem h)
  exact canon_cons_props hl he (by simp only [Prod.fst_add]; omega)
    (by simp only [Prod.snd_add]; omega) (by simp only [Prod.fst_add]; omega)
    (by simp only [Prod.snd_add]; omega)

theorem mem_of_checkA {tA tB : KTree} (hd : dirsOK dirs = true) (hvA : validAll tA = true)
    (hvB : validAll tB = true) (h : checkA m sa sb dirs tA tB = true) {l x : List Cell}
    (hl : l ∈ regions tA) (hx : x ∈ extend m sa sb dirs l) : x ∈ regions tB := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  obtain ⟨w, hw⟩ := KTree.of_all h k hk
  obtain ⟨w', hw'⟩ := KTree.of_all hvA k hk
  obtain ⟨hv, hkey⟩ := valid_of_validB hw'
  obtain ⟨c, hc, v, hvd, hn, rfl⟩ := mem_extend.mp hx
  have := List.all_eq_true.mp (List.all_eq_true.mp hw c hc) v hvd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  obtain ⟨hk1, hk2, hk3, hk4⟩ := grown_props hv hd hc hvd hn
  rcases this with h1 | h1
  · exact absurd h1 hn
  · rw [← hkey] at h1
    exact mem_regions_of_find hvB h1 hk1 hk2 hk3 hk4

theorem exists_of_checkB {tA tB : KTree} (hd : dirsOK dirs = true) (hvA : validAll tA = true)
    (hvB : validAll tB = true) (h : checkB m sa sb dirs tA tB = true) {y : List Cell}
    (hy : y ∈ regions tB) : ∃ z ∈ regions tA, y ∈ extend m sa sb dirs z := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  obtain ⟨w, hw⟩ := KTree.of_all h k hk
  obtain ⟨w', hw'⟩ := KTree.of_all hvB k hk
  obtain ⟨hvy, hkeyy⟩ := valid_of_validB hw'
  simp only [parentOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Nat.beq_eq] at hw
  obtain ⟨⟨⟨hf, hn⟩, c, hc, v, hvd, he⟩, hnew⟩ := hw
  have hz := KTree.mem_keys_of_find hf
  obtain ⟨w'', hw''⟩ := KTree.of_all hvA _ hz
  obtain ⟨hvz, hkeyz⟩ := valid_of_validB hw''
  rw [← he] at hn hnew
  obtain ⟨hk1, hk2, hk3, hk4⟩ := grown_props hvz hd hc hvd hn
  refine ⟨_, List.mem_map_of_mem hz, ?_⟩
  have : canon ((c + v) :: decodeB (w / 1024)) = decodeB k :=
    eq_of_keyB hk2 hvy.sorted hk3 hvy.nodup hk4 hvy.range16 (by rw [hk1, hkeyz, hnew, hkeyy])
  rw [← this]
  exact mem_extend.mpr ⟨c, hc, v, hvd, hn, rfl⟩

/-- **One level checked.** If the tree `tA` lists exactly the regions of `level k`, and the
checks pass, the tree `tB` lists exactly the regions of `level (k + 1)`. -/
theorem level_step {k : ℕ} {tA tB : KTree}
    (hk : ∀ x, x ∈ level m sa sb dirs k ↔ x ∈ regions tA) (hd : dirsOK dirs = true)
    (hvA : validAll tA = true) (hvB : validAll tB = true)
    (hA : checkA m sa sb dirs tA tB = true) (hB : checkB m sa sb dirs tA tB = true) :
    ∀ x, x ∈ level m sa sb dirs (k + 1) ↔ x ∈ regions tB := by
  intro x
  rw [mem_level_succ]
  constructor
  · rintro ⟨l, hl, hx⟩
    exact mem_of_checkA hd hvA hvB hA ((hk l).mp hl) hx
  · intro hx
    obtain ⟨z, hz, hxz⟩ := exists_of_checkB hd hvA hvB hB hx
    exact ⟨z, (hk z).mpr hz, hxz⟩

/-- The first level: one cell. -/
theorem level_zero {t : KTree} (h : regions t = [[(0, 0)]]) :
    ∀ x, x ∈ level m sa sb dirs 0 ↔ x ∈ regions t := by
  intro x; rw [h]; rfl

end Checks

/-! ### Keys increasing -/

/-- The keys are increasing and above `b`. -/
def increasing : ℕ → List ℕ → Bool
  | _, [] => true
  | b, x :: xs => Nat.blt b x && increasing x xs

theorem nodup_of_increasing : ∀ {b : ℕ} {l : List ℕ}, increasing b l = true →
    (∀ x ∈ l, b < x) ∧ l.Nodup
  | _, [], _ => by simp
  | b, x :: xs, h => by
    simp only [increasing, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := nodup_of_increasing h.2
    refine ⟨fun y hy => ?_, List.nodup_cons.mpr ⟨fun hx => by simpa using h1 x hx, h2⟩⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact h.1.trans (h1 y hy)

theorem regions_of_final {t : KTree} (hv : validAll t = true)
    (hinc : increasing 0 t.keys = true) :
    (regions t).Nodup ∧ ∀ y ∈ regions t, canon y = y ∧ y.Nodup := by
  have hk : ∀ k ∈ t.keys, Valid (decodeB k) ∧ keyB (decodeB k) = k := fun k hk => by
    obtain ⟨w, hw⟩ := KTree.of_all hv k hk
    exact valid_of_validB hw
  refine ⟨(nodup_of_increasing hinc).2.map_on fun a ha b hb hab => ?_, ?_⟩
  · rw [← (hk a ha).2, ← (hk b hb).2, hab]
  · intro y hy
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hy
    exact ⟨(hk k hk').1.canon_eq, (hk k hk').1.nodup⟩

/-! ### The count -/

/-- Every note is reached when some combination of the two steps is one. -/
theorem noteHom_surjective_of {m : ℕ} {sa sb p q : ℤ} (h : sa * p + sb * q = 1) :
    Function.Surjective (noteHom m sa sb) := by
  intro z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨toV (p * n, q * n), ?_⟩
  simp only [noteHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toV_apply_zero, toV_apply_one]
  congr 1
  linear_combination n * h


/-- **The count up to translation from checked levels.** For a touching `G` invariant under
translation with steps `dirs`: if the tree `t` lists exactly the regions of the last level of the
enumerator, its keys are valid and increasing, then up to translation there are exactly as many
fundamental domains connected in `G` as `t` has keys. -/
theorem count_of_checks {G : SimpleGraph (Fin 2 → ℤ)} {dirs : List Cell}
    (hadj : AdjDirs G dirs) (hG : TransInv G) {m : ℕ} [NeZero m]
    {sa sb : ℤ} (hsurj : Function.Surjective (noteHom m sa sb)) {t : KTree}
    (hlev : ∀ x, x ∈ level m sa sb dirs (m - 1) ↔ x ∈ regions t)
    (hv : validAll t = true) (hinc : increasing 0 t.keys = true) :
    ∃ F : Finset (Finset (Fin 2 → ℤ)), F.card = t.keys.length ∧
      (∀ E ∈ F, IsDomainOf G m sa sb E) ∧
      ∀ D, IsDomainOf G m sa sb D → ∃! E, E ∈ F ∧ ∃ a : Fin 2 → ℤ, D = a +ᵥ E := by
  obtain ⟨hnd, hcan⟩ := regions_of_final hv hinc
  have hdom : ∀ l ∈ regions t, IsDomainOf G m sa sb (toSet l) := fun l hl =>
    (isDomain_iff_level_of hadj hG hsurj _).mpr ⟨l, (hlev l).mpr hl, 0, (zero_vadd _ _).symm⟩
  have hinj : ∀ a ∈ regions t, ∀ b ∈ regions t, toSet a = toSet b → a = b :=
    fun a ha b hb hab => canon_eq_of_vadd (hcan a ha).1 (hcan b hb).1 (hcan a ha).2
      (hcan b hb).2 (w := 0) (by rw [zero_vadd]; exact hab)
  have hnodup : ((regions t).map toSet).Nodup := hnd.map_on hinj
  refine ⟨((regions t).map toSet).toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup, List.length_map, regions, List.length_map]
  · intro E hE
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    exact hdom l hl
  · intro D hD
    obtain ⟨l, hl, a, hDl⟩ := (isDomain_iff_level_of hadj hG hsurj D).mp hD
    have hl' := (hlev l).mp hl
    refine ⟨toSet l, ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hl'), a, hDl⟩, ?_⟩
    rintro E ⟨hE, a', hDE⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    rw [canon_eq_of_vadd (hcan s hs).1 (hcan l hl').1 (hcan s hs).2 (hcan l hl').2
      (w := -a' + a) (by rw [eq_neg_vadd_iff.mpr hDE.symm, hDl, vadd_vadd])]

end MusicConjectures.LevelCheck
