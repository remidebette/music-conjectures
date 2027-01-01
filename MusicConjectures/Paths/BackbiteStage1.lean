module

public import MusicConjectures.Paths.Backbite

/-!
# Stage 1 reduction lemmas for a graph partitioned into 4-cycle tiles

Let `G` be a simple graph whose vertex set is partitioned into vertex-disjoint 4-cycles (tiles),
forming a spanning subgraph `H ≤ G` (`TileCover G H`), with remaining edges `F = E(G) \ E(H)`.
For a Hamiltonian path `l`, let `hDeg H l v` be the number of `H`-edges of `l` incident to `v`
(at most `2`), and let the potential be

  `phi H l = ∑ v ∈ l, |1 - hDeg H l v|`.

A path has `phi H l = 0` exactly when every vertex has `hDeg H l v = 1`, i.e., `l` uses two
opposite edges of every 4-cycle tile (`T`-settled).

This file formalizes the four Stage 1 results from `notes/problems/arxiv-2610.05068.md`:
1. **`f_end_drop` (`F`-end lemma):** if `l` has an endpoint with `hDeg = 0`, a single backbite
   lowers `phi` by `2`.
2. **`hh_neighbour_drop` (`HH`-neighbour lemma):** if `l = v₀ … v_{n-1}` has `hDeg v₀ = 1` and
   `v₀` has an `F`-neighbour `w ≠ v_{n-1}` with `hDeg w = 2`, at most two backbites lower `phi`
   by `2` without ever exceeding `phi l`.
3. **`f_closed_drop` (`F`-closed lemma):** if `l` has `phi l > 0` and its two endpoints are joined
   by an `F`-edge, backbites staying at `phi ≤ phi l + 2` lower `phi` by `2`.
4. **`cubic_to_settled` (cubic `M ⊔ (⨆ T_j)` theorem):** if `F` is a perfect matching (every
   vertex has degree `3` in `G`), every Hamiltonian path reaches a `T`-settled closed row
   (`phi = 0`, endpoints joined by an `F`-edge) staying at `phi ≤ phi l + 2`.

All results are proved for arbitrary `TileCover G H` (no geometric or Cayley structure required).
The question is A. Kazazi's, arXiv:2610.05068; the proofs follow `notes/problems/arxiv-2610.05068.md`.
-/

@[expose] public section

namespace Backbite.Stage1

open List SimpleGraph Classical

variable {V : Type*}

/-! ### Part 1: 4-cycle tile covers -/

/-- `H ≤ G` partitions `V` into vertex-disjoint 4-cycles (tiles): every vertex `v` lies in a
4-cycle `v – w₁ – x – w₂ – v` of `H` with no other `H`-edges incident to any of its four vertices. -/
structure TileCover (G H : SimpleGraph V) : Prop where
  le : H ≤ G
  tile (v : V) : ∃ w₁ x w₂,
    w₁ ≠ w₂ ∧ v ≠ x ∧ v ≠ w₁ ∧ v ≠ w₂ ∧ x ≠ w₁ ∧ x ≠ w₂ ∧
    (∀ z, H.Adj v z ↔ z = w₁ ∨ z = w₂) ∧
    (∀ z, H.Adj w₁ z ↔ z = v ∨ z = x) ∧
    (∀ z, H.Adj w₂ z ↔ z = v ∨ z = x) ∧
    (∀ z, H.Adj x z ↔ z = w₁ ∨ z = w₂)

/-- `H`-degree of `v` in the path `l`: number of consecutive edges `{l[i], l[i+1]}` that lie in
`H` and contain `v`. -/
noncomputable def hDeg (H : SimpleGraph V) (l : List V) (v : V) : ℕ :=
  (l.zip l.tail).countP (fun e => decide ((e.1 = v ∨ e.2 = v) ∧ H.Adj e.1 e.2))

/-- Deviation `|1 - d|` for `d ∈ {0, 1, 2}` (written in `ℕ` as `if d = 1 then 0 else 1`). -/
def dev (d : ℕ) : ℕ := if d = 1 then 0 else 1

/-- Potential `phi H l = ∑ v ∈ l, |1 - hDeg H l v|` counting vertices with `hDeg ≠ 1`. -/
noncomputable def phi (H : SimpleGraph V) (l : List V) : ℕ :=
  l.countP (fun v => decide (hDeg H l v ≠ 1))

/-- Reachable by moves of `G` while keeping `phi H ≤ B`. -/
def LinkedBounded (G H : SimpleGraph V) (B : ℕ) : List V → List V → Prop :=
  Relation.ReflTransGen (fun l l' => Move G l l' ∧ phi H l' ≤ B)

theorem LinkedBounded.refl {G H : SimpleGraph V} {B : ℕ} (l : List V) :
    LinkedBounded G H B l l := Relation.ReflTransGen.refl

theorem LinkedBounded.trans {G H : SimpleGraph V} {B : ℕ} {a b c : List V}
    (h1 : LinkedBounded G H B a b) (h2 : LinkedBounded G H B b c) :
    LinkedBounded G H B a c := Relation.ReflTransGen.trans h1 h2

theorem LinkedBounded.step {G H : SimpleGraph V} {B : ℕ} {l l' : List V}
    (hm : Move G l l') (hb : phi H l' ≤ B) : LinkedBounded G H B l l' :=
  Relation.ReflTransGen.single ⟨hm, hb⟩

theorem LinkedBounded.mono {G H : SimpleGraph V} {B B' : ℕ} (hBB : B ≤ B') {l l' : List V}
    (h : LinkedBounded G H B l l') : LinkedBounded G H B' l l' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨hm, hb⟩ => ⟨hm, hb.trans hBB⟩) _ _ h

theorem LinkedBounded.toLinked {G H : SimpleGraph V} {B : ℕ} {l l' : List V}
    (h : LinkedBounded G H B l l') : Linked G l l' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨hm, _⟩ => hm) _ _ h

theorem LinkedBounded.isHamPath {G H : SimpleGraph V} {B : ℕ} {l l' : List V}
    (h : LinkedBounded G H B l l') (hl : IsHamPath G l) : IsHamPath G l' :=
  h.toLinked.isHamPath hl

/-! ### Part 2: Basic properties of `hDeg` and `phi` -/

/-- Indicator of whether the edge `{a, b}` is an `H`-edge incident to `v`. -/
noncomputable def incH (H : SimpleGraph V) (a b v : V) : ℕ :=
  if (a = v ∨ b = v) ∧ H.Adj a b then 1 else 0

private theorem incH_comm (H : SimpleGraph V) (a b v : V) : incH H a b v = incH H b a v := by
  unfold incH
  have : ((a = v ∨ b = v) ∧ H.Adj a b) ↔ ((b = v ∨ a = v) ∧ H.Adj b a) :=
    ⟨fun ⟨ho, ha⟩ => ⟨ho.symm, ha.symm⟩, fun ⟨ho, ha⟩ => ⟨ho.symm, ha.symm⟩⟩
  simp [this]

/-- Indicator of whether edge index `i` of `l` is an `H`-edge incident to `v`. -/
private noncomputable def edgeInc (H : SimpleGraph V) (l : List V) (v : V) (i : ℕ) : ℕ :=
  if h : i + 1 < l.length then incH H (l[i]'(by omega)) (l[i + 1]'h) v else 0

/-- An indicator `p : α → Bool` on a list has `countP` equal to the sum of `if p x then 1 else 0`. -/
private theorem countP_eq_sum_ite {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [countP_cons, map_cons, sum_cons, ih]
    cases p a <;> simp [Nat.add_comm]

/-- Exact edge-list formula for `hDeg` in terms of `edgeInc` over `range (l.length - 1)`. -/
private theorem hDeg_eq_sum_range (H : SimpleGraph V) (l : List V) (v : V) :
    hDeg H l v = ((range (l.length - 1)).map (edgeInc H l v)).sum := by
  unfold hDeg
  rw [countP_eq_sum_ite]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have h1 : i < l.length := by simp at hi2; omega
    have h2 : i + 1 < l.length := by simp at hi2; omega
    simp only [getElem_map, getElem_zip, getElem_tail, getElem_range, edgeInc, incH, h2, ↓reduceDIte]
    by_cases hp : (l[i] = v ∨ l[i + 1] = v) ∧ H.Adj l[i] l[i + 1] <;> simp [hp]

/-- `hDeg` is preserved by reversal. -/
theorem hDeg_reverse (H : SimpleGraph V) (l : List V) (v : V) :
    hDeg H l.reverse v = hDeg H l v := by
  rw [hDeg_eq_sum_range, hDeg_eq_sum_range, length_reverse]
  have hrev : (range (l.length - 1)).reverse =
      (range (l.length - 1)).map fun i => l.length - 2 - i := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp at hi1 ⊢; omega
  conv_rhs => rw [← sum_reverse, ← List.map_reverse, hrev, List.map_map]
  congr 1
  refine map_congr_left fun i hi => ?_
  rw [mem_range] at hi
  have h1 : i + 1 < l.reverse.length := by rw [length_reverse]; omega
  have h2 : l.length - 2 - i + 1 < l.length := by omega
  simp only [Function.comp_def, edgeInc, h1, h2, ↓reduceDIte]
  have e1 : l.reverse[i]'(by rw [length_reverse]; omega) = l[l.length - 2 - i + 1]'h2 := by
    rw [getElem_reverse]; congr 1; omega
  have e2 : l.reverse[i + 1]'h1 = l[l.length - 2 - i]'(by omega) := by
    rw [getElem_reverse]; congr 1; omega
  rw [e1, e2, incH_comm]

/-- `phi` is preserved by reversal. -/
theorem phi_reverse (H : SimpleGraph V) (l : List V) : phi H l.reverse = phi H l := by
  unfold phi
  rw [← countP_reverse, reverse_reverse]
  refine countP_congr fun v _ => ?_
  simp [hDeg_reverse]

/-- Explicit value of `hDeg H l l[p]` for a `Nodup` list `l` (`p < l.length`). -/
theorem hDeg_getElem (H : SimpleGraph V) {l : List V} (hnd : l.Nodup) {p : ℕ} (hp : p < l.length) :
    hDeg H l l[p] =
      (if h : 0 < p then if H.Adj (l[p - 1]'(by omega)) l[p] then 1 else 0 else 0) +
      (if h : p + 1 < l.length then if H.Adj l[p] (l[p + 1]'h) then 1 else 0 else 0) := by
  rw [hDeg_eq_sum_range]
  have hinj : ∀ a b (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b := fun a b ha hb h =>
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hterm : ∀ i ∈ range (l.length - 1),
      edgeInc H l l[p] i =
      (if i + 1 = p then (if h : 0 < p then if H.Adj (l[p - 1]'(by omega)) l[p] then 1 else 0 else 0) else 0) +
      (if i = p then (if h : p + 1 < l.length then if H.Adj l[p] (l[p + 1]'h) then 1 else 0 else 0) else 0) := by
    intro i hi
    rw [mem_range] at hi
    have hi0 : i < l.length := by omega
    have hi1 : i + 1 < l.length := by omega
    simp only [edgeInc, incH, hi1, ↓reduceDIte]
    by_cases h1 : i + 1 = p
    · subst h1
      have hpos : 0 < i + 1 := by omega
      have hsub : i + 1 - 1 = i := by omega
      simp [hpos, hsub]
    · by_cases h2 : i = p
      · subst h2
        simp [hi1]
      · have hno1 : l[i] ≠ l[p] := fun q => h2 (hinj i p hi0 hp q)
        have hno2 : l[i + 1] ≠ l[p] := fun q => h1 (hinj (i + 1) p hi1 hp q)
        simp [h1, h2, hno1, hno2]
  have hsum_eq : ((range (l.length - 1)).map (edgeInc H l l[p])).sum =
      ((range (l.length - 1)).map fun i =>
        (if i + 1 = p then (if h : 0 < p then if H.Adj (l[p - 1]'(by omega)) l[p] then 1 else 0 else 0) else 0) +
        (if i = p then (if h : p + 1 < l.length then if H.Adj l[p] (l[p + 1]'h) then 1 else 0 else 0) else 0)).sum := by
    congr 1; exact map_congr_left hterm
  rw [hsum_eq, sum_map_add]
  have hleft : ∀ (m q : ℕ) (c : ℕ),
      ((range m).map fun i => if i = q then c else 0).sum = if q < m then c else 0 := by
    intro m q c
    induction m with
    | zero => simp
    | succ m ih =>
      rw [range_succ, map_append, sum_append, map_singleton, sum_singleton, ih]
      by_cases hqm : q = m
      · subst hqm; simp
      · have hne : m ≠ q := Ne.symm hqm
        by_cases hlt : q < m <;> simp [hne, hlt, show q < m + 1 ↔ q < m by omega]
  have hright : ∀ (m p : ℕ) (c : ℕ),
      ((range m).map fun i => if i + 1 = p then c else 0).sum = if 0 < p ∧ p ≤ m then c else 0 := by
    intro m p c
    by_cases hp0 : p = 0
    · subst hp0; simp
    · have : ∀ i, (i + 1 = p) ↔ (i = p - 1) := by intro i; omega
      simp_rw [this, hleft]
      simp [show 0 < p by omega, show p - 1 < m ↔ p ≤ m by omega]
  rw [hright, hleft]
  congr 1
  · by_cases hp0 : 0 < p
    · simp [hp0, show p ≤ l.length - 1 by omega]
    · simp [hp0]
  · by_cases hps : p + 1 < l.length
    · simp [hps, show p < l.length - 1 by omega]
    · simp [hps, show ¬p < l.length - 1 by omega]

theorem hDeg_le_two (H : SimpleGraph V) {l : List V} (hnd : l.Nodup) (v : V) : hDeg H l v ≤ 2 := by
  by_cases hv : v ∈ l
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
    rw [hDeg_getElem H hnd hp]
    split_ifs <;> omega
  · rw [hDeg_eq_sum_range]
    have hz : ∀ i ∈ range (l.length - 1), edgeInc H l v i = 0 := by
      intro i hi; rw [mem_range] at hi
      have h1 : i + 1 < l.length := by omega
      simp only [edgeInc, incH, h1, ↓reduceDIte]
      have hn1 : l[i]'(by omega) ≠ v := fun q => hv (q ▸ getElem_mem _)
      have hn2 : l[i + 1]'h1 ≠ v := fun q => hv (q ▸ getElem_mem _)
      simp [hn1, hn2]
    have : ((range (l.length - 1)).map (edgeInc H l v)).sum = 0 := by
      rw [map_congr_left hz]; simp
    omega

theorem hDeg_head_le_one (H : SimpleGraph V) {l : List V} (hnd : l.Nodup) (hl : 0 < l.length) :
    hDeg H l (l[0]'hl) ≤ 1 := by
  rw [hDeg_getElem H hnd hl]
  split_ifs <;> omega

theorem hDeg_head_eq_one_iff (H : SimpleGraph V) {l : List V} (hnd : l.Nodup)
    (hl : 1 < l.length) : hDeg H l (l[0]'(by omega)) = 1 ↔ H.Adj (l[0]'(by omega)) (l[1]'hl) := by
  rw [hDeg_getElem H hnd (by omega)]
  simp [hl]

theorem hDeg_head_eq_zero_iff (H : SimpleGraph V) {l : List V} (hnd : l.Nodup)
    (hl : 1 < l.length) : hDeg H l (l[0]'(by omega)) = 0 ↔ ¬H.Adj (l[0]'(by omega)) (l[1]'hl) := by
  rw [hDeg_getElem H hnd (by omega)]
  simp [hl]

/-- **Change of `hDeg` under a backbite**: removes `{l[j - 1], l[j]}` and adds `{l[0], l[j]}`. -/
theorem hDeg_backbite_add (H : SimpleGraph V) {l : List V} (_hnd : l.Nodup)
    {j : ℕ} (hj2 : 2 ≤ j) (hj : j < l.length) (v : V) :
    let l' := (l.take j).reverse ++ l.drop j
    hDeg H l' v + incH H (l[j - 1]'(by omega)) l[j] v =
      hDeg H l v + incH H (l[0]'(by omega)) l[j] v := by
  intro l'
  have hlen' : l'.length = l.length := by simp [l']; omega
  have hget : ∀ i (hi : i < l.length),
      l'[i]'(by rw [hlen']; exact hi) = if i < j then l[j - 1 - i]'(by omega) else l[i]'hi := by
    intro i hi
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, l']
      rw [getElem_append_left (by simp; omega), getElem_reverse]
      simp [show (l.take j).length = j by simp; omega]
    · simp only [hij, ↓reduceIte, l']
      rw [getElem_append_right (by simp; omega)]
      simp [show (l.take j).length = j by simp; omega, show j + (i - j) = i by omega]
  rw [hDeg_eq_sum_range, hDeg_eq_sum_range, hlen']
  have hsplit : ∀ (f : ℕ → ℕ),
      ((range (l.length - 1)).map f).sum =
      ((range (j - 1)).map f).sum + f (j - 1) +
      ((range (l.length - 1 - j)).map fun t => f (j + t)).sum := by
    intro f
    have e1 : l.length - 1 = (j - 1) + 1 + (l.length - 1 - j) := by omega
    conv_lhs => rw [e1]
    rw [range_add, map_append, sum_append, range_add, map_append, sum_append, range_one]
    simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero, List.map_map, Function.comp_def,
      show ∀ x, j - 1 + 1 + x = j + x by omega]
  rw [hsplit, hsplit]
  have hfirst :
      ((range (j - 1)).map (edgeInc H l' v)).sum =
      ((range (j - 1)).map (edgeInc H l v)).sum := by
    have hrev : (range (j - 1)).reverse = (range (j - 1)).map fun i => j - 2 - i := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp at hi1 ⊢; omega
    conv_rhs => rw [← sum_reverse, ← List.map_reverse, hrev, List.map_map]
    congr 1
    refine map_congr_left fun i hi => ?_
    rw [mem_range] at hi
    have h1 : i + 1 < l'.length := by rw [hlen']; omega
    have h2 : j - 2 - i + 1 < l.length := by omega
    simp only [Function.comp_def, edgeInc, h1, h2, ↓reduceDIte]
    rw [hget i (by omega), hget (i + 1) (by omega)]
    simp only [show i < j by omega, show i + 1 < j by omega, ↓reduceIte]
    have e1 : j - 1 - i = j - 2 - i + 1 := by omega
    have e2 : j - 1 - (i + 1) = j - 2 - i := by omega
    rw [incH_comm]
    congr 2
  have hrest :
      ((range (l.length - 1 - j)).map fun t => edgeInc H l' v (j + t)).sum =
      ((range (l.length - 1 - j)).map fun t => edgeInc H l v (j + t)).sum := by
    congr 1
    refine map_congr_left fun t ht => ?_
    rw [mem_range] at ht
    have h1 : j + t + 1 < l'.length := by rw [hlen']; omega
    have h2 : j + t + 1 < l.length := by omega
    simp only [edgeInc, h1, h2, ↓reduceDIte]
    rw [hget (j + t) (by omega), hget (j + t + 1) (by omega)]
    simp only [show ¬(j + t < j) by omega, show ¬(j + t + 1 < j) by omega, ↓reduceIte]
  have hmid' : edgeInc H l' v (j - 1) = incH H (l[0]'(by omega)) l[j] v := by
    have h1 : j - 1 + 1 < l'.length := by rw [hlen']; omega
    simp only [edgeInc, h1, ↓reduceDIte]
    rw [hget (j - 1) (by omega), hget (j - 1 + 1) (by omega)]
    simp [show j - 1 < j by omega, show j - 1 + 1 = j by omega]
  have hmid : edgeInc H l v (j - 1) = incH H (l[j - 1]'(by omega)) l[j] v := by
    have h1 : j - 1 + 1 < l.length := by omega
    simp only [edgeInc, h1, ↓reduceDIte]
    simp [show j - 1 + 1 = j by omega]
  rw [hfirst, hrest, hmid', hmid]
  omega

/-- Comparing `phi` of two lists sharing the same vertices: if `hDeg` agrees outside a set of
three distinct vertices `{a, b, c}`, `phi` shifts by the sum of `dev (hDeg' x) - dev (hDeg x)`. -/
private theorem phi_diff_three (H : SimpleGraph V) {l l' : List V} (hnd : l.Nodup)
    (hperm : l'.Perm l) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hrest : ∀ v, v ≠ a → v ≠ b → v ≠ c → hDeg H l' v = hDeg H l v) :
    phi H l' + dev (hDeg H l a) + dev (hDeg H l b) + dev (hDeg H l c) =
      phi H l + dev (hDeg H l' a) + dev (hDeg H l' b) + dev (hDeg H l' c) := by
  have hsum : ∀ (f : V → ℕ),
      (l.map f).sum = f a + f b + f c + ((l.filter fun v => decide (v ≠ a ∧ v ≠ b ∧ v ≠ c)).map f).sum := by
    intro f
    have hp : l.Perm ([a, b, c] ++ l.filter fun v => decide (v ≠ a ∧ v ≠ b ∧ v ≠ c)) := by
      refine (perm_ext_iff_of_nodup hnd ?_).mpr fun v => ?_
      · refine nodup_append.mpr ⟨by simp [hab, hac, hbc], hnd.filter _, ?_⟩
        intro x hx1 y hy hxy
        subst hxy
        rw [mem_filter, decide_eq_true_eq] at hy
        rcases mem_cons.mp hx1 with rfl | hx1
        · exact hy.2.1 rfl
        rcases mem_cons.mp hx1 with rfl | hx1
        · exact hy.2.2.1 rfl
        rcases mem_cons.mp hx1 with rfl | hx1
        · exact hy.2.2.2 rfl
        exact (not_mem_nil hx1).elim
      · simp only [mem_append, mem_cons, not_mem_nil, or_false, mem_filter, decide_eq_true_eq]
        constructor
        · intro hv
          by_cases h1 : v = a; · left; left; exact h1
          by_cases h2 : v = b; · left; right; left; exact h2
          by_cases h3 : v = c; · left; right; right; exact h3
          right; exact ⟨hv, h1, h2, h3⟩
        · rintro ((rfl | rfl | rfl) | ⟨hv, _⟩) <;> assumption
    rw [hp.map f |>.sum_eq]
    simp only [map_cons, map_append, map_nil, sum_cons, sum_append, sum_nil, add_zero, add_assoc]
  have hp1 : phi H l' = (l.map fun v => dev (hDeg H l' v)).sum := by
    unfold phi; rw [hperm.countP_eq, countP_eq_sum_ite]
    congr 1; refine map_congr_left fun v _ => ?_
    unfold dev; by_cases h1 : hDeg H l' v = 1 <;> simp [h1]
  have hp2 : phi H l = (l.map fun v => dev (hDeg H l v)).sum := by
    unfold phi; rw [countP_eq_sum_ite]
    congr 1; refine map_congr_left fun v _ => ?_
    unfold dev; by_cases h1 : hDeg H l v = 1 <;> simp [h1]
  rw [hp1, hp2, hsum (fun v => dev (hDeg H l' v)), hsum (fun v => dev (hDeg H l v))]
  have hfilt :
      ((l.filter fun v => decide (v ≠ a ∧ v ≠ b ∧ v ≠ c)).map fun v => dev (hDeg H l' v)).sum =
      ((l.filter fun v => decide (v ≠ a ∧ v ≠ b ∧ v ≠ c)).map fun v => dev (hDeg H l v)).sum := by
    congr 1; refine map_congr_left fun v hv => ?_
    simp only [mem_filter, decide_eq_true_eq] at hv
    rw [hrest v hv.2.1 hv.2.2.1 hv.2.2.2]
  rw [hfilt]; omega

/-! ### Part 3: Helper lemma for a single backbite's effect on `phi` -/

private theorem backbite_hDeg_pair {G H : SimpleGraph V} {l : List V} (hl : IsHamPath G l)
    {j : ℕ} (hj2 : 2 ≤ j) (hj : j < l.length) :
    let l' := (l.take j).reverse ++ l.drop j
    let u := l[0]'(by omega)
    let p := l[j - 1]'(by omega)
    let w := l[j]
    (∀ v, v ≠ u → v ≠ p → v ≠ w → hDeg H l' v = hDeg H l v) ∧
    (hDeg H l' u = hDeg H l u + (if H.Adj u w then 1 else 0)) ∧
    (hDeg H l' p + (if H.Adj p w then 1 else 0) = hDeg H l p) ∧
    (hDeg H l' w + (if H.Adj p w then 1 else 0) = hDeg H l w + (if H.Adj u w then 1 else 0)) := by
  intro l' u p w
  have hinj : ∀ a b (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b := fun a b ha hb h =>
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hl.1) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hup : u ≠ p := fun q => by have := hinj 0 (j - 1) (by omega) (by omega) q; omega
  have huw : u ≠ w := fun q => by have := hinj 0 j (by omega) hj q; omega
  have hpw : p ≠ w := fun q => by have := hinj (j - 1) j (by omega) hj q; omega
  have hadd := fun v => hDeg_backbite_add H hl.1 hj2 hj v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v h1 h2 h3
    have := hadd v
    change hDeg H l' v + incH H p w v = hDeg H l v + incH H u w v at this
    simp only [incH, show ¬(p = v ∨ w = v) by tauto, show ¬(u = v ∨ w = v) by tauto,
      false_and, ↓reduceIte, add_zero] at this
    exact this
  · have := hadd u
    change hDeg H l' u + incH H p w u = hDeg H l u + incH H u w u at this
    simp only [incH, show ¬(p = u ∨ w = u) by tauto, true_or, true_and, false_and, ↓reduceIte,
      add_zero] at this
    exact this
  · have := hadd p
    change hDeg H l' p + incH H p w p = hDeg H l p + incH H u w p at this
    simp only [incH, true_or, show ¬(u = p ∨ w = p) by tauto, true_and, false_and, ↓reduceIte,
      add_zero] at this
    exact this
  · have := hadd w
    change hDeg H l' w + incH H p w w = hDeg H l w + incH H u w w at this
    simp only [incH, or_true, true_and] at this
    exact this

private theorem backbite_phi_eq {G H : SimpleGraph V} {l : List V} (hl : IsHamPath G l)
    {j : ℕ} (hj2 : 2 ≤ j) (hj : j < l.length) :
    let l' := (l.take j).reverse ++ l.drop j
    let u := l[0]'(by omega)
    let p := l[j - 1]'(by omega)
    let w := l[j]
    phi H l' + dev (hDeg H l u) + dev (hDeg H l p) + dev (hDeg H l w) =
      phi H l + dev (hDeg H l u + if H.Adj u w then 1 else 0) +
        dev (hDeg H l p - if H.Adj p w then 1 else 0) +
        dev (hDeg H l w + (if H.Adj u w then 1 else 0) - (if H.Adj p w then 1 else 0)) := by
  intro l' u p w
  have hinj : ∀ a b (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b := fun a b ha hb h =>
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hl.1) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hup : u ≠ p := fun q => by have := hinj 0 (j - 1) (by omega) (by omega) q; omega
  have huw : u ≠ w := fun q => by have := hinj 0 j (by omega) hj q; omega
  have hpw : p ≠ w := fun q => by have := hinj (j - 1) j (by omega) hj q; omega
  have hperm : l'.Perm l :=
    (Perm.append_right _ (reverse_perm _)).trans (by rw [take_append_drop])
  obtain ⟨hrest, hu, hp, hw⟩ := backbite_hDeg_pair (H := H) hl hj2 hj
  have hdiff := phi_diff_three H hl.1 hperm hup huw hpw (getElem_mem _) (getElem_mem _) (getElem_mem _) hrest
  change hDeg H l' u = hDeg H l u + (if H.Adj u w then 1 else 0) at hu
  change hDeg H l' p + (if H.Adj p w then 1 else 0) = hDeg H l p at hp
  change hDeg H l' w + (if H.Adj p w then 1 else 0) = hDeg H l w + (if H.Adj u w then 1 else 0) at hw
  have hp_eq : hDeg H l' p = hDeg H l p - (if H.Adj p w then 1 else 0) := by omega
  have hw_eq : hDeg H l' w = hDeg H l w + (if H.Adj u w then 1 else 0) - (if H.Adj p w then 1 else 0) := by omega
  rw [hu, hp_eq, hw_eq] at hdiff
  exact hdiff

/-! ### Part 4: `F`-end lemma -/

/-- **The `F`-end lemma**: in any 4-cycle tile cover `TileCover G H`, if a Hamiltonian path `l`
has first vertex `u` with `hDeg H l u = 0`, then a single backbite at `u` drops `phi` by `2`. -/
theorem f_end_drop {G H : SimpleGraph V} (hTC : TileCover G H) {l : List V} (hl : IsHamPath G l)
    (hl0 : 0 < l.length) (hu0 : hDeg H l (l[0]'hl0) = 0) :
    ∃ l', BackbiteAt G l l' ∧ phi H l' + 2 = phi H l := by
  set u := l[0]'hl0
  obtain ⟨w₁, x, w₂, hw12, hux, huw1, huw2, hxw1, hxw2, hNu, hNw1, hNw2, hNx⟩ := hTC.tile u
  have hl1 : 1 < l.length := by
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem (hl.2.1 w₁)
    by_contra h
    have : p = 0 := by omega
    subst this; exact huw1 hpe
  have h01F : ¬H.Adj u (l[1]'hl1) := (hDeg_head_eq_zero_iff H hl.1 hl1).mp hu0
  have hinj : ∀ a b (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b := fun a b ha hb h =>
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hl.1) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  -- Helper: if some `w ∈ {w₁, w₂}` has `hDeg H l w = 0`, one backbite to `w` drops `phi` by 2.
  have hfree : ∀ w, H.Adj u w → hDeg H l w = 0 →
      ∃ l', BackbiteAt G l l' ∧ phi H l' + 2 = phi H l := by
    intro w huw hw0
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hl.2.1 w)
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact huw.ne hje
      · rw [hje] at h01F; exact h01F huw
    have hpw_not : ¬H.Adj (l[j - 1]'(by omega)) l[j] := by
      intro hH
      have hge := hDeg_getElem H hl.1 hj
      rw [hje, hw0] at hge
      have hpos : 0 < j := by omega
      have hHw : H.Adj (l[j - 1]'(by omega)) w := hje ▸ hH
      simp [hpos, hHw] at hge; omega
    refine ⟨(l.take j).reverse ++ l.drop j, ⟨j, hj2, hj, hTC.le (hje ▸ huw), rfl⟩, ?_⟩
    have hphi := backbite_phi_eq (H := H) hl hj2 hj
    rw [show l[0]'(by omega) = u from rfl, hje] at hphi
    simp only [hu0, hw0, huw, show ¬H.Adj (l[j - 1]'(by omega)) w from hje ▸ hpw_not,
      ↓reduceIte, dev, add_zero, Nat.sub_zero] at hphi
    norm_num at hphi
    omega
  -- Check whether `w₁` or `w₂` has `hDeg = 0`.
  by_cases h1 : hDeg H l w₁ = 0
  · exact hfree w₁ ((hNu w₁).mpr (Or.inl rfl)) h1
  by_cases h2 : hDeg H l w₂ = 0
  · exact hfree w₂ ((hNu w₂).mpr (Or.inr rfl)) h2
  -- Otherwise both `w₁` and `w₂` have `hDeg = 1` (since `u w₁, u w₂ ∉ l`), so both are joined to `x`.
  have hadj_in : ∀ (v : V) (pv : ℕ) (hpv : pv < l.length) (hpe : l[pv] = v) (a : V),
      hDeg H l v ≠ 0 → (∀ z, H.Adj v z ↔ z = u ∨ z = a) →
      (∃ h : 0 < pv, l[pv - 1]'(by omega) = a) ∨ (∃ h : pv + 1 < l.length, l[pv + 1]'h = a) := by
    intro v pv hpv hpe a hne hNv
    have hdeg := hDeg_getElem H hl.1 hpv
    rw [hpe] at hdeg
    have hne_u : ∀ i (hi : i < l.length), l[i] = u → i = 0 := fun i hi h =>
      hinj i 0 hi hl0 h
    by_cases hp0 : 0 < pv
    · by_cases hL : H.Adj (l[pv - 1]'(by omega)) v
      · have hcase := (hNv _).mp hL.symm
        rcases hcase with hu_eq | ha_eq
        · have : pv - 1 = 0 := hne_u (pv - 1) (by omega) hu_eq
          have : pv = 1 := by omega
          subst this; exact absurd (hpe ▸ hL.symm) (fun q => h01F (by simpa [u] using q.symm))
        · exact Or.inl ⟨hp0, ha_eq⟩
      · by_cases hps : pv + 1 < l.length
        · simp [hp0, hps, hL] at hdeg
          have hR : H.Adj v (l[pv + 1]'hps) := by by_contra h; simp [h] at hdeg; exact hne hdeg
          rcases (hNv _).mp hR with hu_eq | ha_eq
          · have := hne_u (pv + 1) hps hu_eq; omega
          · exact Or.inr ⟨hps, ha_eq⟩
        · simp [hp0, hps, hL] at hdeg; exact absurd hdeg hne
    · have hpz : pv = 0 := by omega
      subst hpz
      have h0eq : l[0]'hl0 = v := hpe
      exact absurd (h0eq ▸ hu0) hne
  obtain ⟨p1, hp1, hp1e⟩ := List.getElem_of_mem (hl.2.1 w₁)
  obtain ⟨p2, hp2, hp2e⟩ := List.getElem_of_mem (hl.2.1 w₂)
  obtain ⟨px, hpx, hpxe⟩ := List.getElem_of_mem (hl.2.1 x)
  have hp1_x := hadj_in w₁ p1 hp1 hp1e x h1 hNw1
  have hp2_x := hadj_in w₂ p2 hp2 hp2e x h2 hNw2
  have hp1_adj : p1 + 1 = px ∨ px + 1 = p1 := by
    rcases hp1_x with ⟨_, hL⟩ | ⟨_, hR⟩
    · right; have := hinj (p1 - 1) px (by omega) hpx (hL.trans hpxe.symm); omega
    · left; have := hinj (p1 + 1) px (by omega) hpx (hR.trans hpxe.symm); omega
  have hp2_adj : p2 + 1 = px ∨ px + 1 = p2 := by
    rcases hp2_x with ⟨_, hL⟩ | ⟨_, hR⟩
    · right; have := hinj (p2 - 1) px (by omega) hpx (hL.trans hpxe.symm); omega
    · left; have := hinj (p2 + 1) px (by omega) hpx (hR.trans hpxe.symm); omega
  have hp12_ne : p1 ≠ p2 := fun q => hw12 (by subst q; exact hp1e.symm.trans hp2e)
  -- Hence `{p1, p2} = {px - 1, px + 1}` and `hDeg H l x = 2`.
  have hpx_pos : 0 < px := by omega
  have hpx_lt : px + 1 < l.length := by omega
  have hdx2 : hDeg H l x = 2 := by
    rw [← hpxe, hDeg_getElem H hl.1 hpx]
    have hL : H.Adj (l[px - 1]'(by omega)) l[px] := by
      rw [hpxe]
      rcases hp1_adj with h | h <;> rcases hp2_adj with h' | h'
      · omega
      · have : px - 1 = p1 := by omega
        subst this; rw [hp1e]; exact ((hNw1 x).mpr (Or.inr rfl))
      · have : px - 1 = p2 := by omega
        subst this; rw [hp2e]; exact ((hNw2 x).mpr (Or.inr rfl))
      · omega
    have hR : H.Adj l[px] (l[px + 1]'hpx_lt) := by
      rw [hpxe]
      rcases hp1_adj with h | h <;> rcases hp2_adj with h' | h'
      · omega
      · have : px + 1 = p2 := by omega
        subst this; rw [hp2e]; exact ((hNx w₂).mpr (Or.inr rfl))
      · have : px + 1 = p1 := by omega
        subst this; rw [hp1e]; exact ((hNx w₁).mpr (Or.inl rfl))
      · omega
    simp [hpx_pos, hpx_lt, hL, hR]
  -- Bite `u` to `j = px + 1` (removing `x – l[px+1] ∈ H`, adding `u – l[px+1] ∈ H`).
  set j := px + 1
  have hj2 : 2 ≤ j := by
    have : px ≠ 1 := by
      intro hpx1
      have : p1 = 0 ∨ p2 = 0 := by omega
      rcases this with h | h
      · exact huw1 (by subst h; exact hp1e)
      · exact huw2 (by subst h; exact hp2e)
    omega
  have hj_w : l[j] = w₁ ∨ l[j] = w₂ := by
    rcases hp1_adj with h | h <;> rcases hp2_adj with h' | h'
    · omega
    · exact Or.inr (by rw [← hp2e]; congr 1)
    · exact Or.inl (by rw [← hp1e]; congr 1)
    · omega
  have hu_j : H.Adj u l[j] := by
    rcases hj_w with h | h <;> rw [h]
    · exact (hNu w₁).mpr (Or.inl rfl)
    · exact (hNu w₂).mpr (Or.inr rfl)
  have hpred_eq : l[j - 1]'(by omega) = x := by
    rw [← hpxe]; congr 1
  have hpred_j : H.Adj (l[j - 1]'(by omega)) l[j] := by
    rw [hpred_eq]
    rcases hj_w with h | h <;> rw [h]
    · exact (hNx w₁).mpr (Or.inl rfl)
    · exact (hNx w₂).mpr (Or.inr rfl)
  have hd_j : hDeg H l l[j] = 1 := by
    rw [hDeg_getElem H hl.1 hpx_lt]
    have hL : H.Adj (l[j - 1]'(by omega)) l[j] := hpred_j
    have hpos : 0 < j := by omega
    have hnoR : ∀ h : j + 1 < l.length, ¬H.Adj l[j] (l[j + 1]'h) := by
      intro h hH
      have hne_u : l[j + 1]'h ≠ u := fun q => by
        have := hinj (j + 1) 0 h hl0 q; omega
      have hne_x : l[j + 1]'h ≠ x := fun q => by
        have := hinj (j + 1) px h hpx (q.trans hpxe.symm); omega
      rcases hj_w with hw | hw
      · rw [hw] at hH; rcases (hNw1 _).mp hH with q | q <;> contradiction
      · rw [hw] at hH; rcases (hNw2 _).mp hH with q | q <;> contradiction
    by_cases hjs : j + 1 < l.length
    · simp [hpos, hjs, hL, hnoR hjs]
    · simp [hpos, hjs, hL]
  refine ⟨(l.take j).reverse ++ l.drop j, ⟨j, hj2, hpx_lt, hTC.le hu_j, rfl⟩, ?_⟩
  have hphi := backbite_phi_eq (H := H) hl hj2 hpx_lt
  rw [show l[0]'(by omega) = u from rfl, hpred_eq] at hphi
  have hxw : H.Adj x l[j] := hpred_eq ▸ hpred_j
  simp only [hu0, hdx2, hd_j, hu_j, hxw, ↓reduceIte, dev] at hphi
  norm_num at hphi
  omega

/-! ### Part 5: `HH`-neighbour lemma -/

/-- **The `HH`-neighbour lemma**: if `l` has `hDeg (l[0]) = 1` and `l[0]` has an `F`-neighbour
`w ≠ l.getLast` with `hDeg w = 2`, then at most two backbites lower `phi` by `2` without ever
exceeding `phi H l`. -/
theorem hh_neighbour_drop {G H : SimpleGraph V} (hTC : TileCover G H) {l : List V} (hl : IsHamPath G l)
    (hl1 : 1 < l.length) (hu1 : hDeg H l (l[0]'(by omega)) = 1)
    {w : V} (hadj : G.Adj (l[0]'(by omega)) w) (hF : ¬H.Adj (l[0]'(by omega)) w)
    (hnotlast : w ≠ l.getLast (ne_nil_of_length_pos (by omega)))
    (hw2 : hDeg H l w = 2) :
    ∃ l', LinkedBounded G H (phi H l) l l' ∧ phi H l' + 2 = phi H l := by
  have hinj : ∀ a b (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b := fun a b ha hb h =>
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hl.1) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hl.2.1 w)
  have h01H : H.Adj (l[0]'(by omega)) (l[1]'hl1) := (hDeg_head_eq_one_iff H hl.1 hl1).mp hu1
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact hadj.ne hje
    · rw [hje] at h01H; exact hF h01H
  have hj_lt_last : j < l.length - 1 := by
    by_contra hge
    have : j = l.length - 1 := by omega
    subst this
    apply hnotlast
    rw [← hje, getLast_eq_getElem]
  have hpw_H : H.Adj (l[j - 1]'(by omega)) l[j] := by
    have hdeg := hDeg_getElem H hl.1 hj
    rw [hje, hw2] at hdeg
    have hpos : 0 < j := by omega
    have hjs : j + 1 < l.length := by omega
    by_contra hno
    have hno' : ¬H.Adj (l[j - 1]'(by omega)) w := hje ▸ hno
    simp only [hpos, hjs, ↓reduceDIte, hno', ↓reduceIte, zero_add] at hdeg
    split_ifs at hdeg; omega
  set l₁ := (l.take j).reverse ++ l.drop j
  have hbb1 : BackbiteAt G l l₁ := ⟨j, hj2, hj, hje ▸ hadj, rfl⟩
  have hl₁ : IsHamPath G l₁ := hl.backbite hbb1
  have hphi1 := backbite_phi_eq (H := H) hl hj2 hj
  rw [hje] at hphi1 hpw_H
  have hdp_pos : 1 ≤ hDeg H l (l[j - 1]'(by omega)) := by
    have hdeg := hDeg_getElem H hl.1 (show j - 1 < l.length by omega)
    have hjs : (j - 1) + 1 < l.length := by omega
    have hR : H.Adj (l[j - 1]'(by omega)) (l[(j - 1) + 1]'hjs) := by
      simpa [show j - 1 + 1 = j by omega, hje] using hpw_H
    rw [hdeg]
    simp [hjs, hR]
  have hphi1' : phi H l₁ + dev (hDeg H l (l[j - 1]'(by omega))) + 1 =
      phi H l + dev (hDeg H l (l[j - 1]'(by omega)) - 1) := by
    have h0 : dev 1 = 0 := rfl
    have h2 : dev 2 = 1 := by decide
    simp only [hu1, hw2, hF, hpw_H, ↓reduceIte, h0, h2, add_zero,
      show 2 - 1 = 1 by rfl] at hphi1
    omega
  have hdp_le : hDeg H l (l[j - 1]'(by omega)) ≤ 2 := hDeg_le_two H hl.1 _
  have hdp_cases : hDeg H l (l[j - 1]'(by omega)) = 2 ∨ hDeg H l (l[j - 1]'(by omega)) = 1 := by omega
  rcases hdp_cases with hp2 | hp1
  · have hdrop : phi H l₁ + 2 = phi H l := by
      have : dev 2 = 1 := by decide
      have : dev 1 = 0 := rfl
      rw [hp2] at hphi1'; norm_num at hphi1'; omega
    exact ⟨l₁, LinkedBounded.step (.inl hbb1) (by omega), hdrop⟩
  · have hkeep : phi H l₁ = phi H l := by
      have : dev 1 = 0 := rfl
      have : dev 0 = 1 := by decide
      rw [hp1] at hphi1'; norm_num at hphi1'; omega
    have hlen₁ : l₁.length = l.length := by simp [l₁]; omega
    have hhead₁ : l₁[0]'(by omega) = l[j - 1]'(by omega) := by
      simp only [l₁]
      rw [getElem_append_left (by simp; omega), getElem_reverse]
      simp [show (l.take j).length = j by simp; omega]
    have hd_head : hDeg H l₁ (l₁[0]'(by omega)) = 0 := by
      rw [hhead₁]
      have hpair := (backbite_hDeg_pair (H := H) hl hj2 hj).2.2.1
      change hDeg H l₁ (l[j - 1]'(by omega)) + (if H.Adj (l[j - 1]'(by omega)) l[j] then 1 else 0) =
        hDeg H l (l[j - 1]'(by omega)) at hpair
      rw [hje] at hpair
      simp [hpw_H, hp1] at hpair
      exact hpair
    obtain ⟨l₂, hbb2, hphi2⟩ := f_end_drop hTC hl₁ (by omega) hd_head
    have hstep1 : LinkedBounded G H (phi H l) l l₁ := LinkedBounded.step (.inl hbb1) (by omega)
    have hstep2 : LinkedBounded G H (phi H l) l₁ l₂ := LinkedBounded.step (.inl hbb2) (by omega)
    exact ⟨l₂, hstep1.trans hstep2, by omega⟩

/-! ### Part 6: `F`-closed lemma -/

/-- Rotating a closed path by `1` adds `{l[n-1], l[0]}` and removes `{l[0], l[1]}`. -/
private theorem move_rotate_one_hDeg {G H : SimpleGraph V} {l : List V} (hl : IsHamPath G l)
    (h3 : 3 ≤ l.length) (hclosed : G.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega)))
    (hclosedF : ¬H.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega))) :
    BackbiteAt G l.reverse (l.rotate 1) ∧
    (∀ v, hDeg H (l.rotate 1) v + incH H (l[0]'(by omega)) (l[1]'(by omega)) v = hDeg H l v) ∧
    phi H (l.rotate 1) + dev (hDeg H l (l[0]'(by omega))) + dev (hDeg H l (l[1]'(by omega))) =
      phi H l + dev (hDeg H l (l[0]'(by omega)) - if H.Adj (l[0]'(by omega)) (l[1]'(by omega)) then 1 else 0) +
        dev (hDeg H l (l[1]'(by omega)) - if H.Adj (l[0]'(by omega)) (l[1]'(by omega)) then 1 else 0) := by
  set n := l.length
  set j := n - 1
  have hrev_len : l.reverse.length = n := length_reverse
  have hj2 : 2 ≤ j := by omega
  have hjlt : j < l.reverse.length := by omega
  have h0_eq : l.reverse[0]'(by omega) = l[n - 1]'(by omega) := by
    rw [getElem_reverse]; congr 1
  have hj_eq : l.reverse[j]'hjlt = l[0]'(by omega) := by
    rw [getElem_reverse]; congr 1; omega
  have hp_eq : l.reverse[j - 1]'(by omega) = l[1]'(by omega) := by
    rw [getElem_reverse]; congr 1; omega
  set l₁ := (l.reverse.take j).reverse ++ l.reverse.drop j
  have hbb : BackbiteAt G l.reverse l₁ := ⟨j, hj2, hjlt, by rwa [h0_eq, hj_eq], rfl⟩
  have hrot_eq : l₁ = l.rotate 1 := by
    have ht : (l.reverse.take j).reverse = l.drop 1 := by
      apply List.ext_getElem
      · simp [j, n]
      · intro i hi1 hi2
        rw [getElem_reverse, getElem_take, getElem_reverse, getElem_drop]
        congr 1; simp [j, n] at hi1 ⊢; omega
    have hd : l.reverse.drop j = l.take 1 := by
      apply List.ext_getElem
      · simp [j, n]; omega
      · intro i hi1 hi2
        have : i = 0 := by simp [j, n] at hi1; omega
        subst this; rw [getElem_drop, getElem_reverse, getElem_take]; simp [j, n]
    rw [rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt (by omega : 1 < l.length)]
    simp only [l₁, ht, hd]
  have hhDeg : ∀ v, hDeg H (l.rotate 1) v + incH H (l[0]'(by omega)) (l[1]'(by omega)) v = hDeg H l v := by
    intro v
    have hadd := hDeg_backbite_add H hl.reverse.1 hj2 hjlt v
    change hDeg H l₁ v + incH H (l.reverse[j - 1]'(by omega)) (l.reverse[j]'hjlt) v =
      hDeg H l.reverse v + incH H (l.reverse[0]'(by omega)) (l.reverse[j]'hjlt) v at hadd
    rw [h0_eq, hj_eq, hp_eq, hDeg_reverse, incH_comm H (l[1]'(by omega)) (l[0]'(by omega)) v, hrot_eq] at hadd
    have hzero : incH H (l[n - 1]'(by omega)) (l[0]'(by omega)) v = 0 := by
      unfold incH; exact ite_eq_right_iff.mpr (fun q => absurd q.2 hclosedF)
    rw [hzero, add_zero] at hadd
    exact hadd
  have hphi : phi H (l.rotate 1) + dev (hDeg H l (l[0]'(by omega))) + dev (hDeg H l (l[1]'(by omega))) =
      phi H l + dev (hDeg H l (l[0]'(by omega)) - if H.Adj (l[0]'(by omega)) (l[1]'(by omega)) then 1 else 0) +
        dev (hDeg H l (l[1]'(by omega)) - if H.Adj (l[0]'(by omega)) (l[1]'(by omega)) then 1 else 0) := by
    have hbp := backbite_phi_eq (H := H) hl.reverse hj2 hjlt
    change phi H l₁ + dev (hDeg H l.reverse (l.reverse[0]'(by omega))) +
        dev (hDeg H l.reverse (l.reverse[j - 1]'(by omega))) + dev (hDeg H l.reverse (l.reverse[j]'hjlt)) =
      phi H l.reverse +
        dev (hDeg H l.reverse (l.reverse[0]'(by omega)) +
          if H.Adj (l.reverse[0]'(by omega)) (l.reverse[j]'hjlt) then 1 else 0) +
        dev (hDeg H l.reverse (l.reverse[j - 1]'(by omega)) -
          if H.Adj (l.reverse[j - 1]'(by omega)) (l.reverse[j]'hjlt) then 1 else 0) +
        dev (hDeg H l.reverse (l.reverse[j]'hjlt) +
          (if H.Adj (l.reverse[0]'(by omega)) (l.reverse[j]'hjlt) then 1 else 0) -
          (if H.Adj (l.reverse[j - 1]'(by omega)) (l.reverse[j]'hjlt) then 1 else 0)) at hbp
    rw [h0_eq, hj_eq, hp_eq, hrot_eq, phi_reverse] at hbp
    have hs : H.Adj (l[1]'(by omega)) (l[0]'(by omega)) ↔ H.Adj (l[0]'(by omega)) (l[1]'(by omega)) :=
      ⟨fun h => h.symm, fun h => h.symm⟩
    have hbp' : phi H (l.rotate 1) + dev (hDeg H l (l[0]'(by omega))) + dev (hDeg H l (l[1]'(by omega))) +
        dev (hDeg H l (l[n - 1]'(by omega))) =
      phi H l + dev (hDeg H l (l[n - 1]'(by omega))) +
        dev (hDeg H l (l[1]'(by omega)) - if H.Adj (l[0]'(by omega)) (l[1]'(by omega)) then 1 else 0) +
        dev (hDeg H l (l[0]'(by omega)) - if H.Adj (l[0]'(by omega)) (l[1]'(by omega)) then 1 else 0) := by
      have hbp0 := hbp
      have hcf : ¬H.Adj (l[n - 1]'(by omega)) (l[0]'(by omega)) := hclosedF
      simp only [hDeg_reverse, hs, hcf, ↓reduceIte, add_zero] at hbp0
      omega
    omega
  exact ⟨hrot_eq ▸ hbb, hhDeg, hphi⟩

/-- A rotation step preserving `phi ≤ B` as a `LinkedBounded` chain of length 2. -/
private theorem linkedBounded_rotate_one {G H : SimpleGraph V} {B : ℕ} {l : List V}
    (hl : IsHamPath G l) (h3 : 3 ≤ l.length)
    (hclosed : G.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega)))
    (hclosedF : ¬H.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega)))
    (hB : phi H (l.rotate 1) ≤ B) (hBl : phi H l ≤ B) :
    LinkedBounded G H B l (l.rotate 1) := by
  obtain ⟨hbb, _, _⟩ := move_rotate_one_hDeg hl h3 hclosed hclosedF
  exact (LinkedBounded.step (.inr rfl) (by rwa [phi_reverse])).trans (LinkedBounded.step (.inl hbb) hB)

/-- **The `F`-closed lemma**: in any 4-cycle tile cover `TileCover G H`, if `l` has `phi H l > 0`
and its endpoints are joined by an `F`-edge, then backbites staying at `phi ≤ phi H l + 2` lower
`phi` by `2`. -/
theorem f_closed_drop {G H : SimpleGraph V} (hTC : TileCover G H) {l : List V} (hl : IsHamPath G l)
    (hl0 : 0 < l.length) (hpos : 0 < phi H l)
    (hclosed : G.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega)))
    (hclosedF : ¬H.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega))) :
    ∃ l', LinkedBounded G H (phi H l + 2) l l' ∧ phi H l' + 2 = phi H l := by
  have h3 : 3 ≤ l.length := by
    obtain ⟨w₁, _, w₂, hw12, _, huw1, huw2, _, _, _, _, _, _⟩ := hTC.tile (l[0]'hl0)
    obtain ⟨p1, hp1, h1⟩ := List.getElem_of_mem (hl.2.1 w₁)
    obtain ⟨p2, hp2, h2⟩ := List.getElem_of_mem (hl.2.1 w₂)
    have h01 : p1 ≠ 0 := fun q => huw1 (by subst q; exact h1)
    have h02 : p2 ≠ 0 := fun q => huw2 (by subst q; exact h2)
    have h12 : p1 ≠ p2 := fun q => hw12 (by subst q; exact h1.symm.trans h2)
    omega
  -- If either end has `hDeg = 0`, apply `f_end_drop` directly.
  by_cases h0 : hDeg H l (l[0]'hl0) = 0
  · obtain ⟨l', hbb, hphi'⟩ := f_end_drop hTC hl hl0 h0
    exact ⟨l', LinkedBounded.step (.inl hbb) (by omega), hphi'⟩
  by_cases hlast : hDeg H l (l[l.length - 1]'(by omega)) = 0
  · have hr0 : hDeg H l.reverse (l.reverse[0]'(by simp; omega)) = 0 := by
      rw [hDeg_reverse, getElem_reverse]; simpa using hlast
    obtain ⟨l', hbb, hphi'⟩ := f_end_drop hTC hl.reverse (by simp; omega) hr0
    exact ⟨l', (LinkedBounded.step (.inr rfl) (by rw [phi_reverse]; omega)).trans
      (LinkedBounded.step (.inl hbb) (by rw [phi_reverse] at hphi'; omega)),
      by rw [phi_reverse] at hphi'; exact hphi'⟩
  have hdeg0 : hDeg H l (l[0]'hl0) = 1 := by
    have := hDeg_head_le_one H hl.1 hl0; omega
  have hdegl : hDeg H l (l[l.length - 1]'(by omega)) = 1 := by
    have hle := hDeg_head_le_one H hl.reverse.1 (by simp; omega : 0 < l.reverse.length)
    rw [hDeg_reverse, getElem_reverse] at hle; simp at hle; omega
  -- Find smallest `i ∈ {1, ..., n-2}` with `hDeg H l l[i] ≠ 1`.
  have hex : ∃ i, 1 ≤ i ∧ ∃ hi : i ≤ l.length - 2, hDeg H l (l[i]'(by omega)) ≠ 1 := by
    by_contra hno
    push Not at hno
    have hzero : phi H l = 0 := by
      unfold phi
      refine countP_eq_zero.mpr fun v hv => ?_
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
      by_cases hp0 : p = 0
      · subst hp0; simp [hdeg0]
      by_cases hpl : p = l.length - 1
      · subst hpl; simp [hdegl]
      simp [hno p (by omega) (by omega)]
    omega
  set i := Nat.find hex
  obtain ⟨hi_ge, hi_le, hi_ne⟩ := Nat.find_spec hex
  have hi_spec : 1 ≤ i ∧ i ≤ l.length - 2 ∧ hDeg H l (l[i]'(by omega)) ≠ 1 := ⟨hi_ge, hi_le, hi_ne⟩
  have hi_min : ∀ k, 1 ≤ k → ∀ (hki : k < i), hDeg H l (l[k]'(Nat.lt_of_lt_of_le hki (by omega))) = 1 := by
    intro k hk1 hki
    have hkle : k ≤ l.length - 2 := Nat.le_trans (Nat.le_of_lt hki) hi_le
    by_contra hne
    exact Nat.find_min hex hki ⟨hk1, hkle, hne⟩
  -- Along `l`, edges strictly alternate `H, F, H, F, ...` up to `v_i`.
  have halt : ∀ k (hk : k < i),
      H.Adj (l[k]'(by omega)) (l[k + 1]'(by omega)) ↔ k % 2 = 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_mod, iff_true]
      exact (hDeg_head_eq_one_iff H hl.1 (by omega)).mp hdeg0
    | succ k ih =>
      have hk1 : hDeg H l (l[k + 1]'(by omega)) = 1 := hi_min (k + 1) (by omega) hk
      have hdeg := hDeg_getElem H hl.1 (show k + 1 < l.length by omega)
      rw [hk1] at hdeg
      have hprev := ih (by omega)
      have hpos_k : 0 < k + 1 := by omega
      have hps : k + 1 + 1 < l.length := by omega
      simp only [hpos_k, hps, ↓reduceDIte, Nat.add_sub_cancel] at hdeg
      by_cases hev : k % 2 = 0
      · have hL : H.Adj (l[k]'(by omega)) (l[k + 1]'(by omega)) := hprev.mpr hev
        simp [hL] at hdeg
        exact ⟨fun hR => by simp [hR] at hdeg, fun hmod => by omega⟩
      · have hL : ¬H.Adj (l[k]'(by omega)) (l[k + 1]'(by omega)) := fun q => hev (hprev.mp q)
        simp [hL] at hdeg
        exact ⟨fun _ => by omega, fun hmod => by by_contra hR; simp [hR] at hdeg⟩
  -- Helper: element access in `l.rotate s`.
  have hrot_get : ∀ s k (hk : k < l.length),
      (l.rotate s)[k]'(by simp; exact hk) = l[(s + k) % l.length]'(Nat.mod_lt _ hl0) := by
    intro s k hk
    rw [getElem_rotate]; congr 1; rw [Nat.add_comm]
  -- Helper: advancing two steps `l.rotate (2*t) → l.rotate (2*(t+1))` staying at `phi ≤ phi H l + 2`.
  have hstep2 : ∀ t, 2 * t + 1 < i →
      (LinkedBounded G H (phi H l + 2) l (l.rotate (2 * t)) ∧
       IsHamPath G (l.rotate (2 * t)) ∧
       phi H (l.rotate (2 * t)) = phi H l ∧
       (∀ v, hDeg H (l.rotate (2 * t)) v = hDeg H l v)) →
      LinkedBounded G H (phi H l + 2) l (l.rotate (2 * (t + 1))) ∧
      IsHamPath G (l.rotate (2 * (t + 1))) ∧
      phi H (l.rotate (2 * (t + 1))) = phi H l ∧
      (∀ v, hDeg H (l.rotate (2 * (t + 1))) v = hDeg H l v) := by
    intro t ht ⟨hL0, hm0, hphi0, hdeg0'⟩
    set m0 := l.rotate (2 * t)
    set m1 := m0.rotate 1
    set m2 := m1.rotate 1
    have hlen0 : m0.length = l.length := length_rotate l (2 * t)
    have hm0_0 : m0[0]'(by omega) = l[2 * t]'(by omega) := by
      have hg := hrot_get (2 * t) 0 hl0
      simp [m0, Nat.mod_eq_of_lt (show 2 * t < l.length by omega)]
    have hm0_1 : m0[1]'(by omega) = l[2 * t + 1]'(by omega) := by
      have hg := hrot_get (2 * t) 1 (by omega)
      simpa [m0, Nat.mod_eq_of_lt (show 2 * t + 1 < l.length by omega)] using hg
    have hm0_last : m0[m0.length - 1]'(by omega) =
        if 2 * t = 0 then l[l.length - 1]'(by omega) else l[2 * t - 1]'(by omega) := by
      have hg := hrot_get (2 * t) (l.length - 1) (by omega)
      split_ifs with htz
      · simp [m0, htz]
      · have hmod : (2 * t + (l.length - 1)) % l.length = 2 * t - 1 := by
          rw [show 2 * t + (l.length - 1) = l.length + (2 * t - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        simpa [m0, hmod] using hg
    have hc0 : G.Adj (m0[m0.length - 1]'(by omega)) (m0[0]'(by omega)) := by
      rw [hm0_last, hm0_0]
      split_ifs with htz
      · simpa [htz] using hclosed
      · have := List.isChain_iff_getElem.mp hm0.2.2
        have hch := List.isChain_iff_getElem.mp hl.2.2 (2 * t - 1) (by omega)
        simpa [show 2 * t - 1 + 1 = 2 * t by omega] using hch
    have hc0F : ¬H.Adj (m0[m0.length - 1]'(by omega)) (m0[0]'(by omega)) := by
      rw [hm0_last, hm0_0]
      split_ifs with htz
      · simpa [htz] using hclosedF
      · have := halt (2 * t - 1) (by omega)
        have hodd : (2 * t - 1) % 2 ≠ 0 := by omega
        intro hH; exact hodd (this.mp (by simpa [show 2 * t - 1 + 1 = 2 * t by omega] using hH))
    have h01H : H.Adj (m0[0]'(by omega)) (m0[1]'(by omega)) := by
      rw [hm0_0, hm0_1]; exact (halt (2 * t) (by omega)).mpr (by omega)
    have hd_0 : hDeg H m0 (m0[0]'(by omega)) = 1 := by
      rw [hdeg0', hm0_0]
      by_cases htz : 2 * t = 0
      · simp [htz, hdeg0]
      · exact hi_min (2 * t) (by omega) (by omega)
    have hd_1 : hDeg H m0 (m0[1]'(by omega)) = 1 := by
      rw [hdeg0', hm0_1]; exact hi_min (2 * t + 1) (by omega) ht
    obtain ⟨hbb1, hhDeg1, hphi1⟩ := move_rotate_one_hDeg hm0 (by omega) hc0 hc0F
    simp only [hd_0, hd_1, h01H, ↓reduceIte, dev, hphi0] at hphi1
    norm_num at hphi1
    have hphi1_eq : phi H m1 = phi H l + 2 := by change phi H (m0.rotate 1) = _; omega
    have hLB1 : LinkedBounded G H (phi H l + 2) l m1 :=
      hL0.trans (linkedBounded_rotate_one hm0 (by omega) hc0 hc0F (by omega) (by omega))
    have hm1 : IsHamPath G m1 := hLB1.isHamPath hl
    have hlen1 : m1.length = l.length := by simp [m1, hlen0]
    have hm1_eq : m1 = l.rotate (2 * t + 1) := by simp [m1, m0, rotate_rotate]
    have hm1_0 : m1[0]'(by omega) = l[2 * t + 1]'(by omega) := by
      have := hrot_get (2 * t + 1) 0 hl0
      simp only [hm1_eq, Nat.add_zero, Nat.mod_eq_of_lt (show 2 * t + 1 < l.length by omega)] at this ⊢; exact this
    have hm1_1 : m1[1]'(by omega) = l[2 * t + 2]'(by omega) := by
      have := hrot_get (2 * t + 1) 1 (by omega)
      simp only [hm1_eq, Nat.mod_eq_of_lt (show 2 * t + 2 < l.length by omega)] at this ⊢; exact this
    have hm1_last : m1[m1.length - 1]'(by omega) = l[2 * t]'(by omega) := by
      have := hrot_get (2 * t + 1) (l.length - 1) (by omega)
      have hmod : (2 * t + 1 + (l.length - 1)) % l.length = 2 * t := by
        rw [show 2 * t + 1 + (l.length - 1) = l.length + 2 * t by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      have hlen_r1 : (l.rotate (2 * t + 1)).length = l.length := length_rotate l (2 * t + 1)
      simpa [hm1_eq, hlen_r1, hmod] using this
    have h12F : ¬H.Adj (m1[0]'(by omega)) (m1[1]'(by omega)) := by
      rw [hm1_0, hm1_1]
      intro hH; have := (halt (2 * t + 1) ht).mp hH; omega
    have hm1_0H : H.Adj (m1[m1.length - 1]'(by omega)) (m1[0]'(by omega)) := by
      rw [hm1_last, hm1_0]; exact (halt (2 * t) (by omega)).mpr (by omega)
    set n := m1.length
    set j := n - 1
    have hrev_len : m1.reverse.length = n := length_reverse
    have hj2 : 2 ≤ j := by omega
    have hjlt : j < m1.reverse.length := by omega
    have he0 : m1.reverse[0]'(by omega) = m1[n - 1]'(by omega) := by rw [getElem_reverse]; congr 1
    have hej : m1.reverse[j]'hjlt = m1[0]'(by omega) := by rw [getElem_reverse]; congr 1; omega
    have hep : m1.reverse[j - 1]'(by omega) = m1[1]'(by omega) := by
      rw [getElem_reverse]; congr 1; omega
    set k₁ := (m1.reverse.take j).reverse ++ m1.reverse.drop j
    have hbb2 : BackbiteAt G m1.reverse k₁ :=
      ⟨j, hj2, hjlt, by rw [he0, hej]; exact hTC.le hm1_0H, rfl⟩
    have hm2_eq : k₁ = m2 := by
      have ht' : (m1.reverse.take j).reverse = m1.drop 1 := by
        apply List.ext_getElem
        · simp [j, n]
        · intro a ha1 ha2
          rw [getElem_reverse, getElem_take, getElem_reverse, getElem_drop]
          congr 1; simp [j, n] at ha1 ⊢; omega
      have hd' : m1.reverse.drop j = m1.take 1 := by
        apply List.ext_getElem
        · simp [j, n]; omega
        · intro a ha1 ha2
          have : a = 0 := by simp [j, n] at ha1; omega
          subst this; rw [getElem_drop, getElem_reverse, getElem_take]; simp [j, n]
      change k₁ = m1.rotate 1
      rw [rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt (by omega : 1 < m1.length)]
      simp only [k₁, ht', hd']
    have hdeg2_all : ∀ v, hDeg H m2 v = hDeg H l v := by
      intro v
      have h1 := hhDeg1 v
      have h2 := hDeg_backbite_add H hm1.reverse.1 hj2 hjlt v
      change hDeg H k₁ v + incH H (m1.reverse[j - 1]'(by omega)) (m1.reverse[j]'hjlt) v =
        hDeg H m1.reverse v + incH H (m1.reverse[0]'(by omega)) (m1.reverse[j]'hjlt) v at h2
      rw [he0, hej, hep, hDeg_reverse, hm2_eq] at h2
      have hF' : ¬H.Adj (m1[1]'(by omega)) (m1[0]'(by omega)) := fun q => h12F q.symm
      have hzero' : incH H (m1[1]'(by omega)) (m1[0]'(by omega)) v = 0 := by
        unfold incH; exact ite_eq_right_iff.mpr (fun q => absurd q.2 hF')
      rw [hzero', add_zero] at h2
      have hinc_eq : incH H (m1[n - 1]'(by omega)) (m1[0]'(by omega)) v =
          incH H (m0[0]'(by omega)) (m0[1]'(by omega)) v := by
        rw [hm1_last, hm1_0, hm0_0, hm0_1]
      rw [hinc_eq] at h2
      rw [h2, h1, hdeg0']
    have hphi2 : phi H m2 = phi H l := by
      unfold phi
      have hp : m2.Perm l := by
        simp only [m2, m1, m0, rotate_rotate]; exact rotate_perm _ _
      rw [hp.countP_eq]
      exact countP_congr fun v _ => by simp [hdeg2_all v]
    have hLB2 : LinkedBounded G H (phi H l + 2) m1 m2 :=
      (LinkedBounded.step (.inr rfl) (by rw [phi_reverse]; omega)).trans
        (LinkedBounded.step (.inl (hm2_eq ▸ hbb2)) (by omega))
    have hrot2 : m2 = l.rotate (2 * (t + 1)) := by
      simp [m2, m1, m0, rotate_rotate, show 2 * t + 1 + 1 = 2 * (t + 1) by omega]
    rw [← hrot2]
    exact ⟨hLB1.trans hLB2, (hLB1.trans hLB2).isHamPath hl, hphi2, hdeg2_all⟩
  -- Run `hstep2` up to `t = i / 2`.
  have hreach : ∀ t, 2 * t ≤ i →
      LinkedBounded G H (phi H l + 2) l (l.rotate (2 * t)) ∧
      IsHamPath G (l.rotate (2 * t)) ∧
      phi H (l.rotate (2 * t)) = phi H l ∧
      (∀ v, hDeg H (l.rotate (2 * t)) v = hDeg H l v) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨by simpa using LinkedBounded.refl (G := G) (H := H) (B := phi H l + 2) l,
        by simpa using hl, by simp, fun v => by simp⟩
    | succ t ih => exact hstep2 t (by omega) (ih (by omega))
  set m := i / 2
  obtain ⟨hLBm, hm_ham, hphim, hdegm⟩ := hreach m (by omega)
  by_cases hi_even : i % 2 = 0
  · -- `i = 2m` is even: `l[i-1] – l[i] ∈ F` forces `hDeg H l l[i] = 0`.
    have hi_eq : 2 * m = i := by omega
    have hi_d0 : hDeg H l (l[i]'(by omega)) = 0 := by
      have hdeg := hDeg_getElem H hl.1 (show i < l.length by omega)
      have hprevF : ¬H.Adj (l[i - 1]'(by omega)) (l[i]'(by omega)) := by
        intro hH; have := (halt (i - 1) (by omega)).mp (by simpa [show i - 1 + 1 = i by omega] using hH); omega
      have hle : hDeg H l (l[i]'(by omega)) ≤ 1 := by
        rw [hdeg]; simp [show 0 < i by omega, hprevF]; split_ifs <;> omega
      have hne := hi_spec.2.2
      omega
    have hm_0 : (l.rotate (2 * m))[0]'(by simp; omega) = l[i]'(by omega) := by
      rw [hrot_get (2 * m) 0 hl0]; simp [hi_eq, Nat.mod_eq_of_lt (show i < l.length by omega)]
    have hhead0 : hDeg H (l.rotate (2 * m)) ((l.rotate (2 * m))[0]'(by simp; omega)) = 0 := by
      rw [hdegm, hm_0, hi_d0]
    obtain ⟨l', hbb, hphi'⟩ := f_end_drop hTC hm_ham (by simp; omega) hhead0
    exact ⟨l', hLBm.trans (LinkedBounded.step (.inl hbb) (by omega)), by omega⟩
  · -- `i = 2m + 1` is odd: `l[2m] – l[i] ∈ H` forces `hDeg H l l[i] = 2`.
    have hi_eq : 2 * m + 1 = i := by omega
    have hi_d2 : hDeg H l (l[i]'(by omega)) = 2 := by
      have hdeg := hDeg_getElem H hl.1 (show i < l.length by omega)
      have hprevH : H.Adj (l[2 * m]'(by omega)) (l[i]'(by omega)) := by
        have := (halt (2 * m) (by omega)).mpr (by omega)
        simpa [hi_eq] using this
      have hge : 1 ≤ hDeg H l (l[i]'(by omega)) := by
        rw [hdeg]; simp [show 0 < i by omega, show i - 1 = 2 * m by omega, hprevH]
      have hle := hDeg_le_two H hl.1 (l[i]'(by omega))
      have hne := hi_spec.2.2
      omega
    set r0 := l.rotate (2 * m)
    have hlen_r0 : r0.length = l.length := length_rotate l (2 * m)
    have hr0_0 : r0[0]'(by omega) = l[2 * m]'(by omega) := by
      have hg := hrot_get (2 * m) 0 hl0
      simp [r0, Nat.mod_eq_of_lt (show 2 * m < l.length by omega)]
    have hr0_1 : r0[1]'(by omega) = l[i]'(by omega) := by
      have hg := hrot_get (2 * m) 1 (by omega)
      simpa [r0, hi_eq, Nat.mod_eq_of_lt (show i < l.length by omega)] using hg
    have hr0_last : r0[r0.length - 1]'(by omega) =
        if 2 * m = 0 then l[l.length - 1]'(by omega) else l[2 * m - 1]'(by omega) := by
      have hg := hrot_get (2 * m) (l.length - 1) (by omega)
      split_ifs with hmz
      · simp [r0, hmz]
      · have hmod : (2 * m + (l.length - 1)) % l.length = 2 * m - 1 := by
          rw [show 2 * m + (l.length - 1) = l.length + (2 * m - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        simpa [r0, hmod] using hg
    have hcr0 : G.Adj (r0[r0.length - 1]'(by omega)) (r0[0]'(by omega)) := by
      rw [hr0_last, hr0_0]
      split_ifs with hmz
      · simpa [hmz] using hclosed
      · simpa [show 2 * m - 1 + 1 = 2 * m by omega] using
          List.isChain_iff_getElem.mp hl.2.2 (2 * m - 1) (by omega)
    have hcr0F : ¬H.Adj (r0[r0.length - 1]'(by omega)) (r0[0]'(by omega)) := by
      rw [hr0_last, hr0_0]
      split_ifs with hmz
      · simpa [hmz] using hclosedF
      · intro hH; have := (halt (2 * m - 1) (by omega)).mp
          (by simpa [show 2 * m - 1 + 1 = 2 * m by omega] using hH); omega
    have h01H : H.Adj (r0[0]'(by omega)) (r0[1]'(by omega)) := by
      rw [hr0_0, hr0_1]; simpa [hi_eq] using (halt (2 * m) (by omega)).mpr (by omega)
    have hd_0 : hDeg H r0 (r0[0]'(by omega)) = 1 := by
      rw [hdegm, hr0_0]
      by_cases hmz : 2 * m = 0
      · simp [hmz, hdeg0]
      · exact hi_min (2 * m) (by omega) (by omega)
    have hd_1 : hDeg H r0 (r0[1]'(by omega)) = 2 := by rw [hdegm, hr0_1, hi_d2]
    obtain ⟨hbb1, hhDeg1, hphi1⟩ := move_rotate_one_hDeg hm_ham (by omega) hcr0 hcr0F
    simp only [hd_0, hd_1, h01H, ↓reduceIte, dev, hphim] at hphi1
    norm_num at hphi1
    have hphi1_eq : phi H (r0.rotate 1) = phi H l := by omega
    have hLB1 : LinkedBounded G H (phi H l + 2) r0 (r0.rotate 1) :=
      linkedBounded_rotate_one hm_ham (by omega) hcr0 hcr0F (by omega) (by omega)
    have hr1_ham : IsHamPath G (r0.rotate 1) := hLB1.isHamPath hm_ham
    have hr1_last : (r0.rotate 1)[(r0.rotate 1).length - 1]'(by simp; omega) = r0[0]'(by omega) := by
      rw [getElem_rotate]
      congr 1
      rw [show (r0.rotate 1).length - 1 + 1 = r0.length by simp; omega, Nat.mod_self]
    have hlast0 : hDeg H (r0.rotate 1) ((r0.rotate 1)[(r0.rotate 1).length - 1]'(by simp; omega)) = 0 := by
      have h := hhDeg1 (r0[0]'(by omega))
      rw [hr1_last]
      simp [incH, h01H, hd_0] at h; omega
    have hrev_hd0 : hDeg H (r0.rotate 1).reverse ((r0.rotate 1).reverse[0]'(by simp; omega)) = 0 := by
      rw [hDeg_reverse, getElem_reverse]; simpa using hlast0
    obtain ⟨l', hbb, hphi'⟩ := f_end_drop hTC hr1_ham.reverse (by simp; omega) hrev_hd0
    have hLB_rev : LinkedBounded G H (phi H l + 2) (r0.rotate 1) (r0.rotate 1).reverse :=
      LinkedBounded.step (.inr rfl) (by rw [phi_reverse]; omega)
    have hLB_end : LinkedBounded G H (phi H l + 2) (r0.rotate 1).reverse l' :=
      LinkedBounded.step (.inl hbb) (by rw [phi_reverse] at hphi'; omega)
    exact ⟨l', hLBm.trans (hLB1.trans (hLB_rev.trans hLB_end)),
      by rw [phi_reverse] at hphi'; omega⟩

/-! ### Part 7: Complete theorem for cubic `M ⊔ (⨆ T_j)` graphs -/

/-- **Every row of a cubic `M ⊔ (⨆ T_j)` graph reaches a `T`-settled closed row in `M`**, staying
at `phi ≤ phi H l + 2`: when every vertex has a unique `F`-neighbour (`M` is a perfect matching
disjoint from `H`), backbites drop `phi` to `0`, leaving a path whose endpoints are joined by the
unique unused edge of `M`. -/
theorem cubic_to_settled {G H : SimpleGraph V} (hTC : TileCover G H)
    (hmatch : ∀ v, ∃! w, G.Adj v w ∧ ¬H.Adj v w)
    {l : List V} (hl : IsHamPath G l) (hl0 : 0 < l.length) :
    ∃ l', LinkedBounded G H (phi H l + 2) l l' ∧
      phi H l' = 0 ∧
      ∃ h : 0 < l'.length, G.Adj (l'[l'.length - 1]'(by omega)) (l'[0]'h) ∧
        ¬H.Adj (l'[l'.length - 1]'(by omega)) (l'[0]'h) := by
  -- Helper: when `phi = 0`, all `n` vertices have `hDeg = 1`, so the unique `F`-neighbour of
  -- `l[0]` cannot be `l[1]` or any interior vertex (each has an `F`-edge in `l`), hence is `l[n-1]`.
  have hsettled_closed : ∀ (m : List V) (hm : IsHamPath G m) (hm0 : 0 < m.length),
      phi H m = 0 →
      G.Adj (m[m.length - 1]'(by omega)) (m[0]'hm0) ∧
      ¬H.Adj (m[m.length - 1]'(by omega)) (m[0]'hm0) := by
    intro m hm hm0 hphi0
    have hall1 : ∀ v, hDeg H m v = 1 := by
      intro v
      have h := countP_eq_zero.mp hphi0 v (hm.2.1 v)
      simpa using h
    have hm1 : 1 < m.length := by
      obtain ⟨w, hw, _⟩ := hmatch (m[0]'hm0)
      obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem (hm.2.1 w)
      by_contra h
      have : p = 0 := by omega
      subst this; exact hw.1.ne hpe
    obtain ⟨w, ⟨hwG, hwF⟩, _⟩ := hmatch (m[0]'hm0)
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hm.2.1 w)
    have hj_ne_0 : j ≠ 0 := fun q => hwG.ne (by subst q; exact hje)
    have hj_ne_1 : j ≠ 1 := by
      intro q; subst q
      have h01 := (hDeg_head_eq_one_iff H hm.1 hm1).mp (hall1 (m[0]'hm0))
      rw [hje] at h01; exact hwF h01
    have hj_last : j = m.length - 1 := by
      by_contra hne
      have hjp : 0 < j := by omega
      have hjs : j + 1 < m.length := by omega
      have hdeg := hDeg_getElem H hm.1 hj
      rw [hall1 m[j]] at hdeg
      simp only [hjp, hjs, ↓reduceDIte] at hdeg
      -- Since `hDeg m[j] = 1`, one of `m[j-1], m[j+1]` is an `F`-neighbour of `w = m[j]`,
      -- contradicting uniqueness of `w`'s `F`-neighbour `m[0]`.
      obtain ⟨u, ⟨_, _⟩, hu_uniq⟩ := hmatch w
      have h0_uniq : u = m[0]'hm0 := (hu_uniq (m[0]'hm0) ⟨hwG.symm, fun q => hwF q.symm⟩).symm
      have hinj : ∀ a b (ha : a < m.length) (hb : b < m.length), m[a] = m[b] → a = b := fun a b ha hb h =>
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hm.1) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
      by_cases hL : H.Adj (m[j - 1]'(by omega)) m[j]
      · simp [hL] at hdeg
        have hRF : ¬H.Adj m[j] (m[j + 1]'hjs) := by intro hR; simp [hR] at hdeg
        have hRG : G.Adj w (m[j + 1]'hjs) := hje ▸ List.isChain_iff_getElem.mp hm.2.2 j (by omega)
        have heq := (hu_uniq (m[j + 1]'hjs) ⟨hRG, hje ▸ hRF⟩).trans h0_uniq
        have := hinj (j + 1) 0 hjs hm0 heq; omega
      · have hLG : G.Adj w (m[j - 1]'(by omega)) := by
          have hch := (List.isChain_iff_getElem.mp hm.2.2 (j - 1) (by omega)).symm
          simpa [show j - 1 + 1 = j by omega, hje] using hch
        have hLF : ¬H.Adj w (m[j - 1]'(by omega)) := fun q => hL (hje ▸ q.symm)
        have heq := (hu_uniq (m[j - 1]'(by omega)) ⟨hLG, hLF⟩).trans h0_uniq
        have := hinj (j - 1) 0 (by omega) hm0 heq; omega
    subst hj_last
    rw [hje]; exact ⟨hwG.symm, fun q => hwF q.symm⟩
  -- Strong induction on `phi H l`.
  suffices hgen : ∀ (k : ℕ) (m : List V) (hm : IsHamPath G m) (hm0 : 0 < m.length),
      phi H m ≤ k →
      ∃ l', LinkedBounded G H (phi H m + 2) m l' ∧
        phi H l' = 0 ∧
        ∃ h : 0 < l'.length, G.Adj (l'[l'.length - 1]'(by omega)) (l'[0]'h) ∧
          ¬H.Adj (l'[l'.length - 1]'(by omega)) (l'[0]'h) by
    exact hgen (phi H l) l hl hl0 le_rfl
  intro k
  induction k with
  | zero =>
    intro m hm hm0 hle
    have h0 : phi H m = 0 := by omega
    exact ⟨m, LinkedBounded.refl _, h0, hm0, hsettled_closed m hm hm0 h0⟩
  | succ k ih =>
    intro m hm hm0 hle
    by_cases h0 : phi H m = 0
    · exact ⟨m, LinkedBounded.refl _, h0, hm0, hsettled_closed m hm hm0 h0⟩
    have hpos : 0 < phi H m := by omega
    have hstep : ∃ m', LinkedBounded G H (phi H m + 2) m m' ∧ phi H m' + 2 = phi H m := by
      -- Case 1: head has `hDeg = 0`.
      by_cases hu0 : hDeg H m (m[0]'hm0) = 0
      · obtain ⟨m', hbb, hphi'⟩ := f_end_drop hTC hm hm0 hu0
        exact ⟨m', LinkedBounded.step (.inl hbb) (by omega), hphi'⟩
      have hu1 : hDeg H m (m[0]'hm0) = 1 := by have := hDeg_head_le_one H hm.1 hm0; omega
      obtain ⟨w, ⟨hwG, hwF⟩, hw_uniq⟩ := hmatch (m[0]'hm0)
      -- Case 2: `w = m[last]`, apply `f_closed_drop`.
      by_cases hlast : w = m[m.length - 1]'(by omega)
      · rw [hlast] at hwG hwF
        exact f_closed_drop hTC hm hm0 hpos hwG.symm (fun q => hwF q.symm)
      -- Case 3: `w` is an interior vertex; uniqueness of `F`-edge forces `hDeg H m w = 2`!
      have hm1 : 1 < m.length := by
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hm.2.1 w)
        by_contra h
        have : j = 0 := by omega
        subst this; exact hwG.ne hje
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hm.2.1 w)
      have hj_ne_0 : j ≠ 0 := fun q => hwG.ne (by subst q; exact hje)
      have hj_ne_1 : j ≠ 1 := by
        intro q; subst q
        have h01 := (hDeg_head_eq_one_iff H hm.1 hm1).mp hu1
        rw [hje] at h01; exact hwF h01
      have hj_lt : j < m.length - 1 := by
        by_contra hge
        have : j = m.length - 1 := by omega
        subst this; exact hlast hje.symm
      have hw2 : hDeg H m w = 2 := by
        obtain ⟨u, _, hu_uniq⟩ := hmatch w
        have h0_u : u = m[0]'hm0 := (hu_uniq (m[0]'hm0) ⟨hwG.symm, fun q => hwF q.symm⟩).symm
        have hinj : ∀ a b (ha : a < m.length) (hb : b < m.length), m[a] = m[b] → a = b := fun a b ha hb h =>
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hm.1) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
        have hL : H.Adj (m[j - 1]'(by omega)) m[j] := by
          by_contra hno
          have hLG : G.Adj w (m[j - 1]'(by omega)) := by
            have hch := (List.isChain_iff_getElem.mp hm.2.2 (j - 1) (by omega)).symm
            simpa [show j - 1 + 1 = j by omega, hje] using hch
          have hLF : ¬H.Adj w (m[j - 1]'(by omega)) := fun q => hno (hje ▸ q.symm)
          have := hinj (j - 1) 0 (by omega) hm0 ((hu_uniq _ ⟨hLG, hLF⟩).trans h0_u); omega
        have hR : H.Adj m[j] (m[j + 1]'(by omega)) := by
          by_contra hno
          have hRG : G.Adj w (m[j + 1]'(by omega)) :=
            hje ▸ List.isChain_iff_getElem.mp hm.2.2 j (by omega)
          have := hinj (j + 1) 0 (by omega) hm0 ((hu_uniq _ ⟨hRG, hje ▸ hno⟩).trans h0_u); omega
        rw [← hje, hDeg_getElem H hm.1 hj]
        simp [show 0 < j by omega, show j + 1 < m.length by omega, hL, hR]
      have hnotlast : w ≠ m.getLast (ne_nil_of_length_pos hm0) := by
        rw [getLast_eq_getElem]; exact hlast
      obtain ⟨m', hLB, hphi'⟩ := hh_neighbour_drop hTC hm hm1 hu1 hwG hwF hnotlast hw2
      exact ⟨m', hLB.mono (by omega), hphi'⟩
    obtain ⟨m', hLB1, hphi'⟩ := hstep
    have hm' : IsHamPath G m' := hLB1.isHamPath hm
    have hm'0 : 0 < m'.length := by
      have : m'.length = m.length := by
        obtain ⟨v⟩ : Nonempty V := ⟨m[0]'hm0⟩
        have hperm : m'.Perm m :=
          (perm_ext_iff_of_nodup hm'.1 hm.1).mpr fun x => ⟨fun _ => hm.2.1 x, fun _ => hm'.2.1 x⟩
        exact hperm.length_eq
      omega
    obtain ⟨l', hLB2, hphi0, hend⟩ := ih m' hm' hm'0 (by omega)
    exact ⟨l', hLB1.trans (hLB2.mono (by omega)), hphi0, hend⟩

end Backbite.Stage1
