module

public import MusicConjectures.Paths.BackbiteLayersRules
public import MusicConjectures.Paths.BackbiteOrders
public import MusicConjectures.Paths.BackbiteNest
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Two steps: the rows that use one of them the least are linked

Take a finite commutative group, for instance the notes of a note clock, and two steps `a` and `b`.
The steps `a` alone split the notes into `d` cycles, `d` the index of the subgroup of `a`. A row
visits all of them, so it uses the step `b` at least `d - 1` times (`index_le_joints`).

**The rows that use the step `b` exactly `d - 1` times are all linked by backbites**, as soon as
the step `a` has order at least 3 (`linked_of_fewest_steps`). Nothing else is asked: any number of
cycles, any length, any pair of steps.

Such a row runs once round each cycle (`Rails.exists_rowOf`). `BackbiteNest` folds it into a loop
and links the loops. The same holds for the rings of layers of `BackbiteLayersRules`
(`Layers.Layered.linked_of_fewest_rungs`).

So a proof that every row can lose one of its steps `b`, while it has more than `d - 1` of them,
would link all the rows for the two steps.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

variable {V : Type*} {G D : SimpleGraph V}

/-- `d` rail cycles of `N` notes, `f i s` the place `s` of the cycle `i`; after `d` cycles one is
back on the first, `h` places further. The edges of `D` are the rails. -/
structure Rails (d N : ℕ) (h : ℤ) (G D : SimpleGraph V) (f : ℤ → ℤ → V) : Prop where
  pos : 0 < d
  three : 3 ≤ N
  sub : D ≤ G
  rail {i s : ℤ} {x : V} : D.Adj (f i s) x ↔ x = f i (s + 1) ∨ x = f i (s - 1)
  rung (h2 : 2 ≤ d) (i s : ℤ) : G.Adj (f i s) (f (i + 1) s)
  adj {i s : ℤ} {x : V} : G.Adj (f i s) x → D.Adj (f i s) x ∨ x = f (i + 1) s ∨ x = f (i - 1) s
  wrap (i s : ℤ) : f (i + d) s = f i (s + h)
  cyc {i j s u : ℤ} : f i s = f j u → (d : ℤ) ∣ i - j
  eq {i s u : ℤ} : f i s = f i u ↔ (N : ℤ) ∣ s - u
  surj (x : V) : ∃ i s, x = f i s

namespace Rails

variable {d N : ℕ} {h : ℤ} {f : ℤ → ℤ → V} (R : Rails d N h G D f)
include R

theorem weave : Weave N G f :=
  ⟨R.three, fun _ _ => R.sub (R.rail.mpr (.inl rfl)), fun _ _ => R.eq.mpr (by simp)⟩

/-- The cycles read the other way round. -/
theorem flip : Rails d N (-h) G D fun i s => f i (-s) where
  pos := R.pos
  three := R.three
  sub := R.sub
  rail := by intro i s x; rw [R.rail, or_comm]; ring_nf
  rung h2 i s := R.rung h2 i _
  adj := R.adj
  wrap i s := by rw [R.wrap]; congr 1; ring
  cyc := R.cyc
  eq := by intro i s u; rw [R.eq, ← dvd_neg]; ring_nf
  surj x := by
    obtain ⟨i, s, rfl⟩ := R.surj x
    exact ⟨i, -s, by rw [neg_neg]⟩

theorem wrap_mul (i s k : ℤ) : f (i + k * d) s = f i (s + k * h) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) * (d : ℤ) = i + k * d + d by ring, R.wrap, ih]
    congr 1; ring
  | pred k ih =>
    have := R.wrap (i + (-k - 1) * d) (s - h)
    rw [sub_add_cancel] at this
    rw [← this, show i + (-k - 1) * (d : ℤ) + d = i + -k * d by ring, ih]
    congr 1; ring

/-- The note one rung further does not depend on how the note is written. -/
theorem next {i j s u : ℤ} (e : f i s = f j u) (z : ℤ) : f (i + z) s = f (j + z) u := by
  obtain ⟨k, hk⟩ := R.cyc e
  obtain rfl : i = j + k * d := by linear_combination hk
  rw [show j + k * d + z = j + z + k * d by ring, R.wrap_mul, R.eq]
  rwa [R.wrap_mul, R.eq] at e

/-- The cycle of a note. -/
theorem exists_cl : ∃ cl : V → ZMod d, ∀ i s, cl (f i s) = i := by
  choose c p hc using R.surj
  refine ⟨fun x => c x, fun i s => ?_⟩
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact R.cyc (hc (f i s)).symm

/-- A path along the rails goes straight on. -/
theorem straight (i : ℤ) {e : ℤ} (he : e = 1 ∨ e = -1) : ∀ (t : List V) (a : ℤ),
    (f i a :: f i (a + e) :: t).IsChain D.Adj → (f i a :: f i (a + e) :: t).Nodup →
      f i a :: f i (a + e) :: t = (range (t.length + 2)).map fun j : ℕ => f i (a + e * j)
  | [], a, _, _ => by simp [range_succ]
  | x :: t, a, hc, hn => by
    have h1 := (isChain_cons_cons.mp hc).2
    obtain rfl : x = f i (a + e + e) := by
      have h2 := R.rail.mp (isChain_cons_cons.mp h1).1
      have h3 : x ≠ f i a := by rintro rfl; simp at hn
      rcases he with rfl | rfl
      · rcases h2 with h2 | h2
        · exact h2
        · exact absurd (by rw [h2]; congr 1; ring) h3
      · rcases h2 with h2 | h2
        · exact absurd (by rw [h2]; congr 1; ring) h3
        · rw [h2]; rfl
    rw [straight i he t (a + e) h1 (nodup_cons.mp hn).2, length_cons,
      range_succ_eq_map (n := _ + 2), map_cons, List.map_map]
    congr 1
    · simp
    · refine map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]; congr 1; push_cast; ring

/-- A path along the rails through a whole cycle is a run once round it. -/
theorem run_of_full {i b : ℤ} {B : List V} (hc : B.IsChain D.Adj) (hn : B.Nodup)
    (hh : B.head? = some (f i b)) (hf : ∀ s, f i s ∈ B) : ∃ e, B = run f N i b e := by
  have h3 := R.three
  obtain ⟨t, rfl⟩ : ∃ t, B = f i b :: t := by
    rcases B with _ | ⟨x, t⟩
    · simp at hh
    · exact ⟨t, by simpa using hh⟩
  rcases t with _ | ⟨x, t⟩
  · exfalso
    have h1 := hf (b + 1)
    rw [mem_singleton, R.eq] at h1
    have := Int.le_of_dvd (by omega) h1
    omega
  obtain ⟨e, he, rfl⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ x = f i (b + e) := by
    rcases R.rail.mp (isChain_cons_cons.mp hc).1 with h1 | h1
    · exact ⟨1, .inl rfl, h1⟩
    · exact ⟨-1, .inr rfl, h1⟩
  have hs := R.straight i he t b hc hn
  rw [hs] at hn hf ⊢
  have hdvd : ∀ {p q : ℕ}, f i (b + e * p) = f i (b + e * q) ↔ (N : ℤ) ∣ p - q := fun {p q} => by
    rw [R.eq, show b + e * p - (b + e * q) = e * ((p : ℤ) - q) by ring]
    rcases he with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, dvd_neg]
  -- there are exactly `N` notes
  have hlen : t.length + 2 = N := by
    have h1 : t.length + 2 ≤ N := by
      by_contra hlt
      have := (nodup_map_iff_inj_on nodup_range).mp hn N (mem_range.mpr (by omega)) 0
        (mem_range.mpr (by omega)) (hdvd.mpr (by simp))
      omega
    obtain ⟨j, hj, e1⟩ := mem_map.mp (hf (b + e * (N - 1 : ℕ)))
    have hj := mem_range.mp hj
    obtain ⟨k, hk⟩ := hdvd.mp e1
    have hN : ((N - 1 : ℕ) : ℤ) = N - 1 := by omega
    have hk0 : k = 0 := by
      have h4 : (j : ℤ) - (N - 1) = N * k := by rw [← hN]; exact hk
      have h5 : (N : ℤ) * k ≤ 0 := by omega
      have h6 : -(N : ℤ) < N * k := by omega
      have h7 : (0 : ℤ) < N := by omega
      nlinarith [h5, h6, h7, Int.lt_iff_add_one_le.mp h7, sq_nonneg k,
        show k ≤ 0 by by_contra hk; nlinarith, show -1 < k by by_contra hk; nlinarith]
    rw [hk0, hN] at hk
    omega
  rw [hlen]
  rcases he with rfl | rfl
  · exact ⟨true, by simp [run, up]⟩
  · refine ⟨false, ?_⟩
    rw [run, up, ← map_reverse]
    refine ext_getElem (by simp) fun j h1 h2 => ?_
    simp only [length_map, length_range] at h1
    simp only [getElem_map, getElem_range, getElem_reverse, length_range]
    rw [R.eq]
    refine ⟨-1, ?_⟩
    have : ((N - 1 - j : ℕ) : ℤ) = N - 1 - j := by omega
    rw [this]; ring

/-- The first note of `C` is one rung above the last note of `B`. -/
def Climbs (f : ℤ → ℤ → V) (B C : List V) : Prop :=
  ∃ i s, B.getLast? = some (f i s) ∧ C.head? = some (f (i + 1) s)

/-- A path along the rails through all the notes of the cycles it meets. -/
def Full (D : SimpleGraph V) (cl : V → ZMod d) (B : List V) : Prop :=
  B ≠ [] ∧ B.IsChain D.Adj ∧ B.Nodup ∧ ∀ x ∈ B, ∀ y, cl y = cl x → y ∈ B

/-- Full paths that climb make a row with one run on each cycle. -/
theorem climb {cl : V → ZMod d} (hcl : ∀ i s, cl (f i s) = i) : ∀ (L : List (List V)) (i b : ℤ),
    (∀ B ∈ L, Full D cl B) → L.IsChain (Climbs f) → (∀ B ∈ L.head?, B.head? = some (f i b)) →
      ∃ es, L.flatten = rowOf f N i b es ∧ es.length = L.length
  | [], _, _, _, _, _ => ⟨[], rfl, rfl⟩
  | B :: L, i, b, hB, hL, hh => by
    obtain ⟨h1, h2, h3, h4⟩ := hB B (by simp)
    have h5 : B.head? = some (f i b) := hh B rfl
    obtain ⟨e, he⟩ := R.run_of_full h2 h3 h5 fun s => by
      refine h4 (f i b) (mem_of_mem_head? h5) _ ?_
      rw [hcl, hcl]
    have hlast : B.getLast? = some (f i (exit b e)) := by
      have h3 := R.three
      rw [he]
      cases e
      · have := (R.weave.goes_up i (b + 1) (n := N) (by omega)).reverse.2.2
        exact this
      · have := (R.weave.goes_up i b (n := N) (by omega)).2.2
        rw [show b + (N : ℤ) - 1 = b - 1 + N by ring, R.weave.turn] at this
        exact this
    obtain ⟨es, h6, h7⟩ := climb hcl L (i + 1) (exit b e) (fun C hC => hB C (by simp [hC])) hL.tail
      (fun C hC => by
        rcases L with _ | ⟨C', L⟩
        · simp at hC
        · obtain rfl : C' = C := by simpa using hC
          obtain ⟨j, s, h8, h9⟩ := (isChain_cons_cons.mp hL).1
          rw [hlast, Option.some.injEq] at h8
          rw [h9, R.next h8 1])
    exact ⟨e :: es, by rw [flatten_cons, h6, rowOf, ← he], by simp [h7]⟩

omit R in
/-- Paths on different cycles, each joined to the next by a rung, all climb or all go down. -/
theorem climbs_or {cl : V → ZMod d} (hcl : ∀ i s, cl (f i s) = i) : ∀ (L : List (List V)),
    (∀ B ∈ L, Full D cl B ∧ ∀ x ∈ B, ∀ y ∈ B, cl x = cl y) →
      L.Pairwise (fun B C => ∀ x ∈ B, ∀ y ∈ C, cl x ≠ cl y) →
        L.IsChain (fun B C => Climbs f B C ∨ Climbs f C.reverse B.reverse) →
          L.IsChain (Climbs f) ∨ L.IsChain fun B C => Climbs f C.reverse B.reverse
  | [], _, _, _ => .inl .nil
  | [B], _, _, _ => .inl (.singleton B)
  | [B, C], _, _, h => by simpa using h
  | B :: C :: E :: L, hB, hd, h => by
    have h1 := climbs_or hcl (C :: E :: L) (fun X hX => hB X (by simp [hX])) (pairwise_cons.mp hd).2
      h.tail
    have h2 := (isChain_cons_cons.mp h).1
    have hBE : ∀ x ∈ B, ∀ y ∈ E, cl x ≠ cl y := (pairwise_cons.mp hd).1 E (by simp)
    have hC := (hB C (by simp)).2
    simp only [isChain_cons_cons] at h1 ⊢
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact .inl ⟨h2, h1⟩
    · exfalso
      obtain ⟨i, s, a1, a2⟩ := h2
      obtain ⟨j, u, a3, a4⟩ := h1.1
      rw [getLast?_reverse] at a1
      rw [head?_reverse] at a2
      have := hC _ (mem_of_mem_head? a1) _ (mem_of_mem_getLast? a3)
      refine hBE _ (mem_of_mem_getLast? a2) _ (mem_of_mem_head? a4) ?_
      rw [hcl, hcl] at this ⊢
      push_cast; rw [this]
    · exfalso
      obtain ⟨i, s, a1, a2⟩ := h2
      obtain ⟨j, u, a3, a4⟩ := h1.1
      rw [getLast?_reverse] at a3
      rw [head?_reverse] at a4
      have := hC _ (mem_of_mem_head? a2) _ (mem_of_mem_getLast? a4)
      refine hBE _ (mem_of_mem_getLast? a1) _ (mem_of_mem_head? a3) ?_
      rw [hcl, hcl] at this ⊢
      push_cast at this; exact add_right_cancel this
    · exact .inr ⟨h2, h1⟩

/-- The stretches of rails of a row: they meet all the cycles, and at most one each if there are no
more of them than cycles. -/
theorem cycles_met {cl : V → ZMod d} (hcl : ∀ i s, cl (f i s) = i) {L : List (List V)}
    (hL : ∀ B ∈ L, B ≠ [] ∧ B.IsChain D.Adj) (hall : ∀ x, x ∈ L.flatten) :
    (∀ B ∈ L, ∀ x ∈ B, ∀ y ∈ B, cl x = cl y) ∧ d ≤ L.length ∧
      (L.length ≤ d → L.Pairwise fun B C => ∀ x ∈ B, ∀ y ∈ C, cl x ≠ cl y) := by
  have : NeZero d := ⟨R.pos.ne'⟩
  have hD : ∀ x y, D.Adj x y → cl x = cl y := fun x y hxy => by
    obtain ⟨i, s, rfl⟩ := R.surj x
    rcases R.rail.mp hxy with rfl | rfl <;> rw [hcl, hcl]
  have h1 : ∀ B ∈ L, ∀ x ∈ B, ∀ y ∈ B, cl x = cl y := fun B hB => by
    have h2 := (hL B hB).2
    have : IsTrans V fun x y => cl x = cl y := ⟨fun _ _ _ => Eq.trans⟩
    have : Std.Symm fun x y => cl x = cl y := ⟨fun _ _ => Eq.symm⟩
    have h3 := isChain_iff_pairwise.mp (h2.imp fun x y => hD x y)
    intro x hx y hy
    exact Pairwise.forall_of_forall (R := fun x y => cl x = cl y) (fun _ _ => rfl) h3 hx hy
  obtain ⟨x₀⟩ : Nonempty V := ⟨f 0 0⟩
  let g : List V → ZMod d := fun B => cl (B.headD x₀)
  have hg : ∀ B ∈ L, ∀ x ∈ B, g B = cl x := fun B hB x hx => by
    refine h1 B hB _ ?_ x hx
    rcases B with _ | ⟨y, B⟩
    · simp at hx
    · simp
  have h2 : (L.map g).toFinset = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun z => ?_
    obtain ⟨B, hB, hx⟩ := mem_flatten.mp (hall (f (z.val : ℤ) 0))
    rw [mem_toFinset, mem_map]
    exact ⟨B, hB, by rw [hg B hB _ hx, hcl]; simp⟩
  have h3 : d ≤ L.length := by
    have := toFinset_card_le (L.map g)
    rwa [h2, Finset.card_univ, ZMod.card, length_map] at this
  refine ⟨h1, h3, fun h4 => ?_⟩
  have h5 : (L.map g).Nodup := by
    have h6 : (L.map g).dedup.length = d := by
      rw [← card_toFinset, h2, Finset.card_univ, ZMod.card]
    rw [← (dedup_sublist (L.map g)).eq_of_length (by rw [h6, length_map]; omega)]
    exact nodup_dedup _
  refine (pairwise_map.mp h5).imp_of_mem fun {B C} hB hC hBC x hx y hy e => hBC ?_
  rw [hg B hB x hx, hg C hC y hy, e]

/-- **A row changes cycle at least `d - 1` times.** -/
theorem le_joints {l : List V} (hl : IsHamPath G l) : d ≤ joints D l + 1 := by
  obtain ⟨cl, hcl⟩ := R.exists_cl
  have hne : l ≠ [] := ne_nil_of_mem (hl.2.1 (f 0 0))
  obtain ⟨h1, h2, -⟩ := Blocks.stretches_length (D := D) hne
  rw [← h2]
  exact (R.cycles_met hcl (fun _ => Blocks.stretches_spec) (by rw [h1]; exact hl.2.1)).2.1

/-- **A row that changes cycle only `d - 1` times has one run on each cycle.** -/
theorem exists_rowOf {l : List V} (hl : IsHamPath G l) (hj : joints D l < d) :
    ∃ i b es, es.length = d ∧ (l = rowOf f N i b es ∨ l.reverse = rowOf f N i b es) := by
  obtain ⟨cl, hcl⟩ := R.exists_cl
  have hne : l ≠ [] := ne_nil_of_mem (hl.2.1 (f 0 0))
  obtain ⟨h1, h2, -⟩ := Blocks.stretches_length (D := D) hne
  have hs : ∀ B ∈ Blocks.stretches D l, _ := fun _ => Blocks.stretches_spec
  generalize Blocks.stretches D l = L at h1 h2 hs
  subst h1
  obtain ⟨a1, a2, a3⟩ := R.cycles_met hcl hs hl.2.1
  have a3 := a3 (by omega)
  have hlen : L.length = d := by omega
  have hfull : ∀ B ∈ L, Full D cl B := fun B hB => by
    refine ⟨(hs B hB).1, (hs B hB).2, hl.1.sublist (sublist_flatten_of_mem hB),
      fun x hx y hxy => ?_⟩
    obtain ⟨C, hC, hy⟩ := mem_flatten.mp (hl.2.1 y)
    by_cases hBC : B = C
    · rwa [hBC]
    · exfalso
      have : Std.Symm fun B C : List V => ∀ x ∈ B, ∀ y ∈ C, cl x ≠ cl y :=
        ⟨fun _ _ hXY x hx y hy => (hXY y hy x hx).symm⟩
      exact Pairwise.forall (R := fun B C : List V => ∀ x ∈ B, ∀ y ∈ C, cl x ≠ cl y) a3 hB hC hBC
        x hx y hy hxy.symm
  have hch : L.IsChain fun B C => Climbs f B C ∨ Climbs f C.reverse B.reverse := by
    have h3 := ((isChain_flatten fun h => (hs [] h).1 rfl).mp hl.2.2).2
    refine isChain_iff_getElem.mpr fun n hn => ?_
    obtain ⟨x, hx⟩ := exists_last (hs _ (getElem_mem (by omega : n < L.length))).1
    obtain ⟨y, hy⟩ := exists_head (hs _ (getElem_mem hn)).1
    have h5 := isChain_iff_getElem.mp h3 n hn x hx y hy
    have h6 := pairwise_iff_getElem.mp a3 n (n + 1) (by omega) hn (by omega) x
      (mem_of_mem_getLast? hx) y (mem_of_mem_head? hy)
    obtain ⟨i, s, rfl⟩ := R.surj x
    rcases R.adj h5 with h7 | rfl | rfl
    · rcases R.rail.mp h7 with rfl | rfl <;> rw [hcl, hcl] at h6 <;> exact absurd rfl h6
    · exact .inl ⟨i, s, hx, hy⟩
    · exact .inr ⟨i - 1, s, by rw [getLast?_reverse]; exact hy,
        by rw [head?_reverse, sub_add_cancel]; exact hx⟩
  have finish : ∀ L' : List (List V), (∀ B ∈ L', Full D cl B) → L'.IsChain (Climbs f) →
      L'.length = d → ∃ i b es, es.length = d ∧ L'.flatten = rowOf f N i b es := by
    intro L' b1 b2 b3
    rcases L' with _ | ⟨B, L'⟩
    · have := R.pos; simp at b3; omega
    obtain ⟨x, hx⟩ := exists_head (b1 B (by simp)).1
    obtain ⟨i, b, rfl⟩ := R.surj x
    obtain ⟨es, b4, b5⟩ := R.climb hcl (B :: L') i b b1 b2 (by simpa using hx)
    exact ⟨i, b, es, b5.trans b3, b4⟩
  rcases climbs_or hcl L (fun B hB => ⟨hfull B hB, a1 B hB⟩) a3 hch with h4 | h4
  · obtain ⟨i, b, es, b1, b2⟩ := finish L hfull h4 hlen
    exact ⟨i, b, es, b1, .inl b2⟩
  · obtain ⟨i, b, es, b1, b2⟩ := finish (L.map List.reverse).reverse (fun B hB => by
        obtain ⟨C, hC, rfl⟩ := mem_map.mp (mem_reverse.mp hB)
        obtain ⟨c1, c2, c3, c4⟩ := hfull C hC
        refine ⟨by simpa using c1, isChain_reverse.mpr (c2.imp fun _ _ h => h.symm),
          nodup_reverse.mpr c3, fun x hx y hxy => ?_⟩
        exact mem_reverse.mpr (c4 x (mem_reverse.mp hx) y hxy))
      (isChain_reverse.mpr ((isChain_map _).mpr h4)) (by simpa using hlen)
    exact ⟨i, b, es, b1, .inr (by rw [← b2, reverse_flatten])⟩

/-- Two rows with one run on each cycle are linked. -/
theorem rowOf_tied (hh : d = 2 → ¬(N : ℤ) ∣ h + 1) {i j b c : ℤ} {es es' : List Bool}
    (h1 : es.length = d) (h2 : es'.length = d) :
    Tied G (rowOf f N i b es) (rowOf f N j c es') := by
  have h3 := R.three
  have w := R.weave
  obtain ⟨e, es, rfl⟩ := exists_cons_of_length_pos (h1 ▸ R.pos)
  obtain ⟨e', es', rfl⟩ := exists_cons_of_length_pos (h2 ▸ R.pos)
  rw [length_cons] at h1 h2
  rcases eq_or_ne es.length 0 with h0 | h0
  · -- one cycle: the rungs are not needed
    obtain rfl := length_eq_zero_iff.mp h0
    obtain rfl : es' = [] := length_eq_zero_iff.mp (by omega)
    obtain rfl : d = 1 := by simpa using h1.symm
    let g : ℤ → ℤ → V := fun i s => f 0 (s + i)
    have wg : Weave N G g :=
      ⟨h3, fun i s => by
          have := w.rail 0 (s + i)
          rwa [show s + i + 1 = s + 1 + i by ring] at this,
        fun i s => by
          have := w.turn 0 (s + i)
          rwa [show s + i + (N : ℤ) = s + N + i by ring] at this⟩
    have hg : ∀ i s, G.Adj (g i s) (g (i + 1) s) := fun i s => by
      have := w.rail 0 (s + i)
      rwa [add_assoc] at this
    have key : ∀ i b e, rowOf f N i b [e] = rowOf g N 0 (b + i * h) [e] := by
      intro i b e
      have h4 : ∀ a, up f i a N = up g 0 (a + i * h) N := fun a =>
        map_congr_left fun j _ => by
          have := R.wrap_mul 0 (a + j) i
          rw [Nat.cast_one, mul_one, zero_add] at this
          rw [this]; congr 1; ring
      cases e
      · simp only [rowOf, run, h4, show b + 1 + i * h = b + i * h + 1 by ring]
      · simp only [rowOf, run, h4]
    rw [key, key]
    exact (wg.fold hg 0 _ e [] (good_nil N) rfl 0).trans
      (wg.fold hg 0 _ e' [] (good_nil N) rfl 0).symm
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hr := R.rung (by omega)
    have hwrap : ∀ i s, f (i + (n + 2 : ℕ)) s = f i (s + h) := fun i s => by
      rw [← R.wrap]; congr 3; omega
    set ps := replicate (n + 1) 1 with hps
    have gp : Good N ps := good_ones h3 _
    have step : ∀ c, Tied G (nest f N c ps 0) (nest f N (c + 1) ps 0) := fun c => by
      obtain ⟨p, q, a1, a2, a3, a4, a5⟩ := w.switch hr hwrap (fun hn => hh (by omega)) c
      exact ((w.nest_all hr c (by simp [hps, a3]) gp a1 0 0).trans a5).trans
        (w.nest_all hr (c + 1) (by simp [hps, a4]) a2 gp 0 0)
    have all : ∀ k : ℤ, Tied G (nest f N 0 ps 0) (nest f N k ps 0) := by
      intro k
      induction k with
      | zero => exact .refl _
      | succ k ih => exact ih.trans (step _)
      | pred k ih =>
        have := step (-k - 1)
        rw [sub_add_cancel] at this
        exact ih.trans this.symm
    exact ((w.fold hr i b e es gp (by simp [hps, hn]) 0).trans ((all i).symm.trans (all j))).trans
      (w.fold hr j c e' es' gp (by rw [hps, length_replicate]; omega) 0).symm

/-- **The rows with the fewest rungs are linked.** -/
theorem linked {l l' : List V} (hl : IsHamPath G l) (hl' : IsHamPath G l') (hj : joints D l < d)
    (hj' : joints D l' < d) : Linked G l l' := by
  have main : ∀ {h : ℤ} {f : ℤ → ℤ → V}, Rails d N h G D f → (d = 2 → ¬(N : ℤ) ∣ h + 1) →
      Linked G l l' := by
    intro h f R hh
    obtain ⟨i, b, es, h1, h2⟩ := R.exists_rowOf hl hj
    obtain ⟨j, c, es', h3, h4⟩ := R.exists_rowOf hl' hj'
    have key := R.rowOf_tied hh (i := i) (j := j) (b := b) (c := c) h1 h3
    have h2 : Tied G l (rowOf f N i b es) := by
      rcases h2 with h2 | h2 <;> rw [← h2]
      · exact .refl _
      · exact .rev _
    have h4 : Tied G l' (rowOf f N j c es') := by
      rcases h4 with h4 | h4 <;> rw [← h4]
      · exact .refl _
      · exact .rev _
    exact ((h2.trans key).trans h4.symm).1
  by_cases hh : (N : ℤ) ∣ h + 1
  · refine main R.flip fun _ h' => ?_
    have : (N : ℤ) ≤ 2 := Int.le_of_dvd two_pos (by
      have := dvd_add hh h'
      rwa [show h + 1 + (-h + 1) = 2 by ring] at this)
    have := R.three
    omega
  · exact main R fun _ => hh

end Rails

/-! ### Two steps of a group -/

section Group

variable {A : Type*} [AddCommGroup A]

open AddSubgroup

/-- The notes reached by the steps `a` and `b`, as rail cycles: the rails are the steps `a`. -/
theorem rails_circulant [Finite A] {a b : A} (ha : 3 ≤ addOrderOf a)
    (hab : closure {a, b} = ⊤) :
    ∃ h, Rails (zmultiples a).index (addOrderOf a) h (circulantGraph {a, b}) (circulantGraph {a})
      fun i s => i • b + s • a := by
  obtain ⟨h, hh⟩ := mem_zmultiples_iff.mp ((zmultiples a).nsmul_index_mem b)
  have hsurj : ∀ x : A, ∃ i s : ℤ, x = i • b + s • a := fun x => by
    obtain ⟨s, i, hx⟩ := mem_closure_pair.mp (hab ▸ mem_top x)
    exact ⟨i, s, by rw [← hx, add_comm]⟩
  have hgen : addOrderOf (b : A ⧸ zmultiples a) = (zmultiples a).index := by
    refine addOrderOf_eq_card_of_forall_mem_zmultiples fun x => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i, s, rfl⟩ := hsurj x
    refine mem_zmultiples_iff.mpr ⟨i, ?_⟩
    have : ((s • a : A) : A ⧸ zmultiples a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (zsmul_mem_zmultiples a s)
    rw [QuotientAddGroup.mk_add, this, add_zero, QuotientAddGroup.mk_zsmul]
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hadj : ∀ x y : A, (circulantGraph {a}).Adj x y ↔ y = x + a ∨ y = x - a := fun x y => by
    simp only [circulantGraph_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h1 | h1⟩
      · exact .inr (by rw [← h1]; abel)
      · exact .inl (by rw [← h1]; abel)
    · rintro (rfl | rfl)
      · exact ⟨by simpa using ha0, .inr (by abel)⟩
      · exact ⟨fun e => ha0 (by simpa using e.symm), .inl (by abel)⟩
  have hsub : circulantGraph {a} ≤ circulantGraph {a, b} := fun x y => by
    simp only [circulantGraph_adj, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  refine ⟨h, Nat.pos_of_ne_zero (index_ne_zero_of_finite), ha, hsub, fun {i s x} => ?_,
    fun h2 i s => ?_, fun {i s x} hx => ?_, fun i s => ?_, fun {i j s u} e => ?_,
    fun {i s u} => ?_, hsurj⟩
  · rw [hadj, add_zsmul, sub_zsmul, one_zsmul, add_assoc, add_sub_assoc, sub_eq_add_neg (s • a)]
  · have hb : b ≠ 0 := by
      rintro rfl
      rw [QuotientAddGroup.mk_zero, addOrderOf_zero] at hgen
      omega
    simp only [circulantGraph_adj, Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨fun e => hb ?_, .inr (.inr ?_)⟩
    · simpa [add_zsmul] using e
    · rw [add_zsmul, one_zsmul]; abel
  · simp only [circulantGraph_adj, Set.mem_singleton_iff, Set.mem_insert_iff] at hx
    obtain ⟨h0, (h1 | h1) | (h1 | h1)⟩ := hx
    · exact .inl ((hadj _ _).mpr (.inr (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm)))
    · refine .inr (.inr ?_)
      rw [sub_smul, one_smul, sub_add_eq_add_sub, sub_eq_iff_eq_add.mp h1, add_sub_cancel_left]
    · exact .inl ((hadj _ _).mpr (.inl ((sub_eq_iff_eq_add.mp h1).trans (add_comm _ _))))
    · refine .inr (.inl ?_)
      rw [add_smul, one_smul, sub_eq_iff_eq_add.mp h1]; abel
  · rw [add_zsmul, natCast_zsmul, ← hh, add_zsmul]; abel
  · rw [← hgen, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
      QuotientAddGroup.eq_zero_iff]
    refine mem_zmultiples_iff.mpr ⟨u - s, ?_⟩
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, ← e]
  · rw [addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, sub_eq_zero, add_right_inj]

/-- Two steps that carry a row reach every note. -/
theorem closure_eq_top {a b : A} {l : List A} (hl : IsHamPath (circulantGraph {a, b}) l) :
    closure {a, b} = ⊤ := by
  have : IsTrans A fun x y => x - y ∈ closure {a, b} :=
    ⟨fun x y z h1 h2 => by simpa using add_mem h1 h2⟩
  have : Std.Symm fun x y : A => x - y ∈ closure {a, b} :=
    ⟨fun x y h => by simpa using neg_mem h⟩
  have h1 : l.IsChain fun x y => x - y ∈ closure {a, b} := hl.2.2.imp fun x y hxy => by
    obtain ⟨-, h | h⟩ := (circulantGraph_adj ..).mp hxy
    · exact subset_closure h
    · simpa using neg_mem (subset_closure h)
  refine eq_top_iff.mpr fun x _ => ?_
  have := Pairwise.forall_of_forall (R := fun x y => x - y ∈ closure {a, b})
    (fun x _ => by simp) (isChain_iff_pairwise.mp h1) (hl.2.1 x) (hl.2.1 0)
  simpa using this

/-- **A row uses the step `b` at least `d - 1` times**, `d` the index of the subgroup of `a`. -/
theorem index_le_joints [Finite A] {a b : A} (ha : 3 ≤ addOrderOf a) {l : List A}
    (hl : IsHamPath (circulantGraph {a, b}) l) :
    (zmultiples a).index ≤ joints (circulantGraph {a}) l + 1 := by
  obtain ⟨h, R⟩ := rails_circulant ha (closure_eq_top hl)
  exact R.le_joints hl

/-- **The rows that use one of the two steps the least are linked**: on a finite commutative group
with the steps `a` and `b`, two rows that use the step `b` only `d - 1` times each, `d` the index of
the subgroup of `a`, are linked by backbites, if `a` has order at least 3. -/
theorem linked_of_fewest_steps [Finite A] {a b : A} (ha : 3 ≤ addOrderOf a) {l l' : List A}
    (hl : IsHamPath (circulantGraph {a, b}) l) (hl' : IsHamPath (circulantGraph {a, b}) l')
    (hj : joints (circulantGraph {a}) l < (zmultiples a).index)
    (hj' : joints (circulantGraph {a}) l' < (zmultiples a).index) :
    Linked (circulantGraph {a, b}) l l' := by
  obtain ⟨h, R⟩ := rails_circulant ha (closure_eq_top hl)
  exact R.linked hl hl' hj hj'

/-- **On the note clock** of `n` notes with the steps `a` and `b`: the rows that use the step `b`
only `gcd n a - 1` times are linked, if `n` is at least three times that gcd. -/
theorem linked_of_fewest_steps_zmod {n a : ℕ} (hn : 0 < n) (ha : 3 * n.gcd a ≤ n) {b : ZMod n}
    {l l' : List (ZMod n)} (hl : IsHamPath (circulantGraph {(a : ZMod n), b}) l)
    (hl' : IsHamPath (circulantGraph {(a : ZMod n), b}) l')
    (hj : joints (circulantGraph {(a : ZMod n)}) l < n.gcd a)
    (hj' : joints (circulantGraph {(a : ZMod n)}) l' < n.gcd a) :
    Linked (circulantGraph {(a : ZMod n), b}) l l' := by
  have : NeZero n := ⟨hn.ne'⟩
  have hg : 0 < n.gcd a := Nat.gcd_pos_of_pos_left _ hn
  have ho : addOrderOf (a : ZMod n) = n / n.gcd a := ZMod.addOrderOf_coe a hn.ne'
  have hi : (zmultiples (a : ZMod n)).index = n.gcd a := by
    have h1 := (zmultiples (a : ZMod n)).card_mul_index
    rw [Nat.card_zmultiples, ho, Nat.card_zmod] at h1
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left n a)
    exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (by omega) hg) (h1.trans h2.symm)
  refine linked_of_fewest_steps ?_ hl hl' (by rwa [hi]) (by rwa [hi])
  rw [ho, Nat.le_div_iff_mul_le hg]
  exact ha

end Group

/-! ### Rings of layers -/

namespace Layers.Layered

variable {k m : ℕ} {t : ℤ} {f : ℤ → ℤ → V}

/-- The rails of a ring of layers make `gcd k t` cycles. -/
theorem rails (h : Layered k m t G D f) (hk : 0 < k) (hm : 3 ≤ m) :
    Rails (Int.gcd k t) (k / Int.gcd k t * m) (Int.gcdB k t * m) G D fun i s => f s i := by
  have hd : 0 < Int.gcd k t := Int.gcd_pos_of_ne_zero_left _ (by omega)
  obtain ⟨q, hq⟩ : Int.gcd k t ∣ k := by exact_mod_cast Int.gcd_dvd_left (a := (k : ℤ)) (b := t)
  have hq' : k / Int.gcd k t = q := Nat.div_eq_of_eq_mul_right hd hq
  have hm0 : (0 : ℤ) < m := by omega
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have turns : ∀ i l r : ℤ, f (i + r * m) l = f i (l + r * t) := by
    intro i l r
    induction r generalizing l with
    | zero => simp
    | succ r ih =>
      rw [show i + (r + 1) * (m : ℤ) = i + r * m + m by ring, h.turn, ih]; congr 1; ring
    | pred r ih =>
      have := h.turn (i + (-r - 1) * m) (l - t)
      rw [sub_add_cancel] at this
      rw [← this, show i + (-r - 1) * (m : ℤ) + m = i + -r * m by ring, ih]; congr 1; ring
  have heq : ∀ s u i j : ℤ, f s i = f u j ↔ ∃ r, s = u + r * m ∧ (k : ℤ) ∣ i + r * t - j := by
    intro s u i j
    have e1 : s = u + (s - u) % m + (s - u) / m * m := by
      have := Int.emod_add_mul_ediv (s - u) m; linear_combination -this
    have h1 := Int.emod_nonneg (s - u) hm0.ne'
    have h2 := Int.emod_lt_of_pos (s - u) hm0
    constructor
    · intro e
      rw [e1, turns, h.eq (by rw [abs_lt]; constructor <;> linarith)] at e
      exact ⟨(s - u) / m, by linarith [e.1], e.2⟩
    · rintro ⟨r, rfl, hr⟩
      rw [turns, h.eq (by simpa using hm0)]
      exact ⟨rfl, hr⟩
  have hgk : ((Int.gcd k t : ℕ) : ℤ) ∣ k := Int.gcd_dvd_left ..
  have hgt : ((Int.gcd k t : ℕ) : ℤ) ∣ t := Int.gcd_dvd_right ..
  rw [hq']
  refine ⟨hd, by nlinarith, fun x y hxy => ?_, h.rail, fun _ i s => h.adj.mpr (by simp),
    fun {i s x} hx => ?_, fun i s => ?_, fun {i j s u} e => ?_, fun {i s u} => ?_, fun x => ?_⟩
  · obtain ⟨i, l, rfl⟩ := h.surj x
    rcases h.rail.mp hxy with rfl | rfl <;> exact h.adj.mpr (by simp)
  · rcases h.adj.mp hx with e | e | e | e
    · exact .inl (h.rail.mpr (.inl e))
    · exact .inl (h.rail.mpr (.inr e))
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  · rw [heq]
    refine ⟨-Int.gcdB k t, by ring, Int.gcdA k t, ?_⟩
    linear_combination Int.gcd_eq_gcd_ab k t
  · obtain ⟨r, -, hr⟩ := (heq _ _ _ _).mp e
    have := dvd_sub (hgk.trans hr) (hgt.mul_left r)
    rwa [show i + r * t - j - r * t = i - j by ring] at this
  · rw [heq]
    have hk' : (k : ℤ) = Int.gcd k t * q := by exact_mod_cast hq
    obtain ⟨t', ht'⟩ := hgt
    have hdz : ((Int.gcd k t : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have hcop : IsCoprime (q : ℤ) t' := by
      refine ⟨Int.gcdA k t, Int.gcdB k t, mul_left_cancel₀ hdz ?_⟩
      have := Int.gcd_eq_gcd_ab k t
      linear_combination -this - Int.gcdA k t * hk' - Int.gcdB k t * ht'
    constructor
    · rintro ⟨r, hr, h1⟩
      have h2 : (q : ℤ) ∣ r := by
        refine hcop.dvd_of_dvd_mul_right ?_
        refine (mul_dvd_mul_iff_left hdz).mp ?_
        rw [← hk']
        convert h1 using 1
        linear_combination -r * ht'
      obtain ⟨x, rfl⟩ := h2
      exact ⟨x, by rw [hr]; push_cast; ring⟩
    · rintro ⟨x, hx⟩
      push_cast at hx
      refine ⟨q * x, by linear_combination hx, x * t', ?_⟩
      linear_combination q * x * ht' - x * t' * hk'
  · obtain ⟨i, l, rfl⟩ := h.surj x
    exact ⟨l, i, rfl⟩

/-- **On a ring of `m ≥ 3` layers of `k` notes, the rows with the fewest rungs are linked**: those
with `gcd k t - 1` rungs, `t` the turn of the ring. -/
theorem linked_of_fewest_rungs (h : Layered k m t G D f) (hk : 0 < k) (hm : 3 ≤ m) {l l' : List V}
    (hl : IsHamPath G l) (hl' : IsHamPath G l') (hj : joints D l < Int.gcd k t)
    (hj' : joints D l' < Int.gcd k t) : Linked G l l' :=
  (h.rails hk hm).linked hl hl' hj hj'

end Layers.Layered

end Backbite
