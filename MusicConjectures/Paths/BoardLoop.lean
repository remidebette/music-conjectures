module

public import MusicConjectures.Paths.BoardSwitching
public import MusicConjectures.Paths.LoopSwitch
public import Mathlib.Data.List.Nodup

/-!
# Switching a loop on a 4 × 5 board

`BoardSwitching.lean` finds a switching by a count on numbered ends, `LoopSwitch.lean` joins pieces
of a loop into a loop. Here the two are put together.

**Theorem** (`exists_switched_loop`). Let a loop run through the `9` lines of a `4 × 5` board, in any
order and directions, and let the two vertices at each place of the board be adjacent. Then some
switching, with at least `4` places, cuts the loop into pieces that make one loop with the new edges.
The new loop has the same vertices, and its edges are those of the pieces and one for each place of
the switching.

This is the lemma of the note `notes/problems/gillibert-fair-traversal.md` ("Many steps in N: every
p, with one class on the line") without the group: what is left for the theorem there is to find
enough boards without a common coset.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace BoardSwitching

open Finset LoopSwitch

/-- The place to which the loop goes on, in a list of `2 N` ends cut in pairs. -/
def nextVal (N i : ℕ) : ℕ :=
  if i % 2 = 1 then (if i + 1 < 2 * N then i + 1 else 0) else if i = 0 then 2 * N - 1 else i - 1

theorem nextVal_lt {N i : ℕ} (hi : i < 2 * N) : nextVal N i < 2 * N := by
  unfold nextVal; split_ifs <;> omega

/-- `nextVal` on the places. -/
def nextIdx (N : ℕ) (i : Fin (2 * N)) : Fin (2 * N) := ⟨nextVal N i, nextVal_lt i.2⟩

theorem nextIdx_nextIdx {N : ℕ} (i : Fin (2 * N)) : nextIdx N (nextIdx N i) = i := by
  obtain ⟨i, hi⟩ := i
  simp only [nextIdx, Fin.mk.injEq]
  obtain ⟨j, hj⟩ : ∃ j, j = nextVal N i := ⟨_, rfl⟩
  rw [← hj]
  unfold nextVal at hj ⊢
  split_ifs at hj ⊢ <;> omega

theorem nextIdx_ne {N : ℕ} (i : Fin (2 * N)) : nextIdx N i ≠ i := by
  obtain ⟨i, hi⟩ := i
  simp only [nextIdx, Ne, Fin.mk.injEq, nextVal]
  split_ifs <;> omega

theorem cross_cross (a : ℕ) : cross (cross a) = a := by
  unfold cross
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have h1 : (a + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (a - 1) % 2 = 0 := by omega
    simp [h, h1]
    omega

theorem cross_ne (a : ℕ) : cross a ≠ a := by
  unfold cross
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · simp [h]
  · simp [h]; omega

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := Nat.beq_eq ▸ Iff.rfl

/-- `follow` on a list cut in pairs. -/
theorem follow_eq (h : ℕ) : ∀ (n z : ℕ) (l : List ℕ), l.length = 2 * n → l.Nodup →
    ∀ i (hi : i < l.length), follow h l[i] z l =
      if i % 2 = 1 then l.getD (i + 1) h else if i = 0 then z else l.getD (i - 1) h
  | 0, z, l, hl, _, i, hi => by omega
  | n + 1, z, [], hl, _, i, hi => by simp at hi
  | n + 1, z, [_], hl, _, i, hi => by simp at hl; omega
  | n + 1, z, b :: c :: l, hl, hnd, 0, hi => by
    simp [follow]
  | n + 1, z, b :: c :: l, hl, hnd, 1, hi => by
    have hbc : c ≠ b := fun h0 => by simp [h0] at hnd
    have h1 : Nat.beq c b = false := by rw [Bool.eq_false_iff, Ne, beq_iff]; exact hbc
    cases l <;> simp [follow, h1]
  | n + 1, z, b :: c :: l, hl, hnd, i + 2, hi => by
    have hi' : i < l.length := by simpa using hi
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hmem : l[i] ∈ l := List.getElem_mem _
    have h1 : Nat.beq l[i] b = false := by
      rw [Bool.eq_false_iff, Ne, beq_iff]
      exact fun h0 => hnd.1 (List.mem_cons_of_mem _ (h0 ▸ hmem))
    have h2 : Nat.beq l[i] c = false := by
      rw [Bool.eq_false_iff, Ne, beq_iff]
      exact fun h0 => hnd.2.1 (h0 ▸ hmem)
    have ih := follow_eq h n c l (by simp at hl; omega) hnd.2.2 i hi'
    simp only [List.getElem_cons_succ, follow, h1, h2, Bool.cond_false, ih]
    rcases i with _ | i
    · simp
    · simp [show (i + 1 + 2) % 2 = (i + 1) % 2 by omega]

/-- A list of ends for which the walk of `closes` is a walk among `2 N` ends. -/
structure Ends (e : List ℕ) (N : ℕ) : Prop where
  len : e.length = 2 * N
  nodup : e.Nodup
  cross : ∀ a ∈ e, cross a ∈ e

/-- The place of the other end of the edge between the levels. -/
def crossIdx {e : List ℕ} {N : ℕ} (he : Ends e N) (i : Fin (2 * N)) : Fin (2 * N) :=
  ⟨e.idxOf (cross (e[i.1]'(by rw [he.len]; exact i.2))), 
    (List.idxOf_lt_length_iff.2 (he.cross _ (List.getElem_mem _))).trans_eq he.len⟩

theorem getElem_crossIdx {e : List ℕ} {N : ℕ} (he : Ends e N) (i : Fin (2 * N)) :
    e[(crossIdx he i).1]'(by rw [he.len]; exact (crossIdx he i).2) =
      BoardSwitching.cross (e[i.1]'(by rw [he.len]; exact i.2)) :=
  List.getElem_idxOf _

theorem crossIdx_crossIdx {e : List ℕ} {N : ℕ} (he : Ends e N) (i : Fin (2 * N)) :
    crossIdx he (crossIdx he i) = i :=
  Fin.ext ((he.nodup.getElem_inj_iff (hi := by rw [he.len]; exact (crossIdx he _).2)
    (hj := by rw [he.len]; exact i.2)).1 (by
      rw [getElem_crossIdx, getElem_crossIdx, cross_cross]))

theorem crossIdx_ne {e : List ℕ} {N : ℕ} (he : Ends e N) (i : Fin (2 * N)) :
    crossIdx he i ≠ i := fun h => by
  have h1 := getElem_crossIdx he i
  simp only [h] at h1
  exact cross_ne _ h1.symm

/-- If `walk` succeeds, the first end comes back after exactly that many crossings. -/
theorem walk_true {h : ℕ} {e : List ℕ} {N : ℕ} (he : Ends (h :: e) N) (hN : 0 < N) :
    ∀ (n : ℕ) (i : Fin (2 * N)),
      walk (h :: e) h (e.getLastD h) n ((h :: e)[i.1]'(by rw [he.len]; exact i.2)) = true →
        0 < n ∧ (∀ k, 0 < k → k < n → at' (crossIdx he) (nextIdx N) i k ≠ ⟨0, by omega⟩) ∧
          at' (crossIdx he) (nextIdx N) i n = ⟨0, by omega⟩
  | 0, i, hw => by simp [walk] at hw
  | n + 1, i, hw => by
    have hlen := he.len
    -- one step of `walk` is one step of the walk on places
    have hstep : follow h (BoardSwitching.cross ((h :: e)[i.1]'(by rw [hlen]; exact i.2)))
        (e.getLastD h) (h :: e) = (h :: e)[(nextIdx N (crossIdx he i)).1]'(by
          rw [hlen]; exact (nextIdx N (crossIdx he i)).2) := by
      rw [← getElem_crossIdx he i, follow_eq h N _ _ hlen he.nodup]
      have hj := (crossIdx he i).2
      generalize crossIdx he i = j at hj ⊢
      simp only [nextIdx, nextVal]
      split_ifs with h1 h2 h3
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      · have h4 : e.length = 2 * N - 1 := by simp at hlen; omega
        have h5 : e ≠ [] := fun h0 => by rw [h0] at h4; simp at h4; omega
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil h5, Option.getD_some,
          List.getLast_eq_getElem]
        simp only [show 2 * N - 1 = e.length - 1 + 1 by omega, List.getElem_cons_succ]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hsucc : ∀ k, at' (crossIdx he) (nextIdx N) i (k + 1) =
        at' (crossIdx he) (nextIdx N) (nextIdx N (crossIdx he i)) k := fun k =>
      Function.iterate_succ_apply _ _ _
    have hzero : ∀ j : Fin (2 * N), (h :: e)[j.1]'(by rw [hlen]; exact j.2) = h ↔
        j = ⟨0, by omega⟩ := fun j => by
      rw [Fin.ext_iff]
      exact he.nodup.getElem_inj_iff (hi := by rw [hlen]; exact j.2)
        (hj := by rw [hlen]; exact (⟨0, by omega⟩ : Fin (2 * N)).2)
    unfold walk at hw
    simp only [hstep] at hw
    by_cases h1 : nextIdx N (crossIdx he i) = ⟨0, by omega⟩
    · rw [(beq_iff _ _).2 ((hzero _).2 h1), Bool.cond_true, beq_iff] at hw
      subst hw
      exact ⟨one_pos, fun k h2 h3 => by omega, by rw [hsucc]; exact h1⟩
    · have h2 : Nat.beq ((h :: e)[(nextIdx N (crossIdx he i)).1]'(by
          rw [hlen]; exact (nextIdx N (crossIdx he i)).2)) h = false := by
        rw [Bool.eq_false_iff, Ne, beq_iff, hzero]; exact h1
      rw [h2, Bool.cond_false] at hw
      obtain ⟨h3, h4, h5⟩ := walk_true he hN n _ hw
      refine ⟨by omega, fun k hk hkn => ?_, by rw [hsucc]; exact h5⟩
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hsucc]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact h1
      · exact h4 k hk0 (by omega)

/-- The line of the board on which an end is. -/
def lineOf (a : ℕ) : ℕ := if a % 2 = 0 then 2 * (a / 2 / 4) else 2 * (a / 2 % 4) + 1

theorem IsSwitching.lineOf_eq {W : List (List ℕ)} (hW : IsSwitching W) {l a : ℕ} (hl : l < 9)
    (ha : a ∈ W.getD l []) : lineOf a = l ∧ a < 40 := by
  obtain ⟨h1, h2, -, -⟩ := hW
  unfold lineOf
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · obtain ⟨y, rfl⟩ : ∃ y, l = 2 * y := ⟨l / 2, by omega⟩
    obtain ⟨h3, h4⟩ := (h1 y (by omega)).2.2 a ha
    rw [ite_eq_left h3]; omega
  · obtain ⟨x, rfl⟩ : ∃ x, l = 2 * x + 1 := ⟨l / 2, by omega⟩
    obtain ⟨h3, h4, h5⟩ := (h2 x (by omega)).2.2 a ha
    rw [ite_eq_right (by omega)]; omega

theorem Pairs.even {d : ℕ} : ∀ {l : List ℕ}, Pairs d l → l.length % 2 = 0
  | [], _ => rfl
  | [_], h => h.elim
  | _ :: _ :: l, h => by have := Pairs.even h.2; simp only [List.length_cons]; omega

theorem mem_ends {W : List (List ℕ)} {o : List (ℕ × Bool)} {a : ℕ} :
    a ∈ ends W o ↔ ∃ l ∈ o.map Prod.fst, a ∈ W.getD l [] := by
  unfold ends
  simp only [List.mem_flatMap, List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  split_ifs <;> simp

/-- The ends of a switching along a loop through the nine lines, in any order and directions. -/
theorem IsSwitching.ends {W : List (List ℕ)} (hW : IsSwitching W) {o : List (ℕ × Bool)}
    (ho : (o.map Prod.fst).Perm (List.range 9)) : ∃ N, 4 ≤ N ∧ Ends (ends W o) N := by
  have hlt : ∀ b ∈ o, b.1 < 9 := fun b hb =>
    List.mem_range.1 (ho.mem_iff.1 (List.mem_map_of_mem hb))
  have hline : ∀ l < 9, (W.getD l []).length % 2 = 0 ∧ (W.getD l []).Nodup := fun l hl => by
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · obtain ⟨y, rfl⟩ : ∃ y, l = 2 * y := ⟨l / 2, by omega⟩
      have := hW.1 y (by omega)
      exact ⟨this.1.even, this.2.1⟩
    · obtain ⟨x, rfl⟩ : ∃ x, l = 2 * x + 1 := ⟨l / 2, by omega⟩
      have := hW.2.1 x (by omega)
      exact ⟨this.1.even, this.2.1⟩
  have hlen : (BoardSwitching.ends W o).length =
      ((List.range 9).map fun l => (W.getD l []).length).sum := by
    rw [← (ho.map fun l => (W.getD l []).length).sum_eq, List.map_map, BoardSwitching.ends,
      List.length_flatMap]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  have heven : (BoardSwitching.ends W o).length % 2 = 0 := by
    have : ∀ o' : List (ℕ × Bool), (∀ b ∈ o', b.1 < 9) →
        (BoardSwitching.ends W o').length % 2 = 0 := by
      intro o' ho'
      induction o' with
      | nil => rfl
      | cons b o' ih =>
        have h1 := ih fun c hc => ho' c (List.mem_cons_of_mem _ hc)
        have h2 := (hline b.1 (ho' b List.mem_cons_self)).1
        have h3 : (BoardSwitching.ends W (b :: o')).length =
            (W.getD b.1 []).length + (BoardSwitching.ends W o').length := by
          unfold BoardSwitching.ends
          rw [List.flatMap_cons, List.length_append]
          split_ifs <;> simp
        omega
    exact this o hlt
  have h8 := hW.2.2.2
  refine ⟨(BoardSwitching.ends W o).length / 2, by omega, by omega, ?_, fun a ha => ?_⟩
  · unfold BoardSwitching.ends
    refine List.nodup_flatMap.2 ⟨fun b hb => ?_, ?_⟩
    · split_ifs
      · exact (hline _ (hlt b hb)).2
      · exact List.nodup_reverse.2 (hline _ (hlt b hb)).2
    · have hnd : (o.map Prod.fst).Nodup := ho.nodup_iff.2 List.nodup_range
      refine (List.pairwise_map.1 hnd).imp_of_mem fun {b c} hb hc hbc => ?_
      intro a ha ha'
      refine hbc ?_
      have h1 : a ∈ W.getD b.1 [] := by
        dsimp only at ha; split_ifs at ha <;> simpa using ha
      have h2 : a ∈ W.getD c.1 [] := by
        dsimp only at ha'; split_ifs at ha' <;> simpa using ha'
      rw [← (hW.lineOf_eq (hlt b hb) h1).1, (hW.lineOf_eq (hlt c hc) h2).1]
  · obtain ⟨l, hl, hal⟩ := mem_ends.1 ha
    have hl9 := List.mem_range.1 (ho.mem_iff.1 hl)
    obtain ⟨h1, h2⟩ := hW.lineOf_eq hl9 hal
    have h3 := hW.2.2.1 (a / 2) (by omega)
    refine mem_ends.2 ⟨lineOf (cross a), ho.mem_iff.2 (List.mem_range.2 ?_), ?_⟩
    · have : cross a < 40 := by
        unfold cross
        rcases Nat.mod_two_eq_zero_or_one a with h | h
        · simp [h]; omega
        · simp [h]; omega
      unfold lineOf
      split_ifs <;> omega
    unfold lineOf at h1 ⊢
    unfold cross
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · rw [ite_eq_left h] at h1
      rw [h1, show 2 * (a / 2) = a by omega] at h3
      have h4 : (a + 1) % 2 ≠ 0 := by omega
      simpa [h, h4, show (a + 1) / 2 = a / 2 by omega, show 2 * (a / 2) = a by omega] using h3.1 hal
    · rw [ite_eq_right (by omega)] at h1
      rw [h1, show 2 * (a / 2) + 1 = a by omega] at h3
      have h4 : (a - 1) % 2 = 0 := by omega
      simpa [h, h4, show (a - 1) / 2 = a / 2 by omega, show 2 * (a / 2) = a - 1 by omega]
        using h3.2 hal

/-- A sum over the ends of the pieces counts each piece twice. -/
theorem sum_pieces {N : ℕ} (hN : 0 < N) (f : ℕ → ℕ) :
    ∑ i : Fin (2 * N), (if i.1 % 2 = 1 then f (i.1 / 2) else f (nextVal N i.1 / 2)) =
      2 * ∑ j ∈ range N, f j := by
  rw [Fin.sum_univ_eq_sum_range fun i => if i % 2 = 1 then f (i / 2) else f (nextVal N i / 2)]
  have h1 : ∀ M, ∑ i ∈ range (2 * M), (if i % 2 = 1 then f (i / 2) else f (nextVal N i / 2)) =
      ∑ j ∈ range M, (f (nextVal N (2 * j) / 2) + f j) := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
        ite_eq_right (by omega), ite_eq_left (by omega), show (2 * M + 1) / 2 = M by omega]
      ring
  rw [h1, sum_add_distrib, two_mul]
  congr 1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    congr 1
    unfold nextVal
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · congr 1
    unfold nextVal
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega

/-- **A loop can be switched on a `4 × 5` board.** A loop runs through the row `0` and then through
the other lines of the board, each once, in the order and directions `o`. `v` gives the vertices at
the ends `0, …, 39`, and the two at a place are related by `R`. Then there is a switching `W`, with
`N ≥ 4` places, as follows. Whenever `Q 0, …, Q (N - 1)` are the pieces left of the loop when the
edges of `W` are dropped, there is a list `L` of vertices whose neighbours are related by `R`, its
last vertex to its first as well. It has the vertices of the pieces, and its edges are those of the
pieces and one at each place of `W`, for the count `w` of edges. -/
theorem exists_switched_loop {o : List (ℕ × Bool)}
    (ho : (((0, true) :: o).map Prod.fst).Perm (List.range 9)) :
    ∃ W N, IsSwitching W ∧ 4 ≤ N ∧ Ends (ends W ((0, true) :: o)) N ∧
      ∀ {V : Type} [DecidableEq V] {R : V → V → Prop} (_ : ∀ x y, R x y → R y x) {v : ℕ → V}
        (_ : ∀ c < 20, R (v (2 * c)) (v (2 * c + 1))) {Q : ℕ → List V}
        (_ : ∀ j < N, (Q j).IsChain R)
        (_ : ∀ j < N, (Q j).head? = some (v ((ends W ((0, true) :: o)).getD (2 * j + 1) 0)))
        (_ : ∀ j < N, (Q j).getLast? =
          some (v ((ends W ((0, true) :: o)).getD (nextVal N (2 * j + 1)) 0)))
        {w : V → V → ℕ} (_ : ∀ x y, w x y = w y x),
        ∃ (L : List V) (a b : V), L.IsChain R ∧ L.head? = some a ∧ L.getLast? = some b ∧ R b a ∧
          (∀ x, L.count x = ∑ j ∈ range N, (Q j).count x) ∧
            2 * (edgeSum w L + w b a) = 2 * ∑ j ∈ range N, edgeSum w (Q j) +
              ((ends W ((0, true) :: o)).map fun a => w (v a) (v (cross a))).sum := by
  have ho' : (0 :: o.map Prod.fst).Perm (List.range 9) := ho
  have hnd := List.nodup_cons.1 (ho'.nodup_iff.2 List.nodup_range)
  obtain ⟨W, hW, hcl⟩ := exists_closes hnd.2 fun l => by
    have h1 := ho'.mem_iff (a := l)
    rw [List.mem_cons, List.mem_range] at h1
    refine ⟨fun h2 => ⟨Nat.pos_of_ne_zero fun h3 => hnd.1 (h3 ▸ h2), h1.1 (Or.inr h2)⟩,
      fun h2 => (h1.2 h2.2).resolve_left (by omega)⟩
  obtain ⟨N, hN4, hE⟩ := hW.ends ho
  refine ⟨W, N, hW, hN4, hE, ?_⟩
  intro V _ R hR v hv Q hQ hhead hlast w hw
  have h40 : ∀ a ∈ ends W ((0, true) :: o), a < 40 := fun a ha => by
    obtain ⟨l, hl, hal⟩ := mem_ends.1 ha
    exact (hW.lineOf_eq (List.mem_range.1 (ho.mem_iff.1 hl)) hal).2
  unfold closes at hcl
  generalize ends W ((0, true) :: o) = e at hcl hE hhead hlast h40 ⊢
  rcases e with _ | ⟨h, e⟩
  · simp at hcl
  have hlen := hE.len
  simp only [show (e.length + 1) / 2 = N by rw [List.length_cons] at hlen; omega] at hcl
  obtain ⟨-, hret, hend⟩ := walk_true hE (by omega) N ⟨0, by omega⟩ hcl
  have hget : ∀ i (hi : i < 2 * N), (h :: e).getD i 0 = (h :: e)[i]'(by rw [hlen]; exact hi) :=
    fun i hi => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨v', hv'⟩ : ∃ v' : Fin (2 * N) → V, ∀ i, v' i =
      v ((h :: e)[i.1]'(by rw [hlen]; exact i.2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin (2 * N) → List V, ∀ i, P i =
      if i.1 % 2 = 1 then Q (i.1 / 2) else (Q (nextVal N i.1 / 2)).reverse := ⟨_, fun _ => rfl⟩
  have hnn : ∀ i : Fin (2 * N), nextVal N (nextVal N i.1) = i.1 := fun i =>
    congrArg Fin.val (nextIdx_nextIdx i)
  have hpar : ∀ i : Fin (2 * N), (nextVal N i.1 % 2 = 1 ↔ i.1 % 2 = 0) := fun i => by
    have := i.2
    obtain ⟨j, hj⟩ : ∃ j, j = nextVal N i.1 := ⟨_, rfl⟩
    rw [← hj]
    unfold nextVal at hj
    split_ifs at hj <;> omega
  have hv'α : ∀ i, v' (crossIdx hE i) = v (cross ((h :: e)[i.1]'(by rw [hlen]; exact i.2))) :=
    fun i => by rw [hv', getElem_crossIdx]
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := exists_loop (α := crossIdx hE) (β := nextIdx N)
    (crossIdx_crossIdx hE) (crossIdx_ne hE) nextIdx_nextIdx nextIdx_ne (h := ⟨0, by omega⟩)
    (Fintype.card_fin _) (by omega) hret hend (R := R) (v := v') (P := P)
    (fun i => by
      have hi := i.2
      have hi' := nextVal_lt i.2
      rw [hP]
      split_ifs
      · exact hQ _ (by omega)
      · rw [List.isChain_reverse]
        exact (hQ _ (by omega)).imp fun x y hxy => hR _ _ hxy)
    (fun i => by
      have hi := i.2
      have hi' := nextVal_lt i.2
      rw [hP, hv', ← hget i.1 i.2]
      split_ifs with h6
      · rw [hhead _ (by omega), show 2 * (i.1 / 2) + 1 = i.1 by omega]
      · have h7 := (hpar i).2 (by omega)
        rw [List.head?_reverse, hlast _ (by omega),
          show 2 * (nextVal N i.1 / 2) + 1 = nextVal N i.1 by omega, hnn])
    (fun i => by
      rw [hP, hP]
      simp only [nextIdx, hnn]
      have h6 := hpar i
      by_cases h7 : i.1 % 2 = 1
      · rw [ite_eq_right (fun h8 => by have := h6.1 h8; omega), ite_eq_left h7]
      · rw [ite_eq_left (h6.2 (by omega)), ite_eq_right h7, List.reverse_reverse])
    (fun i => by
      rw [hv'α, hv']
      have h6 := h40 _ (List.getElem_mem (l := h :: e) (n := i.1) (by rw [hlen]; exact i.2))
      generalize (h :: e)[i.1]'(by rw [hlen]; exact i.2) = a at h6 ⊢
      have h7 := hv (a / 2) (by omega)
      unfold cross
      rcases Nat.mod_two_eq_zero_or_one a with h8 | h8
      · rw [show 2 * (a / 2) = a by omega] at h7
        simpa [h8] using h7
      · rw [show 2 * (a / 2) + 1 = a by omega, show 2 * (a / 2) = a - 1 by omega] at h7
        simpa [h8] using hR _ _ h7) hw
  have hsum : ∀ g : List V → ℕ, (∀ l, g l.reverse = g l) →
      ∑ i, g (P i) = 2 * ∑ j ∈ range N, g (Q j) := fun g hg => by
    rw [← sum_pieces (by omega) fun j => g (Q j)]
    refine sum_congr rfl fun i _ => ?_
    rw [hP]
    split_ifs
    · rfl
    · exact hg _
  refine ⟨L, _, _, h1, h2, h3, ?_, fun x => ?_, ?_⟩
  · rw [hv'α, hv']
    have h6 := h40 h List.mem_cons_self
    have h7 := hv (h / 2) (by omega)
    simp only [List.getElem_cons_zero]
    unfold cross
    rcases Nat.mod_two_eq_zero_or_one h with h8 | h8
    · rw [show 2 * (h / 2) = h by omega] at h7
      simpa [h8] using h7
    · rw [show 2 * (h / 2) + 1 = h by omega, show 2 * (h / 2) = h - 1 by omega] at h7
      simpa [h8] using hR _ _ h7
  · have h6 := (h4 x).trans (hsum (fun l => l.count x) fun l => List.count_reverse)
    omega
  · rw [h5, hsum _ (edgeSum_reverse hw)]
    congr 1
    have h6 : ∀ (l : List ℕ) (M : ℕ) (hl : l.length = M) (f : ℕ → ℕ),
        ∑ i : Fin M, f (l[i.1]'(by rw [hl]; exact i.2)) = (l.map f).sum := by
      rintro l M rfl f
      exact Fin.sum_univ_fun_getElem l f
    rw [← h6 _ _ hlen fun a => w (v a) (v (cross a))]
    exact sum_congr rfl fun i _ => by rw [hv'α, hv']

end BoardSwitching
