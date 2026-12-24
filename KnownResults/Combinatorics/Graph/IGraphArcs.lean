module

public import KnownResults.Combinatorics.Graph.IGraphPart

/-!
# A Hamilton cycle of an I-graph from a list of arcs

When both steps `a` and `b` of an I-graph generate everything, each copy of the notes is one cycle: `0, a, 2a, …` in the
first copy and `0, b, 2b, …` in the second one. A Hamilton cycle is then a closed row of arcs, taken in turn from the first
cycle and from the second one, each arc ending on the note where the next one starts.

* `SimpleGraph.arcNote`: the note at place `i` of one of the two cycles.
* **`SimpleGraph.isHamiltonian_of_arcs`**: arcs that share no place, cover both cycles, and match at their ends give a
  Hamilton cycle. Only inequalities between places, and one equation between notes for each pair of ends, are left to check.

**Source.** Ours. The idea to follow the outer and inner edges between the vertices where the cycle turns is that of
S. Bonvicini and T. Pisanski, "A novel characterization of cubic Hamiltonian graphs via the associated quartic graphs",
*Ars Math. Contemp.* 12 (2017), 1–24, Theorem 2.2 and Section 6, pp. 15–20.
-/

@[expose] public section

namespace SimpleGraph

variable {n : ℕ} {a b : ZMod n}

/-- The note at place `i`: `i • a` in the first copy (`false`), `i • b` in the second one (`true`). -/
def arcNote (a b : ZMod n) (e : Bool) (i : ℕ) : ZMod n := i • (bif e then b else a)

private def arcVertex (a b : ZMod n) (e : Bool) (i : ℕ) : ZMod n ⊕ ZMod n :=
  bif e then .inr (arcNote a b e i) else .inl (arcNote a b e i)

private theorem addOrderOf_eq_of_isUnit [NeZero n] {c : ZMod n} (hc : IsUnit c) : addOrderOf c = n := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.2 (by simp)) ?_
  have h := addOrderOf_nsmul_eq_zero c
  rw [nsmul_eq_mul, hc.mul_left_eq_zero] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

private theorem arcNote_inj [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {e : Bool} {m i j : ℕ} (hi : m ≤ i) (hij : i < j)
    (hj : j < m + n) : arcNote a b e i ≠ arcNote a b e j := by
  intro h
  have hc : addOrderOf (bif e then b else a) = n := by cases e <;> exact addOrderOf_eq_of_isUnit ‹_›
  have h1 : (j - i) • (bif e then b else a) = 0 := by
    have h2 : arcNote a b e j = (j - i) • (bif e then b else a) + arcNote a b e i := by
      rw [arcNote, arcNote, ← add_nsmul, Nat.sub_add_cancel hij.le]
    rw [← h] at h2
    exact right_eq_add.1 h2
  have h3 := Nat.le_of_dvd (by omega) (addOrderOf_dvd_iff_nsmul_eq_zero.2 h1)
  omega

private theorem arcVertex_inj [NeZero n] (ha : IsUnit a) (hb : IsUnit b) {e e' : Bool} {m i j : ℕ}
    (h : arcVertex a b e i = arcVertex a b e' j) (hm : e = e' → (m ≤ i ∧ i < m + n) ∧ m ≤ j ∧ j < m + n) :
    e = e' ∧ i = j := by
  obtain rfl : e = e' := by cases e <;> cases e' <;> simp [arcVertex] at h ⊢
  refine ⟨rfl, ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hm rfl
  have h5 : arcNote a b e i = arcNote a b e j := by cases e <;> simpa [arcVertex] using h
  rcases lt_trichotomy i j with h6 | h6 | h6
  · exact absurd h5 (arcNote_inj ha hb h1 h6 h4)
  · exact h6
  · exact absurd h5.symm (arcNote_inj ha hb h3 h6 h2)

/-- **A Hamilton cycle from a list of arcs.** Arc number `t ≤ l` is on the cycle `e t`, from place `p t` to place `q t`,
and is followed backwards when `f t` is true. The places of the cycle `e` are counted from `m e`. -/
theorem isHamiltonian_of_arcs [NeZero n] (hn : 2 ≤ n) (ha : IsUnit a) (hb : IsUnit b) {l : ℕ} {e f : ℕ → Bool}
    {p q : ℕ → ℕ} (m : Bool → ℕ) (hwin : ∀ t ≤ l, m (e t) ≤ p t ∧ p t ≤ q t ∧ q t < m (e t) + n)
    (hdis : ∀ t t', t < t' → t' ≤ l → e t = e t' → q t < p t' ∨ q t' < p t)
    (hcov : ∀ c i, m c ≤ i → i < m c + n → ∃ t ≤ l, e t = c ∧ p t ≤ i ∧ i ≤ q t)
    (hadj : ∀ t < l, e (t + 1) = !e t ∧ arcNote a b (e t) (bif f t then p t else q t) =
      arcNote a b (e (t + 1)) (bif f (t + 1) then q (t + 1) else p (t + 1)))
    (hclose : e 0 = !e l ∧ arcNote a b (e l) (bif f l then p l else q l) =
      arcNote a b (e 0) (bif f 0 then q 0 else p 0)) :
    (bicirculant {a} {0} {b}).IsHamiltonian := by
  let Z : ℕ → Set (ZMod n ⊕ ZMod n) := fun t => {v | ∃ i, p t ≤ i ∧ i ≤ q t ∧ arcVertex a b (e t) i = v}
  let x : ℕ → ZMod n ⊕ ZMod n := fun t => arcVertex a b (e t) (bif f t then q t else p t)
  let y : ℕ → ZMod n ⊕ ZMod n := fun t => arcVertex a b (e t) (bif f t then p t else q t)
  have hstep : ∀ c i, arcNote a b c (i + 1) ≠ arcNote a b c i := fun c i h =>
    arcNote_inj ha hb (m := i) le_rfl (Nat.lt_succ_self i) (by omega) h.symm
  have harc : ∀ t, t ≤ l → ∃ E, PathOn (bicirculant {a} {0} {b}) (Z t) E (x t) (y t) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hwin t ht
    obtain ⟨E, hE⟩ := PathOn.ofSeq (G := bicirculant {a} {0} {b}) (w := arcVertex a b (e t)) h2
      (fun i _ _ => by
        have h4 := hstep (e t) i
        have h5 : arcNote a b (e t) (i + 1) - arcNote a b (e t) i = bif e t then b else a := by
          rw [arcNote, arcNote, succ_nsmul, add_sub_cancel_left]
        cases h6 : e t <;> rw [h6] at h4 h5
        · exact ⟨h4.symm, .inl h5⟩
        · exact ⟨h4.symm, .inl h5⟩)
      fun i j hi hij hj h => by
        have := (arcVertex_inj ha hb (m := m (e t)) h fun _ => ⟨⟨by omega, by omega⟩, by omega, by omega⟩).2
        omega
    cases h6 : f t
    · exact ⟨E, by simpa only [x, y, h6, Bool.cond_false] using hE⟩
    · exact ⟨E, by simpa only [x, y, h6, Bool.cond_true] using hE.symm⟩
  choose! D hD using harc
  have hspoke : ∀ {c c' : Bool} {i j : ℕ}, c' = !c → arcNote a b c i = arcNote a b c' j →
      (bicirculant {a} {0} {b}).Adj (arcVertex a b c i) (arcVertex a b c' j) := by
    rintro c c' i j rfl h
    cases c
    · exact sub_eq_zero.2 h.symm
    · exact sub_eq_zero.2 h
  obtain ⟨E, hE, -⟩ := PathOn.chain hD (fun t t' h1 h2 => Set.disjoint_left.2 fun v ⟨i, h3, h4, h5⟩ ⟨j, h6, h7, h8⟩ => by
      obtain ⟨w1, w2, w3⟩ := hwin t (by omega)
      obtain ⟨w4, w5, w6⟩ := hwin t' h2
      obtain ⟨h9, rfl⟩ := arcVertex_inj ha hb (m := m (e t)) (h5.trans h8.symm) fun h => by
        rw [← h] at w4 w6; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      have := hdis t t' h1 h2 h9
      omega) fun t ht => hspoke (hadj t ht).1 (hadj t ht).2
  have hall : ∀ v, v ∈ {v | ∃ t ≤ l, v ∈ Z t} := fun v => by
    have key : ∀ (c : Bool) (z : ZMod n), ∃ t ≤ l, e t = c ∧
        ∃ i, p t ≤ i ∧ i ≤ q t ∧ arcNote a b c i = z := fun c z => by
      obtain ⟨u, hu⟩ : ∃ u : ZMod n, u * (bif c then b else a) = z := by
        have hc : IsUnit (bif c then b else a) := by cases c <;> assumption
        obtain ⟨d, hd⟩ := hc.exists_left_inv
        exact ⟨z * d, by rw [mul_assoc, hd, mul_one]⟩
      -- the place in the window with the residue `u`
      let i := m c + (u - (m c : ZMod n)).val
      obtain ⟨t, ht, h1, h2, h3⟩ := hcov c i (Nat.le_add_right _ _) (Nat.add_lt_add_left (ZMod.val_lt _) _)
      refine ⟨t, ht, h1, i, h2, h3, ?_⟩
      rw [arcNote, nsmul_eq_mul, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel, hu]
    rcases v with v | v
    · obtain ⟨t, ht, h1, i, h2, h3, h4⟩ := key false v
      exact ⟨t, ht, i, h2, h3, by rw [h1]; exact congrArg _ h4⟩
    · obtain ⟨t, ht, h1, i, h2, h3, h4⟩ := key true v
      exact ⟨t, ht, i, h2, h3, by rw [h1]; exact congrArg _ h4⟩
  obtain ⟨w, hw, hX, hwE⟩ := hE
  have hlen : w.length = n + n - 1 := by
    rw [(hw.isHamiltonian_of_mem fun v => (hX v).2 (hall v)).length_eq, Fintype.card_sum, ZMod.card]
  refine (PathOn.close (X := Set.univ) (E := E) ⟨w, hw, fun v => ⟨fun _ => trivial, fun _ => (hX v).2 (hall v)⟩, hwE⟩
    (hspoke hclose.1 hclose.2) fun h => ?_).isHamiltonian
  have h1 : s(x 0, y l) ∈ w.edges := by rw [Sym2.eq_swap]; exact (hwE _).2 h
  have := hw.length_eq_one_of_mem_edges h1
  omega

end SimpleGraph
