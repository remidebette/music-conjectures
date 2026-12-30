module

public import MusicConjectures.Paths.SharedGaps
public import MusicConjectures.Paths.WrapLayers

/-!
# Many exchanges of one cycle in two gaps

Several layers have the same Hamilton cycles, and a steep colour leads from layer to layer. To join
the tours of the steep colour, a cycle exchanges an edge with it, in the gap between two layers
(`Layers.lean`). In the files before this one, a cycle makes one exchange at most in each gap, so
that many tours need many layers. Here one cycle makes as many exchanges as one likes in two gaps in
a row, between three layers.

The exchanges are taken in the order in which the cycle passes them: they go in the first gap and in
the second one in turn. Three copies of the cycle, one on each layer, are cut at these places and
joined to each other there. If the number of exchanges is even, the three stay in one piece, even if
the third copy has one cut more, for the exchange in the next gap.

* `zigzag`: this statement on three circles, and `zigzag_run` on three copies of a closed run.
* `State.isHamiltonDecomposableInto_several`: all exchanges made, several edges of a cycle in one
  gap allowed; each cycle has to be in one piece.
* `connected_zigzag`, `connected_single`: it is, for a cycle with a zigzag in the two first gaps and
  one exchange in each other gap, and for a cycle with one exchange in each gap.

`ZigzagTours.lean` finds the exchanges. The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

section zigzag

variable {α : Type*} {N : ℕ}

/-- Going round a circle of `N` places: what changes at one step at most does not change. -/
theorem const_of_round {G : ℕ → α} (per : ∀ i, G (i + N) = G i) (N0 : 0 < N) (w : ℕ)
    (h : ∀ i, i % N ≠ w % N → G i = G (i + 1)) (i j : ℕ) : G i = G j := by
  have mult : ∀ q i, G (i + q * N) = G i := fun q => by
    induction q with
    | zero => simp
    | succ q ih => intro i; rw [add_mul, one_mul, ← add_assoc, per, ih]
  have mod : ∀ i, G i = G (i % N) := fun i => by
    conv_lhs => rw [← Nat.mod_add_div' i N, mult]
  have key : ∀ l < N, G (w % N + 1 + l) = G (w % N + 1) := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      rw [← ih (by omega), ← add_assoc]
      refine (h _ fun k => ?_).symm
      have h1 := Nat.mod_lt w N0
      rcases Nat.lt_or_ge (w % N + 1 + l) N with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at k; omega
      · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at k; omega
  have all : ∀ i, G i = G (w % N + 1) := fun i => by
    rw [mod]
    have h1 := Nat.mod_lt w N0
    have h2 := Nat.mod_lt i N0
    rcases Nat.lt_or_ge (w % N) (i % N) with h3 | h3
    · rw [← key (i % N - (w % N + 1)) (by omega)]
      congr 1
      omega
    · rw [← per (i % N), ← key (i % N + N - (w % N + 1)) (by omega)]
      congr 1
      omega
  rw [all i, all j]

/-- Nothing changes from `a` to `b`, if it does not at the steps between. -/
theorem const_between {G : ℕ → α} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → G i = G (i + 1)) : G a = G b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => exact (ih fun i h1 h2 => h i h1 (by omega)).trans (h b hb (by omega))

/-- **The zigzag.** Three copies of a circle of `N` places, `G 0`, `G 1` and `G 2`, are cut at the
places `X 0 < X 1 < …`: the copies 0 and 1 at those of even number, 1 and 2 at those of odd number,
and joined to each other there. The copy 2 has one cut more, at `w`. All is in one piece. -/
theorem zigzag {G : ℕ → ℕ → α} (per : ∀ g i, G g (i + N) = G g i) (N0 : 0 < N) {X : ℕ → ℕ}
    (mono : StrictMono X) {k : ℕ} (k0 : 0 < k) (perX : ∀ j, X (j + 2 * k) = X j + N) {w : ℕ}
    (h0 : ∀ i, (∀ j, i ≠ X (2 * j)) → G 0 i = G 0 (i + 1))
    (h1 : ∀ i, (∀ j, i ≠ X j) → G 1 i = G 1 (i + 1))
    (h2 : ∀ i, (∀ j, i ≠ X (2 * j + 1)) → i % N ≠ w % N → G 2 i = G 2 (i + 1))
    (v0 : ∀ j, G 0 (X (2 * j)) = G 1 (X (2 * j)) ∧ G 0 (X (2 * j) + 1) = G 1 (X (2 * j) + 1))
    (v1 : ∀ j, G 1 (X (2 * j + 1)) = G 2 (X (2 * j + 1)) ∧
      G 1 (X (2 * j + 1) + 1) = G 2 (X (2 * j + 1) + 1)) :
    ∀ g ≤ 2, ∀ i, G g i = G 1 0 := by
  have lt : ∀ {a b}, X a < X b ↔ a < b := mono.lt_iff_lt
  -- the middle copy, from one cut to the next
  have mid : ∀ j, G 1 (X j + 1) = G 1 (X (j + 1)) := fun j =>
    const_between (lt.2 (Nat.lt_succ_self j)) fun i i1 i2 => h1 i fun l k => by
      subst k
      have := lt.1 (Nat.lt_of_succ_le i1)
      have := lt.1 i2
      omega
  -- over an odd cut on the copy 0
  have odd : ∀ j, G 1 (X (2 * j + 1)) = G 1 (X (2 * j + 1) + 1) := fun j => by
    rw [← mid (2 * j), ← (v0 j).2, mid (2 * j + 1), show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
      ← (v0 (j + 1)).1]
    refine const_between (lt.2 (by omega)) fun i i1 i2 => h0 i fun l k => ?_
    subst k
    have := lt.1 (Nat.lt_of_succ_le i1)
    have := lt.1 i2
    omega
  -- over an even cut on the copy 2, if the last cut is not there
  have even : ∀ j, (∀ i, X (2 * j + 1) < i → i < X (2 * j + 3) → i % N ≠ w % N) →
      G 1 (X (2 * j + 2)) = G 1 (X (2 * j + 2) + 1) := fun j hj => by
    rw [← mid (2 * j + 1), (v1 j).2, mid (2 * j + 2), show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by ring,
      (v1 (j + 1)).1]
    refine const_between (lt.2 (by omega)) fun i i1 i2 => h2 i (fun l k => ?_)
      (hj i (Nat.lt_of_succ_le i1) (by simpa [mul_add] using i2))
    subst k
    have := lt.1 (Nat.lt_of_succ_le i1)
    have := lt.1 i2
    omega
  have shift : ∀ q j, X (j + 2 * (k * q)) = X j + q * N := fun q j => by
    induction q with
    | zero => simp
    | succ q ih => rw [show j + 2 * (k * (q + 1)) = j + 2 * (k * q) + 2 * k by ring, perX, ih]; ring
  -- so the middle copy is in one piece
  have one : ∀ i i', G 1 i = G 1 i' := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, ∀ j, (∃ i, X (2 * j + 1) < i ∧ i < X (2 * j + 3) ∧ i % N = w % N) →
        X (2 * j + 2) % N = w₀ % N := by
      by_cases ex : ∃ j i, X (2 * j + 1) < i ∧ i < X (2 * j + 3) ∧ i % N = w % N
      swap
      · exact ⟨0, fun j h => absurd ⟨j, h⟩ ex⟩
      obtain ⟨j₀, i₀, a1, a2, a3⟩ := ex
      refine ⟨X (2 * j₀ + 2), fun j ⟨i, b1, b2, b3⟩ => ?_⟩
      have key : ∀ {j j' i i'}, X (2 * j + 1) < i → i < X (2 * j + 3) → X (2 * j' + 1) < i' →
          i' < X (2 * j' + 3) → i % N = i' % N → i ≤ i' →
          X (2 * j' + 2) % N = X (2 * j + 2) % N := by
        intro j j' i i' b1 b2 a1 a2 e le
        obtain ⟨q, hq⟩ : ∃ q, i' = i + q * N := by
          obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' le).1 e
          exact ⟨q, by rw [mul_comm] at hq; omega⟩
        have s1 := shift q (2 * j + 1)
        have s2 := shift q (2 * j + 3)
        have c1 : X (2 * j' + 1) < X (2 * j + 3 + 2 * (k * q)) := by omega
        have c2 : X (2 * j + 1 + 2 * (k * q)) < X (2 * j' + 3) := by omega
        have c1 := lt.1 c1
        have c2 := lt.1 c2
        obtain rfl : j' = j + k * q := by omega
        rw [show 2 * (j + k * q) + 2 = 2 * j + 2 + 2 * (k * q) by ring, shift,
          Nat.add_mul_mod_self_right]
      rcases Nat.le_total i₀ i with h | h
      · exact key a1 a2 b1 b2 (a3.trans b3.symm) h
      · exact (key b1 b2 a1 a2 (b3.trans a3.symm) h).symm
    refine const_of_round (per 1) N0 w₀ fun i hi => ?_
    by_cases cut : ∃ l, i = X l
    swap
    · exact h1 i fun l h => cut ⟨l, h⟩
    obtain ⟨l, rfl⟩ := cut
    rcases Nat.even_or_odd' l with ⟨j, rfl | rfl⟩
    · obtain ⟨j', hj'⟩ : ∃ j', 2 * j' + 2 = 2 * j + 2 * k := ⟨j + k - 1, by omega⟩
      have h := even j' fun i i1 i2 i3 => hi (by
        rw [← hw₀ j' ⟨i, i1, i2, i3⟩, hj', perX, Nat.add_mod_right])
      rwa [hj', perX, per, add_right_comm, per] at h
    · exact odd j
  have far : ∀ i, i ≤ X i := mono.id_le
  intro g hg i
  obtain rfl | rfl | rfl : g = 0 ∨ g = 1 ∨ g = 2 := by omega
  · have ex : ∃ j, i ≤ X (2 * j) := ⟨i, (far i).trans (mono.monotone (by omega))⟩
    rw [const_between (Nat.find_spec ex) fun l l1 l2 => h0 l fun j h => ?_, (v0 _).1]
    · exact one _ _
    · subst h
      have := lt.1 l2
      exact Nat.find_min ex (m := j) (by omega) l1
  · exact one _ _
  · -- far enough from 0, so that there is a cut before
    obtain ⟨i', hi', e⟩ : ∃ i', X 1 < i' ∧ G 2 i = G 2 i' := by
      have : ∀ q, G 2 (i + q * N) = G 2 i := fun q => by
        induction q with
        | zero => simp
        | succ q ih => rw [add_mul, one_mul, ← add_assoc, per, ih]
      refine ⟨i + (X 1 + 1) * N, ?_, (this _).symm⟩
      have := Nat.le_mul_of_pos_right (X 1 + 1) N0
      omega
    rw [e]
    have ex : ∃ j, i' ≤ X (2 * j + 1) := ⟨i', (far i').trans (mono.monotone (by omega))⟩
    obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      have := Nat.find_spec ex
      rw [h] at this
      simp at this
      omega
    have up := Nat.find_spec ex
    have dn := Nat.find_min ex (m := j) (by omega)
    rw [hj] at up
    push Not at dn
    have off : ∀ l j', X (2 * j + 1) < l → l < X (2 * (j + 1) + 1) → l ≠ X (2 * j' + 1) := by
      rintro l j' l1 l2 rfl
      have := lt.1 l1
      have := lt.1 l2
      omega
    by_cases hw : ∃ l, i' ≤ l ∧ l < X (2 * (j + 1) + 1) ∧ l % N = w % N
    · obtain ⟨l, l1, l2, l3⟩ := hw
      rw [← const_between (Nat.succ_le_of_lt dn) fun l' a1 a2 => h2 l' (fun j' => off l' j'
        (Nat.lt_of_succ_le a1) (by omega)) fun a3 => ?_, ← (v1 _).2]
      · exact one _ _
      · have b1 : X (2 * (j + 1) + 1) ≤ X (2 * j + 1) + N := by
          rw [← perX]
          exact mono.monotone (by omega)
        have := (Nat.modEq_iff_dvd' (by omega : l' ≤ l)).1 (a3.trans l3.symm)
        have := Nat.le_of_dvd (by omega) this
        omega
    · push Not at hw
      rw [const_between up fun l l1 l2 => h2 l (fun j' => off l j' (by omega) l2) (hw l l1 l2),
        ← (v1 _).1]
      exact one _ _
end zigzag

variable {T : Type u} {m : ℕ}

section several

variable [AddCommGroup T] {s : T}
variable {ι : Type*} {κ : ℕ} {C : Fin κ → SimpleGraph T} {π : ι → Fin κ}
  {e : ι → ℕ → Option (T × T)} {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}

omit [AddCommGroup T] in
/-- The edges that the cycle `r` gives: those of the indices `i` with `π i = r`, on both sides of
their gap. -/
def gave (m : ℕ) (π : ι → Fin κ) (e : ι → ℕ → Option (T × T)) (r : Fin κ) :
    SimpleGraph (Fin (m + 1) × T) where
  Adj v w := v.2 ≠ w.2 ∧ v.1 = w.1 ∧ ∃ i g, π i = r ∧ g < m ∧ (v.1.val = g ∨ v.1.val = g + 1) ∧
    (e i g = some (v.2, w.2) ∨ e i g = some (w.2, v.2))
  symm := ⟨fun _ _ ⟨h0, h, i, g, h1, h2, h3, h4⟩ =>
    ⟨h0.symm, h.symm, i, g, h1, h2, h ▸ h3, h4.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [AddCommGroup T] in
/-- The steps up that the cycle `r` takes: those at the ends of the edges that it gives. -/
def took (m : ℕ) (π : ι → Fin κ) (e : ι → ℕ → Option (T × T)) (r : Fin κ) :
    SimpleGraph (Fin (m + 1) × T) where
  Adj v w := v.2 = w.2 ∧ ∃ i g u, π i = r ∧ g < m ∧
    (v.1.val = g ∧ w.1.val = g + 1 ∨ v.1.val = g + 1 ∧ w.1.val = g) ∧
      (e i g = some (v.2, u) ∨ e i g = some (u, v.2))
  symm := ⟨fun _ _ ⟨h, i, g, u, h1, h2, h3, h4⟩ =>
    ⟨h.symm, i, g, u, h1, h2, h3.symm.imp And.symm And.symm, h ▸ h4⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, _, _, _, h, _⟩ => by omega⟩

omit [AddCommGroup T] in
theorem encard_gave (S : State (fun i => C (π i)) m ∅ e σ) {r : Fin κ}
    (turn : ∀ i i' g p q p' q', π i = r → π i' = r → e i g = some (p, q) →
      e i' (g + 1) = some (p', q') → s(p, q) ≠ s(p', q')) (v : Fin (m + 1) × T) :
    ((gave m π e r).neighborSet v).encard = ((took m π e r).neighborSet v).encard := by
  obtain ⟨a, t⟩ := v
  -- the other end of the edge at `t` in the gap `g`
  let Y : ℕ → T := fun g => (σ (pt m g t, false)).1.2
  have hY : ∀ {i g u}, e i g = some (t, u) ∨ e i g = some (u, t) → Y g = u := by
    rintro i g u (h | h)
    · simp only [Y, (S.done h false).1]; rfl
    · simp only [Y, (S.done h false).2]; rfl
  let D : Set ℕ := {g | g < m ∧ (a.val = g ∨ a.val = g + 1) ∧ ∃ i, π i = r ∧
    (e i g = some (t, Y g) ∨ e i g = some (Y g, t))}
  have h1 : (gave m π e r).neighborSet (a, t) = (fun g => (a, Y g)) '' D := by
    ext ⟨b, x⟩
    simp only [mem_neighborSet, gave, Set.mem_image, Prod.mk.injEq, D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, rfl, i, g, h1, h2, h3, h4⟩
      have := hY h4
      exact ⟨g, ⟨h2, h3, i, h1, by rwa [this]⟩, rfl, this⟩
    · rintro ⟨g, ⟨h2, h3, i, h1, h4⟩, rfl, rfl⟩
      refine ⟨?_, rfl, i, g, h1, h2, h3, h4⟩
      rcases h4 with h4 | h4
      exacts [(S.adj h4).ne, (S.adj h4).ne.symm]
  have h2 : D = (fun w : Fin (m + 1) × T => min a.val w.1.val) ''
      (took m π e r).neighborSet (a, t) := by
    ext g
    simp only [mem_neighborSet, took, Set.mem_image, D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2 | h2, i, h3, h4⟩
      · exact ⟨(⟨g + 1, by omega⟩, t), ⟨rfl, i, g, _, h3, h1, Or.inl ⟨h2, rfl⟩, h4⟩, by
          simp; omega⟩
      · exact ⟨(⟨g, by omega⟩, t), ⟨rfl, i, g, _, h3, h1, Or.inr ⟨h2, rfl⟩, h4⟩, by
          simp; omega⟩
    · rintro ⟨w, ⟨-, i, g', x, h1, h2, h3, h4⟩, rfl⟩
      have : min a.val w.1.val = g' := by omega
      rw [this, hY h4]
      exact ⟨h2, by omega, i, h1, h4⟩
  rw [h1, Set.InjOn.encard_image, h2, Set.InjOn.encard_image]
  · rintro ⟨j, x⟩ ⟨rfl, _, g, _, -, h1, h2, -⟩ ⟨j', x'⟩ ⟨rfl, _, g', _, -, h1', h2', -⟩ h
    simp only at h h2 h2'
    ext
    · simp only; omega
    · rfl
  · rintro g ⟨h1, h2, i, h3, h4⟩ g' ⟨h1', h2', i', h3', h4'⟩ h
    simp only [Prod.mk.injEq, true_and] at h
    have key : ∀ {i g}, e i g = some (t, Y g) ∨ e i g = some (Y g, t) →
        ∃ p q, e i g = some (p, q) ∧ s(p, q) = s(t, Y g) := by
      rintro i g (h | h)
      exacts [⟨_, _, h, rfl⟩, ⟨_, _, h, Sym2.eq_swap⟩]
    obtain ⟨p, q, k1, k2⟩ := key h4
    obtain ⟨p', q', k1', k2'⟩ := key h4'
    have same : s(p, q) = s(p', q') := by rw [k2, k2', h]
    by_contra ne
    obtain rfl | rfl : g' = g + 1 ∨ g = g' + 1 := by omega
    exacts [turn _ _ _ _ _ _ _ h3 h3' k1 k1' same, turn _ _ _ _ _ _ _ h3' h3 k1' k1 same.symm]

/-- **All exchanges made, several edges of a cycle in one gap allowed, one steep tour**: `κ + 1`
Hamilton cycles, if each of the `κ` first is in one piece. -/
theorem State.isHamiltonDecomposableInto_several [Finite T] {G : SimpleGraph T}
    (S : State (fun i => C (π i)) m ∅ e σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 2 ≤ m) (hw : ∀ i, e i m = none)
    (turn : ∀ i i' g p q p' q', π i = π i' → e i g = some (p, q) →
      e i' (g + 1) = some (p', q') → s(p, q) ≠ s(p', q')) (h1 : One (up m s) σ)
    (conn : ∀ r, (flat (C r) (m + 1) \ gave m π e r ⊔ took m π e r).Connected) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) (κ + 1) := by
  have deg : ∀ r v, ((C r).neighborSet v).encard = 2 := fun r =>
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      (hC r)).2.2.1.2
  have hx : 2 ≤ m + 1 := by omega
  refine isHamiltonDecomposableInto_of_exchange (S := steep (Equiv.addRight s) (m + 1))
    (A := fun r => flat (C r) (m + 1)) (g := gave m π e) (t := took m π e)
    (encard_steep (τ := Equiv.addRight s) (Or.inr (by omega)) hx)
    (fun r v => ?_) (fun r r' h => ?_)
    (fun r => disjoint_flat_steep hx) (fun r => ?_) (fun r => ?_)
    (fun r r' h => ?_) (fun r => encard_gave S fun i i' g p q p' q' h h' =>
      turn i i' g p q p' q' (h.trans h'.symm)) (fun v w => ?_) conn ?_
  · rw [encard_flat]
    exact deg r v.2
  · rw [disjoint_left]
    exact fun v w h1 h2 => disjoint_left.1 (hd r r' h) _ _ h1.2 h2.2
  · rintro v w ⟨-, h, i, g, rfl, -, -, h4 | h4⟩
    exacts [⟨h, S.adj h4⟩, ⟨h, (S.adj h4).symm⟩]
  · rintro v w ⟨h, i, g, x, -, -, ⟨h2, h3⟩ | ⟨h2, h3⟩, -⟩
    · exact steep_adj_of_up hx (Or.inl ⟨by omega, h⟩)
    · exact (steep_adj_of_up hx (Or.inl ⟨by omega, h.symm⟩)).symm
  · rw [disjoint_left]
    rintro v w ⟨-, i, g, x, h2, -, h3, h4⟩ ⟨-, i', g', x', h2', -, h3', h4'⟩
    obtain rfl : g = g' := by omega
    have ne : i ≠ i' := by rintro rfl; exact h (h2.symm.trans h2')
    rcases h4 with h4 | h4 <;> rcases h4' with h4' | h4' <;> have := S.apart ne h4 h4' <;> tauto
  · simp only [flat, sup_adj, iSup_adj, exists_and_left]
  · set K := (steep (Equiv.addRight s) (m + 1) \ ⨆ r, took m π e r) ⊔ ⨆ r, gave m π e r
    have giv : ∀ {i g p q}, g < m → e i g = some (p, q) → ∀ j, j = g ∨ j = g + 1 →
        K.connectedComponentMk (pt m j p) = K.connectedComponentMk (pt m j q) := by
      intro i g p q hg h j hj
      refine ConnectedComponent.sound (Adj.reachable (Or.inr ?_))
      rw [iSup_adj, pt_eq (by omega), pt_eq (by omega)]
      exact ⟨π i, (S.adj h).ne, rfl, i, g, rfl, hg, hj, Or.inl h⟩
    refine connected_of_const fun i hi t => S.const h1
      (fun g t => K.connectedComponentMk (pt m g t)) (fun g hg t ht => ?_)
      (fun i g hg p q h => ⟨giv hg h g (Or.inl rfl), giv hg h (g + 1) (Or.inr rfl)⟩)
      (fun t _ => ?_) (fun i p q h => by rw [hw] at h; cases h) hi t
    · refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨?_, ?_⟩))
      · rw [pt_eq (by omega), pt_eq (by omega)]
        exact steep_adj_of_up hx (Or.inl ⟨rfl, rfl⟩)
      · rw [iSup_adj, pt_eq (by omega), pt_eq (by omega)]
        rintro ⟨r, -, i, g', x, -, -, h3, h4⟩
        simp only at h3 h4
        obtain rfl : g' = g := by omega
        rcases h4 with h4 | h4 <;> have := ht _ _ _ h4 <;> tauto
    · refine ConnectedComponent.sound (Adj.reachable (Or.inl ⟨?_, ?_⟩))
      · rw [pt_eq (by omega), pt_eq (by omega)]
        exact steep_adj_of_up hx (Or.inr ⟨rfl, rfl, rfl⟩)
      · rw [iSup_adj, pt_eq (by omega), pt_eq (by omega)]
        rintro ⟨r, -, i, g', x, -, -, h3, -⟩
        simp only at h3
        omega

end several

section layers

/-- **The zigzag, for a closed run** `f` of `N` steps: `2 k` of its edges, at the places
`x 0 < x 1 < …`, are cut on three layers, those of even number on the layers 0 and 1, the others on
the layers 1 and 2. The layer 2 has one more cut. -/
theorem zigzag_run {D : SimpleGraph T} {f : ℕ → T} {N : ℕ} (R : IsRun D f N) {k : ℕ} (k0 : 0 < k)
    {x : ℕ → ℕ} (mono : ∀ i j, i < j → j < 2 * k → x i < x j) (lt : ∀ j < 2 * k, x j < N)
    {α : Type*} {F : ℕ → T → α} {w : ℕ} (hw : w < N)
    (h0 : ∀ i < N, (∀ j < 2 * k, j % 2 = 0 → i ≠ x j) → F 0 (f i) = F 0 (f (i + 1)))
    (h1 : ∀ i < N, (∀ j < 2 * k, i ≠ x j) → F 1 (f i) = F 1 (f (i + 1)))
    (h2 : ∀ i < N, (∀ j < 2 * k, j % 2 = 1 → i ≠ x j) → i ≠ w → F 2 (f i) = F 2 (f (i + 1)))
    (v : ∀ j < 2 * k, F (j % 2) (f (x j)) = F (j % 2 + 1) (f (x j)) ∧
      F (j % 2) (f (x j + 1)) = F (j % 2 + 1) (f (x j + 1))) :
    ∀ g ≤ 2, ∀ t, F g t = F 1 (f 0) := by
  have N0 : 0 < N := by omega
  have k2 : 0 < 2 * k := by omega
  -- the run and the cuts, over and over
  let X : ℕ → ℕ := fun j => x (j % (2 * k)) + j / (2 * k) * N
  have Xmod : ∀ j, X j % N = x (j % (2 * k)) := fun j => by
    simp only [X, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (lt _ (Nat.mod_lt _ k2))
  have next : ∀ i, f ((i + 1) % N) = f (i % N + 1) := fun i => by
    rcases Nat.lt_or_ge (i % N + 1) N with h | h
    · rw [Nat.add_mod, Nat.mod_eq_of_lt (a := i % N + 1 % N)]
      · rcases Nat.lt_or_ge 1 N with h' | h'
        · rw [Nat.mod_eq_of_lt h']
        · omega
      · rcases Nat.lt_or_ge 1 N with h' | h'
        · rwa [Nat.mod_eq_of_lt h']
        · omega
    · have e : i % N + 1 = N := by have := Nat.mod_lt i N0; omega
      have : (i + 1) % N = 0 := by
        rw [← Nat.mod_add_mod, e, Nat.mod_self]
      rw [this, e, R.closed]
  have par : ∀ j, j % (2 * k) % 2 = j % 2 := fun j => Nat.mod_mod_of_dvd _ ⟨k, rfl⟩
  have none' : ∀ {i} {P : ℕ → Prop}, (∀ j, P (j % 2) → i ≠ X j) →
      ∀ j < 2 * k, P (j % 2) → i % N ≠ x j := by
    intro i P h j hj hP e
    refine h (j + 2 * k * (i / N)) (by rwa [Nat.mul_assoc, Nat.add_mul_mod_self_left]) ?_
    simp only [X, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ k2,
      Nat.div_eq_of_lt hj, Nat.zero_add, ← e]
    exact (Nat.mod_add_div' i N).symm
  have vert : ∀ j, F (j % 2) (f (X j % N)) = F (j % 2 + 1) (f (X j % N)) ∧
      F (j % 2) (f ((X j + 1) % N)) = F (j % 2 + 1) (f ((X j + 1) % N)) := fun j => by
    rw [next, Xmod, ← par j]
    exact v _ (Nat.mod_lt _ k2)
  have key := zigzag (G := fun g i => F g (f (i % N))) (X := X) (w := w)
    (fun g i => by simp only [Nat.add_mod_right]) N0 (strictMono_nat_of_lt_succ fun j => ?_) k0
    (fun j => ?_) (fun i h => ?_) (fun i h => ?_) (fun i h h' => ?_) (fun j => ?_) (fun j => ?_)
  · intro g hg t
    obtain ⟨i, -, hi, rfl⟩ := R.surj t
    have := key g hg i
    simp only [Nat.zero_mod] at this
    rcases Nat.lt_or_ge i N with h | h
    · rwa [Nat.mod_eq_of_lt h] at this
    · have e : i = N := by omega
      rw [e, R.closed]
      rwa [e, Nat.mod_self] at this
  · -- the cuts in increasing order
    have h3 := Nat.mod_lt j k2
    rcases Nat.lt_or_ge (j % (2 * k) + 1) (2 * k) with h | h
    · have e1 : (j + 1) % (2 * k) = j % (2 * k) + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
      have e2 : (j + 1) / (2 * k) = j / (2 * k) := by
        rw [Nat.succ_div_of_not_dvd]
        rw [Nat.dvd_iff_mod_eq_zero, e1]
        omega
      simp only [X, e1, e2]
      have := mono _ _ (Nat.lt_add_one (j % (2 * k))) h
      omega
    · have e1 : (j + 1) % (2 * k) = 0 := by
        rw [← Nat.mod_add_mod, show j % (2 * k) + 1 = 2 * k by omega, Nat.mod_self]
      have e2 : (j + 1) / (2 * k) = j / (2 * k) + 1 :=
        Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero e1)
      simp only [X, e1, e2, add_mul, one_mul]
      have := lt _ h3
      omega
  · have e : (j + 2 * k) / (2 * k) = j / (2 * k) + 1 := Nat.add_div_right _ k2
    simp only [X, Nat.add_mod_right, e]
    ring
  · simp only [next]
    exact h0 _ (Nat.mod_lt _ N0) (none' (P := fun a => a = 0) fun j hj e => h (j / 2) (by
      rwa [show 2 * (j / 2) = j by omega]))
  · simp only [next]
    exact h1 _ (Nat.mod_lt _ N0) fun j hj =>
      none' (P := fun _ => True) (fun j _ => h j) j hj trivial
  · simp only [next]
    refine h2 _ (Nat.mod_lt _ N0) (none' (P := fun a => a = 1) fun j hj e => h (j / 2) (by
      rwa [show 2 * (j / 2) + 1 = j by omega])) fun e => h' ?_
    rw [e, Nat.mod_eq_of_lt hw]
  · simpa using vert (2 * j)
  · have := vert (2 * j + 1)
    simpa only [show (2 * j + 1) % 2 = 1 by omega] using this

end layers

section climb

/-- **Going up**: the layers up to `a` are in one piece, and each layer above is joined to the one
below by one exchange. -/
theorem connected_climb [AddCommGroup T] {G D : SimpleGraph T}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G D)
    {K : SimpleGraph (Fin (m + 1) × T)} {a : ℕ} {M : K.ConnectedComponent}
    (base : ∀ g ≤ a, ∀ t, K.connectedComponentMk (pt m g t) = M) {p q : ℕ → T}
    (adj : ∀ g, a ≤ g → g < m → D.Adj (p g) (q g))
    (flat : ∀ i, a ≤ i → i < m → ∀ t t', D.Adj t t' → s(t, t') ≠ s(p i, q i) →
      (i + 1 < m → s(t, t') ≠ s(p (i + 1), q (i + 1))) → K.Adj (pt m (i + 1) t) (pt m (i + 1) t'))
    (vert : ∀ g, a ≤ g → g < m → ∀ t, t = p g ∨ t = q g → K.Adj (pt m g t) (pt m (g + 1) t)) :
    K.Connected := by
  refine connected_of_const (M := M) fun i => ?_
  induction i with
  | zero => exact fun _ t => base 0 (Nat.zero_le _) t
  | succ i ih =>
    intro hi t
    rcases Nat.lt_or_ge i a with h | h
    · exact base _ h t
    have ends : ∀ t, t = p i ∨ t = q i → K.connectedComponentMk (pt m (i + 1) t) = M :=
      fun t ht => by
        rw [← ih (by omega) t]
        exact (ConnectedComponent.sound (vert i h hi t ht).reachable).symm
    -- the layer without the edge of the next gap is still connected
    obtain ⟨D', le, conn, off⟩ : ∃ D' ≤ D, D'.Connected ∧ ∀ t t', D'.Adj t t' → i + 1 < m →
        s(t, t') ≠ s(p (i + 1), q (i + 1)) := by
      rcases Nat.lt_or_ge (i + 1) m with h' | h'
      · refine ⟨_, deleteEdges_le {s(p (i + 1), q (i + 1))},
          connected_deleteEdge hC (adj _ (by omega) h'), fun t t' h _ => ?_⟩
        rw [deleteEdges_adj] at h
        simpa using h.2
      · exact ⟨D, le_rfl, hC.connected, fun _ _ _ h => by omega⟩
    have walk : ∀ x, (D'.deleteEdges {s(p i, q i)}).Reachable t x →
        K.connectedComponentMk (pt m (i + 1) t) = K.connectedComponentMk (pt m (i + 1) x) := by
      rintro x ⟨W⟩
      induction W with
      | nil => rfl
      | cons h' _ ih' =>
        rw [← ih']
        rw [deleteEdges_adj] at h'
        exact ConnectedComponent.sound (flat i h hi _ _ (le h'.1) (by simpa using h'.2)
          (off _ _ h'.1)).reachable
    rcases reachable_end conn (p i) (q i) t with h' | h'
    · rw [walk _ h', ends _ (Or.inl rfl)]
    · rw [walk _ h', ends _ (Or.inr rfl)]

variable {ι : Type*} {κ : ℕ} {π : ι → Fin κ} {e : ι → ℕ → Option (T × T)} {r : Fin κ}

/-- An edge that is not given stays. -/
theorem flat_adj {D : SimpleGraph T} {i : ℕ} (hi : i ≤ m) {t t' : T} (h : D.Adj t t')
    (off : ∀ j g p q, π j = r → g < m → i = g ∨ i = g + 1 → e j g = some (p, q) →
      s(t, t') ≠ s(p, q)) :
    (flat D (m + 1) \ gave m π e r ⊔ took m π e r).Adj (pt m i t) (pt m i t') := by
  rw [pt_eq (by omega), pt_eq (by omega)]
  refine Or.inl ⟨⟨rfl, h⟩, ?_⟩
  rintro ⟨-, -, j, g, h1, h2, h3, h4 | h4⟩
  · exact off j g _ _ h1 h2 h3 h4 rfl
  · exact off j g _ _ h1 h2 h3 h4 Sym2.eq_swap

/-- The steps up at the ends of an edge that is given. -/
theorem took_adj {D : SimpleGraph T} {j : ι} {g : ℕ} {p q : T} (hj : π j = r) (hg : g < m)
    (h : e j g = some (p, q)) {t : T} (ht : t = p ∨ t = q) :
    (flat D (m + 1) \ gave m π e r ⊔ took m π e r).Adj (pt m g t) (pt m (g + 1) t) := by
  rw [pt_eq (by omega), pt_eq (by omega)]
  refine Or.inr ⟨rfl, j, g, ?_⟩
  rcases ht with rfl | rfl
  exacts [⟨q, hj, hg, Or.inl ⟨rfl, rfl⟩, Or.inl h⟩, ⟨p, hj, hg, Or.inl ⟨rfl, rfl⟩, Or.inr h⟩]

/-- **One edge in each gap**: the cycle stays in one piece. -/
theorem connected_single [AddCommGroup T] {G D : SimpleGraph T}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G D) (hm : 1 ≤ m)
    (one : ∀ g < m, ∃ p q, D.Adj p q ∧ (∃ j, π j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', π j = r → e j g = some (p', q') → p' = p ∧ q' = q) :
    (flat D (m + 1) \ gave m π e r ⊔ took m π e r).Connected := by
  have ex : ∀ g, ∃ p q, g < m → D.Adj p q ∧ (∃ j, π j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', π j = r → e j g = some (p', q') → p' = p ∧ q' = q := fun g => by
    by_cases h : g < m
    · obtain ⟨p, q, h'⟩ := one g h
      exact ⟨p, q, fun _ => h'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose p q h using ex
  refine connected_climb hC (a := 0) (M := connectedComponentMk _ (pt m 0 0)) (fun g hg t => ?_)
    (fun g _ hg => (h g hg).1) (fun i _ hi t t' ht h1 h2 => flat_adj hi ht ?_)
    (fun g _ hg t ht => ?_)
  · obtain rfl : g = 0 := by omega
    obtain ⟨W⟩ := (connected_deleteEdge hC (h 0 hm).1).preconnected t 0
    generalize (0 : T) = z at W ⊢
    induction W with
    | nil => rfl
    | cons h' _ ih =>
      rw [← ih]
      rw [deleteEdges_adj] at h'
      refine ConnectedComponent.sound (flat_adj (Nat.zero_le _) h'.1
        fun j g p' q' h1 h2 h3 h4 => ?_).reachable
      obtain rfl : g = 0 := by omega
      obtain ⟨rfl, rfl⟩ := (h 0 hm).2.2 j p' q' h1 h4
      simpa using h'.2
  · rintro j g p' q' h3 h4 (h5 | h5) h6
    · obtain rfl : i + 1 = g := h5
      obtain ⟨rfl, rfl⟩ := (h _ h4).2.2 j p' q' h3 h6
      exact h2 h4
    · obtain rfl : i = g := by omega
      obtain ⟨rfl, rfl⟩ := (h _ h4).2.2 j p' q' h3 h6
      exact h1
  · obtain ⟨j, h1, h2⟩ := (h g hg).2.1
    exact took_adj h1 hg h2 ht

/-- **Many edges in the two first gaps, in turn, and one edge in each other gap**: the cycle stays
in one piece. -/
theorem connected_zigzag [AddCommGroup T] {G D : SimpleGraph T}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G D) (hm : 2 ≤ m) {f : ℕ → T} {N : ℕ}
    (R : IsRun D f N) {k : ℕ} (k0 : 0 < k) {x : ℕ → ℕ} (mono : ∀ i j, i < j → j < 2 * k → x i < x j)
    (lt : ∀ j < 2 * k, x j < N)
    (zig : ∀ j < 2 * k, ∃ i, π i = r ∧ e i (j % 2) = some (f (x j), f (x j + 1)))
    (only : ∀ i, ∀ g < 2, ∀ p q, π i = r → e i g = some (p, q) →
      ∃ j < 2 * k, j % 2 = g ∧ p = f (x j) ∧ q = f (x j + 1))
    (one : ∀ g, 2 ≤ g → g < m → ∃ p q, D.Adj p q ∧ (∃ j, π j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', π j = r → e j g = some (p', q') → p' = p ∧ q' = q) :
    (flat D (m + 1) \ gave m π e r ⊔ took m π e r).Connected := by
  have ex : ∀ g, ∃ p q, 2 ≤ g → g < m → D.Adj p q ∧ (∃ j, π j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', π j = r → e j g = some (p', q') → p' = p ∧ q' = q := fun g => by
    by_cases h : 2 ≤ g ∧ g < m
    · obtain ⟨p, q, h'⟩ := one g h.1 h.2
      exact ⟨p, q, fun _ _ => h'⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose p q h using ex
  have N0 : 0 < N := (Nat.zero_le _).trans_lt (lt 0 (by omega))
  -- the place of the edge exchanged in the third gap, if there is one
  obtain ⟨w, hw, hw'⟩ : ∃ w < N, 2 < m → s(f w, f (w + 1)) = s(p 2, q 2) := by
    by_cases h' : 2 < m
    · obtain ⟨w, hw, e⟩ := R.adj.1 (h 2 le_rfl h').1
      exact ⟨w, hw, fun _ => e.symm⟩
    · exact ⟨0, N0, fun k => absurd k h'⟩
  have cut : ∀ {i j}, i < N → j < 2 * k → i ≠ x j →
      s(f i, f (i + 1)) ≠ s(f (x j), f (x j + 1)) :=
    fun hi hj ne e => ne (R.edge hi (lt _ hj) e)
  set K := flat D (m + 1) \ gave m π e r ⊔ took m π e r with hK
  have base := zigzag_run R k0 mono lt (F := fun g t => K.connectedComponentMk (pt m g t)) hw
    (fun i hi off => ?_) (fun i hi off => ?_) (fun i hi off ne => ?_) (fun j hj => ?_)
  · refine connected_climb hC (a := 2) base (fun g h1 h2 => (h g h1 h2).1)
      (fun i i2 hi t t' ht h1 h2 => flat_adj hi ht ?_) (fun g g2 hg t ht => ?_)
    · rintro j g p' q' h3 h4 (h5 | h5) h6
      · obtain rfl : i + 1 = g := h5
        obtain ⟨rfl, rfl⟩ := (h _ (by omega) h4).2.2 j p' q' h3 h6
        exact h2 h4
      · obtain rfl : i = g := by omega
        obtain ⟨rfl, rfl⟩ := (h _ i2 h4).2.2 j p' q' h3 h6
        exact h1
    · obtain ⟨j, h1, h2⟩ := (h g g2 hg).2.1
      exact took_adj h1 hg h2 ht
  · refine ConnectedComponent.sound (flat_adj (by omega) (R.adj.2 ⟨i, hi, rfl⟩)
      fun j g p' q' h1 h2 h3 h4 => ?_).reachable
    obtain ⟨l, hl, l2, rfl, rfl⟩ := only j g (by omega) p' q' h1 h4
    exact cut hi hl (off l hl (by omega))
  · refine ConnectedComponent.sound (flat_adj (by omega) (R.adj.2 ⟨i, hi, rfl⟩)
      fun j g p' q' h1 h2 h3 h4 => ?_).reachable
    obtain ⟨l, hl, l2, rfl, rfl⟩ := only j g (by omega) p' q' h1 h4
    exact cut hi hl (off l hl)
  · refine ConnectedComponent.sound (flat_adj (by omega) (R.adj.2 ⟨i, hi, rfl⟩)
      fun j g p' q' h1 h2 h3 h4 => ?_).reachable
    rcases h3 with h3 | h3
    · subst h3
      obtain ⟨rfl, rfl⟩ := (h 2 le_rfl h2).2.2 j p' q' h1 h4
      rw [← hw' h2]
      exact fun e => ne (R.edge hi hw e)
    · obtain ⟨l, hl, l2, rfl, rfl⟩ := only j g (by omega) p' q' h1 h4
      exact cut hi hl (off l hl (by omega))
  · obtain ⟨i, h1, h2⟩ := zig j hj
    have := Nat.mod_lt j two_pos
    exact ⟨ConnectedComponent.sound (took_adj h1 (by omega) h2 (Or.inl rfl)).reachable,
      ConnectedComponent.sound (took_adj h1 (by omega) h2 (Or.inr rfl)).reachable⟩

end climb

end LayerStages
