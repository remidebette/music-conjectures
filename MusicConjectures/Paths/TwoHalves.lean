module

public import MusicConjectures.Paths.LiftedOdd
public import MusicConjectures.Paths.ManyTours

/-!
# A cycle with two quiet classes and a graph on two halves

The places of a commutative group are two halves, a copy of a group with two steps `u` and `v` and
the same copy moved by `s`. On each half, the steps `u` and `v` make two Hamilton cycles by the
theorem of J.-C. Bermond, O. Favaron and M. Maheo, J. Combin. Theory Ser. B 46 (1989) 142–153, Main
Theorem p. 143 (`FourNeighbours.lean`); the same two cycles are taken on the other half. A third
cycle `K` goes through all places and runs along two classes modulo `s` almost without a break. It
gives two edges `s` to each pair of copies, which makes them one cycle, and takes two edges `v`.

* `connected_double`: the two copies of a cycle become one.
* `reachable_run`, `connected_quiet`: `K` stays one cycle, because in a run it does not matter that
  the part between the two edges is walked backwards.
* `exists_step`: each of the two cycles has a step `v` in each class.
* **`isHamiltonDecomposableInto_of_halves`**: three Hamilton cycles, if `v` has order 5 or more.
-/

@[expose] public section

namespace TwoHalves
open SimpleGraph

section
variable {V : Type*}

/-- The two edges `a b` and `c d`. -/
def pairs (a b c d : V) : SimpleGraph V := fromEdgeSet {s(a, b), s(c, d)}

theorem pairs_adj {a b c d x x' : V} (h1 : a ≠ b) (h2 : c ≠ d) : (pairs a b c d).Adj x x' ↔
    (x = a ∧ x' = b ∨ x = b ∧ x' = a) ∨ (x = c ∧ x' = d ∨ x = d ∧ x' = c) := by
  simp only [pairs, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · exact fun h => h.1
  · refine fun h => ⟨h, ?_⟩
    rintro rfl
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩ | ⟨rfl, h⟩
    exacts [h1 h, h1 h.symm, h2 h, h2 h.symm]

/-- Four places in a square: the two edges of one direction and the two of the other. -/
theorem encard_pairs {a b c d : V} (h1 : a ≠ b) (h2 : c ≠ d) (h3 : a ≠ c) (h4 : b ≠ d)
    (h5 : a ≠ d) (h6 : b ≠ c) (x : V) :
    ((pairs a b c d).neighborSet x).encard = ((pairs a c b d).neighborSet x).encard := by
  have e1 := fun x' => pairs_adj (x := x) (x' := x') h1 h2
  have e2 := fun x' => pairs_adj (x := x) (x' := x') h3 h4
  have one : ∀ {K : SimpleGraph V} {z : V}, (∀ x', K.Adj x x' ↔ x' = z) →
      (K.neighborSet x).encard = 1 := fun {K z} h => by
    rw [show K.neighborSet x = {z} from Set.ext h, Set.encard_singleton]
  by_cases ha : x = a
  · subst ha
    rw [one (z := b) fun x' => by rw [e1]; simp [h1, h3, h5],
      one (z := c) fun x' => by rw [e2]; simp [h1, h3, h5]]
  by_cases hb : x = b
  · subst hb
    rw [one (z := a) fun x' => by rw [e1]; simp [ha, h4, h6],
      one (z := d) fun x' => by rw [e2]; simp [ha, h4, h6]]
  by_cases hc : x = c
  · subst hc
    rw [one (z := d) fun x' => by rw [e1]; simp [ha, hb, h2],
      one (z := a) fun x' => by rw [e2]; simp [ha, hb, h2]]
  by_cases hd : x = d
  · subst hd
    rw [one (z := c) fun x' => by rw [e1]; simp [ha, hb, hc],
      one (z := b) fun x' => by rw [e2]; simp [ha, hb, hc]]
  · congr 1
    ext x'
    rw [mem_neighborSet, mem_neighborSet, e1, e2]
    simp [ha, hb, hc, hd]

/-- **An exchange inside a run.** Along the run `f`, the edges at `i` and at `j` are replaced by the
edges from `f i` to `f j` and from `f (i + 1)` to `f (j + 1)`. -/
theorem reachable_run {K : SimpleGraph V} {f : ℕ → V} {i j : ℕ} (ij : i < j)
    (mid : ∀ n, i < n → n < j → K.Reachable (f n) (f (n + 1))) (h1 : K.Reachable (f i) (f j))
    (h2 : K.Reachable (f (i + 1)) (f (j + 1))) :
    K.Reachable (f i) (f (i + 1)) ∧ K.Reachable (f j) (f (j + 1)) := by
  have go : ∀ n, i + 1 + n ≤ j → K.Reachable (f (i + 1)) (f (i + 1 + n)) := by
    intro n
    induction n with
    | zero => exact fun _ => .rfl
    | succ n ih => exact fun h => (ih (by omega)).trans (mid _ (by omega) (by omega))
  have h := go (j - (i + 1)) (by omega)
  rw [show i + 1 + (j - (i + 1)) = j by omega] at h
  exact ⟨h1.trans h.symm, h.symm.trans h2⟩

variable {B I : Type*}

/-- The graph `H` on each of several copies, here two halves. -/
def double (φ : B × I ≃ V) (H : SimpleGraph B) : SimpleGraph V where
  Adj x x' := (φ.symm x).2 = (φ.symm x').2 ∧ H.Adj (φ.symm x).1 (φ.symm x').1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.2⟩

variable {φ : B × I ≃ V} {H : SimpleGraph B}

theorem double_adj {b b' : B} {i i' : I} :
    (double φ H).Adj (φ (b, i)) (φ (b', i')) ↔ i = i' ∧ H.Adj b b' := by simp [double]

theorem encard_double (h : ∀ b, (H.neighborSet b).encard = 2) (x : V) :
    ((double φ H).neighborSet x).encard = 2 := by
  obtain ⟨⟨b, i⟩, rfl⟩ := φ.surjective x
  rw [← h b, show (double φ H).neighborSet (φ (b, i)) = (fun b' => φ (b', i)) '' H.neighborSet b by
    ext x'
    obtain ⟨⟨b', i'⟩, rfl⟩ := φ.surjective x'
    rw [mem_neighborSet, double_adj]
    simp [and_comm, eq_comm]]
  exact Function.Injective.encard_image (fun x x' h => by simpa using h) _

end

variable {A : Type*} [AddCommGroup A] {s y : A} {B : Type*} [AddCommGroup B] {u v : B}
  {φ : B × Bool ≃ A}

/-- **The two halves of a cycle joined**: the edge from `c` to `c + v` is taken out on both halves,
and two edges of `s` join the ends. -/
theorem connected_double (up : ∀ b, φ (b, true) = φ (b, false) + s)
    (next : ∀ b, φ (b + v, false) = φ (b, false) + y) {G C : SimpleGraph B}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C) {c : B} (h : C.Adj c (c + v)) {z : A}
    (hz : φ (c, false) = z) (s0 : s ≠ 0) (y0 : y ≠ 0) :
    (double φ C \ pairs z (z + y) (z + s) (z + y + s) ⊔
      pairs z (z + s) (z + y) (z + y + s)).Connected := by
  set K := double φ C \ pairs z (z + y) (z + s) (z + y + s) ⊔ pairs z (z + s) (z + y) (z + y + s)
  have L := Layers.connected_deleteEdge hC h
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  have hz1 : φ (c, true) = z + s := by rw [up, hz]
  have hz2 : φ (c + v, false) = z + y := by rw [next, hz]
  have hz3 : φ (c + v, true) = z + y + s := by rw [up, hz2]
  have edge : ∀ {b b'} (i), (C.deleteEdges {s(c, c + v)}).Adj b b' →
      K.Adj (φ (b, i)) (φ (b', i)) := by
    intro b b' i hb
    rw [deleteEdges_adj] at hb
    refine Or.inl ⟨double_adj.2 ⟨rfl, hb.1⟩, fun h' => hb.2 ?_⟩
    rw [pairs_adj (ne y0) (by rw [add_right_comm]; exact ne y0), ← hz3, ← hz1, ← hz2, ← hz] at h'
    simp only [φ.injective.eq_iff, Prod.mk.injEq] at h'
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    tauto
  have half : ∀ {b b'} (i), K.Reachable (φ (b, i)) (φ (b', i)) := by
    intro b b' i
    obtain ⟨p⟩ := L.preconnected b b'
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (edge i h).reachable.trans ih
  have cross : K.Reachable (φ (c, false)) (φ (c, true)) := by
    rw [hz, hz1]
    exact Adj.reachable (Or.inr ((pairs_adj (ne s0) (ne s0)).2 (Or.inl (Or.inl ⟨rfl, rfl⟩))))
  refine (connected_iff _).2 ⟨fun x x' => ?_, ⟨z⟩⟩
  obtain ⟨⟨b, i⟩, rfl⟩ := φ.surjective x
  obtain ⟨⟨b', i'⟩, rfl⟩ := φ.surjective x'
  refine (half (b' := c) i).trans (Reachable.trans ?_ (half (b := c) i'))
  cases i <;> cases i'
  exacts [.rfl, cross, cross.symm, .rfl]

/-- **Two exchanges in two quiet classes.** -/
theorem connected_quiet [Finite A] {K : SimpleGraph A} (cK : K.Connected) (s2 : s + s ≠ 0) {w : ℕ}
    (hy : y = w • s) (y0 : y ≠ 0) {a z : Fin 2 → A}
    (far : ∀ i j : ℕ, a 0 + i • s ≠ a 1 + j • s)
    (quiet : ∀ r, ∀ i : ℕ, a r + i • s ≠ a r → a r + i • s ≠ a r + s →
      K.Adj (a r + i • s) (a r + i • s + s))
    (hz : ∀ r, ∃ n : ℕ, z r = a r + n • s) (z0 : ∀ r, z r ≠ a r) (z1 : ∀ r, z r ≠ a r + s)
    (z2 : ∀ r, z r + y ≠ a r) (z3 : ∀ r, z r + y ≠ a r + s) :
    ((K \ ⨆ r, pairs (z r) (z r + s) (z r + y) (z r + y + s)) ⊔
      ⨆ r, pairs (z r) (z r + y) (z r + s) (z r + y + s)).Connected := by
  set K' := (K \ ⨆ r, pairs (z r) (z r + s) (z r + y) (z r + y + s)) ⊔
      ⨆ r, pairs (z r) (z r + y) (z r + s) (z r + y + s) with hK'
  have s0 : s ≠ 0 := by rintro rfl; simp at s2
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  have padj : ∀ {r x x'}, (pairs (z r) (z r + s) (z r + y) (z r + y + s)).Adj x x' ↔ _ :=
    fun {r x x'} => pairs_adj (ne s0) (ne s0)
  -- the two edges of `s` that are taken are still joined
  have key : ∀ r, K'.Reachable (z r) (z r + s) ∧ K'.Reachable (z r + y) (z r + y + s) := by
    intro r
    set M := addOrderOf s with hM
    have M0 : 0 < M := addOrderOf_pos s
    let f : ℕ → A := fun n => a r + n • s
    have f1 : ∀ n, f (n + 1) = f n + s := fun n => by simp only [f, succ_nsmul]; abel
    have fm : ∀ n, f (n % M) = f n := fun n => by simp only [f]; rw [mod_addOrderOf_nsmul]
    have inj : ∀ {i j}, i < M → j < M → f i = f j → i = j := fun h1 h2 h =>
      nsmul_injOn_Iio_addOrderOf h1 h2 (add_left_cancel h)
    have two : ∀ {i}, i < M → f i ≠ a r → f i ≠ a r + s → 2 ≤ i := fun {i} _ h1 h2 => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h
      · exact absurd (by simp [f]) h1
      · exact absurd (by simp [f]) h2
      · exact h
    obtain ⟨n, hn⟩ := hz r
    have e1 : f (n % M) = z r := by rw [fm, hn]
    have e2 : f ((n + w) % M) = z r + y := by rw [fm, hn, hy]; simp only [f, add_smul]; abel
    have l1 := Nat.mod_lt n M0
    have l2 := Nat.mod_lt (n + w) M0
    have t1 := two l1 (by rw [e1]; exact z0 r) (by rw [e1]; exact z1 r)
    have t2 := two l2 (by rw [e2]; exact z2 r) (by rw [e2]; exact z3 r)
    have dif : n % M ≠ (n + w) % M := fun h => ne y0 (e1.symm.trans ((congrArg f h).trans e2))
    -- the other edges of the run are kept
    have kept : ∀ i, 2 ≤ i → i < M → i ≠ n % M → i ≠ (n + w) % M →
        K'.Reachable (f i) (f (i + 1)) := by
      intro i i2 iM h1 h2
      have g0 : f i ≠ a r := fun h => by
        have := inj iM M0 (h.trans (by simp [f])); omega
      have g1 : f i ≠ a r + s := fun h => by
        have := inj iM (by omega : 1 < M) (h.trans (by simp [f])); omega
      rw [f1]
      refine Adj.reachable (Or.inl ⟨quiet r i g0 g1, ?_⟩)
      rw [iSup_adj]
      rintro ⟨r', h'⟩
      by_cases hr : r' = r
      · subst hr
        rw [padj, ← e2, ← e1] at h'
        rcases h' with (⟨h', -⟩ | ⟨h3, h4⟩) | ⟨h', -⟩ | ⟨h3, h4⟩
        · exact h1 (inj iM l1 h')
        · rw [h3, add_assoc] at h4; exact s2 (add_eq_left.1 h4)
        · exact h2 (inj iM l2 h')
        · rw [h3, add_assoc] at h4; exact s2 (add_eq_left.1 h4)
      · obtain ⟨n', hn'⟩ := hz r'
        have : ∃ k : ℕ, f i = a r' + k • s := by
          rw [padj, hn', hy] at h'
          rcases h' with (⟨h', -⟩ | ⟨h', -⟩) | ⟨h', -⟩ | ⟨h', -⟩
          exacts [⟨n', h'⟩, ⟨n' + 1, by rw [h', succ_nsmul, add_assoc]⟩,
            ⟨n' + w, by rw [h', add_smul, add_assoc]⟩,
            ⟨n' + w + 1, by rw [h', succ_nsmul, add_smul]; abel⟩]
        obtain ⟨k, hk⟩ := this
        rcases (by omega : r = 0 ∧ r' = 1 ∨ r = 1 ∧ r' = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [far _ _ hk, far _ _ hk.symm]
    have a1 : K'.Reachable (z r) (z r + y) := Adj.reachable (Or.inr (iSup_adj.2 ⟨r,
      (pairs_adj (ne y0) (by rw [add_right_comm]; exact ne y0)).2 (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩))
    have a2 : K'.Reachable (z r + s) (z r + y + s) := Adj.reachable (Or.inr (iSup_adj.2 ⟨r,
      (pairs_adj (ne y0) (by rw [add_right_comm]; exact ne y0)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
    rcases Nat.lt_or_gt_of_ne dif with lt | lt
    · have := reachable_run (K := K') (f := f) lt
        (fun i h1 h2 => kept i (by omega) (by omega) (by omega) (by omega))
        (by rw [e1, e2]; exact a1) (by rw [f1, f1, e1, e2]; exact a2)
      rwa [f1, f1, e1, e2] at this
    · have := reachable_run (K := K') (f := f) lt
        (fun i h1 h2 => kept i (by omega) (by omega) (by omega) (by omega))
        (by rw [e1, e2]; exact a1.symm) (by rw [f1, f1, e1, e2]; exact a2.symm)
      rw [f1, f1, e1, e2] at this
      exact this.symm
  have edge : ∀ {x x'}, K.Adj x x' → K'.Reachable x x' := by
    intro x x' h
    by_cases h' : (⨆ r, pairs (z r) (z r + s) (z r + y) (z r + y + s)).Adj x x'
    · rw [iSup_adj] at h'
      obtain ⟨r, h'⟩ := h'
      rw [padj] at h'
      rcases h' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(key r).1, (key r).1.symm, (key r).2, (key r).2.symm]
    · exact Adj.reachable (Or.inl ⟨h, h'⟩)
  refine (connected_iff _).2 ⟨fun x x' => ?_, ⟨s⟩⟩
  obtain ⟨p⟩ := cK.preconnected x x'
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (edge h).trans ih

/-- **Each cycle has a step `v` in each column.** Two cycles share the steps `u` and `v`; a column
without a step `v` of one would be a closed tour of the other. -/
theorem exists_step [Finite B] (st : ColourSwitch.Steps u v) (hu : ∀ k : ℕ, k • v ≠ u)
    {C C' : SimpleGraph B} (two : ∀ b, (C'.neighborSet b).encard = 2) (cC : C'.Connected)
    (all : ∀ b, C.Adj b (b + v) ∨ C'.Adj b (b + v)) (b : B) :
    ∃ k : ℕ, C.Adj (b + k • v) (b + k • v + v) := by
  by_contra hh
  push Not at hh
  have adj : ∀ k : ℕ, C'.Adj (b + k • v) (b + k • v + v) := fun k => (all _).resolve_left (hh k)
  have closed : ∀ {x x'}, C'.Reachable x x' → (∃ k : ℕ, x = b + k • v) →
      ∃ k : ℕ, x' = b + k • v := by
    rintro x x' ⟨p⟩
    induction p with
    | nil => exact id
    | @cons x x₁ _ h _ ih =>
      rintro ⟨k, rfl⟩
      refine ih ?_
      have n0 := addOrderOf_pos v
      have e1 : b + (k + (addOrderOf v - 1)) • v + v = b + k • v := by
        rw [add_assoc, ← succ_nsmul, show k + (addOrderOf v - 1) + 1 = k + addOrderOf v by omega,
          add_nsmul, addOrderOf_nsmul_eq_zero, add_zero]
      have h1 := adj (k + (addOrderOf v - 1))
      rw [e1] at h1
      have dif : b + k • v + v ≠ b + (k + (addOrderOf v - 1)) • v := fun h => by
        rw [← e1, add_assoc] at h; exact st.right (add_eq_left.1 h)
      have sub : {b + k • v + v, b + (k + (addOrderOf v - 1)) • v} ⊆
          C'.neighborSet (b + k • v) := by
        rintro _ (rfl | rfl)
        exacts [adj k, h1.symm]
      have eq := (Set.toFinite _).eq_of_subset_of_encard_le sub
        (by rw [two, Set.encard_pair dif])
      have : x₁ ∈ C'.neighborSet (b + k • v) := h
      rw [← eq] at this
      rcases this with rfl | rfl
      · exact ⟨k + 1, by rw [succ_nsmul, add_assoc]⟩
      · exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := closed (cC.preconnected b (b + u)) ⟨0, by simp⟩
  exact hu k (add_left_cancel hk).symm

omit [AddCommGroup A] in
/-- The same graph on two halves that are moved. -/
theorem double_translate (t : B) {S : Set B} :
    double (((Equiv.addRight t).prodCongr (Equiv.refl Bool)).trans φ) (circulantGraph S) =
      double φ (circulantGraph S) := by
  ext x x'
  obtain ⟨⟨b, i⟩, rfl⟩ := (((Equiv.addRight t).prodCongr (Equiv.refl Bool)).trans φ).surjective x
  obtain ⟨⟨b', i'⟩, rfl⟩ := (((Equiv.addRight t).prodCongr (Equiv.refl Bool)).trans φ).surjective x'
  rw [double_adj]
  change _ ↔ (double φ _).Adj (φ (b + t, i)) (φ (b' + t, i'))
  rw [double_adj, circulantGraph_adj_translate]

omit [AddCommGroup A] in
/-- Five heights, of which four are not allowed. -/
theorem exists_five {f : Fin 4 → ℕ → A} (inj : ∀ r, ∀ i < 5, ∀ j < 5, f r i = f r j → i = j)
    (x : Fin 4 → A) : ∃ τ < 5, ∀ r, f r τ ≠ x r := by
  classical
  by_contra hh
  push Not at hh
  have h1 : ∀ τ : Fin 5, ∃ r, f r τ = x r := fun τ => hh τ τ.2
  choose r hr using h1
  obtain ⟨i, j, ij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  exact ij (Fin.ext (inj (r i) i i.2 j j.2 ((hr i).trans (by rw [h, hr]))))

/-- **A cycle with two quiet classes, and a graph on two halves.** The cycle `K` runs along the
class of `a r` but for the two edges at `a r + s`. Each half has the steps `u` and `v`, and `v` is
the step `y = w • s` of the group, of order 5 or more. Together they split into three Hamilton
cycles. -/
theorem isHamiltonDecomposableInto_of_halves [Finite A] (st : ColourSwitch.Steps u v)
    (gen : AddSubgroup.closure {u, v} = ⊤) (hu : ∀ k : ℕ, k • v ≠ u)
    (up : ∀ b, φ (b, true) = φ (b, false) + s) (next : ∀ b, φ (b + v, false) = φ (b, false) + y)
    {w : ℕ} (hy : y = w • s) (m5 : 5 ≤ addOrderOf y) (s2 : s + s ≠ 0) {K : SimpleGraph A}
    (hK : ∀ x, (K.neighborSet x).encard = 2) (cK : K.Connected)
    (dK : Disjoint (double φ (circulantGraph {u, v})) K) {a : Fin 2 → A}
    (far : ∀ i j : ℕ, a 0 + i • s ≠ a 1 + j • s)
    (quiet : ∀ r, ∀ i : ℕ, a r + i • s ≠ a r → a r + i • s ≠ a r + s →
      K.Adj (a r + i • s) (a r + i • s + s)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (double φ (circulantGraph {u, v}) ⊔ K) 3 := by
  have : Finite B := Finite.of_injective (fun b => φ (b, false)) fun b b' h => by simpa using h
  have y0 : y ≠ 0 := by rintro rfl; simp at m5
  have s0 : s ≠ 0 := by rintro rfl; simp at s2
  obtain ⟨C, hC⟩ := PaperLib.SimpleGraph.isHamiltonDecomposableInto_iff.1
    (ColourSwitch.isHamiltonDecomposableInto_two st gen)
  obtain ⟨h1, h2, h3⟩ := PaperLib.SimpleGraph.isHamiltonDecomposition_iff.1 hC
  have fac := fun i =>
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 (h1 i)
  have two : ∀ i b, ((C i).neighborSet b).encard = 2 := fun i => (fac i).2.2.1.2
  have all : ∀ b b', (C 0).Adj b b' ∨ (C 1).Adj b b' ↔ (circulantGraph {u, v}).Adj b b' :=
    fun b b' => by rw [← h3]; simp [Fin.exists_fin_two]
  have vv : ∀ b, (circulantGraph {u, v}).Adj b (b + v) := fun b => by
    rw [circulantGraph_adj]
    exact ⟨fun h => st.symm.left_ne (left_eq_add.1 h), Or.inr (by simp)⟩
  -- a step `v` of each cycle in its class
  have col : ∀ r, ∃ (b : B) (n : ℕ), φ (b, false) = a r + n • s := by
    intro r
    obtain ⟨⟨b, i⟩, h⟩ := φ.surjective (a r)
    cases i
    · exact ⟨b, 0, by simp [h]⟩
    · refine ⟨b, addOrderOf s - 1, ?_⟩
      have := addOrderOf_pos s
      rw [← h, up, add_assoc, ← succ_nsmul', show addOrderOf s - 1 + 1 = addOrderOf s by omega,
        addOrderOf_nsmul_eq_zero, add_zero]
  choose b n hb using col
  have ex : ∀ r, ∃ k : ℕ, (C r).Adj (b r + k • v) (b r + k • v + v) :=
    Fin.forall_fin_two.2 ⟨exists_step st hu (two 1) (fac 1).2.2.2 (fun x => (all _ _).2 (vv x)) _,
      exists_step st hu (two 0) (fac 0).2.2.2 (fun x => ((all _ _).2 (vv x)).symm) _⟩
  choose k hk using ex
  have nexts : ∀ (j : ℕ) c, φ (c + j • v, false) = φ (c, false) + j • y := by
    intro j c
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ← add_assoc, next, ih, succ_nsmul, add_assoc]
  -- the height
  let Z : Fin 2 → ℕ → A := fun r τ => φ (b r + k r • v, false) + τ • y
  have injZ : ∀ r, ∀ i < 5, ∀ j < 5, Z r i = Z r j → i = j := fun r i hi j hj h =>
    nsmul_injOn_Iio_addOrderOf (show i < addOrderOf y by omega) (show j < addOrderOf y by omega)
      (add_left_cancel h)
  have half : ∀ {c c' : B}, φ (c, false) ≠ φ (c', false) + s := fun h => by
    rw [← up] at h; simpa using φ.injective h
  have bad : ∀ r, ∃ x, ∀ c, φ (c, false) ≠ x → φ (c, false) ≠ a r ∧ φ (c, false) ≠ a r + s := by
    intro r
    obtain ⟨⟨d, i⟩, h⟩ := φ.surjective (a r)
    cases i
    · exact ⟨a r, fun c hc => ⟨hc, by rw [← h]; exact half⟩⟩
    · exact ⟨a r + s, fun c hc => ⟨by rw [← h, up]; exact half, hc⟩⟩
  choose x hx using bad
  obtain ⟨τ, -, hτ⟩ := exists_five (f := ![Z 0, Z 1, fun τ => Z 0 τ + y, fun τ => Z 1 τ + y])
    (Fin.forall_fin_succ.2 ⟨injZ 0, Fin.forall_fin_succ.2 ⟨injZ 1, Fin.forall_fin_two.2
      ⟨fun i hi j hj h => injZ 0 i hi j hj (add_right_cancel h),
        fun i hi j hj h => injZ 1 i hi j hj (add_right_cancel h)⟩⟩⟩) ![x 0, x 1, x 0, x 1]
  have t1 : ∀ r, Z r τ ≠ x r := Fin.forall_fin_two.2 ⟨hτ 0, hτ 1⟩
  have t2 : ∀ r, Z r τ + y ≠ x r := Fin.forall_fin_two.2 ⟨hτ 2, hτ 3⟩
  have z1 := fun r => hx r (b r + k r • v + τ • v) (by rw [nexts]; exact t1 r)
  have z2 := fun r => hx r (b r + k r • v + τ • v + v) (by rw [next, nexts]; exact t2 r)
  simp only [next, nexts] at z1 z2
  -- the halves moved to this height
  let ψ : B × Bool ≃ A := ((Equiv.addRight (τ • v)).prodCongr (Equiv.refl Bool)).trans φ
  have hψ : ∀ c i, ψ (c, i) = φ (c + τ • v, i) := fun _ _ => rfl
  have up' : ∀ c, ψ (c, true) = ψ (c, false) + s := fun c => by rw [hψ, hψ, up]
  have next' : ∀ c, ψ (c + v, false) = ψ (c, false) + y := fun c => by
    rw [hψ, hψ, add_right_comm, next]
  rw [← double_translate (τ • v)] at dK ⊢
  change Disjoint (double ψ _) K at dK
  change PaperLib.SimpleGraph.IsHamiltonDecomposableInto (double ψ _ ⊔ K) 3
  let z : Fin 2 → A := fun r => ψ (b r + k r • v, false)
  have hz : ∀ r, z r = φ (b r, false) + k r • y + τ • y := fun r => by
    simp only [z, hψ, nexts]
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  have ne' : ∀ {x : A}, x + s ≠ x + y + s := fun {x} => by rw [add_right_comm]; exact ne y0
  have half' : ∀ {c c' : B}, ψ (c, false) ≠ ψ (c', false) + s := fun h => by
    rw [← up'] at h; simpa using ψ.injective h
  have ys : ∀ r, z r + y ≠ z r + s := fun r h => half' (c := b r + k r • v + v)
    (c' := b r + k r • v) (by rw [next']; exact h)
  have ysz : ∀ r, z r ≠ z r + y + s := fun r h => half' (c := b r + k r • v)
    (c' := b r + k r • v + v) (by rw [next']; exact h)
  have hn : ∀ r, ∃ n : ℕ, z r = a r + n • s := fun r => ⟨n r + k r * w + τ * w, by
    rw [hz, hb, hy]; simp only [add_smul, mul_smul]; abel⟩
  have dA : ∀ i j, i ≠ j → Disjoint (double ψ (C i)) (double ψ (C j)) := fun i j ij => by
    rw [disjoint_left]
    intro x x' h h'
    exact disjoint_left.1 (h2 ij) _ _ h.2 h'.2
  have le : ∀ r, double ψ (C r) ≤ double ψ (circulantGraph {u, v}) := fun r x x' h =>
    ⟨h.1, (all _ _).1 (by revert r; exact Fin.forall_fin_two.2 ⟨fun h => Or.inl h.2,
      fun h => Or.inr h.2⟩)⟩
  refine LayerStages.isHamiltonDecomposableInto_of_exchange (S := K)
    (A := fun r => double ψ (C r)) (g := fun r => pairs (z r) (z r + y) (z r + s) (z r + y + s))
    (t := fun r => pairs (z r) (z r + s) (z r + y) (z r + y + s)) hK
    (fun r => encard_double (two r)) dA (fun r => dK.mono_left (le r)) (fun r x x' h => ?_)
    (fun r x x' h => ?_) (fun r r' hr => ?_)
    (fun r => encard_pairs (ne y0) ne' (ne s0) (ne s0) (ysz r) (ys r)) (fun x x' => ?_)
    (fun r => connected_double up' next' (h1 r) (hk r) rfl s0 y0)
    (connected_quiet cK s2 hy y0 far quiet hn (fun r => by rw [hz]; exact (z1 r).1)
      (fun r => by rw [hz]; exact (z1 r).2) (fun r => by rw [hz]; exact (z2 r).1)
      fun r => by rw [hz]; exact (z2 r).2)
  · have e1 : z r + s = ψ (b r + k r • v, true) := (up' _).symm
    have e2 : z r + y = ψ (b r + k r • v + v, false) := (next' _).symm
    have e3 : z r + y + s = ψ (b r + k r • v + v, true) := by rw [e2, up']
    rw [pairs_adj (ne y0) ne', e3, e1, e2] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [double_adj.2 ⟨rfl, hk r⟩, double_adj.2 ⟨rfl, (hk r).symm⟩, double_adj.2 ⟨rfl, hk r⟩,
      double_adj.2 ⟨rfl, (hk r).symm⟩]
  · rw [pairs_adj (ne s0) (ne s0)] at h
    obtain ⟨n, e⟩ := hn r
    have e' : z r + y = a r + (n + w) • s := by rw [e, hy, add_smul, add_assoc]
    have q1 := quiet r n (by rw [← e, hz]; exact (z1 r).1) (by rw [← e, hz]; exact (z1 r).2)
    have q2 := quiet r (n + w) (by rw [← e', hz]; exact (z2 r).1)
      (by rw [← e', hz]; exact (z2 r).2)
    rw [← e] at q1
    rw [← e'] at q2
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [q1, q1.symm, q2, q2.symm]
  · have cl : ∀ {r x x'}, (pairs (z r) (z r + s) (z r + y) (z r + y + s)).Adj x x' →
        ∃ j : ℕ, x = a r + j • s := by
      intro r x x' h
      obtain ⟨n, e⟩ := hn r
      rw [pairs_adj (ne s0) (ne s0), e, hy] at h
      rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ | ⟨h, -⟩
      exacts [⟨n, h⟩, ⟨n + 1, by rw [h, succ_nsmul, add_assoc]⟩,
        ⟨n + w, by rw [h, add_smul, add_assoc]⟩,
        ⟨n + w + 1, by rw [h, succ_nsmul, add_smul]; abel⟩]
    rw [disjoint_left]
    intro x x' h h'
    obtain ⟨i, hi⟩ := cl h
    obtain ⟨j, hj⟩ := cl h'
    rcases (by omega : r = 0 ∧ r' = 1 ∨ r = 1 ∧ r' = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [far _ _ (hi.symm.trans hj), far _ _ (hj.symm.trans hi)]
  · rw [sup_adj]
    refine or_congr_left ?_
    change _ ∧ _ ↔ ∃ r, _ ∧ _
    rw [exists_and_left, ← all]
    simp [Fin.exists_fin_two]

end TwoHalves
