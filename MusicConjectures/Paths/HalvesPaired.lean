module

public import MusicConjectures.Paths.HalfSteps

/-!
# Two layers that both fall into two halves

`s` and `c` are two steps of a finite commutative group. A layer with the step `s` falls into two
halves, one moved by `c` from the other, and a layer with the step `c` falls into two halves, one
moved by `s` from the other. Each half has two Hamilton cycles.

* **`TwoHalves.isHamiltonDecomposableInto_of_pair`**: a cycle on the halves of the first layer and
  one on those of the second. If both have an edge in the square of `s` and `c` at one place, an
  exchange along this square joins the halves of both.
* `LiftedTours.exists_quiet_cycles`: a bundle of tours through 9 classes or more, and its step,
  split into two Hamilton cycles, one of which runs along one class but for one edge.
* **`ClassWalks.isHamiltonDecomposableInto_of_halves`**: four Hamilton cycles, for two walks modulo
  the subgroup of `s` and `c`.
-/

@[expose] public section

namespace TwoHalves
open SimpleGraph

variable {A : Type*} [AddCommGroup A] {s c : A} {B B' : Type*} [AddCommGroup B] [AddCommGroup B']
  {u v : B} {u' v' : B'} {φ : B × Bool ≃ A} {ψ : B' × Bool ≃ A}

omit [AddCommGroup A] [AddCommGroup B] in
theorem double_sup (C D : SimpleGraph B) : double φ (C ⊔ D) = double φ C ⊔ double φ D := by
  ext x x'
  simp [double, and_or_left]

omit [AddCommGroup A] [AddCommGroup B] in
theorem double_disjoint {C D : SimpleGraph B} (h : Disjoint C D) :
    Disjoint (double φ C) (double φ D) := by
  rw [disjoint_left] at h ⊢
  exact fun x x' h1 h2 => h _ _ h1.2 h2.2

theorem next_zsmul (next : ∀ b i, φ (b + v, i) = φ (b, i) + s) (k : ℤ) (b : B) (i : Bool) :
    φ (b + k • v, i) = φ (b, i) + k • s := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_smul, one_smul, ← add_assoc, next, ih, add_smul, one_smul, add_assoc]
  | pred k ih =>
    have := next (b + (-(k : ℤ) - 1) • v) i
    rw [add_assoc, ← add_one_zsmul, sub_add_cancel, ih] at this
    rw [sub_smul (M := A), one_smul, ← add_sub_assoc, this, add_sub_cancel_right]

theorem pairs_le_double (up : ∀ b, φ (b, true) = φ (b, false) + c)
    (next : ∀ b, φ (b + v, false) = φ (b, false) + s) {C : SimpleGraph B} {b : B}
    (h : C.Adj b (b + v)) (s0 : s ≠ 0) {z : A} (hz : φ (b, false) = z) :
    pairs z (z + s) (z + c) (z + s + c) ≤ double φ C := by
  intro x x' h'
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  have e1 : z + c = φ (b, true) := by rw [up, hz]
  have e2 : z + s = φ (b + v, false) := by rw [next, hz]
  have e3 : z + s + c = φ (b + v, true) := by rw [e2, up]
  rw [pairs_adj (ne s0) (by rw [add_right_comm]; exact ne s0), e3, e1, e2, ← hz] at h'
  rcases h' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [double_adj.2 ⟨rfl, h⟩, double_adj.2 ⟨rfl, h.symm⟩, double_adj.2 ⟨rfl, h⟩,
    double_adj.2 ⟨rfl, h.symm⟩]

/-- **Two pairs of halves joined by one square.** -/
theorem isHamiltonDecomposableInto_of_pair [Finite A] (up : ∀ b, φ (b, true) = φ (b, false) + c)
    (next : ∀ b, φ (b + v, false) = φ (b, false) + s) (up' : ∀ b, ψ (b, true) = ψ (b, false) + s)
    (next' : ∀ b, ψ (b + v', false) = ψ (b, false) + c) {G C : SimpleGraph B}
    {G' D : SimpleGraph B'}
    (hC : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C)
    (hD : PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G' D)
    (dis : Disjoint (double φ C) (double ψ D)) {b : B} {b' : B'} (h : C.Adj b (b + v))
    (h' : D.Adj b' (b' + v')) (z : φ (b, false) = ψ (b', false)) (s0 : s ≠ 0) (c0 : c ≠ 0)
    (sc : s ≠ c) (sc' : s + c ≠ 0) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (double φ C ⊔ double ψ D) 2 := by
  have two : ∀ {V : Type _} {G C : SimpleGraph V},
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G C → ∀ b, (C.neighborSet b).encard = 2 :=
    fun h => (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1
      h).2.2.1.2
  have two' : ∀ b, (D.neighborSet b).encard = 2 :=
    (PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 hD).2.2.1.2
  have ne : ∀ {x t : A}, t ≠ 0 → x ≠ x + t := fun h h' => h (left_eq_add.1 h')
  set x := φ (b, false) with hx
  have com : pairs x (x + s) (x + c) (x + c + s) = pairs x (x + s) (x + c) (x + s + c) := by
    rw [add_right_comm]
  have com' : pairs x (x + c) (x + s) (x + c + s) = pairs x (x + c) (x + s) (x + s + c) := by
    rw [add_right_comm]
  refine LayerStages.isHamiltonDecomposableInto_of_exchange (k := 1) (S := double φ C)
    (A := fun _ => double ψ D) (g := fun _ => pairs x (x + c) (x + s) (x + c + s))
    (t := fun _ => pairs x (x + s) (x + c) (x + c + s)) (encard_double (two hC))
    (fun _ => encard_double two') (fun i j ij => absurd (Subsingleton.elim i j) ij)
    (fun _ => dis.symm) (fun _ => pairs_le_double up' next' h' c0 z.symm)
    (fun _ => com ▸ pairs_le_double up next h s0 hx.symm)
    (fun i j ij => absurd (Subsingleton.elim i j) ij)
    (fun _ => encard_pairs (ne c0) (by rw [add_right_comm]; exact ne c0) (ne s0) (ne s0)
      (by rw [add_assoc, add_comm c]; exact ne sc') (fun h => sc (add_left_cancel h).symm))
    (fun x x' => by simp [or_comm])
    (fun _ => connected_double up' next' hD h' z.symm s0 c0) ?_
  rw [iSup_const, iSup_const, com, com']
  exact connected_double up next hC h hx.symm c0 s0

end TwoHalves

namespace LiftedTours

open SimpleGraph

/-- **A cycle with a quiet class.** A bundle whose shift is even, through nine classes or more, and
its step `s` of even order split into two Hamilton cycles, one of which runs along the class of `a`,
but for the edges at `a` and `a + s`. -/
theorem exists_quiet_cycles {A : Type*} [AddCommGroup A] [Finite A] {s : A} {m d : ℕ} {γ : ℤ}
    {p : ℤ → A} (T : Tour s m d p γ) (hN : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d) (hd : 9 ≤ d)
    (hm : 3 ≤ m) (m2 : 2 ∣ m) (e : γ % 2 = 0) :
    ∃ (K Z : SimpleGraph A) (a : A), Z ⊔ K = graph s p ⊔ circulantGraph {s} ∧ Disjoint Z K ∧
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph Z Z ∧
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph K K ∧
      ∀ y, cls s y = cls s a → y ≠ a → y ≠ a + s → K.Adj y (y + s) := by
  classical
  let _ : Fintype (A ⧸ AddSubgroup.zmultiples s) := Fintype.ofFinite _
  obtain ⟨ν, μ, L, hν, H, hμ, move, round, nz, order⟩ :=
    exists_ways (by omega) hm fun _ : Fin 3 => T
  have : NeZero (Int.gcd γ m) := nz 0
  have g2 : 2 ∣ Int.gcd γ m := Int.dvd_gcd (Int.dvd_of_emod_eq_zero e) (by exact_mod_cast m2)
  have gm : Int.gcd γ m ≤ m := Nat.le_of_dvd (by omega) (by
    exact_mod_cast Int.gcd_dvd_right γ (m : ℤ))
  obtain ⟨B, a, a', -, free, one, ns, all, q1, -⟩ := exists_quiet (H 0) (by omega)
    (order ▸ gm) (even_iff_two_dvd.2 g2) (hμ 0) (round 0) (move 0) (by
      rw [← Nat.card_eq_fintype_card, hN]; exact hd)
  obtain ⟨Z, K, ZK, dZK, hZ, eK, cK, keep⟩ :=
    exists_cycles T (by omega) hm (hν 0) free ns one all
  exact ⟨K, Z, a, ZK, dZK, hZ,
    PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨inferInstance, cK.nonempty, ⟨le_rfl, eK⟩, cK⟩,
    fun y h h1 h2 => keep _ (q1 y h h1 h2).1 (q1 y h h1 h2).2⟩

/-- A bundle goes through `d` classes. -/
theorem Tour.card_classes {A : Type*} [AddCommGroup A] {s : A} {m d : ℕ} (hd : 0 < d) {γ : ℤ}
    {p : ℤ → A} (T : Tour s m d p γ) : Nat.card (A ⧸ AddSubgroup.zmultiples s) = d := by
  have b : Function.Bijective fun i : Fin d => cls s (p (i : ℕ)) := by
    constructor
    · intro i j h
      obtain ⟨z, hz⟩ := cls_eq.1 h
      have := T.inj (i := (j : ℕ)) (i' := (i : ℕ)) (y := 0) (y' := z) (by simp [pt, hz])
      have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
      exact Fin.ext (by omega)
    · intro x
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨i, y, rfl⟩ := T.surj x
      have e1 := Int.emod_nonneg i (show (d : ℤ) ≠ 0 by omega)
      have e2 := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
      refine ⟨⟨(i % d).toNat, by omega⟩, cls_eq.2 ⟨i / d * γ + y, ?_⟩⟩
      simp only
      rw [Int.toNat_of_nonneg e1, add_smul, ← add_assoc, ← T.shift_int, mul_comm,
        Int.emod_add_mul_ediv, pt]
  simpa using (Nat.card_congr (Equiv.ofBijective _ b)).symm

end LiftedTours

namespace ClassWalks

open SimpleGraph LiftedTours

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {s c t t' : A} {d : ℕ} {q q' : ℤ → A}

/-- Only the even multiples of `s` are multiples of `c`. -/
theorem even_of_zsmul_mem {H : AddSubgroup A} (two : s + s ∈ H) (out : s ∉ H) {n : ℤ}
    (h : n • s ∈ H) : n % 2 = 0 := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · omega
  · refine absurd ?_ out
    rw [add_smul, one_smul, mul_comm, mul_smul, two_smul] at h
    exact (H.add_mem_cancel_left (H.zsmul_mem two k)).1 h

/-- The multiples of `s` are one half of `K`, and those of `c` too. -/
structure Halves (K : AddSubgroup A) (s c : A) : Prop where
  left : s ∈ K
  right : c ∈ K
  cover : ∀ k ∈ K, k ∈ AddSubgroup.zmultiples s ∨ k - c ∈ AddSubgroup.zmultiples s
  out : c ∉ AddSubgroup.zmultiples s

theorem Halves.two (H : Halves K s c) : c + c ∈ AddSubgroup.zmultiples s :=
  (H.cover _ (K.add_mem H.right H.right)).resolve_right fun h => H.out (by simpa using h)

/-- **One layer in two halves**, with a cycle that has a quiet class. -/
theorem Walk.exists_layer [Finite A] (W : Walk K d q t) (hd : 9 ≤ d) (H : Halves K s c)
    (H' : Halves K c s) (m3 : 3 ≤ addOrderOf s) (ht : t ∈ AddSubgroup.zmultiples s)
    (ht' : t ∈ AddSubgroup.zmultiples c) :
    ∃ (B : Type) (_ : AddCommGroup B) (v : B) (φ : B × Bool ≃ A) (Q Z : SimpleGraph B) (a : B),
      (∀ b, φ (b, true) = φ (b, false) + c) ∧ (∀ b i, φ (b + v, i) = φ (b, i) + s) ∧
      (∀ w : B,
        TwoHalves.double (((Equiv.addRight w).prodCongr (Equiv.refl Bool)).trans φ) (Z ⊔ Q) =
          lift K q ⊔ circulantGraph {s}) ∧ Disjoint Z Q ∧
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph Z Z ∧
      PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph Q Q ∧
      (∀ k : ℤ, k • s ≠ 0 → k • s ≠ s → Q.Adj (a + k • v) (a + k • v + v)) ∧
      ∀ b, ∃ k : ℤ, Z.Adj (b + k • v) (b + k • v + v) := by
  obtain ⟨γ, hγ⟩ := ht
  obtain ⟨B, _, u, v, φ, st, gen, hu, T, up, next, h⟩ := W.exists_halves (by omega) H.left H.right
    H.cover H.out hγ.symm (by omega)
  have : Finite B := Finite.of_injective (fun b => φ (b, false)) fun b b' h => by simpa using h
  have m2 : 2 ∣ addOrderOf s := by
    have := even_of_zsmul_mem H'.two H'.out (n := addOrderOf s)
      (by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]; exact zero_mem _)
    omega
  have e : γ % 2 = 0 := even_of_zsmul_mem H'.two H'.out (by simpa only [hγ] using ht')
  obtain ⟨Q, Z, a, ZQ, D, hZ, hQ, quiet⟩ :=
    exists_quiet_cycles T (T.card_classes (by omega)) hd (by omega) m2 e
  have uv : graph v (fun i => i • u) ⊔ circulantGraph {v} = circulantGraph {u, v} := by
    rw [graph_multiples st.left_ne (by omega) T]
    ext x y
    simp only [sup_adj, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [uv] at ZQ
  have inj : ∀ {k l : ℤ}, a + k • v = a + l • v → k • s = l • s := fun {k l} h => by
    have := congrArg (fun b => φ (b, false)) h
    simp only [TwoHalves.next_zsmul next] at this
    exact add_left_cancel this
  refine ⟨B, inferInstance, v, φ, Q, Z, a, up, next, fun w => ?_, D, hZ, hQ, fun k h1 h2 => ?_,
    fun b => ?_⟩
  · rw [ZQ, TwoHalves.double_translate, h]
  · refine quiet _ (cls_shift _ _) (fun h => h1 ?_) fun h => h2 ?_
    · simpa using inj (k := k) (l := 0) (by simpa using h)
    · simpa using inj (k := k) (l := 1) (by simpa using h)
  · have fac := PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.1 hQ
    obtain ⟨k, hk⟩ := TwoHalves.exists_step st hu (C := Z) (C' := Q) fac.2.2.1.2 fac.2.2.2
      (fun b => by
        rw [← sup_adj, ZQ, circulantGraph_adj]
        exact ⟨fun h => st.symm.left_ne (left_eq_add.1 h), Or.inr (by simp)⟩) b
    exact ⟨k, by simpa using hk⟩

/-- **Both layers in two halves.** Two walks modulo `K` through 9 classes or more, which both end in
a multiple of `s` that is a multiple of `c`. One layer takes the step `s` and the other one the step
`c`. There are four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_halves [Finite A] (W : Walk K d q t) (W' : Walk K d q' t')
    (hd : 9 ≤ d) (H : Halves K s c) (H' : Halves K c s) (m3 : 3 ≤ addOrderOf s)
    (m3' : 3 ≤ addOrderOf c) (ht : t ∈ AddSubgroup.zmultiples s)
    (htc : t ∈ AddSubgroup.zmultiples c) (ht' : t' ∈ AddSubgroup.zmultiples s)
    (htc' : t' ∈ AddSubgroup.zmultiples c)
    (dis : Disjoint (lift K q ⊔ circulantGraph {s}) (lift K q' ⊔ circulantGraph {c})) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (lift K q ⊔ circulantGraph {s} ⊔ (lift K q' ⊔ circulantGraph {c})) 4 := by
  obtain ⟨B, _, v, φ, Q, Z, a, up, next, hφ, D, hZ, hQ, quiet, some⟩ :=
    W.exists_layer hd H H' m3 ht htc
  obtain ⟨B', _, v', ψ₀, Q', Z', a', up₀, next₀, hψ₀, D', hZ', hQ', quiet', some'⟩ :=
    W'.exists_layer hd H' H m3' htc' ht'
  have s0 : s ≠ 0 := fun h => by rw [h] at m3; simp at m3
  have c0 : c ≠ 0 := fun h => by rw [h] at m3'; simp at m3'
  have sc : s ≠ c := fun h => H.out (h ▸ AddSubgroup.mem_zmultiples s)
  have sc' : s + c ≠ 0 := fun h => H.out (by
    rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem (AddSubgroup.mem_zmultiples s))
  -- the second layer moved, first within its halves, then along `K`
  obtain ⟨⟨w', i⟩, hw'⟩ := ψ₀.surjective (φ (a, false))
  let ψ₁ := ((Equiv.addRight (w' - a')).prodCongr (Equiv.refl Bool)).trans ψ₀
  have e1 : ∀ b i, ψ₁ (b, i) = ψ₀ (b + (w' - a'), i) := fun _ _ => rfl
  have up₁ : ∀ b, ψ₁ (b, true) = ψ₁ (b, false) + s := fun b => by rw [e1, e1, up₀]
  have next₁ : ∀ b i, ψ₁ (b + v', i) = ψ₁ (b, i) + c := fun b i => by
    rw [e1, e1, add_right_comm, next₀]
  have side : ∀ b i, ψ₁ (b, i) - ψ₁ (b, false) ∈ K := by
    rintro b (_ | _)
    · rw [sub_self]; exact K.zero_mem
    · rw [up₁, add_sub_cancel_left]; exact H.left
  have a1 : φ (a, false) - ψ₁ (a', false) ∈ K := by
    have := side a' i
    rwa [e1 a' i, add_sub_cancel, hw'] at this
  -- each other cycle has one of the two edges that the quiet class misses; these two meet
  obtain ⟨k₁, hk₁⟩ := some a
  obtain ⟨k₂, hk₂⟩ := some' a'
  let τ := φ (a + k₁ • v, false) - ψ₁ (a' + k₂ • v', false)
  have τK : τ ∈ K := by
    have h2 := K.sub_mem (K.add_mem a1 (K.zsmul_mem H.left k₁)) (K.zsmul_mem H.right k₂)
    convert h2 using 1
    simp only [τ, TwoHalves.next_zsmul next, TwoHalves.next_zsmul next₁]; abel
  let ψ := ψ₁.trans (Equiv.addRight τ)
  have e2 : ∀ b i, ψ (b, i) = ψ₁ (b, i) + τ := fun _ _ => rfl
  have up' : ∀ b, ψ (b, true) = ψ (b, false) + s := fun b => by
    rw [e2, e2, up₁, add_right_comm]
  have next' : ∀ b i, ψ (b + v', i) = ψ (b, i) + c := fun b i => by
    rw [e2, e2, next₁, add_right_comm]
  have hψ : TwoHalves.double ψ (Z' ⊔ Q') = lift K q' ⊔ circulantGraph {c} := by
    rw [← hψ₀ (w' - a')]
    ext x x'
    have h1 : (TwoHalves.double ψ (Z' ⊔ Q')).Adj x x' ↔
        (TwoHalves.double ψ₁ (Z' ⊔ Q')).Adj (x + -τ) (x' + -τ) := Iff.rfl
    rw [h1, hψ₀, sup_adj, sup_adj, W'.lift_adj_add (by omega) (K.neg_mem τK),
      circulantGraph_adj_translate]
  -- two steps further both quiet classes have their edge
  have q1 : k₁ • s = 0 ∨ k₁ • s = s := by
    by_contra hh
    rw [not_or] at hh
    exact disjoint_left.1 D _ _ hk₁ (quiet _ hh.1 hh.2)
  have q2 : k₂ • c = 0 ∨ k₂ • c = c := by
    by_contra hh
    rw [not_or] at hh
    exact disjoint_left.1 D' _ _ hk₂ (quiet' _ hh.1 hh.2)
  obtain ⟨n, hn⟩ := H'.two
  simp only at hn
  have s2 : s + s ≠ 0 := fun h => by
    have := addOrderOf_le_of_nsmul_eq_zero (x := s) two_pos (by rw [two_nsmul, h])
    omega
  have sM : s ∈ AddSubgroup.zmultiples s := AddSubgroup.mem_zmultiples s
  have cM : c ∈ AddSubgroup.zmultiples c := AddSubgroup.mem_zmultiples c
  have far : (k₁ + 2) • s ≠ 0 ∧ (k₁ + 2) • s ≠ s := by
    rw [add_smul, two_smul]
    rcases q1 with h | h <;> rw [h]
    · exact ⟨by simpa using s2, fun h => s0 (by simpa using h)⟩
    · refine ⟨fun h => H'.out ?_, fun h => s2 (by simpa using h)⟩
      rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem H'.two
  have far' : (k₂ + n) • c ≠ 0 ∧ (k₂ + n) • c ≠ c := by
    rw [add_smul, hn]
    rcases q2 with h | h <;> rw [h]
    · exact ⟨by simpa using s2, fun h => H.out (by rw [← h, zero_add]; exact add_mem sM sM)⟩
    · refine ⟨fun h => H.out ?_, fun h => s2 (by simpa using h)⟩
      rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem (add_mem sM sM)
  rw [← hφ 0, ← hψ] at dis ⊢
  have e0 : ((Equiv.addRight (0 : B)).prodCongr (Equiv.refl Bool)).trans φ = φ := by
    ext ⟨b, i⟩; simp
  rw [e0] at dis ⊢
  rw [TwoHalves.double_sup, TwoHalves.double_sup] at dis ⊢
  rw [disjoint_sup_left, disjoint_sup_right, disjoint_sup_right] at dis
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := dis
  have next1 := fun b => next b false
  have next1' := fun b => next' b false
  have P1 := TwoHalves.isHamiltonDecomposableInto_of_pair up next1 up' next1' hZ hZ' d1 hk₁ hk₂
    (by rw [e2]; simp [τ]) s0 c0 sc sc'
  have P0 := TwoHalves.isHamiltonDecomposableInto_of_pair up next1 up' next1' hQ hQ' d4
    (quiet _ far.1 far.2) (quiet' _ far'.1 far'.2)
    (by
      rw [add_smul k₁, ← add_assoc, TwoHalves.next_zsmul next, add_smul k₂, ← add_assoc,
        TwoHalves.next_zsmul next', hn, two_smul, e2]
      simp [τ]) s0 c0 sc sc'
  rw [sup_sup_sup_comm]
  exact P1.sup P0 (disjoint_sup_left.2 ⟨disjoint_sup_right.2 ⟨TwoHalves.double_disjoint D, d2⟩,
    disjoint_sup_right.2 ⟨d3.symm, TwoHalves.double_disjoint D'⟩⟩)

end ClassWalks
