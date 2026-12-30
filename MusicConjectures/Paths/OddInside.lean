module

public import MusicConjectures.Paths.CrossedPairs
public import MusicConjectures.Paths.OddClasses

/-!
# Two pairs of steps, and an odd number of classes

`a`, `b`, `c`, `d` are four steps of a finite commutative group. The steps `a` and `b` generate a
subgroup `H`, and `c` and `d` a subgroup `K` with an odd number of classes, which holds neither `a`
nor `b`. The step `d` goes through all classes of `H`, and `c` may be in `H`. If the classes are
large enough for the numbers of tours, the graph of the four steps splits into four Hamilton cycles.

The start is that of `CrossedPairs.lean`, and the trades are those of `OddClasses.lean`. The theorem
is a part of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4).
-/

@[expose] public section

namespace HostLayers

open SimpleGraph EdgeColours Strands ColourSwitch

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {a b c d : A} {H K : AddSubgroup A}

/-- **Two pairs of steps, and an odd number of classes.** -/
theorem isHamiltonDecomposableInto_of_odd [Finite A] (ab : Steps a b) (cd : Steps c d)
    (ac : Steps a c) (ad : Steps a d) (bc : Steps b c) (bd : Steps b d)
    (hH : H = AddSubgroup.closure {a, b}) (hK : K = AddSubgroup.closure {c, d})
    (aK : a ∉ K) (bK : b ∉ K) (top : H ⊔ AddSubgroup.zmultiples d = ⊤) (odd : Odd K.index)
    {p r : ℕ}
    (hp : max (AddSubgroup.zmultiples a).index (AddSubgroup.zmultiples b).index ≤ p * H.index)
    (hr : max (AddSubgroup.zmultiples c).index (AddSubgroup.zmultiples d).index ≤ r * K.index)
    (room : 4 * p + 4 * r + 16 * (H.index + K.index) < Nat.card (H ⊓ K : AddSubgroup A))
    (rH : 16 * p + 18 * r * K.index + 68 * (H.index + K.index) < Nat.card H)
    (rK : 18 * p * H.index + 16 * r + 68 * (H.index + K.index) < Nat.card K) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto (circulantGraph {a, b, c, d}) 4 := by
  have dK : AddSubgroup.zmultiples d ≤ K := by
    rw [AddSubgroup.zmultiples_le, hK]
    exact AddSubgroup.subset_closure (by simp)
  have top' : H ⊔ K = ⊤ := top_le_iff.1 (top ▸ sup_le_sup_left dK H)
  obtain ⟨a', b', ha, hb, S, s0, s1, s2, s3⟩ := exists_pair_switches ab hH
  obtain ⟨c', d', hc, hd, R, r0, r1, r2, r3⟩ := exists_pair_switches cd hK
  rw [circulantGraph_signs ha hb hc hd]
  have ab' := steps_signs ha hb ab
  have cd' := steps_signs hc hd cd
  have ac' := steps_signs ha hc ac
  have ad' := steps_signs ha hd ad
  have bc' := steps_signs hb hc bc
  have bd' := steps_signs hb hd bd
  have C := exists_start_can ab' cd' ac' ad' bc' bd' s0 s1 s2 r0 r1 r2
  have cS : S.ncard ≤ p := Nat.le_of_mul_le_mul_right (s3.trans hp)
    (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
  have cR : R.ncard ≤ r := Nat.le_of_mul_le_mul_right (r3.trans hr)
    (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
  have T : Tame (circulantGraph {(a' : A), (b' : A), (c' : A), (d' : A)})
      ![(a' : A), b', c', d'] (bill H K p r (4 * (H.index + K.index)))
      fun t => if t = 0 ∨ t = 1 then told H ∅ else told K ∅ := by
    refine ⟨_, ![H.index, H.index, K.index, K.index], C, fun t => ?_, fun t M => ?_⟩
    · fin_cases t
      · simpa using ncard_told
      · simpa using ncard_told
      · simpa using ncard_told
      · simpa using ncard_told
    · rw [Fin.sum_univ_four]
      have := bill_mono (H := H) (K := K) (e := 4 * (H.index + K.index)) cS cR t M
      refine le_trans (le_of_eq ?_) this
      simp only [Matrix.cons_val]
      ring
  have h3 : (3 : Fin 4) = 2 ∨ (3 : Fin 4) = 3 := Or.inr rfl
  have out : ∀ {u v : A}, v ∉ K → u = v ∨ u = -v → u ∉ K := by
    rintro u v h (rfl | rfl)
    exacts [h, fun h' => h (neg_mem_iff.1 h')]
  have genU : ∀ x : A ⧸ H, x ∈ AddSubgroup.zmultiples ((d' : A) : A ⧸ H) := fun x => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.1 (top ▸ AddSubgroup.mem_top x)
    have hv' : v ∈ AddSubgroup.zmultiples (d' : A) := by
      rcases hd with h | h <;> rw [h]
      · exact hv
      · rwa [AddSubgroup.zmultiples_neg]
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hv'
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff u).2 hu, zero_add]
    rfl
  obtain ⟨κ, f, o⟩ := exists_one_of_odd (apart_of_steps ab' cd' ac' ad' bc' bd') top' T a'.2 b'.2
    c'.2 d'.2 (out aK ha) (out bK hb) genU (closure_mk hH top' ha hb) odd
    (fun i hi => by rw [(bill_low top' hi).1, (bill_high top' h3).1]; omega)
    (fun i hi => by rw [(bill_low top' hi).2.1, (bill_high top' h3).2.1]; linarith)
    (fun i j hi hj => by rw [(bill_low top' hi).2.2, (bill_high top' hj).2.2]; linarith)
  exact EdgeColours.isHamiltonDecomposableInto f o

end HostLayers
