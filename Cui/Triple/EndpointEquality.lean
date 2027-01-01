module

public import Cui.Triple.EndpointRange

/-!
# Equality in the endpoint rank bound

A witness for a column endpoint forces every row of the reduced cross
matrix to be nonzero. Indeed a zero row would make the projection onto
one prefix preserve proportionality of two restricted columns, although
it fixes one full column and annihilates the other.
-/

@[expose] public section

namespace TriplePriority

open Matrix Finset ZMod

variable {I J : Type*} {K : Type*} [Field K]

/-- A coordinate span of dimension at least the rank exhausts the range.
Rows outside that coordinate set are therefore zero. -/
theorem zero_off_single_range [Fintype I] [DecidableEq I] [Fintype J]
    (W : Matrix I J K) (E : Finset I)
    (hs : ∀ x ∈ E, Pi.single x (1 : K) ∈ W.mulVecLin.range)
    (hr : W.rank ≤ E.card) (i : I) (hi : i ∉ E) (j : J) : W i j = 0 := by
  classical
  let v : E → I → K := fun x => Pi.single x.val 1
  have hli : LinearIndependent K v :=
    (Pi.linearIndependent_single_one I K).comp Subtype.val Subtype.val_injective
  have hle : Submodule.span K (Set.range v) ≤ W.mulVecLin.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact hs _ x.property
  have he := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
    exact (W.finrank_range_mulVecLin.trans_le hr))
  have hker : W.mulVecLin.range ≤ LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K) := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have hne : i ≠ x.val := fun h => hi (h.symm ▸ x.property)
    exact LinearMap.mem_ker.mpr (by simp [v, hne])
  have hmem : W.col j ∈ W.mulVecLin.range :=
    ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  exact LinearMap.mem_ker.mp (hker hmem)

variable {N p s t c L R : ℕ} [NeZero N] [CharP K 2] {A B : Finset (ZMod N)}

/-- Action of a projected column set on one reduced column. -/
theorem reduced_column_projection (hs : SpectralPair A B) (hm : Odd A.card)
    (hN : N = 2^c*R) (ho : Odd R) {w : K} (hw : IsPrimitiveRoot w R)
    (C : Finset (ZMod N)) (hC : C ⊆ B) (x : A) (y : B) :
    (∑ z : A, (∑ v ∈ C, w ^ (v*(x.val-z.val)).val) * w ^ (y.val*z.val).val) =
      if y.val ∈ C then w ^ (y.val*x.val).val else 0 := by
  have hwN : w ^ N = 1 := (hw.pow_eq_one_iff_dvd _).mpr ((dvd_mul_left _ _).trans hN.symm.dvd)
  have hodd : Odd B.card := hs.1 ▸ hm
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v ∈ C, if y.val = v then w ^ (v*x.val).val else 0 := by
      refine sum_congr rfl fun v hv => ?_
      let v' : B := ⟨v, hC hv⟩
      have hgram := reduced_orthogonality hs.symm hodd hN ho hw y v'
      calc
        _ = w ^ (v*x.val).val *
            ∑ z : A, w ^ (y.val*z.val).val * w ^ (-(v*z.val)).val := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [← phase_add _ _ hwN, ← phase_add (y.val*z.val) _ hwN,
            ← phase_add _ _ hwN]
          congr 2
          ring
        _ = _ := by
          have hu : (y = v') ↔ y.val = v := Subtype.ext_iff
          rw [hgram, if_congr hu rfl rfl, mul_ite, mul_one, mul_zero]
    _ = _ := sum_ite_eq C y.val (fun v => w ^ (v*x.val).val)

/-- A witness on the column side precludes a zero row, with the same
choice of primitive root as for the original row endpoint. -/
theorem reducedCross_nonzero_row
    (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(t+1+s)*L)) (ho : Odd (p^(t+1+s)*L))
    (hcop : ¬ p ∣ 2^c*L) {w : K} (hw : IsPrimitiveRoot w (p^(t+1+s)*L))
    (y y' : B)
    (hdiff : y.val.val % p^(t+1) ≠ y'.val.val % p^(t+1))
    (hsame : y.val.val % p^t = y'.val.val % p^t)
    (hL : y.val.val % L = y'.val.val % L) (x : A) :
    ∃ j, reducedCross A B p s t w x j ≠ 0 := by
  let D := p^(s+1)
  let R := p^(t+1+s)*L
  let δ := y.val - y'.val
  have hRN : R ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hfact : R = D * (p^t*L) := by
    unfold R D
    rw [← mul_assoc, ← pow_add, show s+1+t = t+1+s by omega]
  have htN : p^t ∣ N := by
    rw [hfact] at hRN
    exact (dvd_mul_of_dvd_right (dvd_mul_right _ _) _).trans hRN
  have hLN : L ∣ N := (dvd_mul_left _ _).trans hRN
  have hdz : R ∣ D * δ.val := by
    have ha : p^t ∣ δ.val := (residue_dvd_iff htN _ _).mpr hsame
    have hb : L ∣ δ.val := (residue_dvd_iff hLN _ _).mpr hL
    have hc : p.Coprime L :=
      hp.coprime_iff_not_dvd.mpr fun h => hcop (dvd_mul_of_dvd_right h _)
    rw [hfact]
    exact Nat.mul_dvd_mul_left _ ((hc.pow_left t).mul_dvd_of_dvd_of_dvd ha hb)
  have hwN : w ^ N = 1 := (hw.pow_eq_one_iff_dvd _).mpr hRN
  let C := prefixSet B (p^(t+1)) (y.val.val % p^(t+1))
  have hC : C ⊆ B := filter_subset _ _
  have hy : y.val ∈ C := mem_filter.mpr ⟨y.property, rfl⟩
  have hy' : y'.val ∉ C := fun h => hdiff (mem_filter.mp h).2.symm
  let Q (z : A) := ∑ v ∈ C, w ^ (v*(x.val-z.val)).val
  let χ := w ^ ((↑(x.val.val % D) : ZMod N) * δ).val
  by_contra hn
  have hcmp (z : A) :
      Q z * w ^ (y.val*z.val).val = Q z * w ^ (y'.val*z.val).val * χ := by
    by_cases he : x.val.val % D = z.val.val % D
    · unfold χ
      rw [mul_assoc, ← reduced_phase_prefix hRN hdz he.symm hw, ← phase_add _ _ hwN]
      unfold δ
      rw [mul_comm z.val, ← add_mul, add_sub_cancel]
    · let _ : NeZero p := ⟨hp.ne_zero⟩
      let b : ZMod (p^(t+1)) := ↑y.val.val
      have hb : b.val = y.val.val % p^(t+1) := ZMod.val_natCast _ _
      have hz : reducedCross A B p s t w x (b,z) = 0 := by_contra fun h => hn ⟨_, h⟩
      have hq : Q z = 0 := by
        change (if x.val.val % D ≠ z.val.val % D then
          ∑ v ∈ prefixSet B (p^(t+1)) b.val, w ^ (v*(x.val-z.val)).val else 0) = 0 at hz
        rw [ite_eq_left he, hb] at hz
        exact hz
      rw [hq, zero_mul, zero_mul, zero_mul]
  have hsum := sum_congr (s₁ := univ) rfl (fun z _ => hcmp z)
  rw [← Finset.sum_mul] at hsum
  unfold Q at hsum
  rw [reduced_column_projection hs hm hN ho hw C hC x y,
    reduced_column_projection hs hm hN ho hw C hC x y', ite_eq_left hy, ite_eq_right hy', zero_mul] at hsum
  exact (pow_ne_zero _ (hw.ne_zero (Odd.pos ho).ne')) hsum

/-- Equality in the endpoint bound, together with one dual endpoint,
forces every row to be an endpoint. -/
theorem endpoint_eq_univ_of_rank [NeZero p]
    (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(t+1+s)*L)) (ho : Odd (p^(t+1+s)*L))
    (hcop : ¬ p ∣ 2^c*L) {w : K} (hw : IsPrimitiveRoot w (p^(t+1+s)*L))
    (E : Finset A)
    (hE : ∀ x ∈ E, ∃ x' : A, x.val.val % p^(s+1) ≠ x'.val.val % p^(s+1) ∧
      x.val.val % p^s = x'.val.val % p^s ∧ x.val.val % L = x'.val.val % L)
    (hr : (reducedCross A B p s t w).rank ≤ E.card)
    (y y' : B)
    (hdiff : y.val.val % p^(t+1) ≠ y'.val.val % p^(t+1))
    (hsame : y.val.val % p^t = y'.val.val % p^t)
    (hL : y.val.val % L = y'.val.val % L) :
    E = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  by_contra hx
  obtain ⟨j, hj⟩ := reducedCross_nonzero_row hs hm hp hN ho hcop hw y y' hdiff hsame hL x
  apply hj
  apply zero_off_single_range _ E _ hr x hx j
  intro z hz
  obtain ⟨z', hd, he, hl⟩ := hE z hz
  exact reducedCross_endpoint hs hm hp hN ho hcop hw z z' hd he hl

end TriplePriority
