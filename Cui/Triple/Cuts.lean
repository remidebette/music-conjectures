module

public import Cui.Triple.Reduction
public import Cui.Triple.Star

/-! Direct link from the complex hypothesis to the reduced prefix argument. -/

@[expose] public section

namespace TriplePriority
open ZMod Finset
variable {N M c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- Distinct orthogonal column blocks on any nonempty row cut must be
distinguishable by a phase ratio modulo the odd part of the conductor.
No reduction, inverse, or nondegeneracy hypothesis is required. -/
theorem cut_separation (hs : SpectralPair A B) (hm : Odd A.card)
    (hN : N = 2^c * M) (ho : Odd M) (F : Finset A) (hF : F.Nonempty)
    {D : Type*} (a : B → D)
    (hort : ∀ u v : B, a u ≠ a v →
      ∑ x ∈ F, stdAddChar (x.val * (v.val - u.val)) = 0)
    (u v : B) (d : ℕ)
    (hphase : ∀ x ∈ F, (x.val * (v.val - u.val)).val % M = d) :
    a u = a v := by
  obtain ⟨w, hw⟩ := exists_binary_root ho
  have hw0 := hw.ne_zero (show M ≠ 0 by intro h; subst M; simp at ho)
  have hn : w^N = 1 := (hw.pow_eq_one_iff_dvd N).mpr (by rw [hN]; exact dvd_mul_left _ _)
  let L := fun (x : A) (y : B) ↦ w ^ (x.val * y.val).val
  let R := fun (y : B) (x : A) ↦ w ^ (-(x.val * y.val)).val
  apply Star.prefix_of_proportional L R (reduced_orthogonality hs hm hN ho hw) F u v _ a
  · intro y z hyz
    have hred := reduce_sum F _ hN ho (hort y z hyz) hw
    simpa only [R, L, ← phase_add _ _ hn, neg_add_eq_sub, ← mul_sub] using hred
  · refine ⟨w^d, ?_⟩
    intro x hx
    have he : w^d = w ^ (x.val * (v.val-u.val)).val := by
      rw [← hphase x hx, hw.eq_orderOf, pow_mod_orderOf]
    unfold R
    rw [he, ← phase_add _ _ hn, mul_sub, sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  · obtain ⟨x,hx⟩ := hF
    exact ⟨x,hx,pow_ne_zero _ hw0⟩

end TriplePriority
