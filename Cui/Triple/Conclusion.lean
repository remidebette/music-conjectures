module

public import Cui.Triple.LastCases
public import Cui.Triple.MissingR

/-! Unrestricted divisibility and reduction to the critical pair.
The exclusion of that pair is in Triple.Theorem. -/

@[expose] public section

namespace TriplePriority

/-- The only additional input here is the exclusion of one explicitly
specified type of pair. No tiling or geometric statement is a premise. -/
theorem triple_of_no_critical (h : NoCriticalPair) : TripleGoal := by
  apply triple_of_no_middle
  intro p q r hp hq hr h2 hpq hqr c a b hc ha hb N inst hN A B hs
  apply no_middle_of_no_critical h hp hq hr h2 hpq hqr hc hb _ (by omega) hN hs
  intro k n hne hn X Y hxy
  exact no_largest_bad hxy hp hq hr h2 hpq hqr hb hn

/-- No assumptions on N other than positivity. -/
theorem triple_divisibility_explicit {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (A B : Finset (ZMod N)) (hA : A.card = p*q*r) (hB : B.card = p*q*r)
    (hs : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∑ x ∈ A, ZMod.stdAddChar (x * (u-v)) = (0 : ℂ)) : p*q*r ∣ N :=
  triple_card_dvd (A:=A) ⟨hA.trans hB.symm,hs⟩ hB hp hq hr hpq hqr

/-- T1 for any square-free tile, for use on either side of a spectral pair. -/
theorem tile_squarefree_T1 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    {T : Set (ZMod N)} (ht : Tiles (A : Set (ZMod N)) T) (hsq : Squarefree A.card) :
    pureProduct A = A.card := by
  apply pureProduct_eq_of_exists hsq
  intro p hp hd
  obtain ⟨z,j,ho,hz⟩ := tiled_has_pure hp ht hd
  have hj : p^(j+1) ∣ N := ho ▸ frequency_order_dvd z
  exact ⟨j,hj,mask_eq_zero_of_order _ hz ((order_of_step hj).trans ho.symm)⟩

theorem common_squarefree_T1 {N m : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (hc : CommonAt N m) (hm : Squarefree m)
    (hs : SpectralPair A B) (hB : B.card = m) :
    pureProduct A = m ∧ pureProduct B = m := by
  have hA := hs.1.trans hB
  obtain ⟨T,hT⟩ := hc B hB
  obtain ⟨S,hS⟩ := hc A hA
  exact ⟨(tile_squarefree_T1 (hT A hA hs) (hA.symm ▸ hm)).trans hA,
    (tile_squarefree_T1 (hS B hB hs.symm) (hB.symm ▸ hm)).trans hB⟩

end TriplePriority
