module

public import Cui.Triple.Cell
public import Cui.Triple.Nonstar
public import Cui.Triple.GramCut

/-! Restriction of the q-compressions to a column r-class. -/

@[expose] public section

namespace TriplePriority
open Matrix Finset ZMod
variable {N p q r u b k β i M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

omit [NeZero N] in
theorem cell_parent (hp : ∀ y∈prefixSet B r k, y.val%q^(b-1)=β) :
    prefixSet (prefixSet B r k) (q^(b-1)) β = prefixSet B r k :=
  filter_true_of_mem hp

omit [NeZero N] in
theorem cell_total (hq : q.Prime) (hb : 1≤b) (hβ : β < q^(b-1))
    (hpar : ∀ y∈prefixSet B r k,y.val%q^(b-1)=β) :
    ∑ j:Fin q, (cellGroup B q r b k β j).card = (prefixSet B r k).card := by
  have h := prefix_card_children (prefixSet B r k) hq.pos hβ
  rw [Nat.sub_add_cancel hb,cell_parent hpar] at h
  exact h.symm

theorem cell_projectors (A : Finset (ZMod N)) (hq : q.Prime) (hb : 1≤b)
    (hβ : β < q^(b-1)) (hpar : ∀ y∈prefixSet B r k,y.val%q^(b-1)=β) :
    ∑ j:Fin q, colProj A (cellGroup B q r b k β j) = colProj A (prefixSet B r k) := by
  have h := colProj_children A (prefixSet B r k) hq.pos hβ
  rw [Nat.sub_add_cancel hb] at h
  have hc : (prefixSet B r k).filter (fun x ↦ x.val%q^(b-1)=β) = prefixSet B r k :=
    cell_parent hpar
  rw [hc] at h
  exact h

theorem cell_structure (hs : SpectralPair A B) (hq : q.Prime) (ho : 2 < q)
    (hb : 1≤b) (hN : N=q^b*M) (hM : ¬q ∣ M) (hβ : β < q^(b-1))
    (hpar : ∀ y∈prefixSet B r k, y.val%q^(b-1)=β)
    (hort : ∀ x ∈ prefixSet A q i, ∀ y ∈ A, y ∉ prefixSet A q i →
      mask (prefixSet B r k) (y-x)=0) :
    let G := fun j ↦ cutGram (rowFibre A q i) (colProj A (cellGroup B q r b k β j))
    (∃ R : ℕ, ∀ j, ∃ n : ℕ, (G j).trace = (n:ℂ) + (R:ℂ)/q) ∧
    (∀ j l, G j-G j*G j=G l-G l*G l) ∧
    (∀ j, (G j-(q:ℂ)⁻¹ • 1)*(G j-G j*G j)=0) := by
  let S := rowFibre A q i
  let Q := fun j ↦ colProj A (cellGroup B q r b k β j)
  let C := prefixSet B r k
  have hzero (x:A) (hx:x∈S) (y:A) (hy:y∉S) : mask C (y.val-x.val)=0 := by
    exact hort x.val (mem_filter.mpr ⟨x.property,(mem_rowFibre _ _ _ _).mp hx⟩)
      y.val y.property (fun h ↦ hy ((mem_rowFibre _ _ _ _).mpr (mem_filter.mp h).2))
  have hzero' (x:A) (hx:x∈S) (y:A) (hy:y∉S) : mask C (x.val-y.val)=0 :=
    mask_eq_zero_of_order C (hzero x hx y hy) (by rw [← neg_sub y.val x.val,addOrderOf_neg])
  have hcomm : cutP S * (∑ j,Q j) = (∑ j,Q j) * cutP S := by
    rw [show ∑ j,Q j=colProj A C from cell_projectors A hq hb hβ hpar]
    ext x y
    rw [cutP_mul,mul_cutP,colProj_apply]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [hx,hy]
    · simp [hx,hy,hzero' x hx y hy]
    · simp [hx,hy,hzero y hy x hx]
    · simp [hx,hy]
  have he : N = q^(b-1+1)*(q^0*M) := by rwa [Nat.sub_add_cancel hb,pow_zero,one_mul]
  have hd : q ∣ N := (dvd_pow_self q (by omega : b≠0)).trans
    ((dvd_mul_right _ M).trans hN.symm.dvd)
  have hcross : ∀ x∈S,∀ y∈S,∀ z∉S,∀ j l,Q j x z * Q j z y = Q l x z * Q l z y := by
    intro x hx y hy z hz j l
    have hn (w:A) (hw:w∈S) : ¬ q ∣ (w.val-z.val).val := cut_cross_ne A hd hw hz
    have hz1 : ¬q^(0+1) ∣ (x.val-z.val).val := by simpa using hn x hx
    have hz2 : ¬q^(0+1) ∣ (z.val-y.val).val := by
      rw [pow_one,residue_dvd_iff hd]
      exact Ne.symm ((residue_dvd_iff hd _ _).not.mp (hn y hy))
    have heq : q^(0+1) ∣ (x.val-z.val+(z.val-y.val)).val := by
      rw [sub_add_sub_cancel,pow_one,residue_dvd_iff hd]
      exact ((mem_rowFibre _ _ _ _).mp hx).trans ((mem_rowFibre _ _ _ _).mp hy).symm
    have h := mask_reflected_product hq he hM (hzero' x hx z hz) (hzero y hy z hz)
      hz1 hz2 heq hβ j l
    simp only [Nat.sub_add_cancel hb] at h
    simp only [Q,colProj_apply]
    conv_lhs => rw [mul_mul_mul_comm]
    conv_rhs => rw [mul_mul_mul_comm]
    exact congrArg (fun z : ℂ ↦ (A.card:ℂ)⁻¹ * (A.card:ℂ)⁻¹ * z) h
  have hsub (j : Fin q) : cellGroup B q r b k β j ⊆ B :=
    fun _ hx ↦ (mem_cellGroup.mp hx).1
  have hstar (j) : (Q j)ᴴ = Q j := colProj_hermitian _ _
  have hid (j) : Q j*Q j = Q j := colProj_idempotent hs (hsub j)
  have horth (j l) (hne:j≠l) : Q j*Q l = 0 := by
    apply colProj_disjoint hs (hsub j) (hsub l)
    refine disjoint_left.mpr fun y hy hy' ↦ hne ?_
    have h := (mem_cellGroup.mp hy).2.2.symm.trans (mem_cellGroup.mp hy').2.2
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos _) (Nat.add_left_cancel h))
  exact ⟨cutGram_trace ho S Q hstar hid horth hcomm hcross,
    cutGram_common_defect S Q hid hcross,cutGram_polynomial ho S Q hstar hid horth hcomm hcross⟩

theorem cell_trace_card (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hm : A.card=p*q*r) (hsize : (prefixSet A q i).card=r*u)
    (F : Finset (ZMod N)) :
    (cutGram (rowFibre A q i) (colProj A F)).trace * (p:ℂ) * (q:ℂ) = (u:ℂ) * F.card := by
  have hn : 0<A.card := hm.symm ▸ Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have ht : (cutGram (rowFibre A q i) (colProj A F)).trace * (A.card:ℂ) =
      ((rowFibre A q i).card:ℂ) * F.card := colProj_trace A F _ hn
  rw [card_rowFibre,hm,hsize,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at ht
  apply mul_left_cancel₀ (show (r:ℂ)≠0 by exact_mod_cast hr.ne_zero)
  rw [← mul_assoc (r:ℂ) (u:ℂ)]
  rw [← ht]
  ring

end TriplePriority
