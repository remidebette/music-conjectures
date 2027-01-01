module

public import Cui.Triple.RankBudget
public import Cui.Triple.FibreEndpoints
public import Cui.Triple.EndpointEquality
public import Cui.Triple.ProjectedAxis
public import Cui.Triple.Saturated

/-! One odd prime with extra depth, in the presence of an arbitrary
binary factor. The branching digit is determined by the spectrum. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p a L c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem single_axis_sharp [NeZero p] {K : Type*} [Field K] [CharP K 2] {w : K}
    (hs : SpectralPair A B) (hp : p.Prime) (ho : 2<p)
    (hN : N=2^c*(p^a*L)) (hL : ¬p ∣ L) (hodd : Odd (p^a*L)) (hm : A.card=p*L)
    (hw : IsPrimitiveRoot w (p^a*L)) :
    (∀ i : Fin a, (fibreEnds A p L i.val).card =
      (reducedCross A B p i.val (a-1-i.val) w).rank) ∧
    ∀ x : A, ∃! i : Fin a, x ∈ fibreEnds A p L i.val := by
  have hcop : ¬p ∣ 2^c*L := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp Nat.prime_two).mpr ho.ne').pow_right c).mul_right
      (hp.coprime_iff_not_dvd.mpr hL))
  have hLodd : Odd L := Nat.not_even_iff_odd.mp fun h ↦
    Nat.not_even_iff_odd.mpr hodd (h.mul_left _)
  have hmodd : Odd A.card := hm.symm ▸ (hp.odd_of_ne_two ho.ne').mul hLodd
  have hpm : ¬p^2 ∣ A.card := by
    rw [hm,pow_two]
    exact fun h ↦ hL (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
  have hrank := rank_budget hs hp ho
    (show N=p^a*(2^c*L) from hN.trans (mul_left_comm ..)) hcop hmodd.pos hpm hN hodd hw
  refine fibreEnds_sharp hs hp ho hN hL hodd hm
    (fun i ↦ (reducedCross A B p i.val (a-1-i.val) w).rank) ?_ hrank
  intro i
  have hi : a-1-i.val+1+i.val = a := by omega
  have hn : N=2^c*(p^(a-1-i.val+1+i.val)*L) := by rw [hi,hN]
  have he : Odd (p^(a-1-i.val+1+i.val)*L) := by rw [hi];exact hodd
  have hw' : IsPrimitiveRoot w (p^(a-1-i.val+1+i.val)*L) := by rw [hi];exact hw
  exact endpoint_card_rank_le hs hmodd hp hn he hcop hw' _
    (fun x hx ↦ (mem_fibreEnds _ _ _ _ _).mp hx)

theorem single_axis_split (hs : SpectralPair A B) (hp : p.Prime) (ho : 2<p)
    (hN : N=2^c*(p^a*L)) (hL : ¬p ∣ L) (hodd : Odd (p^a*L)) (hm : A.card=p*L)
    (i : Fin a) (y y' : B)
    (hdiff : y.val.val % p^(i.val+1) ≠ y'.val.val % p^(i.val+1))
    (hsame : y.val.val % p^i.val = y'.val.val % p^i.val)
    (hLy : y.val.val % L = y'.val.val % L)
    (x x' : A) (hxx : x ≠ x') (hLx : x.val.val % L = x'.val.val % L) :
    x.val.val % p^(a-1-i.val+1) ≠ x'.val.val % p^(a-1-i.val+1) ∧
    x.val.val % p^(a-1-i.val) = x'.val.val % p^(a-1-i.val) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨w,hw⟩ := exists_binary_root hodd
  obtain ⟨hr,hu⟩ := single_axis_sharp hs hp ho hN hL hodd hm hw
  let j : Fin a := ⟨a-1-i.val,by omega⟩
  have hij : i.val+1+j.val=a := by unfold j; simp;omega
  have hcop : ¬p ∣ 2^c*L := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp Nat.prime_two).mpr ho.ne').pow_right c).mul_right
      (hp.coprime_iff_not_dvd.mpr hL))
  have hmodd : Odd A.card := by
    rw [hm]
    exact (hp.odd_of_ne_two ho.ne').mul (Nat.not_even_iff_odd.mp fun h ↦
      Nat.not_even_iff_odd.mpr hodd (h.mul_left _))
  have hjs : (reducedCross A B p j.val i.val w).rank ≤ (fibreEnds A p L j.val).card := by
    have hh := (hr j).symm.le
    rwa [show a-1-j.val=i.val by omega] at hh
  have hfull := endpoint_eq_univ_of_rank (s:=j.val) (t:=i.val) hs hmodd hp
    (by rw [hij,hN] : N=2^c*(p^(i.val+1+j.val)*L))
    (by rw [hij];exact hodd) hcop
    (w:=w) (by rw [hij];exact hw) (fibreEnds A p L j.val)
    (fun u h ↦ (mem_fibreEnds _ _ _ _ _).mp h) hjs y y' hdiff hsame hLy
  obtain ⟨k,hk,_⟩ := fibre_first_diff hs hp ho hN hL hodd hm x x' hxx hLx
  have hxk : x ∈ fibreEnds A p L k.val :=
    (mem_fibreEnds _ _ _ _ _).mpr ⟨x',hk.1,hk.2,hLx⟩
  have hxj : x ∈ fibreEnds A p L j.val := hfull.symm ▸ mem_univ x
  have heq := (hu x).unique hxk hxj
  rw [heq] at hk
  exact hk

/-- No upper bound on either exponent, and no square-freeness assumption on L. -/
theorem common_one_odd_axis (hp : p.Prime) (ho : 2<p)
    (hN : N=2^c*(p^a*L)) (hL : ¬p ∣ L) (hodd : Odd (p^a*L)) :
    CommonAt N (p*L) := by
  intro B hB
  by_cases h : ∃ W, SpectralPair W B
  swap
  · exact ⟨∅,fun A _ hs ↦ (h ⟨A,hs⟩).elim⟩
  obtain ⟨W,hW⟩ := h
  have hdiv : L ∣ N := (dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans hN.symm.dvd)
  have hpos := Nat.pos_of_dvd_of_pos hdiv (NeZero.pos N)
  have hbig : L < B.card := by
    rw [hB]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
  obtain ⟨u,hu,v,hv,hne,hk⟩ := kernel_collision hdiv hbig
  let y : B := ⟨u,hu⟩
  let y' : B := ⟨v,hv⟩
  have hne' : y ≠ y' := fun he ↦ hne (congrArg Subtype.val he)
  have hLy := (residue_dvd_iff hdiv _ _).mp hk
  obtain ⟨i,⟨h1,h2⟩,_⟩ := fibre_first_diff hW.symm hp ho hN hL hodd hB y y' hne' hLy
  apply common_of_fixed_split hp hN hL hodd hB (show a-1-i.val<a by omega)
  intro A hs
  exact single_axis_split hs hp ho hN hL hodd (hs.1.trans hB) i y y' h1 h2 hLy

end TriplePriority
