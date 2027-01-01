module

public import Cui.Triple.Cell
public import Cui.Triple.Nonstar
public import Cui.Triple.SymmetricChildren

/-!
# Complete last p-children from the q-cells

Within a fixed r-class, one cross-digit row identity gives equalities of
two dephased child masks. Their difference vanishes at every primitive
p-power root after reduction. Thus the symmetric differences of the
label sets are unions of complete last-digit lines.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod AddChar
open scoped symmDiff

variable {N p q r a b c k β : ℕ} {A B : Finset (ZMod N)}

/-- The parent of a p-label in the last-digit partition. -/
def cellParent (p a : ℕ) (x : ZMod (p^a)) := x.val % p^(a-1)

theorem cellParent_fibre [NeZero (p^a)] (hp : p.Prime) (ha : 1 ≤ a) (x : ZMod (p^a)) :
    (univ.filter (fun z => cellParent p a z = cellParent p a x)).card = p := by
  let w := cellParent p a x
  let d := p^(a-1)
  have hw : w < d := Nat.mod_lt _ (pow_pos hp.pos _)
  have hd : p^a = p*d := by unfold d; rw [← pow_succ', Nat.sub_add_cancel ha]
  let f : Fin p → ZMod (p^a) := fun i => ↑(w+i.val*d)
  have hf (i : Fin p) : (f i).val = w+i.val*d := by
    apply ZMod.val_cast_of_lt
    simpa only [Nat.sub_add_cancel ha] using child_lt (p := p) (t := a-1) hw i
  have hi : Function.Injective f := by
    intro i j h
    have he := congrArg ZMod.val h
    rw [hf, hf] at he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel he))
  have hs : univ.filter (fun z => cellParent p a z = cellParent p a x) = univ.image f := by
    ext z
    rw [mem_filter, and_iff_right (mem_univ _), mem_image]
    constructor
    · intro h
      have hlt : z.val / d < p :=
        (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (z.val_lt.trans_eq hd)
      refine ⟨⟨z.val / d, hlt⟩, mem_univ _, (ZMod.val_injective _ ?_)⟩
      rw [hf]
      change w + z.val / d*d = z.val
      exact (congrArg (· + z.val / d*d) h.symm).trans (Nat.mod_add_div' _ _)
    · rintro ⟨i, _, rfl⟩
      change (f i).val % d = w
      rw [hf, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  rw [hs, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

variable [NeZero N]

private theorem cell_r_phase {D : ℕ} (hN : N = r*D) (u z : ZMod N) (l : Fin q) :
    mask (cellGroup B q r b k β l) (z + (D : ZMod N)*u) =
      mask (cellGroup B q r b k β l) z * stdAddChar ((k : ZMod N)*((D : ZMod N)*u)) := by
  unfold mask
  rw [Finset.sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have hr : y.val % r = k := (mem_cellGroup.mp hy).2.1
  have hv : y.val = k + r*(y.val/r) := by rw [← hr, Nat.mod_add_div]
  have he : (r : ZMod N)*((D : ZMod N)*u) = 0 := by
    rw [← mul_assoc, ← Nat.cast_mul, ← hN, ZMod.natCast_self, zero_mul]
  have hmul : y*((D : ZMod N)*u) = (k : ZMod N)*((D : ZMod N)*u) := by
    conv_lhs => lhs; rw [← ZMod.natCast_zmod_val y, hv]
    rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_comm (r : ZMod N), mul_assoc, he, mul_zero,
      add_zero]
  rw [mul_add, hmul, map_add_eq_mul]

/-- Only a restricted mask equality on the indicated r-class is used. -/
theorem cell_mask_order (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (hβ : β < q^(b-1))
    {x y : ZMod N} (hp' : x.val % p ≠ y.val % p) (hq' : x.val % q ≠ y.val % q)
    (hz : mask (prefixSet B r k) (x-y) = 0) (i j : Fin q) :
    ∃ (z : ZMod N) (e : ℕ), addOrderOf z = 2^e*p^a ∧
      mask (cellGroup B q r b k β i) z = mask (cellGroup B q r b k β j) z := by
  let W := 2^c*p^a
  have hN' : N = q^b*(W*r) := by unfold W; rw [hN]; ac_rfl
  have hN'' : N = q^b*r*(2^c*p^a) := by rw [hN]; ac_rfl
  have hqN : q ∣ N := (dvd_pow_self q (by omega : b ≠ 0)).trans
    ((dvd_mul_right _ _).trans hN'.symm.dvd)
  have hpN : p ∣ N := (dvd_pow_self p (by omega : a ≠ 0)).trans
    ((dvd_mul_of_dvd_right (dvd_mul_left _ _) _).trans hN''.symm.dvd)
  have hqu := (residue_dvd_iff hqN x y).not.mpr hq'
  have hpu := (residue_dvd_iff hpN x y).not.mpr hp'
  have hqW : ¬ q ∣ W*r := hq.coprime_iff_not_dvd.mp
    (((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      (((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a)).mul_right
      ((Nat.coprime_primes hq hr).mpr hqr.ne))
  have hrW : r.Coprime W :=
    (((Nat.coprime_primes hr Nat.prime_two).mpr ((hp2.trans hpq).trans hqr).ne').pow_right c).mul_right
      (((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne').pow_right a)
  have hu : (r+W).Coprime (W*r) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_add_self_left, Nat.coprime_self_add_left]
    exact ⟨hrW, hrW.symm⟩
  have hchild := dephased_children hq (by omega : 0 < b) hN' hqW hu hqu hz hβ i j
  have hpr : ¬ p ∣ q^b*r := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
  obtain ⟨e, he⟩ := full_order_after_shift hp (by omega : 1 ≤ a) hN'' hpr hpu
  let z := (↑(q^b*r) : ZMod N)*(x-y)
  let T := (↑(q^b*(r+W)) : ZMod N)*(x-y)
  have hfac : N = r*(q^b*W) := by rw [hN']; ac_rfl
  have hT : T = z + (↑(q^b*W) : ZMod N)*(x-y) := by
    unfold T z
    rw [mul_add, Nat.cast_add, add_mul]
  change mask (cellGroup B q r b k β i) T = mask (cellGroup B q r b k β j) T at hchild
  rw [hT, cell_r_phase hfac, cell_r_phase hfac] at hchild
  exact ⟨z, e, he, mul_right_cancel₀
    ((primitive_value _).ne_zero (addOrderOf_pos _).ne') hchild⟩

omit [NeZero N] in
private theorem cell_count [NeZero (p^a)] (F : Finset (ZMod N))
    (hi : Set.InjOn (fun z : ZMod N => (↑z.val : ZMod (p^a))) (F : Set (ZMod N)))
    (u : ZMod (p^a)) :
    (residueCount F u : FTwo) =
      if u ∈ F.image (fun z => (↑z.val : ZMod (p^a))) then 1 else 0 := by
  have hle : residueCount F u ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    exact hi hx hy (hx'.trans hy'.symm)
  have hpos : 0 < residueCount F u ↔ u ∈ F.image (fun z => (↑z.val : ZMod (p^a))) := by
    simp only [residueCount, card_pos, Finset.Nonempty, mem_filter, mem_image]
  split
  · rename_i h
    rw [le_antisymm hle (hpos.mpr h), Nat.cast_one]
  · rename_i h
    rw [Nat.eq_zero_of_not_pos (fun he => h (hpos.mp he)), Nat.cast_zero]

/-- A nontrivial symmetric difference at any label contains all siblings. -/
theorem cell_symmetric [NeZero (p^a)] (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (hβ : β < q^(b-1))
    {x y : ZMod N} (hp' : x.val % p ≠ y.val % p) (hq' : x.val % q ≠ y.val % q)
    (hz : mask (prefixSet B r k) (x-y) = 0) (i j : Fin q) :
    Nonstar.Complete (cellParent p a)
      (cellLabels B p q r a b k β i ∆ cellLabels B p q r a b k β j) := by
  have ho : Odd (p^a) := (hp.odd_of_ne_two hp2.ne').pow
  obtain ⟨ξ,hξ⟩ := exists_binary_root ho
  let _ : NeZero (↑(p^a) : FTwo) := ⟨fun h0 => Nat.not_even_iff_odd.mpr ho
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff FTwo 2 (p^a)).mp h0))⟩
  let C := cellGroup B q r b k β
  let V := cellLabels B p q r a b k β
  let f (u : ZMod (p^a)) := (residueCount (C i) u : FTwo) - (residueCount (C j) u : FTwo)
  obtain ⟨z,e,hz',he⟩ := cell_mask_order hp hq hr hp2 hpq hqr ha hb hN hβ hp' hq' hz i j
  have htest (u : ZMod (p^a)) : u ∈ V i ∆ V j ↔ f u ≠ 0 := by
    have hc (l : Fin q) : (residueCount (C l) u : FTwo) = if u ∈ V l then 1 else 0 :=
      cell_count _ (cell_inj h hp hq hr hp2 hpq hqr hN k β l) u
    unfold f
    rw [hc, hc, mem_symmDiff]
    by_cases hi : u ∈ V i <;> by_cases hj : u ∈ V j <;> simp [hi, hj]
  intro u hu v hv
  apply (htest v).mpr
  have hd : p^a = p^(a-1+1) := by rw [Nat.sub_add_cancel (show 1 ≤ a by omega)]
  have hval (t : ZMod (p^a)) :
      (↑(cellParent p a t) : ZMod (p^a)) + ↑(t.val / p^(a-1)*p^(a-1)) = t := by
    rw [← Nat.cast_add, cellParent, Nat.mod_add_div', ZMod.natCast_zmod_val]
  have heq := Children.siblings hp hd (NeZero.ne (↑(p^a) : FTwo)) hξ f
    (fun _ hη => mask_difference_reduce he hz' ho hη) (↑(cellParent p a v))
    (v.val / p^(a-1)) (u.val / p^(a-1))
  rw [hval, hv, hval] at heq
  exact heq.symm ▸ (htest u).mp hu

/-- Every q-child is a union of complete p-lines, because its union with
each other child is and the different children are pairwise disjoint. -/
theorem cell_complete (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (hβ : β < q^(b-1))
    (hc : ∀ l, (cellGroup B q r b k β l).card = p)
    (hd : Function.Injective (cellLabels B p q r a b k β))
    {x y : ZMod N} (hp' : x.val % p ≠ y.val % p) (hq' : x.val % q ≠ y.val % q)
    (hz : mask (prefixSet B r k) (x-y) = 0) (l : Fin q) :
    Nonstar.Complete (cellParent p a) (cellLabels B p q r a b k β l) := by
  let _ : NeZero (p^a) := ⟨(pow_pos hp.pos _).ne'⟩
  exact Nonstar.all_children_complete hp hp2 (hp2.trans hpq) (cellParent p a)
    (cellParent_fibre hp (by omega)) (cellLabels B p q r a b k β)
    (fun i => (cellLabels_card h hp hq hr hp2 hpq hqr hN k β i).trans (hc i)) hd
    (fun i j _ => cell_symmetric h hp hq hr hp2 hpq hqr ha hb hN hβ hp' hq' hz i j) l

/-- Reassemble the full last p-children in the original set. The other
odd labels are held fixed jointly modulo q^b r. -/
theorem finish_children (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r)))
    (hcell : ∀ k < r, ∃ β < q^(b-1),
      (∀ y ∈ prefixSet B r k, y.val % q^(b-1) = β) ∧
      (∀ l : Fin q, (cellGroup B q r b k β l).card = p) ∧
      Function.Injective (cellLabels B p q r a b k β) ∧
      ∃ x ∈ A, ∃ y ∈ A, x.val % p ≠ y.val % p ∧ x.val % q ≠ y.val % q ∧
        mask (prefixSet B r k) (x-y) = 0) :
    ∀ w < p^(a-1), CompleteChildren B p (a-1) (q^b*r) w := by
  let _ : NeZero (p^a) := ⟨(pow_pos hp.pos _).ne'⟩
  have hqrN : q^b*r ∣ N := ⟨2^c*p^a, by rw [hN]; ac_rfl⟩
  have hqN := (dvd_mul_right (q^b) r).trans hqrN
  have hrN := (dvd_mul_left r (q^b)).trans hqrN
  have hcop := ((Nat.coprime_primes hq hr).mpr hqr.ne).pow_left b
  intro w hw z hz i
  obtain ⟨hzB, hzp⟩ := mem_filter.mp hz
  let k := z.val % r
  obtain ⟨β, hβ, hall, hc, hd, x, _, y, _, hp', hq', hzero⟩ :=
    hcell k (Nat.mod_lt _ hr.pos)
  have hzβ := hall z (mem_filter.mpr ⟨hzB, rfl⟩)
  let l : Fin q := ⟨z.val / q^(b-1) % q, Nat.mod_lt _ hq.pos⟩
  have hzq : z.val % q^b = β + l.val*q^(b-1) := by
    have he := (child_residue_iff hq.pos hβ z.val l).mpr ⟨hzβ, rfl⟩
    rwa [Nat.sub_add_cancel (show 1 ≤ b by omega)] at he
  have hzg : z ∈ cellGroup B q r b k β l := mem_cellGroup.mpr ⟨hzB, rfl, hzq⟩
  have hzlabel : (↑z.val : ZMod (p^a)) ∈ cellLabels B p q r a b k β l :=
    mem_image_of_mem (fun z : ZMod N => (↑z.val : ZMod (p^a))) hzg
  let v : ZMod (p^a) := ↑(w+i.val*p^(a-1))
  have hvlt : w+i.val*p^(a-1) < p^a := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ a by omega)] using child_lt hw i
  have hpar : cellParent p a v = cellParent p a (↑z.val) := by
    rw [cellParent, cellParent, show v.val = _ from ZMod.val_cast_of_lt hvlt,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.sub_le _ _)), hzp]
  have hfull := cell_complete h hp hq hr hp2 hpq hqr ha hb hN hβ hc hd hp' hq' hzero l
  obtain ⟨u, hu, huv⟩ := mem_image.mp (hfull _ hzlabel v hpar)
  obtain ⟨huB, hur, huq⟩ := mem_cellGroup.mp hu
  have hup : u.val % p^a = w+i.val*p^(a-1) := by
    have he := congrArg ZMod.val huv
    change (↑u.val : ZMod (p^a)).val = (↑(w+i.val*p^(a-1)) : ZMod (p^a)).val at he
    rwa [ZMod.val_natCast, ZMod.val_cast_of_lt hvlt] at he
  have hboth : u.val % (q^b*r) = z.val % (q^b*r) :=
    (residue_dvd_iff hqrN _ _).mp (hcop.mul_dvd_of_dvd_of_dvd
      ((residue_dvd_iff hqN _ _).mpr (huq.trans hzq.symm))
      ((residue_dvd_iff hrN _ _).mpr hur))
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)]
  refine ⟨u, ⟨mem_filter.mpr ⟨huB, hup⟩, hboth⟩, ?_⟩
  rintro u' ⟨hu', he⟩
  obtain ⟨hu'B, hu'p⟩ := mem_filter.mp hu'
  have hdiv := (residue_dvd_iff hqrN _ _).mpr he
  have hqz := (residue_dvd_iff hqN _ _).mp ((dvd_mul_right _ _).trans hdiv)
  have hrz := (residue_dvd_iff hrN _ _).mp ((dvd_mul_left _ _).trans hdiv)
  have hu'g : u' ∈ cellGroup B q r b k β l :=
    mem_cellGroup.mpr ⟨hu'B, hrz, hqz.trans hzq⟩
  exact cell_inj h hp hq hr hp2 hpq hqr hN k β l hu'g hu
    ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hu'p.trans hup.symm))

end TriplePriority
