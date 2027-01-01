module

public import Cui.Triple.RectLines
public import Cui.Triple.MixedParity
public import Cui.Triple.Middle

/-!
# Rectangular parity and the obstruction from a pure zero

A mixed zero gives rectangular parity for the actual support. A simultaneous
pure zero forces divisibility of the leaf size by the smaller prime.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod
variable {N p a r : ℕ} {F : Finset (ZMod N)}

theorem rect_entry_count (hinj : ∀ x ∈ F, ∀ y ∈ F,
    x.val % p^a = y.val % p^a → x.val % r = y.val % r → x = y) (u v : ℕ) :
    (prefixSet (prefixSet F (p^a) u) r v).card ≤ 1 := by
  refine card_le_one_iff.mpr ?_
  intro x y hx hy
  obtain ⟨hx,hxr⟩ := mem_filter.mp hx
  obtain ⟨hx,hxp⟩ := mem_filter.mp hx
  obtain ⟨hy,hyr⟩ := mem_filter.mp hy
  obtain ⟨hy,hyp⟩ := mem_filter.mp hy
  exact hinj _ hx _ hy (hxp.trans hyp.symm) (hxr.trans hyr.symm)

theorem rectBit_count (hinj : ∀ x ∈ F, ∀ y ∈ F,
    x.val % p^a = y.val % p^a → x.val % r = y.val % r → x = y)
    (w : ℕ) (i : Fin p) (k : Fin r) :
    rectBit F p a r w i k =
      (prefixSet (prefixSet F (p^a) (w+i.val*p^(a-1))) r k.val).card := by
  have he : 0 < (prefixSet (prefixSet F (p^a) (w+i.val*p^(a-1))) r k.val).card ↔
      RectCell F p a r w i k := by
    simp only [card_pos,Finset.Nonempty,prefixSet,mem_filter,RectCell,Supports,and_assoc]
  unfold rectBit
  split
  next h => exact le_antisymm (he.mpr h) (rect_entry_count hinj _ _)
  next h => exact (Nat.eq_zero_of_not_pos (he.not.mpr h)).symm

theorem rect_even_of_mixed (hp : p.Prime) (hr : r.Prime) (hp2 : 2 < p) (hr2 : 2 < r)
    (hpr : p < r) (ha : 1 ≤ a)
    (hinj : ∀ x ∈ F, ∀ y ∈ F, x.val % p^a = y.val % p^a →
      x.val % r = y.val % r → x = y)
    (hmix : ModZero F (p^a*r)) : RectEven F p a r := by
  intro w hw i j _ k l _
  have hlt (m : Fin p) : w + m.val*p^(a-1) < p^a := by
    simpa only [Nat.sub_add_cancel ha] using child_lt hw m
  have he : (w+i.val*p^(a-1)) % p^(a-1) = (w+j.val*p^(a-1)) % p^(a-1) := by
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
  have h := mixed_parity hp hr hp2 hr2 hpr.ne ha F hmix
    (hlt i) (hlt j) he k.isLt l.isLt
  have htwo : (2 : FTwo) = 0 := by exact_mod_cast (CharP.cast_eq_zero FTwo 2)
  rw [even_iff_two_dvd, ← CharP.cast_eq_zero_iff FTwo 2]
  simp only [rectBit_count hinj,Nat.cast_add]
  have aux (x y z t : FTwo) (e : x+t = y+z) : x+y+z+t = 0 := by
    rw [show x+y+z+t = (x+t)+(y+z) by ac_rfl, e, ← two_mul,htwo,zero_mul]
  exact aux _ _ _ _ h

theorem mixed_pure_dvd (hp : p.Prime) (hr : r.Prime) (hp2 : 2 < p) (hr2 : 2 < r)
    (hpr : p < r) (ha : 1 ≤ a)
    (hinj : ∀ x ∈ F, ∀ y ∈ F, x.val % p^a = y.val % p^a →
      x.val % r = y.val % r → x = y)
    (hmix : ModZero F (p^a*r)) (hpure : ModZero F (p^a)) : p ∣ F.card := by
  cases a with
  | zero => omega
  | succ s =>
    let _ : NeZero (p^(s+1)) := ⟨(pow_pos hp.pos _).ne'⟩
    have hcop : ¬ r ∣ p^(s+1) := hr.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes hr hp).mpr hpr.ne').pow_right (s+1))
    rw [← prefix_card_total F hr.pos]
    apply dvd_sum
    intro k _
    let G := prefixSet F r k.val
    have hz : ModZero G (p^(s+1)) :=
      (mixed_slice_zero hr (hr.odd_of_ne_two hr2.ne') hcop F hmix k.val k.isLt).mp hpure
    have hsmall (u : ℕ) : (prefixSet G (p^(s+1)) u).card ≤ 1 := by
      have heq : prefixSet G (p^(s+1)) u = prefixSet (prefixSet F (p^(s+1)) u) r k.val := by
        ext x
        simp only [G,prefixSet,mem_filter]
        tauto
      rw [heq]
      exact rect_entry_count hinj _ _
    change p ∣ G.card
    rw [← prefix_card_total G (pow_pos hp.pos s)]
    apply dvd_sum
    intro z _
    let l : Fin p := ⟨0,hp.pos⟩
    have he (i : Fin p) : (prefixSet G (p^(s+1)) (z.val+i.val*p^s)).card =
        (prefixSet G (p^(s+1)) (z.val+l.val*p^s)).card := by
      have h := modZero_siblings hp hp2 G hz z.val i.val l.val
      rw [← Nat.cast_add, ← Nat.cast_add, residueCount_prefix G (child_lt z.isLt i),
        residueCount_prefix G (child_lt z.isLt l)] at h
      have h1 := hsmall (z.val+i.val*p^s)
      have h2 := hsmall (z.val+l.val*p^s)
      generalize (prefixSet G (p^(s+1)) (z.val+i.val*p^s)).card = m at h h1 ⊢
      generalize (prefixSet G (p^(s+1)) (z.val+l.val*p^s)).card = n at h h2 ⊢
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;>
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp at h ⊢
    rw [prefix_card_children G hp.pos z.isLt]
    rw [sum_congr rfl (fun i _ => he i),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact dvd_mul_right _ _

end TriplePriority
