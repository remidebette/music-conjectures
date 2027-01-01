module

public import Cui.Triple.LineParent

/-! Cells with a fixed r-label and a fixed last q-child. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c : ℕ} {A B : Finset (ZMod N)}

def cellGroup (B : Finset (ZMod N)) (q r b k β : ℕ) (l : Fin q) :=
  prefixSet (prefixSet B r k) (q^b) (β+l.val*q^(b-1))

def cellLabels (B : Finset (ZMod N)) (p q r a b k β : ℕ) (l : Fin q) :=
  (cellGroup B q r b k β l).image (fun z ↦ (↑z.val : ZMod (p^a)))

theorem mem_cellGroup {k β : ℕ} {l : Fin q} {z : ZMod N} :
    z ∈ cellGroup B q r b k β l ↔
    z ∈ B ∧ z.val % r = k ∧ z.val % q^b = β + l.val*q^(b-1) := by
  simp only [cellGroup, prefixSet, mem_filter, and_assoc]

variable [NeZero N]

theorem cell_inj (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (k β : ℕ) (l : Fin q) :
    Set.InjOn (fun z : ZMod N ↦ (↑z.val : ZMod (p^a)))
      (cellGroup B q r b k β l : Set (ZMod N)) := by
  have hm : Odd B.card := by
    rw [← h.middle.pair.1, h.middle.size]
    exact ((hp.odd_of_ne_two hp2.ne').mul (hq.odd_of_ne_two (hp2.trans hpq).ne')).mul
      (hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne')
  intro x hx y hy he
  obtain ⟨hxB, hxr, hxq⟩ := mem_cellGroup.mp hx
  obtain ⟨hyB, hyr, hyq⟩ := mem_cellGroup.mp hy
  exact line_labels_inj h.middle.pair.symm hm hp hq hr hpq hqr hN (Subset.refl B)
    x hxB y hyB ((ZMod.natCast_eq_natCast_iff' _ _ _).mp he)
    (hxq.trans hyq.symm) (hxr.trans hyr.symm)

theorem cellLabels_card (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hN : N = 2^c*(q^b*(p^a*r)))
    (k β : ℕ) (l : Fin q) :
    (cellLabels B p q r a b k β l).card = (cellGroup B q r b k β l).card :=
  card_image_of_injOn (cell_inj h hp hq hr hp2 hpq hqr hN k β l)

end TriplePriority
