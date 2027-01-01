module

public import Cui.Triple.FullEnd

/-!
# Counts for a complete last digit

Restriction to a class modulo a divisor of L preserves completeness.
The arguments apply to any finite set, independently of spectrality.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q a L b : ℕ} {B : Finset (ZMod N)}

/-- Count a q-class by first splitting into the p-classes. -/
theorem prefix_card_partition (A : Finset (ZMod N)) (hp : 0 < p) (q i : ℕ) :
    (prefixSet A q i).card =
      ∑ j : Fin p, (prefixSet (prefixSet A p j.val) q i).card := by
  rw [← prefix_card_total (prefixSet A q i) hp]
  refine sum_congr rfl fun j _ => ?_
  apply congrArg Finset.card
  ext x
  simp only [prefixSet, mem_filter]
  tauto

/-- Restrict a complete parent to a label carried by L. -/
theorem completeChildren_prefix (hc : CompleteChildren B p a L b) (hq : q ∣ L)
    (i : ℕ) : CompleteChildren (prefixSet B q i) p a L b := by
  intro z hz j
  obtain ⟨hz',hzb⟩ := mem_filter.mp hz
  obtain ⟨hzB,hzi⟩ := mem_filter.mp hz'
  obtain ⟨u,⟨hu,he⟩,huniq⟩ := hc z (mem_filter.mpr ⟨hzB,hzb⟩) j
  have hui : u.val % q = i := by
    rw [← Nat.mod_mod_of_dvd u.val hq, he, Nat.mod_mod_of_dvd _ hq, hzi]
  obtain ⟨huB,huj⟩ := mem_filter.mp hu
  refine ⟨u,⟨mem_filter.mpr ⟨mem_filter.mpr ⟨huB,hui⟩,huj⟩,he⟩,?_⟩
  rintro v ⟨hv,hev⟩
  obtain ⟨hv',hvj⟩ := mem_filter.mp hv
  exact huniq v ⟨mem_filter.mpr ⟨(mem_filter.mp hv').1,hvj⟩,hev⟩

/-- Within each parent the selection has one p-th of the original size. -/
theorem chosen_parent_count (hp : p.Prime) (hb : b < p^a)
    (hc : CompleteChildren B p a L b) (f : ℕ → Fin p) :
    (prefixSet (chosenChildren B p a f) (p^a) b).card * p =
      (prefixSet B (p^a) b).card := by
  let C (j : Fin p) := prefixSet B (p^(a+1)) (b+j.val*p^a)
  have he : prefixSet (chosenChildren B p a f) (p^a) b = C (f b) := by
    ext y
    simp only [C,chosenChildren,prefixSet,mem_filter,child_residue_iff hp.pos hb]
    by_cases h : y.val % p^a = b
    · simp [h,digit]
    · simp [h]
  have hj (j : Fin p) : (C j).card = (C (f b)).card := by
    obtain ⟨e,_⟩ := sparse_child_equiv hp hb hc j (f b)
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  rw [he,prefix_card_children B hp.pos hb]
  calc
    (C (f b)).card * p = ∑ _j : Fin p, (C (f b)).card := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    _ = _ := sum_congr rfl (fun j _ => (hj j).symm)

theorem chosen_total_count (hp : p.Prime)
    (hc : ∀ b < p^a, CompleteChildren B p a L b) (f : ℕ → Fin p) :
    (chosenChildren B p a f).card * p = B.card := by
  rw [← prefix_card_total (chosenChildren B p a f) (pow_pos hp.pos a),
    ← prefix_card_total B (pow_pos hp.pos a), Finset.sum_mul]
  exact sum_congr rfl (fun b _ => chosen_parent_count hp b.isLt (hc _ b.isLt) f)

theorem full_end_prefix_count (hp : p.Prime)
    (hc : ∀ b < p^a, CompleteChildren B p a L b) (hq : q ∣ L)
    (f : ℕ → Fin p) (i : ℕ) :
    (prefixSet (chosenChildren B p a f) q i).card * p = (prefixSet B q i).card := by
  have he : prefixSet (chosenChildren B p a f) q i =
      chosenChildren (prefixSet B q i) p a f := by
    ext x
    simp only [prefixSet,chosenChildren,mem_filter]
    tauto
  rw [he]
  exact chosen_total_count hp
    (fun b hb => completeChildren_prefix (hc b hb) hq i) f

theorem full_end_fullFirst (hp : p.Prime)
    (hc : ∀ b < p^a, CompleteChildren B p a L b) (hq : q ∣ L)
    (f : ℕ → Fin p) (hfull : FullFirst B q) : FullFirst (chosenChildren B p a f) q := by
  intro i
  have h := hfull i
  rw [← full_end_prefix_count hp hc hq f] at h
  exact Nat.pos_of_mul_pos_right h

theorem full_end_prefix_dvd (hp : p.Prime)
    (hc : ∀ b < p^a, CompleteChildren B p a L b) (hq : q ∣ L)
    (i : ℕ) : p ∣ (prefixSet B q i).card := by
  rw [← full_end_prefix_count hp hc hq (fun _ => ⟨0,hp.pos⟩)]
  exact dvd_mul_left _ _

end TriplePriority
