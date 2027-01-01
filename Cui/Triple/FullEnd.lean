module

public import Cui.Triple.DyadicMiddle
public import Cui.Triple.DigitPhase

/-!
# Independent choices of the last column digit

The selection can vary from parent to parent. Equality of the restricted
complex masks follows by lifting the reduced Gram identities, with the
binary coordinates still present in the original matrix.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod Matrix

variable {N c p a L : ℕ} [NeZero N] {A B : Finset (ZMod N)}

def chosenChildren (B : Finset (ZMod N)) (p a : ℕ) (f : ℕ → Fin p) :=
  B.filter fun y => digit p a y = (f (y.val % p^a)).val

theorem chosenChildren_mask (B : Finset (ZMod N)) (hp : 0 < p)
    (f : ℕ → Fin p) (a : ℕ) (u : ZMod N) :
    mask (chosenChildren B p a f) u =
      ∑ b ∈ range (p^a), mask (prefixSet B (p^(a+1)) (b+(f b).val*p^a)) u := by
  let C := chosenChildren B p a f
  have hmem : ∀ y ∈ C, y.val % p^a ∈ range (p^a) :=
    fun y _ => mem_range.mpr (Nat.mod_lt _ (pow_pos hp _))
  change mask C u = _
  unfold mask
  rw [← sum_fiberwise_of_maps_to (g := fun y : ZMod N => y.val % p^a) hmem]
  refine sum_congr rfl fun b hb => ?_
  have he : C.filter (fun y => y.val % p^a = b) =
      prefixSet B (p^(a+1)) (b+(f b).val*p^a) := by
    ext y
    simp only [C,chosenChildren,prefixSet,mem_filter,child_residue_iff hp (mem_range.mp hb)]
    by_cases h : y.val % p^a = b
    · simp [h,digit]
    · simp [h]
  rw [he]

omit [NeZero N] in
theorem odd_axis_gt_two (hp : p.Prime) (hodd : Odd (p^(a+1)*L)) : 2 < p := by
  refine lt_of_le_of_ne hp.two_le ?_
  intro he
  have hd : p ∣ p^(a+1)*L := dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
  exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (he.symm ▸ hd))

/-- All children of a complete parent have the same complex mask on
a difference of two rows with the same first digit. -/
theorem complete_parent_mask (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(a+1)*L)) (hodd : Odd (p^(a+1)*L)) (hM : ¬p ∣ 2^c*L)
    {b : ℕ} (hb : b < p^a) (hc : CompleteChildren B p a L b)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hxy : x.val % p = y.val % p)
    (i j : Fin p) :
    mask (prefixSet B (p^(a+1)) (b+i.val*p^a)) (x-y) =
      mask (prefixSet B (p^(a+1)) (b+j.val*p^a)) (x-y) := by
  have he : N = p^(a+1)*(2^c*L) := hN.trans (mul_left_comm ..)
  obtain ⟨w,hw⟩ := exists_binary_root hodd
  have hl := end_child_lift hs hm hp (odd_axis_gt_two hp hodd) he hM hN hodd
    (x.val % p) hb i j hw
    (fun u v h => complete_child_rows hp hN hM hb hc w hw u.val v.val h i j)
  have e := congrArg (fun T : Matrix A A ℂ => T ⟨x,hx⟩ ⟨y,hy⟩) hl
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩).ne'
  apply mul_left_cancel₀ (inv_ne_zero hn)
  simpa only [cutGram_apply,mem_rowFibre,hxy,ite_true,and_self,childProj,colProj_apply] using e

/-- The selected Gram equals 1/p times the full Gram on each first row
class, including the diagonal entries. -/
theorem full_end_mask (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(a+1)*L)) (hodd : Odd (p^(a+1)*L)) (hM : ¬p ∣ 2^c*L)
    (hc : ∀ b < p^a, CompleteChildren B p a L b) (f : ℕ → Fin p)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hxy : x.val % p = y.val % p) :
    mask B (x-y) = (p : ℂ) * mask (chosenChildren B p a f) (x-y) := by
  let g (z : ZMod N) : Fin p := ⟨digit p a z,Nat.mod_lt _ hp.pos⟩
  have hall : mask B (x-y) =
      ∑ i : Fin p, mask (B.filter fun z => digit p a z = i.val) (x-y) := by
    unfold mask
    simp_rw [Finset.sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single_of_mem (g z) (mem_univ _)]
    · exact (ite_eq_left rfl).symm
    · intro i _ hn
      exact ite_eq_right fun e => hn (Fin.ext e.symm)
  rw [hall]
  calc
    _ = ∑ _i : Fin p, mask (chosenChildren B p a f) (x-y) := by
      refine sum_congr rfl fun i _ => ?_
      rw [digit_mask_split B hp.pos a i, chosenChildren_mask B hp.pos]
      exact sum_congr rfl (fun b hb => complete_parent_mask hs hm hp hN hodd hM
        (mem_range.mp hb) (hc b (mem_range.mp hb)) hx hy hxy i (f b))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- One arbitrary child per parent gives the correct cardinality and
complex orthogonality within every first row class. -/
theorem full_end (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(a+1)*L)) (hodd : Odd (p^(a+1)*L)) (hM : ¬p ∣ 2^c*L)
    (hc : ∀ b < p^a, CompleteChildren B p a L b) (f : ℕ → Fin p) :
    (chosenChildren B p a f).card * p = B.card ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x.val % p = y.val % p →
        mask (chosenChildren B p a f) (x-y) = 0 := by
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by
      have := Nat.odd_iff.mp hm
      omega)
    have he := full_end_mask hs hm hp hN hodd hM hc f hx hx rfl
    simp [mask] at he
    rw [mul_comm]
    exact_mod_cast he.symm
  · intro x hx y hy hne hxy
    have he := full_end_mask hs hm hp hN hodd hM hc f hx hy hxy
    have hz : mask B (x-y) = 0 := hs.symm.2 _ hx _ hy hne
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left (by exact_mod_cast hp.ne_zero)


/-- Every first row class and every permitted selection have equal size. -/
theorem full_end_size (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(a+1)*L)) (hodd : Odd (p^(a+1)*L)) (hM : ¬p ∣ 2^c*L)
    (hc : ∀ b < p^a, CompleteChildren B p a L b) (f : ℕ → Fin p) (i : Fin p) :
    (prefixSet A p i.val).card = (chosenChildren B p a f).card := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by
    rw [← hs.1]
    have := Nat.odd_iff.mp hm
    omega)
  let b := y.val % p^a
  have hb : b < p^a := Nat.mod_lt _ (pow_pos hp.pos _)
  have hn : (prefixSet B (p^a) b).Nonempty := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  have he : p * (chosenChildren B p a f).card = A.card :=
    (Nat.mul_comm ..).trans ((full_end hs hm hp hN hodd hM hc f).1.trans hs.1.symm)
  have hle (j : Fin p) (_ : j ∈ univ) :
      (prefixSet A p j.val).card ≤ (chosenChildren B p a f).card := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [he]
    exact complete_parent_bound hs hm hp (odd_axis_gt_two hp hodd) hN hodd hM hb hn
      (hc b hb) j.val
  have hsum : (∑ j : Fin p, (prefixSet A p j.val).card) =
      ∑ _j : Fin p, (chosenChildren B p a f).card := by
    rw [prefix_card_total A hp.pos,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,he]
  exact (sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ _)

/-- A genuine complex spectral pair in the original group for every
independent choice of a first row digit and a last column section. -/
theorem full_end_pair (hs : SpectralPair A B) (hm : Odd A.card) (hp : p.Prime)
    (hN : N = 2^c*(p^(a+1)*L)) (hodd : Odd (p^(a+1)*L)) (hM : ¬p ∣ 2^c*L)
    (hc : ∀ b < p^a, CompleteChildren B p a L b) (f : ℕ → Fin p) (i : Fin p) :
    SpectralPair (chosenChildren B p a f) (prefixSet A p i.val) := by
  refine ⟨(full_end_size hs hm hp hN hodd hM hc f i).symm,?_⟩
  intro x hx y hy hne
  obtain ⟨hxA,hxi⟩ := mem_filter.mp hx
  obtain ⟨hyA,hyi⟩ := mem_filter.mp hy
  exact (full_end hs hm hp hN hodd hM hc f).2 x hxA y hyA hne (hxi.trans hyi.symm)

end TriplePriority
