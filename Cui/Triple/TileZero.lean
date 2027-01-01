module

public import Cui.Triple.Saturated
public import Cui.Triple.PrefixPhase

/-!
# A pure zero forced by tiling, and the last level after projection

A tiling partitions the nontrivial characters between the two masks.
At each prime dividing the set size this forces at least one pure zero.
A quotient which is injective on the set and tiles transfers such a zero
back with exactly the same order.
-/

@[expose] public section

namespace TriplePriority

open Finset AddChar ZMod

variable {N q L K d M : ℕ} [NeZero N] {B C : Finset (ZMod N)} {T : Set (ZMod N)}

omit [NeZero N] in
/-- The unique-representation definition gives an actual product bijection. -/
theorem tiled_bijective (ht : Tiles (B : Set (ZMod N)) (C : Set (ZMod N))) :
    Function.Bijective (fun w : B × C => w.1.val + w.2.val) := by
  constructor
  · rintro ⟨a,b⟩ ⟨x,y⟩ h
    obtain ⟨u, _, hu⟩ := ht (a.val + b.val)
    have h1 : (a.val, b.val) = u := hu _ ⟨a.property, b.property, rfl⟩
    have h2 : (x.val, y.val) = u := hu _ ⟨x.property, y.property, h.symm⟩
    have he := h1.trans h2.symm
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · intro x
    obtain ⟨⟨b,c⟩, ⟨hb,hc,hx⟩, _⟩ := ht x
    exact ⟨(⟨b,hb⟩,⟨c,hc⟩), hx⟩

theorem tiled_card (ht : Tiles (B : Set (ZMod N)) (C : Set (ZMod N))) :
    B.card * C.card = N := by
  have h := Fintype.card_congr (Equiv.ofBijective _ (tiled_bijective ht))
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, ZMod.card] at h

theorem tiled_mask_product (ht : Tiles (B : Set (ZMod N)) (C : Set (ZMod N)))
    {z : ZMod N} (hne : z ≠ 0) : mask B z * mask C z = 0 := by
  have h := Equiv.sum_comp (Equiv.ofBijective _ (tiled_bijective ht))
    (fun x => stdAddChar (x*z))
  change (∑ w : B × C, stdAddChar ((w.1.val + w.2.val) * z)) = _ at h
  rw [Fintype.sum_prod_type] at h
  simp only [add_mul, map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [Finset.sum_coe_sort B (fun x => stdAddChar (x*z)),
      Finset.sum_coe_sort C (fun x => stdAddChar (x*z))] at h
  apply h.trans
  simp_rw [mul_comm _ z]
  exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N hne)

/-- A prime dividing the set size occurs at a pure zero of that set. -/
theorem tiled_has_pure (hq : q.Prime) (ht : Tiles (B : Set (ZMod N)) T)
    (hd : q ∣ B.card) :
    ∃ z : ZMod N, ∃ j : ℕ, addOrderOf z = q^(j+1) ∧ mask B z = 0 := by
  classical
  let C := T.toFinset
  have ht' : Tiles (B : Set (ZMod N)) (C : Set (ZMod N)) := by simpa [C] using ht
  obtain ⟨a, V, hV, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne N) q hq.ne_one
  by_contra h
  have hdiv : q^(range a).card ∣ C.card := by
    apply power_dvd_card_of_zero_orders hq
    intro j hj
    have hpow : q^(j+1) ∣ N :=
      (Nat.pow_dvd_pow q (mem_range.mp hj)).trans ((dvd_mul_right _ _).trans hN.symm.dvd)
    have ho := order_of_step hpow
    have hne : (↑(N / q^(j+1)) : ZMod N) ≠ 0 := by
      intro he
      rw [he, addOrderOf_zero] at ho
      exact (Nat.one_lt_pow (Nat.succ_ne_zero j) hq.one_lt).ne ho
    refine ⟨_, ho, (mul_eq_zero.mp (tiled_mask_product ht' hne)).resolve_left ?_⟩
    exact fun hz => h ⟨_, j, ho, hz⟩
  rw [card_range] at hdiv
  have hbig := Nat.mul_dvd_mul hd hdiv
  rw [tiled_card ht', hN, mul_comm q] at hbig
  exact hV (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos a) hbig)

omit [NeZero N] in
theorem frequency_order_dvd (z : ZMod N) : addOrderOf z ∣ N := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- If q divides the modulus exactly once the zero has order q itself. -/
theorem tiled_first_step (hq : q.Prime) (ht : Tiles (B : Set (ZMod N)) T)
    (hd : q ∣ B.card) (hN : N = q * L) (hL : ¬ q ∣ L) :
    mask B (↑L : ZMod N) = 0 := by
  obtain ⟨z, j, ho, hz⟩ := tiled_has_pure hq ht hd
  have hdiv := frequency_order_dvd z
  rw [ho, hN, pow_succ'] at hdiv
  have hj : j = 0 := by
    by_contra h
    exact hL ((dvd_pow_self q h).trans (Nat.dvd_of_mul_dvd_mul_left hq.pos hdiv))
  have hqN : q ∣ N := (dvd_mul_right _ _).trans hN.symm.dvd
  have he : N / q = L := by rw [hN, Nat.mul_div_cancel_left _ hq.pos]
  apply mask_eq_zero_of_order B hz
  rw [ho, hj, pow_one, ← he]
  exact order_of_step hqN

/-- A pure order-q zero distributes the set evenly over the first q-digit. -/
theorem first_equal_of_order (hq : q.Prime) {z : ZMod N}
    (ho : addOrderOf z = q) (hz : mask B z = 0) (i j : Fin q) :
    (prefixSet B q i.val).card = (prefixSet B q j.val).card := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have hp : IsPrimitiveRoot (stdAddChar z) q := ho ▸ primitive_value z
  have hsum : ∀ ξ : ℂ, IsPrimitiveRoot ξ q →
      ∑ t : ZMod q, (residueCount B t : ℂ) * ξ ^ t.val = 0 := by
    intro ξ hξ
    apply group_by_residue hξ
    apply integral_mask_at_root hz
    rw [ho]
    exact hξ.isRoot_cyclotomic hq.pos
  have h := Children.siblings (s := 0) hq (by simp) (NeZero.ne (q : ℂ)) hp
    (fun t => (residueCount B t : ℂ)) hsum 0 i.val j.val
  have hc (l : Fin q) : residueCount B (l.val : ZMod q) = (prefixSet B q l.val).card := by
    unfold residueCount prefixSet
    apply congrArg Finset.card
    ext x
    rw [mem_filter, mem_filter, ← (ZMod.val_injective q).eq_iff, ZMod.val_natCast,
      ZMod.val_cast_of_lt l.isLt]
  simp only [pow_zero, mul_one, zero_add, hc] at h
  exact_mod_cast h

theorem tiled_first_equal (hq : q.Prime) (ht : Tiles (B : Set (ZMod N)) T)
    (hd : q ∣ B.card) (hN : N = q * L) (hL : ¬ q ∣ L) (i j : Fin q) :
    (prefixSet B q i.val).card = (prefixSet B q j.val).card := by
  have hqN : q ∣ N := (dvd_mul_right _ _).trans hN.symm.dvd
  have he : N / q = L := by rw [hN, Nat.mul_div_cancel_left _ hq.pos]
  exact first_equal_of_order hq (z := (↑L : ZMod N)) (he ▸ order_of_step hqN)
    (tiled_first_step hq ht hd hN hL) i j

/-- The lifted frequency has the same order, since its primitive root in
the fixed complex character is unchanged. -/
theorem multipleEmbedding_order [NeZero K] (he : N = q*K) (y : ZMod K) :
    addOrderOf (multipleEmbedding he y) = addOrderOf y := by
  have h := primitive_value (multipleEmbedding he y)
  change IsPrimitiveRoot (stdAddChar ((q : ZMod N) * residueRep N y))
    (addOrderOf (multipleEmbedding he y)) at h
  rw [stdAddChar_multiple he] at h
  exact h.eq_orderOf.trans (primitive_value y).eq_orderOf.symm

/-- A tiled injective quotient has already used the unique q-level below
the top. Hence the original set has no zero of maximal q-power order. -/
theorem projected_no_top [NeZero K] {hK : K ∣ N} (hq : q.Prime)
    (he : N = q*K) (hN : N = q^d*M) (hM : ¬ q ∣ M) (hd : 0 < d)
    (hb : q ∣ B.card) (hsq : ¬ q^2 ∣ B.card)
    (hi : Set.InjOn (ZMod.castHom hK (ZMod K)) (B : Set (ZMod N)))
    {S : Set (ZMod K)}
    (ht : Tiles (↑(B.image (ZMod.castHom hK (ZMod K))) : Set (ZMod K)) S)
    {z : ZMod N} (ho : addOrderOf z = q^d) : mask B z ≠ 0 := by
  let π := ZMod.castHom hK (ZMod K)
  have hb' : q ∣ (B.image π).card := by rw [card_image_of_injOn hi]; exact hb
  obtain ⟨y, j, hy, hyz⟩ := tiled_has_pure hq ht hb'
  have hz : mask B (multipleEmbedding he y) = 0 := by
    change mask B ((q : ZMod N) * residueRep N y) = 0
    rw [← mask_quotient he hK B hi, cast_residueRep]
    exact hyz
  have hyo := (multipleEmbedding_order he y).trans hy
  cases d with
  | zero => omega
  | succ a =>
    intro hz'
    have hja := unique_pure_level_at hq hsq hyo ho hz hz'
    have hdiv := frequency_order_dvd y
    rw [hy, hja] at hdiv
    have hbad := Nat.mul_dvd_mul_left q hdiv
    rw [← he, hN, mul_comm q] at hbad
    exact hM (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos _) hbad)

end TriplePriority
