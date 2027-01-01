module

public import Cui.Triple.Restrict
public import Cui.Triple.PrefixPhase

/-!
# A concentrated side of a spectral pair

A single occupied prefix on one side gives an honest spectral pair in
the quotient by dividing that side and projecting the other side.
The count of one residue in a tiling then gives an obstruction.
-/

@[expose] public section

namespace TriplePriority

open ZMod Finset AddChar

variable {N k L r M d m z : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- A one-prefix hypothesis permits compression in the complex field.
The projection on the opposite side is injective. -/
theorem spectral_compress_prefix [NeZero L] (hs : SpectralPair A B)
    (hN : N = k * L) (hL : L ∣ N) (hA : A.card ≤ (prefixSet A k z).card) :
    let π := ZMod.castHom hL (ZMod L)
    Set.InjOn π (B : Set (ZMod N)) ∧
      ∃ A' : Finset (ZMod L), SpectralPair A' (B.image π) := by
  intro π
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => NeZero.ne N (by rw [hN, h, zero_mul])
  let f : ZMod N → ZMod L := fun x => ↑(x.val / k)
  have heq : prefixSet A k z = A := eq_of_subset_of_card_le (filter_subset _ _) hA
  have hx (x : ZMod N) (ha : x ∈ A) : x = (z : ZMod N) + multipleEmbedding hN (f x) := by
    have hr : x.val % k = z := (mem_filter.mp (show x ∈ prefixSet A k z by rwa [heq])).2
    have hd : x.val / k < L := (Nat.div_lt_iff_lt_mul hk).mpr
      (by rw [mul_comm, ← hN]; exact x.val_lt)
    change x = (z : ZMod N) + (k : ZMod N) * ↑(↑(x.val / k) : ZMod L).val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd, ← Nat.cast_mul, ← Nat.cast_add,
      ← hr, Nat.mod_add_div, ZMod.natCast_zmod_val]
  have hi : Set.InjOn f (A : Set (ZMod N)) := by
    intro x ha y hb h
    exact (hx x ha).trans ((congrArg (fun v => (z : ZMod N) + multipleEmbedding hN v) h).trans
      (hx y hb).symm)
  have hz (u) (hu : u ∈ B) (v) (hv : v ∈ B) (hne : u ≠ v) :
      (∑ x ∈ A, stdAddChar (f x * (π u - π v))) = 0 := by
    have hn := (primitive_value ((z : ZMod N) * (u-v))).ne_zero (addOrderOf_pos _).ne'
    apply mul_left_cancel₀ hn
    rw [mul_zero, Finset.mul_sum, ← hs.2 u hu v hv hne]
    refine sum_congr rfl fun x ha => ?_
    conv_rhs => rw [hx x ha]
    rw [add_mul, map_add_eq_mul]
    congr 1
    change _ = stdAddChar ((k : ZMod N) * residueRep N (f x) * (u-v))
    rw [mul_assoc, ← stdAddChar_quotient hN hL, map_mul (ZMod.castHom hL (ZMod L)),
      map_sub (ZMod.castHom hL (ZMod L)), cast_residueRep]
  have hj : Set.InjOn π (B : Set (ZMod N)) := by
    intro u hu v hv he
    by_contra hne
    have hm : 0 < A.card := hs.1.symm ▸ card_pos.mpr ⟨u, hu⟩
    have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact hn (by simpa [he] using hz u hu v hv hne)
  refine ⟨hj, A.image f, ?_, ?_⟩
  · rw [card_image_of_injOn hi, card_image_of_injOn hj, hs.1]
  · intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    rw [Finset.sum_image hi]
    exact hz a ha b hb (fun he => hne (congrArg π he))

omit [NeZero N] in
/-- Exactly M elements of the group of order rM reduce to zero modulo r. -/
theorem zero_residue_size [NeZero (r*M)] [NeZero M] [NeZero r]
    (hr : r ∣ r*M) :
    (∑ x : ZMod (r*M), if ZMod.castHom hr (ZMod r) x = 0 then (1 : ℕ) else 0) = M := by
  let ι := multipleEmbedding (N := r*M) (k := r) (M := M) rfl
  let τ := ZMod.castHom hr (ZMod r)
  have he : (univ.filter fun x => τ x = 0) = univ.image ι := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      have hdiv : r ∣ x.val := by
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast τ, ZMod.natCast_zmod_val, hx]
      obtain ⟨y, hy⟩ := hdiv
      have hyM : y < M := (Nat.mul_lt_mul_left (NeZero.pos r)).mp (by rw [← hy]; exact x.val_lt)
      refine ⟨(↑y : ZMod M), ?_⟩
      change (r : ZMod (r*M)) * ↑(↑y : ZMod M).val = x
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hyM, ← Nat.cast_mul, ← hy, ZMod.natCast_zmod_val]
    · rintro ⟨y, rfl⟩
      change τ ((r : ZMod (r*M)) * residueRep (r*M) y) = 0
      rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  change (∑ x : ZMod (r*M), if τ x = 0 then (1 : ℕ) else 0) = M
  rw [← Finset.sum_filter, he, sum_const, smul_eq_mul, mul_one,
    card_image_of_injective _ (multipleEmbedding_injective _), card_univ, ZMod.card]

/-- Count representations with sum zero modulo r, using the tiling of the
projected set. Their number is a sum of original first-digit populations. -/
theorem first_count_dvd_of_projected_tile [NeZero (r*M)] [NeZero M] [NeZero r]
    (hL : r*M ∣ N)
    (hj : Set.InjOn (ZMod.castHom hL (ZMod (r*M))) (B : Set (ZMod N)))
    (ho : ∀ i : Fin r, r ∣ (prefixSet B r i.val).card)
    {T : Set (ZMod (r*M))}
    (ht : Tiles (↑(B.image (ZMod.castHom hL (ZMod (r*M)))) : Set (ZMod (r*M))) T) :
    r ∣ M := by
  classical
  let π := ZMod.castHom hL (ZMod (r*M))
  let τ := ZMod.castHom (dvd_mul_right r M) (ZMod r)
  let g : T × B → ZMod (r*M) := fun w => π w.2.val + w.1.val
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨t,x⟩ ⟨u,y⟩ h
      obtain ⟨w, _, hw⟩ := ht (g (t,x))
      have h1 : (π x.val, t.val) = w :=
        hw _ ⟨mem_image_of_mem π x.property, t.property, rfl⟩
      have h2 : (π y.val, u.val) = w :=
        hw _ ⟨mem_image_of_mem π y.property, u.property, h.symm⟩
      have he := h1.trans h2.symm
      exact Prod.ext (Subtype.ext (congrArg Prod.snd he))
        (Subtype.ext (hj x.property y.property (congrArg Prod.fst he)))
    · intro x
      obtain ⟨⟨y,t⟩, ⟨hy,ht',hx⟩, _⟩ := ht x
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact ⟨(⟨t,ht'⟩,⟨b,hb⟩), hx⟩
  have hval (x : ZMod N) : τ (π x) = (x.val : ZMod r) := by
    rw [← map_natCast τ, ← map_natCast π, ZMod.natCast_zmod_val]
  let test : ZMod (r*M) → ℕ := fun x => if τ x = 0 then 1 else 0
  have hsum : ∑ w : T × B, test (g w) = M :=
    (Equiv.sum_comp (Equiv.ofBijective g hg) test).trans (zero_residue_size (dvd_mul_right r M))
  rw [← hsum, Fintype.sum_prod_type]
  apply dvd_sum
  intro t _
  let i : Fin r := ⟨(-τ t.val).val, ZMod.val_lt _⟩
  have he (x : ZMod N) : τ (π x + t.val) = 0 ↔ x.val % r = i.val := by
    rw [map_add, hval, add_eq_zero_iff_eq_neg, ← (ZMod.val_injective r).eq_iff, ZMod.val_natCast]
  change r ∣ ∑ x : B, if τ (π x.val + t.val) = 0 then (1 : ℕ) else 0
  simp only [he]
  rw [Finset.sum_coe_sort B (fun x => if x.val % r = i.val then (1 : ℕ) else 0),
    ← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]
  exact ho i

theorem concentrated_impossible [NeZero (r*M)] (hs : SpectralPair A B)
    (hB : B.card = m) (hN : N = r^d * M) (hM : ¬ r ∣ M) (hd : 1 ≤ d)
    (hA : A.card ≤ (prefixSet A (r^(d-1)) z).card)
    (ho : ∀ i : Fin r, r ∣ (prefixSet B r i.val).card)
    (hc : CommonAt (r*M) m) : False := by
  let _ : NeZero M := ⟨fun he => hM (he ▸ dvd_zero r)⟩
  let _ : NeZero r := ⟨fun he => NeZero.ne (r*M) (by rw [he, zero_mul])⟩
  have he : N = r^(d-1) * (r*M) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd, ← hN]
  have hL : r*M ∣ N := (dvd_mul_left _ _).trans he.symm.dvd
  let π := ZMod.castHom hL (ZMod (r*M))
  obtain ⟨hj, A', hs'⟩ := spectral_compress_prefix hs he hL hA
  have hB' : (B.image π).card = m := (card_image_of_injOn hj).trans hB
  obtain ⟨T, hT⟩ := hc A' (hs'.1.trans hB')
  exact hM (first_count_dvd_of_projected_tile hL hj ho (hT _ hB' hs'.symm))

end TriplePriority
