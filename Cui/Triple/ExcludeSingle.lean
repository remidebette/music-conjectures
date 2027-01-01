module

public import Cui.Triple.Nonstar
public import Cui.Triple.LeafOrder
public import Cui.Triple.LastCases
public import Cui.Triple.FibreEndpoints

/-!
# Excluding a single occupied final q-digit

The reflected parity conditions are derived from the original complex
pair and the restricted row orthogonality. The complete r-lines supply
a replacement row on the reference slice whenever needed.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c L : ℕ} [NeZero N] {A B F : Finset (ZMod N)}
    {u v : ZMod N}

/-- Character order after removing a constant component. -/
theorem order_after_removal (hp : p.Prime) (hN : N = 2^c*(p^a*L)) (hL : ¬ p ∣ L)
    (y : ZMod N) (hfix : L ∣ y.val) (he : y.val % p^a = (u-v).val % p^a) :
    ∃ j, addOrderOf y = 2^j * p^pDepth p a u v := by
  have hcop := (hp.coprime_iff_not_dvd.mpr hL).pow_left a
  refine leaf_complex_order hN (pow_pos hp.pos _) ?_
  intro k
  have hd : p^a ∣ y.val*k ↔ p^a ∣ (u-v).val*k := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,Nat.mul_mod (u-v).val k,he]
  rw [← pDepth_kill_iff hp a u v k, ← hd]
  exact ⟨fun h => (dvd_mul_right _ _).trans h,
    fun h => hcop.mul_dvd_of_dvd_of_dvd h (dvd_mul_of_dvd_left hfix _)⟩

/-- A pure p-component in the odd projection supplies a mask zero
over the residue field for every primitive substitution. -/
theorem modZero_same_cofactor (hp : p.Prime) (hp2 : 2 < p)
    (hN : N = 2^c*(p^a*L)) (hL : ¬p ∣ L) (he : u.val%L = v.val%L)
    (hz : mask F (u-v) = 0) : ModZero F (p^pDepth p a u v) := by
  have hd : L ∣ N := (dvd_mul_of_dvd_right (dvd_mul_left _ _) _).trans hN.symm.dvd
  obtain ⟨j,hj⟩ := order_after_removal (u := u) (v := v) hp hN hL (u-v)
    ((residue_dvd_iff hd u v).mpr he) rfl
  exact modZero_of_mask (hp.odd_of_ne_two hp2.ne').pow hz hj

/-- A constant cofactor on the support can be removed before reduction. -/
theorem modZero_fixed_cofactor (hp : p.Prime) (hp2 : 2 < p)
    (hN : N = 2^c*(p^a*L)) (hL : ¬p ∣ L) (hodd : Odd L)
    {z : ℕ} (hf : ∀ x ∈ F, x.val % L = z)
    (hz : mask F (u-v) = 0) : ModZero F (p^pDepth p a u v) := by
  have hc : Nat.Coprime L (2^c*p^a) :=
    (((Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h))).symm.pow_right c).mul_right
        ((hp.coprime_iff_not_dvd.mpr hL).symm.pow_right a))
  have hfac : N = L*(2^c*p^a) := hN.trans (by ac_rfl)
  obtain ⟨y,hd,hk,hy⟩ := leaf_component hfac hc (u-v)
  have he : y.val % p^a = (u-v).val % p^a := by
    rw [← Nat.mod_mod_of_dvd y.val (dvd_mul_left (p^a) (2^c)),hy,
      Nat.mod_mod_of_dvd _ (dvd_mul_left (p^a) (2^c))]
  obtain ⟨j,hj⟩ := order_after_removal hp hN hL y hd he
  apply modZero_of_mask (hp.odd_of_ne_two hp2.ne').pow _ hj
  have hf' : prefixSet F L z = F := filter_true_of_mem hf
  rw [← hf']
  apply prefix_unshift _ _ _ _ _ hk
  rw [hf',add_sub_cancel,hz]

omit [NeZero N] in
theorem cofactor_eq_of_parts (hc : Nat.Coprime q r) (x y : ZMod N)
    (h1 : x.val % q = y.val % q) (h2 : x.val % r = y.val % r) :
    x.val % (q*r) = y.val % (q*r) := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩

def pTreeDigit (hp : p.Prime) (i : ℕ) (x : ZMod N) : Fin p :=
  ⟨digit p i x,Nat.mod_lt _ hp.pos⟩

omit [NeZero N] in
theorem pTree_node (hp : p.Prime) (i : ℕ) (x y : ZMod N) :
    y ∈ Nonstar.node F (pTreeDigit hp) i x ↔
    y ∈ F ∧ y.val % p^i = x.val % p^i := by
  rw [Nonstar.node,mem_filter,prefix_eq_iff_digits hp.pos]
  exact and_congr_right fun _ => ⟨fun h j hj => congrArg Fin.val (h ⟨j,hj⟩),
    fun h j => Fin.ext (h _ j.isLt)⟩

omit [NeZero N] in
theorem pTree_child (hp : p.Prime) (i : ℕ) (x : ZMod N) (k : Fin p) :
    Nonstar.child F (pTreeDigit hp) i x k =
      prefixSet F (p^(i+1)) (x.val % p^i + k.val * p^i) := by
  ext y
  rw [Nonstar.child,mem_filter,pTree_node,prefixSet,mem_filter,
    child_residue_iff hp.pos (Nat.mod_lt _ (pow_pos hp.pos _)),and_assoc,
    Fin.ext_iff]
  rfl

omit [NeZero N] in
theorem pTree_balanced (hp : p.Prime) (hp2 : 2 < p) (i : ℕ)
    (h : ModZero F (p^(i+1))) : Nonstar.Balanced F (pTreeDigit hp) i := by
  let _ : NeZero (p^(i+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  intro x _ k l
  have hb := Nat.mod_lt x.val (pow_pos hp.pos i)
  rw [pTree_child,pTree_child,← residueCount_prefix F (child_lt hb k),
    ← residueCount_prefix F (child_lt hb l),Nat.cast_add,Nat.cast_add]
  let ψ := ZMod.castHom (dvd_refl 2) FTwo
  apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
  apply ψ.injective
  rw [map_natCast,map_natCast]
  exact modZero_siblings hp hp2 F h _ k.val l.val

theorem pTree_depth (hp : p.Prime) (hd : p^a ∣ N) {i : ℕ} (hi : i < a)
    {x y : ZMod N} (hy : y ∈ Nonstar.node F (pTreeDigit hp) i x)
    (hne : pTreeDigit hp i y ≠ pTreeDigit hp i x) :
    pDepth p a y x = a-1-i+1 := by
  have hu : pDepth p a y x ≤ a-i := by
    rw [pDepth_iff hp hd,show a-(a-i) = i by omega]
    exact ((pTree_node hp i x y).mp hy).2
  have hl : ¬ pDepth p a y x ≤ a-1-i := by
    rw [pDepth_iff hp hd,show a-(a-1-i) = i+1 by omega]
    exact fun h => hne (Fin.ext ((prefix_eq_iff_digits hp.pos y x _).mp h i (by omega)))
  omega


/-- With one fixed cofactor label, odd-coordinate injectivity reduces
to injectivity of the exact p-label. -/
theorem fixed_cofactor_injective (hs : SpectralPair A B) (hm : Odd B.card)
    (hp : p.Prime) (hN : N = 2^c*(p^a*L)) (hL : ¬ p ∣ L)
    {x y : ZMod N} (hx : x ∈ B) (hy : y ∈ B)
    (hxy : x.val % L = y.val % L) (he : x.val % p^a = y.val % p^a) : x = y := by
  let _ : NeZero (p^a*L) := ⟨fun e => NeZero.ne N (by rw [hN,e,mul_zero])⟩
  have hd : p^a*L ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hcop := (hp.coprime_iff_not_dvd.mpr hL).pow_left a
  have hw := (residue_dvd_iff hd x y).mpr (cofactor_eq_of_parts hcop x y he hxy)
  let π := ZMod.castHom hd (ZMod (p^a*L))
  rw [← ZMod.natCast_eq_zero_iff,← map_natCast π,ZMod.natCast_zmod_val,
    map_sub,sub_eq_zero] at hw
  exact spectral_inj Nat.prime_two hN (fun h => Nat.not_even_iff_odd.mpr hm
    (even_iff_two_dvd.mpr h)) hs.symm hx hy hw

/-- A single occupied q-child in the fixed column r-class would force
a set of pq distinct p-labels to have prime-power size. -/
theorem exclude_single (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (_ha : 2 ≤ a) (_hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (i : Fin q)
    (hne : (prefixSet A q i.val).Nonempty)
    (hline : ∀ x ∈ prefixSet A q i.val, ∀ k < r, ∃ y ∈ prefixSet A q i.val,
      y.val % p^a = x.val % p^a ∧ y.val % q^b = x.val % q^b ∧ y.val % r = k)
    {k : ℕ} (_hk : k < r) (hcard : (prefixSet B r k).card = p*q)
    {β : ℕ} (hconst : ∀ z ∈ prefixSet B r k, z.val % q^b = β)
    (hort : ∀ x ∈ prefixSet A q i.val, ∀ y ∈ A, x ≠ y →
      (y ∉ prefixSet A q i.val ∨ x.val % r = y.val % r) →
      mask (prefixSet B r k) (y-x) = 0) : False := by
  let S := prefixSet B r k
  let L := q^b*r
  have hN' : N = 2^c*(p^a*L) := hN.trans (by unfold L; ac_rfl)
  have hd : p^a ∣ N := (dvd_mul_of_dvd_right (dvd_mul_right _ L) _).trans hN'.symm.dvd
  have hL : ¬ p ∣ L := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b).mul_right
      ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne))
  have hoddp := hp.odd_of_ne_two hp2.ne'
  have hoddq := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hoddr := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hoddA : Odd A.card := h.middle.size.symm ▸ (hoddp.mul hoddq).mul hoddr
  have hoddB : Odd B.card := h.middle.pair.1 ▸ hoddA
  have hoddS : Odd S.card := hcard.symm ▸ hoddp.mul hoddq
  have hoddL : Odd L := hoddq.pow.mul hoddr
  have hsame (x : ZMod N) (hx : x ∈ S) (y : ZMod N) (hy : y ∈ S) :
      x.val % L = y.val % L :=
    cofactor_eq_of_parts (((Nat.coprime_primes hq hr).mpr hqr.ne).pow_left b) x y
      ((hconst x hx).trans (hconst y hy).symm)
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by
    exact hcard.symm ▸ Nat.mul_pos hp.pos hq.pos)
  obtain ⟨x₀,hx₀⟩ := hne
  have hxA := (mem_filter.mp hx₀).1
  refine Nonstar.exclude_single_child (X := A) (S := S) (b := a)
    (dx := pTreeDigit hp) (ds := pTreeDigit hp) hp hq hpq hxA
    (Nat.odd_iff.mp hoddA) (Nat.odd_iff.mp hoddS) hcard ?_ ?_
    (fun x => x ∈ prefixSet A q i.val) (fun y => x₀.val % r = y.val % r) ?_ ?_
  · intro y hy z hz
    obtain ⟨hz',he⟩ := (pTree_node hp a y z).mp hz
    exact fixed_cofactor_injective h.middle.pair hoddB hp hN' hL
      (mem_filter.mp hz').1 (mem_filter.mp hy).1 (hsame _ hz' _ hy) he
  · rintro j hj ⟨y,hy,z,hz,hdiff⟩
    have hz' := ((pTree_node hp j y z).mp hz).1
    have hne' : z ≠ y := fun e => hdiff (by rw [e])
    have hmask : mask A (z-y) = 0 :=
      h.middle.pair.2 _ (mem_filter.mp hz').1 _ (mem_filter.mp hy).1 hne'
    have hzero := modZero_same_cofactor hp hp2 hN' hL (hsame _ hz' _ hy) hmask
    rw [pTree_depth hp hd hj hz hdiff] at hzero
    exact pTree_balanced hp hp2 _ hzero
  · intro x _ hx
    obtain ⟨y,hy,hyp,_,hyr⟩ := hline x hx _ (Nat.mod_lt x₀.val hr.pos)
    exact ⟨y,(mem_filter.mp hy).1,hyr.symm,fun j hj =>
      Fin.ext ((prefix_eq_iff_digits hp.pos y x a).mp hyp j hj)⟩
  · intro j hj y hy hwhere hdiff
    have hy' := ((pTree_node hp j x₀ y).mp hy).1
    have hne' : x₀ ≠ y := fun e => hdiff (by rw [e])
    have hmask : mask S (y-x₀) = 0 := hort _ hx₀ _ hy' hne' hwhere
    have hzero := modZero_fixed_cofactor hp hp2 hN' hL hoddL
      (fun z hz => hsame z hz s hs) hmask
    rw [pTree_depth hp hd hj hy hdiff] at hzero
    exact pTree_balanced hp hp2 _ hzero

end TriplePriority
