module

public import Cui.Triple.SpectralCuts
public import Cui.Triple.Cuts

/-!
# Orthogonality on sparse first-digit classes

A missing sibling forces vanishing on every child of the same parent.
The resulting complex identities are used before applying cut separation.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N q s t M a c L : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- At a reflected cut, one missing row child suffices to make all
sibling restrictions of the two columns orthogonal. -/
theorem empty_sibling_zero (hs : SpectralPair A B) (hq : q.Prime)
    (hN : N = q^(t+1)*(q^s*M)) (hM : ¬ q ∣ M)
    {y z : ZMod N} (hy : y ∈ B) (hz : z ∈ B)
    (hne : y.val % q^(s+1) ≠ z.val % q^(s+1))
    {b : ℕ} (hb : b < q^t) {i : Fin q}
    (he : prefixSet A (q^(t+1)) (b+i.val*q^t) = ∅) (j : Fin q) :
    mask (prefixSet A (q^(t+1)) (b+j.val*q^t)) (y-z) = 0 := by
  have hneq : y ≠ z := fun e => hne (by rw [e])
  have hd := reflected_step_dvd hN
  have hn := (residue_dvd_iff hd y z).not.mpr hne
  have hn' := (residue_dvd_iff hd z y).not.mpr (Ne.symm hne)
  have hu : mask A (y-z) = 0 := hs.2 _ hy _ hz hneq
  have hv : mask A (z-y) = 0 := hs.2 _ hz _ hy (Ne.symm hneq)
  have hsum : q^(s+1) ∣ ((y-z)+(z-y)).val := by simp
  have h := mask_reflected_product hq hN hM hu hv hn hn' hsum hb j i
  dsimp only at h
  rw [he, show mask (∅ : Finset (ZMod N)) (y-z) = 0 by simp [mask], zero_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact mask_eq_zero_of_order _ h (by rw [← neg_sub z y, addOrderOf_neg])

omit [NeZero N] in
/-- Sparse exact labels in a first-digit class leave a missing child
in every deeper parent in that class. -/
theorem sparse_missing_sibling (A : Finset (ZMod N)) (hq : 0 < q)
    (ht : 1 ≤ t) (ha : t+1 ≤ a) {b : ℕ} (hb : b < q^t)
    (hsp : ((prefixSet A q (b%q)).image (fun x => x.val % q^a)).card < q) :
    ∃ i : Fin q, prefixSet A (q^(t+1)) (b+i.val*q^t) = ∅ := by
  let J := (prefixSet A q (b%q)).image (fun x => x.val % q^a)
  let K := J.image (fun v => v % q^(t+1))
  let f : Fin q → ℕ := fun i => b+i.val*q^t
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hq t) (Nat.add_left_cancel he))
  have hc : K.card < (univ.image f).card := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le hsp
  obtain ⟨e,he,hn⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  refine ⟨i,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  obtain ⟨hxA,hxi⟩ := mem_filter.mp hx
  have hxq : x.val % q = b % q := by
    have h := ((child_residue_iff hq hb x.val i).mp hxi).1
    rw [← Nat.mod_mod_of_dvd x.val (dvd_pow_self q (show t ≠ 0 by omega)), h]
  have hxJ : x.val % q^a ∈ J := mem_image_of_mem _ (mem_filter.mpr ⟨hxA,hxq⟩)
  apply hn
  exact mem_image.mpr ⟨_,hxJ,(Nat.mod_mod_of_dvd x.val (pow_dvd_pow q ha)).trans hxi⟩

/-- Every length-(t+1) prefix inside a sparse class gives the required
complex zero for columns with distinct length-(s+1) prefixes. -/
theorem sparse_cut_zero (hs : SpectralPair A B) (hq : q.Prime)
    (hN : N = q^(t+1)*(q^s*M)) (hM : ¬ q ∣ M) (ht : 1 ≤ t)
    {k : ℕ} (hsp : ((prefixSet A q k).image (fun x => x.val % q^(t+1+s))).card < q)
    {y z : ZMod N} (hy : y ∈ B) (hz : z ∈ B)
    (hne : y.val % q^(s+1) ≠ z.val % q^(s+1))
    {w : ℕ} (hw : w < q^(t+1)) (hwk : w % q = k) :
    mask (prefixSet A (q^(t+1)) w) (y-z) = 0 := by
  let b := w % q^t
  have hb : b < q^t := Nat.mod_lt _ (pow_pos hq.pos t)
  have hk : b % q = k :=
    (Nat.mod_mod_of_dvd w (dvd_pow_self q (show t ≠ 0 by omega))).trans hwk
  rw [← hk] at hsp
  obtain ⟨i,he⟩ := sparse_missing_sibling A hq.pos ht (Nat.le_add_right (t+1) s) hb hsp
  let j : Fin q := ⟨w / q^t, (Nat.div_lt_iff_lt_mul (pow_pos hq.pos _)).mpr
    (by rwa [← pow_succ'])⟩
  have h := empty_sibling_zero hs hq hN hM hy hz hne hb he j
  have hw' : b + j.val * q^t = w := by
    rw [mul_comm j.val]
    exact Nat.mod_add_div w _
  rwa [hw'] at h

theorem rowFibre_sum (A : Finset (ZMod N)) (D b : ℕ) (u : ZMod N) :
    ∑ x ∈ rowFibre A D b, stdAddChar (x.val * u) = mask (prefixSet A D b) u := by
  unfold rowFibre mask prefixSet
  rw [sum_filter, sum_filter]
  exact sum_coe_sort A (fun x => if x.val % D = b then stdAddChar (x*u) else 0)


/-- The phase ratio is constant modulo the odd part on a reflected cut
for a pair sharing the other odd coordinates and the shorter q-prefix. -/
theorem reflected_phase_constant (hq : q.Prime) (hN : N = 2^c*(q^a*L))
    (hM : ¬ q ∣ 2^c*L) (ha : t+1+s = a)
    (x x₀ y z : ZMod N) (hx : x.val % q^(t+1) = x₀.val % q^(t+1))
    (hshort : y.val % q^s = z.val % q^s) (he : y.val % L = z.val % L) :
    (x * (z-y)).val % (q^a*L) = (x₀ * (z-y)).val % (q^a*L) := by
  have hodd : q^a*L ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hd : q^a ∣ N := (dvd_mul_right _ _).trans hodd
  have h1 : q^(t+1) ∣ N := (pow_dvd_pow q (show t+1 ≤ a by omega)).trans hd
  have h2 : q^s ∣ N := (pow_dvd_pow q (show s ≤ a by omega)).trans hd
  have h3 : L ∣ N := (dvd_mul_left _ _).trans hodd
  have hcop : Nat.Coprime (q^s) L :=
    (hq.coprime_iff_not_dvd.mpr (fun h => hM (dvd_mul_of_dvd_right h _))).pow_left _
  have hrow := (residue_dvd_iff h1 x x₀).mpr hx
  have hcol := hcop.mul_dvd_of_dvd_of_dvd ((residue_dvd_iff h2 z y).mpr hshort.symm)
    ((residue_dvd_iff h3 z y).mpr he.symm)
  rw [← residue_dvd_iff hodd, ← sub_mul, val_mul, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd _ hodd, ← Nat.dvd_iff_mod_eq_zero, ← ha, pow_add, mul_assoc]
  exact Nat.mul_dvd_mul hrow hcol

/-- In the presence of one nonempty sparse first-q class, the remaining
odd coordinates of a column determine its q-prefix through digit a−1.
The binary coordinate is completely arbitrary. -/
theorem sparse_parent_unique (hs : SpectralPair A B) (hm : Odd A.card)
    (hq : q.Prime) (hN : N = 2^c*(q^a*L)) (ho : Odd (q^a*L)) (hM : ¬ q ∣ 2^c*L)
    (k : ℕ) (hne : (prefixSet A q k).Nonempty)
    (hsp : ((prefixSet A q k).image (fun x => x.val % q^a)).card < q)
    {y z : ZMod N} (hy : y ∈ B) (hz : z ∈ B) (he : y.val % L = z.val % L) :
    y.val % q^(a-1) = z.val % q^(a-1) := by
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨hxA,hxk⟩ := mem_filter.mp hx₀
  suffices step : ∀ s ≤ a-1, y.val % q^s = z.val % q^s from step _ le_rfl
  intro s hsa
  induction s with
  | zero => simp [Nat.mod_one]
  | succ s ih =>
    let t := a-1-s
    have ht : 1 ≤ t := by omega
    have ha : t+1+s = a := by omega
    have hfac : N = q^(t+1)*(q^s*(2^c*L)) := by
      rw [hN, ← ha, pow_add]
      ring
    let w := x₀.val % q^(t+1)
    have hw : w < q^(t+1) := Nat.mod_lt _ (pow_pos hq.pos _)
    have hwk : w % q = k :=
      (Nat.mod_mod_of_dvd x₀.val (dvd_pow_self q (Nat.succ_ne_zero t))).trans hxk
    let F := rowFibre A (q^(t+1)) w
    have hF : F.Nonempty := ⟨⟨x₀,hxA⟩,(mem_rowFibre _ _ _ _).mpr rfl⟩
    let tag (u : B) := u.val.val % q^(s+1)
    have hort (u v : B) (huv : tag u ≠ tag v) :
        ∑ x ∈ F, stdAddChar (x.val * (v.val - u.val)) = 0 := by
      unfold F
      rw [rowFibre_sum]
      have hs' : ((prefixSet A q k).image (fun x => x.val % q^(t+1+s))).card < q :=
        by rwa [ha]
      exact sparse_cut_zero hs hq hfac hM ht hs' v.property u.property (Ne.symm huv) hw hwk
    refine cut_separation hs hm hN ho F hF tag hort ⟨y,hy⟩ ⟨z,hz⟩
      ((x₀*(z-y)).val % (q^a*L)) ?_
    intro x hx
    exact reflected_phase_constant hq hN hM ha x.val x₀ y z
      ((mem_rowFibre _ _ _ _).mp hx) (ih (by omega)) he


/-- Over each fixed label on the remaining odd axes there are at most
q columns. Equality realizes every digit of one last q-parent. -/
theorem sparse_capacity (hs : SpectralPair A B) (hm : Odd A.card)
    (hq : q.Prime) (hN : N = 2^c*(q^a*L)) (ho : Odd (q^a*L)) (hM : ¬ q ∣ 2^c*L)
    (k : ℕ) (hne : (prefixSet A q k).Nonempty)
    (hsp : ((prefixSet A q k).image (fun x => x.val % q^a)).card < q)
    (b : ℕ) :
    (prefixSet B L b).card ≤ q ∧
      ((prefixSet B L b).card = q → ∀ i : Fin q,
        ∃! y : ZMod N, y ∈ prefixSet B L b ∧ y.val / q^(a-1) % q = i.val) := by
  let T := prefixSet B L b
  let f (y : T) : Fin q := ⟨y.val.val / q^(a-1) % q,Nat.mod_lt _ hq.pos⟩
  let : NeZero (q^a*L) := ⟨fun e => NeZero.ne N (by rw [hN,e,mul_zero])⟩
  have hd : q^a*L ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hcop : Nat.Coprime (q^a) L :=
    (hq.coprime_iff_not_dvd.mpr (fun h => hM (dvd_mul_of_dvd_right h _))).pow_left _
  have h2 : ¬ 2 ∣ B.card := by
    rw [← hs.1]
    exact fun h => Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr h)
  have hinj : Function.Injective f := by
    intro y z he
    have hy := (mem_filter.mp y.property).1
    have hz := (mem_filter.mp z.property).1
    have hL : y.val.val % L = z.val.val % L :=
      (mem_filter.mp y.property).2.trans (mem_filter.mp z.property).2.symm
    have hs' := sparse_parent_unique hs hm hq hN ho hM k hne hsp hy hz hL
    let r := y.val.val % q^(a-1)
    have hr : r < q^(a-1) := Nat.mod_lt _ (pow_pos hq.pos _)
    have hl : y.val.val % q^(a-1+1) = z.val.val % q^(a-1+1) := by
      have h1 := (child_residue_iff hq.pos hr y.val.val (f y)).mpr ⟨rfl,rfl⟩
      have h2' := (child_residue_iff hq.pos hr z.val.val (f y)).mpr
        ⟨hs'.symm,congrArg Fin.val he.symm⟩
      exact h1.trans h2'.symm
    have ht : q^a ∣ q^(a-1+1) := pow_dvd_pow q (by omega)
    have hq' : y.val.val % q^a = z.val.val % q^a := by
      rw [← Nat.mod_mod_of_dvd y.val.val ht, hl, Nat.mod_mod_of_dvd _ ht]
    have hdq : q^a ∣ N := (dvd_mul_right _ _).trans hd
    have hdL : L ∣ N := (dvd_mul_left _ _).trans hd
    have hdv := hcop.mul_dvd_of_dvd_of_dvd ((residue_dvd_iff hdq y.val z.val).mpr hq')
      ((residue_dvd_iff hdL y.val z.val).mpr hL)
    let π := ZMod.castHom hd (ZMod (q^a*L))
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast π, ZMod.natCast_zmod_val,
      map_sub, sub_eq_zero] at hdv
    exact Subtype.ext (spectral_inj Nat.prime_two hN h2 hs.symm hy hz hdv)
  constructor
  · simpa [T] using Fintype.card_le_of_injective f hinj
  intro hc i
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simpa [T] using hc⟩
  obtain ⟨y,hy⟩ := bij.surjective i
  refine ⟨y.val,⟨y.property,congrArg Fin.val hy⟩,?_⟩
  rintro z ⟨hz,he⟩
  exact congrArg Subtype.val (hinj ((show f ⟨z,hz⟩ = i from Fin.ext he).trans hy.symm))

end TriplePriority
