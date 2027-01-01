module

public import Cui.Triple.OddMiddleFamily

/-!
# Full last circles at saturated capacity

For each remaining odd label the upper bound is q, so equality of the
total size with qL forces equality at every label. Within each last
parent the children are therefore in bijection preserving labels.
The Fourier comparison uses only the odd conductor. It does not assert
that the corresponding complex sums with dyadic phases are equal.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c L : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- In one last parent each occurring label modulo L occurs exactly
once at every child. -/
def CompleteChildren (B : Finset (ZMod N)) (q a L b : ℕ) : Prop :=
  ∀ z ∈ prefixSet B (q^a) b, ∀ i : Fin q,
    ∃! u : ZMod N, u ∈ prefixSet B (q^(a+1)) (b+i.val*q^a) ∧ u.val % L = z.val % L

theorem sparse_children (hs : SpectralPair A B) (hm : Odd A.card)
    (hq : q.Prime) (hN : N = 2^c*(q^(a+1)*L)) (ho : Odd (q^(a+1)*L))
    (hM : ¬ q ∣ 2^c*L) (k : ℕ) (hne : (prefixSet A q k).Nonempty)
    (hsp : ((prefixSet A q k).image (fun x => x.val % q^(a+1))).card < q)
    (hsize : A.card = q*L) (hb : b < q^a) : CompleteChildren B q a L b := by
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => hM (by rw [h,mul_zero]; exact dvd_zero _))
  have hc := sparse_capacity hs hm hq hN ho hM k hne hsp
  have htot : (∑ i : Fin L, (prefixSet B L i.val).card) = ∑ _i : Fin L, q := by
    rw [prefix_card_total B hL, ← hs.1, hsize, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm q]
  have he := (sum_eq_sum_iff_of_le (fun i _ => (hc i.val).1)).mp htot
  intro z hz i
  let j : Fin L := ⟨z.val % L,Nat.mod_lt _ hL⟩
  obtain ⟨u,⟨hu,hui⟩,huniq⟩ := (hc j.val).2 (he j (mem_univ _)) i
  obtain ⟨huB,huL⟩ := mem_filter.mp hu
  obtain ⟨hzB,hzb⟩ := mem_filter.mp hz
  have hub := sparse_parent_unique hs hm hq hN ho hM k hne hsp huB hzB huL
  rw [Nat.succ_sub_one] at hub hui huniq
  refine ⟨u,⟨mem_filter.mpr ⟨huB,(child_residue_iff hq.pos hb u.val i).mpr
    ⟨hub.trans hzb,hui⟩⟩,huL⟩,?_⟩
  rintro v ⟨hv,hvL⟩
  obtain ⟨hvB,hvi⟩ := mem_filter.mp hv
  exact huniq v ⟨mem_filter.mpr ⟨hvB,hvL⟩,(child_residue_iff hq.pos hb v.val i).mp hvi |>.2⟩

omit [NeZero N] in
theorem sparse_children_nonempty (hc : CompleteChildren B q a L b)
    (hn : (prefixSet B (q^a) b).Nonempty) (i : Fin q) :
    (prefixSet B (q^(a+1)) (b+i.val*q^a)).Nonempty := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨u,hu,_⟩ := hc z hz i
  exact ⟨u,hu.1⟩

omit [NeZero N] in
theorem sparse_child_equiv (hq : q.Prime) (hb : b < q^a)
    (hc : CompleteChildren B q a L b) (i j : Fin q) :
    ∃ e : (prefixSet B (q^(a+1)) (b+i.val*q^a)) ≃ (prefixSet B (q^(a+1)) (b+j.val*q^a)),
      ∀ z, (e z).val.val % L = z.val.val % L := by
  let C := fun i : Fin q => prefixSet B (q^(a+1)) (b+i.val*q^a)
  have hsub (l : Fin q) (x : C l) : x.val ∈ prefixSet B (q^a) b := by
    obtain ⟨hx,hxi⟩ := mem_filter.mp x.property
    exact mem_filter.mpr ⟨hx,((child_residue_iff hq.pos hb x.val.val l).mp hxi).1⟩
  have hm (l m : Fin q) (x : C l) : ∃ y : C m, y.val.val % L = x.val.val % L := by
    obtain ⟨y,⟨hy,h⟩,_⟩ := hc x.val (hsub l x) m
    exact ⟨⟨y,hy⟩,h⟩
  have hi (l : Fin q) (u v : C l) (he : u.val.val % L = v.val.val % L) : u = v := by
    apply Subtype.ext
    exact (hc v.val (hsub l v) l).unique ⟨u.property,he⟩ ⟨v.property,rfl⟩
  choose f hf using hm
  let e : C i ≃ C j :=
    ⟨f i j, f j i, fun x => hi i _ x ((hf j i _).trans (hf i j x)),
      fun y => hi j _ y ((hf i j _).trans (hf j i y))⟩
  exact ⟨e,hf i j⟩

/-- Matching children have the same character sums at the odd conductor
whenever the two row labels agree in the first q-digit. -/
theorem complete_child_rows (hq : q.Prime) (hN : N = 2^c*(q^(a+1)*L))
    (hM : ¬ q ∣ 2^c*L) (hb : b < q^a) (hc : CompleteChildren B q a L b)
    {K : Type*} [Field K] (w : K) (hw : IsPrimitiveRoot w (q^(a+1)*L))
    (x y : ZMod N) (he : x.val % q = y.val % q) (i j : Fin q) :
    (∑ z ∈ prefixSet B (q^(a+1)) (b+i.val*q^a), w^(z*(x-y)).val) =
      ∑ z ∈ prefixSet B (q^(a+1)) (b+j.val*q^a), w^(z*(x-y)).val := by
  obtain ⟨e,heq⟩ := sparse_child_equiv hq hb hc i j
  have hd : q^(a+1)*L ∣ N := (dvd_mul_left _ _).trans hN.symm.dvd
  have hpow (n : ℕ) : w^(n % (q^(a+1)*L)) = w^n := by
    rw [hw.eq_orderOf, pow_mod_orderOf]
  rw [← Finset.sum_coe_sort (prefixSet B (q^(a+1)) (b+i.val*q^a)),
    ← Finset.sum_coe_sort (prefixSet B (q^(a+1)) (b+j.val*q^a))]
  refine Fintype.sum_equiv e (fun u => w^(u.val*(x-y)).val)
    (fun v => w^(v.val*(x-y)).val) fun z => ?_
  have hz := ((child_residue_iff hq.pos hb z.val.val i).mp (mem_filter.mp z.property).2).1
  have hz' := ((child_residue_iff hq.pos hb (e z).val.val j).mp
    (mem_filter.mp (e z).property).2).1
  have hm : (z.val*(x-y)).val % (q^(a+1)*L) = ((e z).val*(x-y)).val % (q^(a+1)*L) := by
    rw [← residue_dvd_iff hd, ← sub_mul, mul_comm (z.val-(e z).val) (x-y), sub_mul, residue_dvd_iff hd]
    exact reflected_phase_constant (t := 0) (s := a) hq hN hM (by omega)
      x y (e z).val z.val (by simpa using he) (hz'.trans hz.symm) (heq z)
  exact (hpow _).symm.trans ((congrArg (fun n => w^n) hm).trans (hpow _))

theorem sparse_capacity_rows (hs : SpectralPair A B) (hm : Odd A.card)
    (hq : q.Prime) (hN : N = 2^c*(q^(a+1)*L)) (ho : Odd (q^(a+1)*L))
    (hM : ¬ q ∣ 2^c*L) (k : ℕ) (hne : (prefixSet A q k).Nonempty)
    (hsp : ((prefixSet A q k).image (fun x => x.val % q^(a+1))).card < q)
    (hsize : A.card = q*L) (hb : b < q^a)
    {K : Type*} [Field K] (w : K) (hw : IsPrimitiveRoot w (q^(a+1)*L))
    (x y : A) (he : x.val.val % q = y.val.val % q) (i j : Fin q) :
    (∑ z ∈ prefixSet B (q^(a+1)) (b+i.val*q^a), w^(z*(x.val-y.val)).val) =
      ∑ z ∈ prefixSet B (q^(a+1)) (b+j.val*q^a), w^(z*(x.val-y.val)).val :=
  complete_child_rows hq hN hM hb (sparse_children hs hm hq hN ho hM k hne hsp hsize hb)
    w hw x.val y.val he i j

/-- Specialization to cardinality pqr with one p and one r in the modulus. -/
theorem bad_middle_children (h : BadMiddle A B p q r (a+1))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p) (hpq : p < q) (hqr : q < r)
    (hN : N = 2^c*(q^(a+1)*(p*r))) (hb : b < q^a) :
    CompleteChildren B q a (p*r) b := by
  obtain ⟨i,u,hu,_,hi,_,hsp⟩ := h.sparse.small
  have hne : (prefixSet A q i.val).Nonempty :=
    card_pos.mp (hi.symm ▸ Nat.mul_pos hr.pos hu)
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hm : Odd A.card := h.size.symm ▸ (hpo.mul hqo).mul hro
  have ho : Odd (q^(a+1)*(p*r)) := hqo.pow.mul (hpo.mul hro)
  have hM : ¬q ∣ 2^c*(p*r) := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      (((Nat.coprime_primes hq hp).mpr hpq.ne').mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  exact sparse_children h.pair hm hq hN ho hM i.val hne hsp
    (h.size.trans (by ac_rfl)) hb

theorem bad_middle_capacity_rows (h : BadMiddle A B p q r (a+1))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p) (hpq : p < q) (hqr : q < r)
    (hN : N = 2^c*(q^(a+1)*(p*r))) (hb : b < q^a)
    {K : Type*} [Field K] (w : K) (hw : IsPrimitiveRoot w (q^(a+1)*(p*r)))
    (x y : A) (he : x.val.val % q = y.val.val % q) (i j : Fin q) :
    (∑ z ∈ prefixSet B (q^(a+1)) (b+i.val*q^a), w^(z*(x.val-y.val)).val) =
      ∑ z ∈ prefixSet B (q^(a+1)) (b+j.val*q^a), w^(z*(x.val-y.val)).val := by
  have hM : ¬q ∣ 2^c*(p*r) := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      (((Nat.coprime_primes hq hp).mpr hpq.ne').mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  exact complete_child_rows hq hN hM hb (bad_middle_children h hp hq hr hp2 hpq hqr hN hb)
    w hw x.val y.val he i j

end TriplePriority
