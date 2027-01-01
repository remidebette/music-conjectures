module

public import Cui.Triple.SymmetricChildren
public import Cui.Triple.CapacityRows

/-!
# Saturation inside a separated q-parent

An exact p-label in the parent determines its r-label across the entire
column set. We can therefore apply the q-capacity result with the joint
p,r-label. Divisibility and a proper row child force saturation whenever
two q-children disagree.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

omit [NeZero N] in
theorem star_child_iff (hq : q.Prime) (hb : 1 ≤ b)
    {β : ℕ} (hβ : β < q^(b-1)) (x : ZMod N) (j : Fin q) :
    x.val % q^b = β+j.val*q^(b-1) ↔
      x.val % q^(b-1) = β ∧ x.val / q^(b-1) % q = j.val := by
  have h := child_residue_iff hq.pos hβ x.val j
  rwa [Nat.sub_add_cancel hb] at h

theorem star_label_capacity (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) {β κ : ℕ} (hβ : β < q^(b-1))
    (hκ : ∀ y ∈ prefixSet B (q^(b-1)) β, y.val % r = κ)
    (hsep : ∀ y ∈ prefixSet B (q^(b-1)) β, ∀ z ∈ B,
      y.val % p^a = z.val % p^a → z.val % r = κ)
    {j : Fin q} {v : ℕ} (hj : ChildHas B p q a b β j v) :
    0 < (prefixSet B (p^a) v).card ∧ (prefixSet B (p^a) v).card ≤ q ∧
      ((prefixSet B (p^a) v).card = q → ∀ j', ChildHas B p q a b β j' v) := by
  obtain ⟨y,hy,hyq,hyp⟩ := hj
  have hyb := ((star_child_iff hq (by omega) hβ y j).mp hyq).1
  have hy' : y ∈ prefixSet B (q^(b-1)) β := mem_filter.mpr ⟨hy,hyb⟩
  let L := p^a*r
  have hd : L ∣ N :=
    (dvd_mul_of_dvd_right (dvd_mul_left L (q^b)) (2^c)).trans hN.symm.dvd
  have hcop := ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a
  have heq : prefixSet B (p^a) v = prefixSet B L (y.val % L) := by
    ext z
    rw [prefixSet,prefixSet,mem_filter,mem_filter]
    refine ⟨?_,?_⟩
    · rintro ⟨hz,hzp⟩
      have he := hyp.trans hzp.symm
      have hrz := hsep y hy' z hz he
      have hprime := (residue_dvd_iff ((dvd_mul_right _ _).trans hd) z y).mpr he.symm
      have hrest := (residue_dvd_iff ((dvd_mul_left _ _).trans hd) z y).mpr
        (hrz.trans (hκ y hy').symm)
      exact ⟨hz,(residue_dvd_iff hd z y).mp (hcop.mul_dvd_of_dvd_of_dvd hprime hrest)⟩
    · rintro ⟨hz,hz'⟩
      exact ⟨hz,by rw [← Nat.mod_mod_of_dvd z.val (show p^a ∣ L from dvd_mul_right _ _),
        hz', Nat.mod_mod_of_dvd _ (show p^a ∣ L from dvd_mul_right _ _), hyp]⟩
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two (hp2.trans hpq).ne'
  have hro := hr.odd_of_ne_two ((hp2.trans hpq).trans hqr).ne'
  have hm : Odd A.card := h.size.symm ▸ (hpo.mul hqo).mul hro
  have ho : Odd (q^b*L) := hqo.pow.mul (hpo.pow.mul hro)
  have hM : ¬q ∣ 2^c*L := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  obtain ⟨i,_,_,_,_,_,hsp⟩ := h.sparse.small
  have hn := card_pos.mp (h.first_left i)
  have hcap := sparse_capacity h.pair hm hq hN ho hM i.val hn hsp (y.val % L)
  refine ⟨card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hyp⟩⟩,?_,?_⟩
  · rw [heq]
    exact hcap.1
  intro hs j'
  rw [heq] at hs
  obtain ⟨z,⟨hz,hzj⟩,_⟩ := hcap.2 hs j'
  have hz' := (mem_filter.mp hz).1
  have hzb := sparse_parent_unique h.pair hm hq hN ho hM i.val hn hsp
    hz' hy (mem_filter.mp hz).2
  exact ⟨z,hz',(star_child_iff hq (by omega) hβ z j').mpr ⟨hzb.trans hyb,hzj⟩,
    (mem_filter.mp (show z ∈ prefixSet B (p^a) v by rw [heq]; exact hz)).2⟩


theorem star_parent_agree (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (hAp : FullFirst A p) (_hBp : FullFirst B p)
    {β κ : ℕ} (hβ : β < q^(b-1))
    (hκ : ∀ y ∈ prefixSet B (q^(b-1)) β, y.val % r = κ)
    (hsep : ∀ y ∈ prefixSet B (q^(b-1)) β, ∀ z ∈ B,
      y.val % p^a = z.val % p^a → z.val % r = κ)
    (hspl : ∀ w < p^(a-1), ∃ i : Fin p, ∃ s : ℕ,
      0 < s ∧ s < (prefixSet A p i.val).card ∧
      p*q*r ∣ p*(s*(prefixSet B (p^(a-1)) w).card))
    {w : ℕ} (hw : w < p^(a-1)) (j j' : Fin q) (l : Fin p) :
    ChildHas B p q a b β j (w+l.val*p^(a-1)) ↔
      ChildHas B p q a b β j' (w+l.val*p^(a-1)) := by
  let T := fun (i : Fin q) (k : Fin p) => ChildHas B p q a b β i (w+k.val*p^(a-1))
  let n := fun i : Fin p => (prefixSet A p i.val).card
  let pop := fun k : Fin p => (prefixSet B (p^a) (w+k.val*p^(a-1))).card
  have hcap (i k) (hi : T i k) : 0 < pop k ∧ pop k ≤ q ∧
      (pop k = q → ∀ l', T l' k) :=
    star_label_capacity h hp hq hr hp2 hpq hqr hb hN hβ hκ hsep hi
  have hsum : ∑ k, pop k = (prefixSet B (p^(a-1)) w).card := by
    have e := prefix_card_children B hp.pos hw
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at e
    exact e.symm
  have hfac : N = p^a*(2^c*(q^b*r)) := hN.trans (by ac_rfl)
  have hM : ¬p ∣ 2^c*(q^b*r) := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp Nat.prime_two).mpr hp2.ne').pow_right c).mul_right
      ((((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b).mul_right
        ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)))
  have h1 (i k) : p*q*r ∣ p*(n i*pop k) := by
    rw [mul_comm (n i), ← h.size, h.pair.1]
    exact spectral_leaf_first_dvd h.pair.symm hp hp2 hfac hM (by omega)
      (w+k.val*p^(a-1)) i
  have h2 (i) : p*q*r ∣ n i * ∑ k, pop k := by
    rw [hsum, ← h.size]
    simpa only [pow_one] using spectral_shallow_dvd (s := 1) (t := a-1)
      h.pair hp hfac hM (by omega) i.val w
  have h3 : ∃ i v, 0 < v ∧ v < n i ∧ p*q*r ∣ p*(v*∑ k, pop k) := by
    rw [hsum]
    exact hspl w hw
  have hall := Star.children_agree hp hq hr hpq hqr T pop n
    (symmetric_children h hAp hp hq hr hp2 hpq hqr ha hb hN hβ hκ hw)
    (fun i k hi => ⟨(hcap i k hi).1,(hcap i k hi).2.1⟩)
    (fun i k hi => (hcap i k hi).2.2)
    hAp ((prefix_card_total A hp.pos).trans h.size) h1 h2 h3 j j'
  exact Iff.of_eq (congrFun hall l)

/-- All children of this q-parent have identical (p^a,r)-labels.
The exact p-label separation is needed only for columns in this parent. -/
theorem star_complete_children (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (hAp : FullFirst A p) (hBp : FullFirst B p)
    {β κ : ℕ} (hβ : β < q^(b-1))
    (hκ : ∀ y ∈ prefixSet B (q^(b-1)) β, y.val % r = κ)
    (hsep : ∀ y ∈ prefixSet B (q^(b-1)) β, ∀ z ∈ B,
      y.val % p^a = z.val % p^a → z.val % r = κ)
    (hspl : ∀ w < p^(a-1), ∃ i : Fin p, ∃ s : ℕ,
      0 < s ∧ s < (prefixSet A p i.val).card ∧
      p*q*r ∣ p*(s*(prefixSet B (p^(a-1)) w).card)) :
    CompleteChildren B q (b-1) (p^a*r) β := by
  intro y hy j
  obtain ⟨hyB,hyq⟩ := mem_filter.mp hy
  let i : Fin q := ⟨y.val / q^(b-1) % q,Nat.mod_lt _ hq.pos⟩
  have hyi : ChildHas B p q a b β i (y.val % p^a) :=
    ⟨y,hyB,(star_child_iff hq (by omega) hβ y i).mpr ⟨hyq,rfl⟩,rfl⟩
  let w := y.val % p^(a-1)
  let l : Fin p := ⟨y.val / p^(a-1) % p,Nat.mod_lt _ hp.pos⟩
  have hw : w < p^(a-1) := Nat.mod_lt _ (pow_pos hp.pos _)
  have hyl : y.val % p^a = w + l.val*p^(a-1) :=
    (star_child_iff hp (by omega) hw y l).mpr ⟨rfl,rfl⟩
  have hall := star_parent_agree h hp hq hr hp2 hpq hqr ha hb hN hAp hBp
    hβ hκ hsep hspl hw i j l
  rw [← hyl] at hall
  obtain ⟨z,hz,hzq,hzp⟩ := hall.mp hyi
  have hzr := hsep y hy z hz hzp.symm
  have hd : p^a*r ∣ N :=
    (dvd_mul_of_dvd_right (dvd_mul_left _ (q^b)) (2^c)).trans hN.symm.dvd
  have hcop := ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a
  have hzy : z.val % (p^a*r) = y.val % (p^a*r) := by
    apply (residue_dvd_iff hd z y).mp
    exact hcop.mul_dvd_of_dvd_of_dvd
      ((residue_dvd_iff ((dvd_mul_right _ _).trans hd) z y).mpr hzp)
      ((residue_dvd_iff ((dvd_mul_left _ _).trans hd) z y).mpr
        (hzr.trans (hκ y hy).symm))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hz' : z ∈ prefixSet B (q^b) (β+j.val*q^(b-1)) := mem_filter.mpr ⟨hz,hzq⟩
  refine ⟨z,⟨hz',hzy⟩,?_⟩
  rintro z' ⟨hz'',hzy'⟩
  have hz'p : z'.val % p^a = y.val % p^a := by
    rw [← Nat.mod_mod_of_dvd z'.val (dvd_mul_right (p^a) r),hzy',
      Nat.mod_mod_of_dvd _ (dvd_mul_right (p^a) r)]
  exact card_le_one_iff.mp
    (child_simple_label h hp hq hr hp2 hpq hqr hN hβ hκ j (y.val % p^a))
    (mem_filter.mpr ⟨hz'',hz'p⟩) (mem_filter.mpr ⟨hz',hzp⟩)

end TriplePriority
