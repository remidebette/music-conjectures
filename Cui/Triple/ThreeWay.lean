module

public import Cui.Triple.StarSeparation
public import Cui.Triple.StarChildren
public import Cui.Triple.FlattenSplit

/-! Every remaining critical pair has a column pair changing all three
low digits. The initial second row digit need not branch. -/

@[expose] public section

namespace TriplePriority
open Finset ZMod
variable {N p q r a b c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem bad_incomplete (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) {β : ℕ} (hβ : β < q^(b-1))
    (hn : (prefixSet B (q^(b-1)) β).Nonempty)
    (hc : CompleteChildren B q (b-1) (p^a*r) β) : False := by
  have h2 := hp2.trans hpq
  have hpo := hp.odd_of_ne_two hp2.ne'
  have hqo := hq.odd_of_ne_two h2.ne'
  have hro := hr.odd_of_ne_two (h2.trans hqr).ne'
  have hm : Odd A.card := h.size.symm ▸ (hpo.mul hqo).mul hro
  have hL : Odd (q^(b-1+1)*(p^a*r)) := hqo.pow.mul (hpo.pow.mul hro)
  have hM : ¬q ∣ 2^c*(p^a*r) := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr h2.ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  have he : N = 2^c*(q^(b-1+1)*(p^a*r)) := by rwa [Nat.sub_add_cancel (by omega : 1≤b)]
  have hsize : A.card = q*(p*r) := h.size.trans (by ring)
  have hle (i : Fin q) : (prefixSet A q i.val).card ≤ p*r := by
    have hh := complete_parent_bound h.pair hm hq h2 he hL hM hβ hn hc i.val
    rw [hsize] at hh
    exact Nat.le_of_mul_le_mul_left hh hq.pos
  obtain ⟨i,u,_,hup,hi,_,_⟩ := h.sparse.small
  have hsum : (∑ j : Fin q, (prefixSet A q j.val).card) < ∑ _j : Fin q, p*r := by
    apply Finset.sum_lt_sum (fun j _ ↦ hle j)
    refine ⟨i,mem_univ i,?_⟩
    rw [hi, mul_comm r u]
    exact Nat.mul_lt_mul_of_pos_right hup hr.pos
  rw [prefix_card_total A hq.pos, hsize, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  exact (lt_irrefl _ hsum)

theorem no_three_lines (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (hAp : FullFirst A p) (hBp : FullFirst B p)
    (hspl : ∀ w < p^(a-1), ∃ i : Fin p, ∃ s : ℕ,
      0 < s ∧ s < (prefixSet A p i.val).card ∧
      p*q*r ∣ p*(s*(prefixSet B (p^(a-1)) w).card))
    (o κ : ℕ) (hQ : ∀x∈B, x.val%q ≠ o → x.val%r = κ) : False := by
  obtain ⟨y,hy,_⟩ := full_avoids_two h.first_right (hp2.trans hpq) o o
  let β := y.val.val % q^(b-1)
  have hβ : β < q^(b-1) := Nat.mod_lt _ (pow_pos hq.pos _)
  have hn : (prefixSet B (q^(b-1)) β).Nonempty := ⟨y.val,mem_filter.mpr ⟨y.property,rfl⟩⟩
  have hcol (x) (hx:x∈prefixSet B (q^(b-1)) β) : x.val%q ≠ o := by
    have hd := dvd_pow_self q (show b-1≠0 by omega)
    rw [← Nat.mod_mod_of_dvd x.val hd,(mem_filter.mp hx).2]
    unfold β
    rwa [Nat.mod_mod_of_dvd y.val.val hd]
  apply bad_incomplete h hp hq hr hp2 hpq hqr hb hN hβ hn
  apply star_complete_children h hp hq hr hp2 hpq hqr ha hb hN hAp hBp hβ
    (fun x hx ↦ hQ x (mem_filter.mp hx).1 (hcol x hx)) _ hspl
  intro x hx z hz hxz
  exact star_separation h hp hq hr hp2 hpq hqr hb hN hQ
    (mem_filter.mp hx).1 (hcol x hx) hz hxz

theorem critical_three_way (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) :
    ∃ y ∈ B, ∃ z ∈ B, y.val%p ≠ z.val%p ∧ y.val%q ≠ z.val%q ∧ y.val%r ≠ z.val%r := by
  by_contra hn
  have hpair (y z : B) :
      y.val.val%p = z.val.val%p ∨ y.val.val%q = z.val.val%q ∨ y.val.val%r = z.val.val%r := by
    by_cases he : y.val.val%p = z.val.val%p
    · exact .inl he
    by_cases hf : y.val.val%q = z.val.val%q
    · exact .inr (.inl hf)
    exact .inr (.inr (by_contra fun hg ↦ hn ⟨_,y.property,_,z.property,he,hf,hg⟩))
  obtain ⟨_,o,κ,hlines⟩ := Star.three_lines
    (fun y : B ↦ y.val.val%p) (fun y : B ↦ y.val.val%q) (fun y : B ↦ y.val.val%r)
    (full_avoids_two h.firstP.2 hp2)
    (fullFirst_varies hq h.middle.first_right) (fullFirst_varies hr h.firstR.2) hpair
  obtain ⟨g,hg,hBp,_,hgq,hgr,hspl⟩ := flatten_split h hp hq hr hp2 hpq hqr ha hb hN
  apply no_three_lines hg hp hq hr hp2 hpq hqr ha hb hN h.firstP.1 hBp hspl o κ
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [hgq,hgr]
  intro hne
  rcases hlines ⟨y,hy⟩ with h | h | h
  · exact (hne h.2).elim
  · exact h.2
  · exact h.2

end TriplePriority
