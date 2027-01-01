module

public import Cui.Triple.MiddleFamily

/-!
# Reduction of the remaining middle-prime case to a single spectral pair

The modulus is q^a M with arbitrary q-free M. In particular M may contain
an additional power of two. No projection of the spectral pair away from
that factor is used.
-/

@[expose] public section

namespace TriplePriority
open Finset

variable {N p q r a M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- The support and counting data required from one oriented spectral pair.
Neither membership in a fixed family nor a divisibility hypothesis on N is
part of the definition. -/
structure BadMiddle (U V : Finset (ZMod N)) (p q r a : ℕ) : Prop where
  pair : SpectralPair U V
  size : U.card = p*q*r
  first_left : FullFirst U q
  first_right : FullFirst V q
  last : FullParent U q (a-1)
  sparse : SparseMiddle U p q r a

/-- A full last parent lies within one low class and costs at least q
units there. The second digit need not have a full parent. -/
theorem sparse_of_full_last (hs : SpectralPair A B)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hN : N = q^a*M) (hM : ¬ q ∣ M) (ha : 2 ≤ a)
    (hA : FullFirst A q) (hB : FullFirst B q) (hlast : FullParent A q (a-1))
    (ho : ∀ i : Fin q, r ∣ (prefixSet A q i.val).card) :
    SparseMiddle A p q r a := by
  have he := oriented_middle_leaf_dvd hs hp hq hr hpq hqr hm hN hM ha hA hB ho
  have hmin (z) (_ : z < q^(a-1+1)) (hz : 0 < (prefixSet A (q^(a-1+1)) z).card) :
      r ≤ (prefixSet A (q^(a-1+1)) z).card := by
    apply Nat.le_of_dvd hz
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
    exact he z
  obtain ⟨z,_,hle⟩ := fullParent_lower hq.pos hlast hmin
  have hsubset : prefixSet A (q^(a-1)) z ⊆ prefixSet A q (z%q) := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    rw [← Nat.mod_mod_of_dvd x.val (dvd_pow_self q (show a-1 ≠ 0 by omega)), hz]
  let n := fun i : Fin q => (prefixSet A q i.val).card
  have sn : ∑ i, n i = p*q*r := (prefix_card_total A hq.pos).trans hm
  obtain ⟨i,u,hu,hup,hc⟩ := Star.small_class hpq hr.pos n hA sn ho
    ⟨⟨z%q,Nat.mod_lt z hq.pos⟩,hle.trans (card_le_card hsubset)⟩
  have hb := prefix_label_bound (dvd_pow_self q (show a ≠ 0 by omega)) hr.pos he i.val hc
  exact ⟨he,i,u,hu,hup,hc,hb,hb.trans_lt (hup.trans hpq)⟩

omit [NeZero N] in
/-- With r-divisible positive counts, at least one first class has
population prime to q. -/
theorem exists_first_not_dvd (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hA : FullFirst A q)
    (ho : ∀ i : Fin q, r ∣ (prefixSet A q i.val).card) :
    ∃ i : Fin q, ¬ q ∣ (prefixSet A q i.val).card := by
  by_contra! h
  have he : (∑ _i : Fin q, q*r) ≤ ∑ i : Fin q, (prefixSet A q i.val).card :=
    sum_le_sum fun i _ => Nat.le_of_dvd (hA i)
      (((Nat.coprime_primes hq hr).mpr hqr.ne).mul_dvd_of_dvd_of_dvd (h i) (ho i))
  rw [prefix_card_total A hq.pos, hm, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← mul_assoc] at he
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hpq hq.pos)
    hr.pos).not_ge he

/-- If neither cut works uniformly, two possibly different witnesses
force a single oriented pair with a sparse class and a full last parent. -/
theorem odd_middle_family [NeZero (q^(a-1)*M)]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : B.card = p*q*r) (hN : N = q^a*M) (hM : ¬ q ∣ M) (ha : 2 ≤ a)
    (hc : CommonAt (q^(a-1)*M) (p*q*r)) :
    (∀ A, SpectralPair A B → EndZero A B q a) ∨
    (∀ A, SpectralPair A B → EndZero B A q a) ∨
    ∃ U V : Finset (ZMod N), BadMiddle U V p q r a := by
  have ha' : 0 < a := by omega
  by_cases h : ∀ A, SpectralPair A B → EndZero A B q a
  · exact .inl h
  right
  by_cases g : ∀ A, SpectralPair A B → EndZero B A q a
  · exact .inl g
  right
  push Not at h g
  obtain ⟨X,hs,hx⟩ := h
  obtain ⟨Y,ht,hy⟩ := g
  have hX : FullFirst X q :=
    by_contra fun hbad => hx (endZero_of_sparse hs hq hN hM ha' (.inl hbad))
  have hB : FullFirst B q :=
    by_contra fun hbad => hy (endZero_of_sparse ht.symm hq hN hM ha' (.inl hbad))
  have hlastB : FullParent B q (a-1) :=
    by_contra fun hbad => hx (endZero_of_sparse hs hq hN hM ha' (.inr hbad))
  have hlastY : FullParent Y q (a-1) :=
    by_contra fun hbad => hy (endZero_of_sparse ht.symm hq hN hM ha' (.inr hbad))
  by_cases hbo : ∀ i : Fin q, r ∣ (prefixSet B q i.val).card
  · exact ⟨B,X,hs.symm,hm,hB,hX,hlastB,
      sparse_of_full_last hs.symm hp hq hr hpq hqr hm hN hM ha hB hX hlastB hbo⟩
  have orient (D : Finset (ZMod N)) (hD : SpectralPair D B) :
      ∀ i : Fin q, r ∣ (prefixSet D q i.val).card :=
    (Star.orient (p := p) (q := q) hr
      (fun i : Fin q => (prefixSet D q i.val).card)
      (fun i : Fin q => (prefixSet B q i.val).card)
      (fun i j => (hD.1.trans hm) ▸ spectral_first_dvd hD hq hN hM ha i j)).resolve_right hbo
  have hY : FullFirst Y q := by
    by_contra hbad
    have hz := endZero_of_sparse ht hq hN hM ha' (.inl hbad)
    have hqm : q ∣ p*q*r := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨i,hi⟩ := exists_first_not_dvd hq hr hpq hqr (hs.1.trans hm) hX (orient X hs)
    exact hi (endZero_forces_low_dvd hs ht hq hm hqm hN hM ha' hz hc i)
  exact ⟨Y,B,ht,ht.1.trans hm,hY,hB,hlastY,
    sparse_of_full_last ht hp hq hr hpq hqr (ht.1.trans hm)
      hN hM ha hY hB hlastY (orient Y ht)⟩

end TriplePriority
