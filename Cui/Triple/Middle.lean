module

public import Cui.Triple.SpectralCuts
public import Cui.Triple.Star

/-!
# Prefix counts at the largest and middle primes

The first and branching hypotheses specify support only. All divisibilities
come from the complementary and reflected cuts of the complex spectral pair.
Digits are numbered from the least significant end.
-/

@[expose] public section

namespace TriplePriority
open Finset

variable {N p q r a M D E : ℕ} {A B : Finset (ZMod N)}

/-- Every residue occurs at the first digit. -/
def FullFirst (A : Finset (ZMod N)) (p : ℕ) : Prop :=
  ∀ i : Fin p, 0 < (prefixSet A p i.val).card

/-- At depth t some parent has all p occupied children. -/
def FullParent (A : Finset (ZMod N)) (p t : ℕ) : Prop :=
  ∃ z < p^t, ∀ i : Fin p, 0 < (prefixSet A (p^(t+1)) (z + i.val*p^t)).card

theorem prefix_card_total (A : Finset (ZMod N)) (hp : 0 < p) :
    (∑ i : Fin p, (prefixSet A p i.val).card) = A.card := by
  rw [Fin.sum_univ_eq_sum_range (fun z => (prefixSet A p z).card)]
  exact (card_eq_sum_card_fiberwise (s := A) (t := range p) (f := fun x => x.val % p)
    (fun x _ => mem_range.mpr (Nat.mod_lt x.val hp))).symm

/-- A shallow class is a disjoint union of the exact classes it meets. -/
theorem prefix_card_refine (A : Finset (ZMod N)) (h : D ∣ E) (z : ℕ) :
    (prefixSet A D z).card =
      ∑ j ∈ (prefixSet A D z).image (fun x => x.val % E), (prefixSet A E j).card := by
  let S := prefixSet A D z
  let f := fun x : ZMod N => x.val % E
  refine (card_eq_sum_card_fiberwise (s := S) (t := S.image f) (f := f)
    (fun x hx => mem_image_of_mem f hx)).trans ?_
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  have hx' : x.val % D = z := (mem_filter.mp hx).2
  apply congrArg Finset.card
  ext y
  simp only [S, prefixSet, f, mem_filter]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hy,hxy⟩
    exact ⟨⟨hy, by rw [← Nat.mod_mod_of_dvd y.val h, hxy, Nat.mod_mod_of_dvd _ h, hx']⟩,hxy⟩

theorem prefix_card_children (A : Finset (ZMod N)) {z t : ℕ} (hp : 0 < p) (hz : z < p^t) :
    (prefixSet A (p^t) z).card =
      ∑ i : Fin p, (prefixSet A (p^(t+1)) (z + i.val*p^t)).card := by
  let f := fun x : ZMod N => (⟨x.val / p^t % p, Nat.mod_lt _ hp⟩ : Fin p)
  refine (card_eq_sum_card_fiberwise (s := prefixSet A (p^t) z) (t := univ)
    (f := f) (fun x _ => mem_univ _)).trans ?_
  refine sum_congr rfl fun i _ => ?_
  apply congrArg Finset.card
  ext x
  simp only [prefixSet, mem_filter, f, Fin.ext_iff, child_residue_iff hp hz, and_assoc]

/-- Nonempty exact classes contribute at least the specified lower bound. -/
theorem fullParent_lower (hp : 0 < p) {t k : ℕ} (hf : FullParent A p t)
    (hmin : ∀ j < p^(t+1), 0 < (prefixSet A (p^(t+1)) j).card →
      k ≤ (prefixSet A (p^(t+1)) j).card) :
    ∃ z < p^t, p*k ≤ (prefixSet A (p^t) z).card := by
  obtain ⟨z,hz,hf⟩ := hf
  refine ⟨z,hz,?_⟩
  rw [prefix_card_children A hp hz]
  have hl : (∑ _i : Fin p, k) ≤ ∑ i : Fin p, (prefixSet A (p^(t+1)) (z+i.val*p^t)).card :=
    sum_le_sum fun i _ => hmin _ (child_lt hz i) (hf i)
  simpa using hl

variable [NeZero N]

/-- The complementary-cut divisibility also holds for shallower prefixes. -/
theorem spectral_shallow_dvd {s t : ℕ} (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^a * M) (hM : ¬ p ∣ M) (hle : s+t ≤ a) (i j : ℕ) :
    A.card ∣ (prefixSet A (p^s) i).card * (prefixSet B (p^t) j).card := by
  have he : N = p^(a-s) * (p^s*M) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : s ≤ a), ← hN]
  rw [prefix_card_refine B (Nat.pow_dvd_pow p (by omega : t ≤ a-s)) j, Finset.mul_sum]
  apply dvd_sum
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  exact spectral_complementary_dvd hs hp he hM i (Nat.mod_lt x.val (pow_pos hp.pos _))

theorem spectral_first_dvd (hs : SpectralPair A B) (hp : p.Prime)
    (hN : N = p^a * M) (hM : ¬ p ∣ M) (ha : 2 ≤ a) (i j : Fin p) :
    A.card ∣ (prefixSet A p i.val).card * (prefixSet B p j.val).card := by
  simpa only [pow_one] using spectral_shallow_dvd (s := 1) (t := 1) hs hp hN hM ha i.val j.val

theorem spectral_leaf_first_dvd (hs : SpectralPair A B) (hp : p.Prime) (ho : 2 < p)
    (hN : N = p^a * M) (hM : ¬ p ∣ M) (ha : 1 ≤ a) (z : ℕ) (j : Fin p) :
    A.card ∣ p * ((prefixSet A (p^a) z).card * (prefixSet B p j.val).card) := by
  have he : N = p^(0+1) * (p^(a-1)*M) := by
    rw [← mul_assoc, ← pow_add, show 0+1+(a-1) = a by omega, ← hN]
  simpa only [zero_add, pow_one, Nat.sub_add_cancel ha] using
    spectral_reflected_dvd hs hp ho he hM z (b := j.val) (by simp)

/-- Once oriented, every exact q-label has r-divisible population.
The chosen low class uses at most u labels, with 0 < u < p. -/
structure SparseMiddle (A : Finset (ZMod N)) (p q r a : ℕ) : Prop where
  leaf_dvd : ∀ z, r ∣ (prefixSet A (q^a) z).card
  small : ∃ (i : Fin q) (u : ℕ), 0 < u ∧ u < p ∧
    (prefixSet A q i.val).card = r*u ∧
    ((prefixSet A q i.val).image (fun x => x.val % q^a)).card ≤ u ∧
    ((prefixSet A q i.val).image (fun x => x.val % q^a)).card < q

omit [NeZero N] in
theorem prefix_dvd_of_leaf_dvd (h : D ∣ E)
    (hd : ∀ z, r ∣ (prefixSet A E z).card) (i : ℕ) : r ∣ (prefixSet A D i).card := by
  rw [prefix_card_refine A h]
  exact dvd_sum fun z _ => hd z

omit [NeZero N] in
theorem prefix_label_bound (h : D ∣ E) (hr : 0 < r)
    (hd : ∀ z, r ∣ (prefixSet A E z).card) (i : ℕ) {u : ℕ}
    (hc : (prefixSet A D i).card = r*u) :
    ((prefixSet A D i).image (fun x => x.val % E)).card ≤ u := by
  let labels := (prefixSet A D i).image (fun x => x.val % E)
  have hsize (z) (hz : z ∈ labels) : r ≤ (prefixSet A E z).card := by
    apply Nat.le_of_dvd _ (hd z)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,rfl⟩⟩
  have hle : (∑ _z ∈ labels, r) ≤ ∑ z ∈ labels, (prefixSet A E z).card := sum_le_sum hsize
  have hs : (∑ z ∈ labels, (prefixSet A E z).card) = r*u :=
    (prefix_card_refine A h i).symm.trans hc
  rw [hs, sum_const, smul_eq_mul, mul_comm labels.card] at hle
  exact Nat.le_of_mul_le_mul_left hle hr

private theorem middle_oriented (hs : SpectralPair A B) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hN : N = q^a*M) (hM : ¬ q ∣ M) (ha : 2 ≤ a)
    (hA : FullFirst A q) (hB : FullFirst B q) (h2 : FullParent A q 1)
    (ho : ∀ i : Fin q, r ∣ (prefixSet A q i.val).card) :
    SparseMiddle A p q r a := by
  let n := fun i : Fin q => (prefixSet A q i.val).card
  let b := fun j : Fin q => (prefixSet B q j.val).card
  have sn : ∑ i, n i = p*q*r := (prefix_card_total A hq.pos).trans hm
  have sb : ∑ i, b i = p*q*r := (prefix_card_total B hq.pos).trans (hs.1.symm.trans hm)
  have he : ∀ z, r ∣ (prefixSet A (q^a) z).card := by
    refine Star.exact_multiple hq hr hpq hqr n b
      (fun z => (prefixSet A (q^a) z).card) hA hB sn sb ho ?_ ?_
    · intro i j
      exact hm ▸ spectral_first_dvd hs hq hN hM ha i j
    · intro z j
      exact hm ▸ spectral_leaf_first_dvd hs hq (hp.two_le.trans_lt hpq) hN hM
        (by omega) z j
  have h2' := prefix_dvd_of_leaf_dvd (Nat.pow_dvd_pow q ha) he
  obtain ⟨k,hk,hl⟩ := fullParent_lower hq.pos (k := r) h2
    (fun j _ hj => Nat.le_of_dvd hj (h2' j))
  rw [pow_one] at hk hl
  obtain ⟨i,u,hu,hup,hc⟩ := Star.small_class hpq hr.pos n hA sn ho ⟨⟨k,hk⟩,hl⟩
  have hdiv : q ∣ q^a := dvd_pow_self _ (by omega)
  have hb := prefix_label_bound hdiv hr.pos he i.val hc
  exact ⟨he,i,u,hu,hup,hc,hb,hb.trans_lt (hup.trans hpq)⟩

/-- The middle prime has a small class on one side of the actual spectral
pair, provided the first two levels on both sides have full branching. -/
theorem spectral_middle (hs : SpectralPair A B) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hN : N = q^a*M) (hM : ¬ q ∣ M) (ha : 2 ≤ a)
    (hA : FullFirst A q) (hB : FullFirst B q)
    (hA2 : FullParent A q 1) (hB2 : FullParent B q 1) :
    SparseMiddle A p q r a ∨ SparseMiddle B p q r a := by
  have h := Star.orient (p := p) (q := q) hr
    (fun i : Fin q => (prefixSet A q i.val).card)
    (fun i : Fin q => (prefixSet B q i.val).card)
    (fun i j => hm ▸ spectral_first_dvd hs hq hN hM ha i j)
  rcases h with h | h
  · exact .inl (middle_oriented hs hp hq hr hpq hqr hm hN hM ha hA hB hA2 h)
  · exact .inr (middle_oriented hs.symm hp hq hr hpq hqr (hs.1.symm.trans hm)
      hN hM ha hB hA hB2 h)

omit [NeZero N] in
private theorem full_first_excludes_concentration (hp : 1 < p) (hf : FullFirst A p)
    (hd : p ∣ D) (z : ℕ) (he : A.card ≤ (prefixSet A D z).card) : False := by
  have hset : prefixSet A D z = A := eq_of_subset_of_card_le (filter_subset _ _) he
  have h (i : Fin p) : z % p = i.val := by
    obtain ⟨x,hx⟩ := card_pos.mp (hf i)
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    have hm : x ∈ prefixSet A D z := hset.symm ▸ hx
    have hz : x.val % D = z := (mem_filter.mp hm).2
    rw [← hz, Nat.mod_mod_of_dvd _ hd, hi]
  exact Nat.zero_ne_one ((h ⟨0,by omega⟩).symm.trans (h ⟨1,hp⟩))

private theorem largest_oriented (hs : SpectralPair A B) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hN : N = r^a*M) (hM : ¬ r ∣ M) (ha : 2 ≤ a)
    (hA : FullFirst A r) (hB : FullFirst B r) (hLast : FullParent B r (a-1))
    (ho : ∀ i : Fin r, r ∣ (prefixSet A r i.val).card) : False := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin r, (prefixSet A r i.val).card ≤ p*q := by
    by_contra! h
    have hlt : (∑ _i : Fin r, p*q) < ∑ i : Fin r, (prefixSet A r i.val).card :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i
    rw [prefix_card_total A hr.pos, hm, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm r] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨u,hu⟩ := ho i
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun he => (hA i).ne' (by rw [hu,he,mul_zero]))
  have hup : u < p := by
    rw [hu,mul_comm] at hi
    exact (Nat.mul_lt_mul_right hr.pos).mp (hi.trans_lt (Nat.mul_lt_mul_of_pos_left hqr hp.pos))
  have hcu : (p*q).Coprime u :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hup.not_ge (Nat.le_of_dvd hu0 h))).mul_left
      (hq.coprime_iff_not_dvd.mpr
        (fun h => (hup.trans hpq).not_ge (Nat.le_of_dvd hu0 h)))
  have hcr : (p*q).Coprime r :=
    ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_left
      ((Nat.coprime_primes hq hr).mpr hqr.ne)
  have hcop : (p*q).Coprime (prefixSet A r i.val).card := hu.symm ▸ hcr.mul_right hcu
  have hd (z : ℕ) : p*q ∣ (prefixSet B (r^a) z).card := by
    have h := spectral_leaf_first_dvd hs.symm hr (hq.two_le.trans_lt hqr) hN hM
      (by omega) z i
    rw [← hs.1,hm,mul_comm (p*q) r] at h
    exact hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hr.pos h)
  have hmin (z) (_ : z < r^(a-1+1)) (hz : 0 < (prefixSet B (r^(a-1+1)) z).card) :
      p*q ≤ (prefixSet B (r^(a-1+1)) z).card := by
    apply Nat.le_of_dvd hz
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
    exact hd z
  obtain ⟨z,_,hle⟩ := fullParent_lower hr.pos hLast hmin
  rw [mul_comm r (p*q), ← hm, hs.1] at hle
  exact full_first_excludes_concentration hr.one_lt hB (dvd_pow_self _ (by omega)) z hle

/-- A repeated largest prime is incompatible with full first and last
branching on both sides. No spectrality assumption on a quotient is used. -/
theorem spectral_largest_impossible (hs : SpectralPair A B) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : A.card = p*q*r) (hN : N = r^a*M) (hM : ¬ r ∣ M) (ha : 2 ≤ a)
    (hA : FullFirst A r) (hB : FullFirst B r)
    (hA' : FullParent A r (a-1)) (hB' : FullParent B r (a-1)) : False := by
  have h := Star.orient (p := p) (q := q) hr
    (fun i : Fin r => (prefixSet A r i.val).card)
    (fun i : Fin r => (prefixSet B r i.val).card)
    (fun i j => hm ▸ spectral_first_dvd hs hr hN hM ha i j)
  rcases h with h | h
  · exact largest_oriented hs hp hq hr hpq hqr hm hN hM ha hA hB hB' h
  · exact largest_oriented hs.symm hp hq hr hpq hqr (hs.1.symm.trans hm)
      hN hM ha hB hA hA' h

end TriplePriority
