module

public import Cui.Triple.Flatten
public import Cui.Triple.LastCases

/-!
# A proper second split after flattening

The last full parent supplies two different exact p-labels with the same
first digit. Use the longest prefix already determined by that digit.
The next level contains a proper child, and the reflected count at its
opposite depth becomes a last-parent count on the flattened columns.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b c s M : ℕ} {A B : Finset (ZMod N)}

private theorem same_first_different_last (hp : p.Prime) (ha : 2 ≤ a)
    (h : FullParent A p (a-1)) :
    ∃ x ∈ A, ∃ y ∈ A, x.val % p = y.val % p ∧ x.val % p^a ≠ y.val % p^a := by
  obtain ⟨z,hz,hfull⟩ := h
  let i : Fin p := ⟨0,hp.pos⟩
  let j : Fin p := ⟨1,hp.one_lt⟩
  obtain ⟨x,hx⟩ := card_pos.mp (hfull i)
  obtain ⟨y,hy⟩ := card_pos.mp (hfull j)
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  obtain ⟨hy,hj⟩ := mem_filter.mp hy
  refine ⟨x,hx,y,hy,?_,?_⟩
  · have h1 := ((child_residue_iff hp.pos hz x.val i).mp hi).1
    have h2 := ((child_residue_iff hp.pos hz y.val j).mp hj).1
    have hd := dvd_pow_self p (show a-1 ≠ 0 by omega)
    rw [← Nat.mod_mod_of_dvd x.val hd,← Nat.mod_mod_of_dvd y.val hd,h1,h2]
  · intro he
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hi hj
    have hmul := Nat.add_left_cancel (hi.symm.trans (he.trans hj))
    exact Nat.zero_ne_one (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul)

/-- A first digit determines all positions up to some s, but at depth
s+1 a low class has a nonempty proper child. -/
theorem proper_second_split (hp : p.Prime) (ha : 2 ≤ a)
    (h : FullParent A p (a-1)) :
    ∃ s, 1 ≤ s ∧ s < a ∧
      (∀ x ∈ A, ∀ y ∈ A, x.val%p = y.val%p → x.val%p^s = y.val%p^s) ∧
      ∃ i : Fin p, ∃ z : ℕ, 0 < (prefixSet A (p^(s+1)) z).card ∧
        (prefixSet A (p^(s+1)) z).card < (prefixSet A p i.val).card := by
  classical
  let P := fun s : ℕ => ∀ x ∈ A, ∀ y ∈ A, x.val%p = y.val%p → x.val%p^s = y.val%p^s
  have hne : ¬ P a := by
    obtain ⟨x,hx,y,hy,hxy,hn⟩ := same_first_different_last hp ha h
    exact fun he => hn (he x hx y hy hxy)
  let J := (range (a+1)).filter P
  have h1 : 1 ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [P]⟩
  let s := J.max' ⟨1,h1⟩
  have hs : s ∈ J := max'_mem J _
  have hlow : 1 ≤ s := le_max' J _ h1
  have hlt : s < a := by
    obtain ⟨hl,hp'⟩ := mem_filter.mp hs
    have hsa : s ≠ a := fun he => hne (he ▸ hp')
    have := mem_range.mp hl
    omega
  have hnext : ¬P (s+1) := by
    intro hn
    exact Nat.not_succ_le_self s (le_max' J (s+1)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩))
  unfold P at hnext
  push Not at hnext
  obtain ⟨x,hx,y,hy,he,hd⟩ := hnext
  let i : Fin p := ⟨x.val%p,Nat.mod_lt _ hp.pos⟩
  let z := x.val%p^(s+1)
  refine ⟨s,hlow,hlt,(mem_filter.mp hs).2,i,z,
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩,?_⟩
  apply card_lt_card
  constructor
  · intro u hu
    obtain ⟨hu,hz⟩ := mem_filter.mp hu
    have hdv := dvd_pow_self p (Nat.succ_ne_zero s)
    exact mem_filter.mpr ⟨hu, by
      change u.val % p = x.val % p
      rw [← Nat.mod_mod_of_dvd u.val hdv, hz, show z = x.val%p^(s+1) from rfl,
        Nat.mod_mod_of_dvd x.val hdv]⟩
  · intro hsub
    have hmem : y ∈ prefixSet A p i.val := mem_filter.mpr ⟨hy,he.symm⟩
    exact hd (mem_filter.mp (hsub hmem)).2.symm

variable [NeZero N]

private theorem flattened_reflected_count (hs : SpectralPair A B)
    (hp : p.Prime) (hp2 : 2 < p) (hN : N = p^a*M) (hM : ¬ p ∣ M)
    (h1 : 1 ≤ s) (hlt : s < a)
    (hf : ∀ y ∈ B, ∀ z ∈ B, y.val%p^(a-s) = z.val%p^(a-s) →
      y.val%p^(a-1) = z.val%p^(a-1)) (z w : ℕ) :
    A.card ∣ p * ((prefixSet A (p^(s+1)) z).card * (prefixSet B (p^(a-1)) w).card) := by
  by_cases hn : (prefixSet B (p^(a-1)) w).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  have he : prefixSet B (p^(a-1)) w = prefixSet B (p^(a-s)) (x.val % p^(a-s)) := by
    ext y
    simp only [prefixSet,mem_filter]
    constructor
    · rintro ⟨hy,he⟩
      have hd := pow_dvd_pow p (by omega : a-s ≤ a-1)
      exact ⟨hy, by rw [← Nat.mod_mod_of_dvd y.val hd,← Nat.mod_mod_of_dvd x.val hd,he,hw]⟩
    · rintro ⟨hy,he⟩
      exact ⟨hy,(hf y hy x hx he).trans hw⟩
  let t := a-s-1
  have ht : t+1 = a-s := by unfold t;omega
  have hn' : N = p^(t+1)*(p^s*M) := by
    rw [← mul_assoc,← pow_add, ht,Nat.sub_add_cancel hlt.le,hN]
  rw [he,← ht]
  exact spectral_reflected_dvd hs hp hp2 hn' hM z (Nat.mod_lt _ (pow_pos hp.pos _))

/-- One global change of the column labels suffices for every last
parent. The middle support and the three first digits are preserved. -/
theorem flatten_split (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) :
    ∃ g : ZMod N → ZMod N,
      BadMiddle A (B.image g) p q r b ∧ FullFirst (B.image g) p ∧
      (∀ y, (g y).val%p = y.val%p) ∧ (∀ y, (g y).val%q = y.val%q) ∧
      (∀ y, (g y).val%r = y.val%r) ∧
      ∀ w < p^(a-1), ∃ i : Fin p, ∃ v : ℕ, 0 < v ∧ v < (prefixSet A p i.val).card ∧
        p*q*r ∣ p * (v * (prefixSet (B.image g) (p^(a-1)) w).card) := by
  let M := 2^c*(q^b*r)
  have hM : ¬ p ∣ M := hp.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hp Nat.prime_two).mpr hp2.ne').pow_right c).mul_right
      ((((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b).mul_right
        ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne)))
  have hdim : N = p^a*M := hN.trans (by unfold M; ac_rfl)
  obtain ⟨s,h1,hlt,hconst,i,z,hz,hsmall⟩ := proper_second_split hp ha h.lastP.1
  obtain ⟨g,hi,hs,hg,hp',he⟩ :=
    flatten_columns h.middle.pair hp hdim hM ha h1 hlt hconst
  have hqm : q^b ∣ M := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hrm : r ∣ M := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hpm := dvd_pow_self p (show a-s ≠ 0 by omega)
  refine ⟨g,?_,?_, keep_residue hp' hpm,
    keep_residue hg ((dvd_pow_self q (show b ≠ 0 by omega)).trans hqm),
    keep_residue hg hrm,?_⟩
  · have hi' : Set.InjOn id (A : Set (ZMod N)) := fun _ _ _ _ h => h
    have hh := h.middle.keep hqm hb hi' hi (fun _ => rfl) hg (by simpa using hs)
    simpa using hh
  · intro j
    rw [keep_prefix_card hi hp' hpm]
    exact h.firstP.2 j
  · intro w _
    have hflat : ∀ y ∈ B.image g, ∀ z ∈ B.image g,
        y.val%p^(a-s) = z.val%p^(a-s) → y.val%p^(a-1) = z.val%p^(a-1) := by
      intro y hy z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      exact he x u
    refine ⟨i,_,hz,hsmall,?_⟩
    rw [← h.middle.size]
    exact flattened_reflected_count hs hp hp2 hdim hM h1 hlt hflat z w

end TriplePriority
