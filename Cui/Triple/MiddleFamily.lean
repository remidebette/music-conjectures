module

public import Cui.Triple.MiddleBalance
public import Cui.Triple.EndTransfer
public import Cui.Triple.Concentrated

/-!
# A single sparse direction for all partners of a spectrum

If one partner compresses at the first digit, its projected spectrum tiles
the quotient by the smaller-modulus theorem applied in the reverse direction.
Counting those tiling representations that lie above residue zero gives a
constraint on the first-digit populations of every partner.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod

variable {N p q r a b M m : ℕ} [NeZero N] {A B C : Finset (ZMod N)}

/-- Count over a residue class modulo r in a group of order rM.
The common divisor q of all counts may be smaller than the modulus r. -/
theorem prefix_divisor_of_projected_tile [NeZero (r*M)] [NeZero M] [NeZero r]
    (hL : r*M ∣ N)
    (hj : Set.InjOn (ZMod.castHom hL (ZMod (r*M))) (B : Set (ZMod N)))
    (ho : ∀ i : Fin r, q ∣ (prefixSet B r i.val).card)
    {T : Set (ZMod (r*M))}
    (ht : Tiles (↑(B.image (ZMod.castHom hL (ZMod (r*M)))) : Set (ZMod (r*M))) T) :
    q ∣ M := by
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
  change q ∣ ∑ x : B, if τ (π x.val + t.val) = 0 then (1 : ℕ) else 0
  simp only [he]
  rw [Finset.sum_coe_sort B (fun x => if x.val % r = i.val then (1 : ℕ) else 0),
    ← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]
  exact ho i

/-- The cofactor M is arbitrary. In particular it can include an auxiliary
power of two. A single compressible partner C forces first-digit counts of
every partner A to be multiples of q. -/
theorem endZero_forces_low_dvd [NeZero (q^(a-1)*M)]
    (hs : SpectralPair A B) (ht : SpectralPair C B)
    (hq : q.Prime) (hm : B.card = m) (hqm : q ∣ m)
    (hN : N = q^a*M) (hM : ¬ q ∣ M) (ha : 1 ≤ a)
    (hz : EndZero C B q a) (hc : CommonAt (q^(a-1)*M) m) (i : Fin q) :
    q ∣ (prefixSet A q i.val).card := by
  by_contra hnd
  let _ : NeZero M := ⟨fun h => hM (h ▸ dvd_zero q)⟩
  let _ : NeZero (q^(a-1)) := ⟨(pow_pos hq.pos _).ne'⟩
  have hcut : N = q^(a-1)*(q^1*M) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha, ← hN]
  have hb (j : Fin (q^(a-1))) : q ∣ (prefixSet B (q^(a-1)) j.val).card := by
    have hd := spectral_complementary_dvd hs hq hcut hM i.val j.isLt
    rw [hs.1, hm, pow_one] at hd
    exact (hq.dvd_mul.mp (hqm.trans hd)).resolve_left hnd
  have he : N = q * (q^(a-1)*M) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha, ← hN]
  obtain ⟨δ,hδ,hk,hv⟩ := exists_end_digit he hN (hq.coprime_iff_not_dvd.mpr hM)
  let F := endMap (q^(a-1)*M) q δ 0
  have hK : q^(a-1)*M ∣ N := (dvd_mul_left _ _).trans he.symm.dvd
  let π := castHom hK (ZMod (q^(a-1)*M))
  obtain ⟨hf,hi,hpair⟩ := compress_pair he ht.1 F (endMap_mask ht hq he hz δ hδ hk hv 0)
  obtain ⟨T,hT⟩ := hc (C.image F) ((card_image_of_injOn hf).trans (ht.1.trans hm))
  have htile := hT (B.image π) ((card_image_of_injOn hi).trans hm) hpair.symm
  exact hM (prefix_divisor_of_projected_tile hK hi hb htile)

/-- A uniform choice of end for the entire spectrum. The first and second
witnesses in a failed dichotomy are allowed to be different partners. -/
theorem middle_family [NeZero (q^(a-1)*(p^b*r))]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hm : B.card = p*q*r) (hN : N = q^a*(p^b*r)) (ha : 2 ≤ a)
    (hc : CommonAt (q^(a-1)*(p^b*r)) (p*q*r)) :
    (∀ A, SpectralPair A B → EndZero A B q a) ∨
    (∀ A, SpectralPair A B → EndZero B A q a) := by
  have hM : ¬ q ∣ p^b*r := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right b).mul_right
      ((Nat.coprime_primes hq hr).mpr hqr.ne))
  have ha' : 0 < a := by omega
  by_cases h : ∀ A, SpectralPair A B → EndZero A B q a
  · exact .inl h
  right
  push Not at h
  obtain ⟨X,hs,hn⟩ := h
  have hX : FullFirst X q :=
    by_contra fun hbad => hn (endZero_of_sparse hs hq hN hM ha' (.inl hbad))
  by_cases hB : FullFirst B q
  swap
  · exact fun C ht => endZero_of_sparse ht.symm hq hN hM ha' (.inl hB)
  have hbo : ¬ ∀ i : Fin q, r ∣ (prefixSet B q i.val).card := by
    intro h
    have hlast := (middle_balance hs.symm hp hq hr hpq hqr hm hN ha hB hX h).2
    exact hn (endZero_of_sparse hs hq hN hM ha' (.inr hlast))
  have orient (D : Finset (ZMod N)) (hD : SpectralPair D B) :
      ∀ i : Fin q, r ∣ (prefixSet D q i.val).card :=
    (Star.orient (p := p) (q := q) hr
      (fun i : Fin q => (prefixSet D q i.val).card)
      (fun i : Fin q => (prefixSet B q i.val).card)
      (fun i j => (hD.1.trans hm) ▸ spectral_first_dvd hD hq hN hM ha i j)).resolve_right hbo
  have hbal := (middle_balance hs hp hq hr hpq hqr (hs.1.trans hm) hN ha hX hB
    (orient X hs)).1
  intro C ht
  have hC : FullFirst C q := by
    by_contra hbad
    have hz := endZero_of_sparse ht hq hN hM ha' (.inl hbad)
    have hqm : q ∣ p*q*r := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    let i : Fin q := ⟨0,hq.pos⟩
    have hdiv := endZero_forces_low_dvd hs ht hq hm hqm hN hM ha' hz hc i
    rw [(hbal i).1] at hdiv
    exact (hq.coprime_iff_not_dvd.mp (((Nat.coprime_primes hq hp).mpr hpq.ne').mul_right
      ((Nat.coprime_primes hq hr).mpr hqr.ne))) hdiv
  have hlast := (middle_balance ht hp hq hr hpq hqr (ht.1.trans hm)
    hN ha hC hB (orient C ht)).2
  exact endZero_of_sparse ht.symm hq hN hM ha' (.inr hlast)

end TriplePriority
