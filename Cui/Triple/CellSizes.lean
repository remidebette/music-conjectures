module

public import Cui.Triple.CellTrace
public import Cui.Triple.ExcludeSingle

/-!
# Every child in a fixed r-class has p columns

The common fractional multiplicity in the compressed Gram traces gives
two possible sizes. The single-child case would contradict the reflected
parity argument on the actual row and column digit trees.
-/

@[expose] public section

namespace TriplePriority
open Finset ZMod Matrix

variable {N p q r a b c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem cell_sizes (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p)
    (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (i : Fin q)
    (hline : ∀ x ∈ prefixSet A q i.val, ∀ l < r, ∃ y ∈ prefixSet A q i.val,
      y.val % p^a = x.val % p^a ∧ y.val % q^b = x.val % q^b ∧ y.val % r = l)
    {u : ℕ} (hsize : (prefixSet A q i.val).card = r*u) (hu : 0 < u) (hup : u < p)
    {k β : ℕ} (hk : k < r) (hβ : β < q^(b-1))
    (hpar : ∀ y ∈ prefixSet B r k, y.val % q^(b-1) = β)
    (hcard : (prefixSet B r k).card = p*q)
    (hort : ∀ x ∈ prefixSet A q i.val, ∀ y ∈ A, x ≠ y →
      (y ∉ prefixSet A q i.val ∨ x.val % r = y.val % r) →
      mask (prefixSet B r k) (y-x) = 0) :
    ∀ j : Fin q, (cellGroup B q r b k β j).card = p := by
  have hN' : N = q^b*(2^c*(p^a*r)) := hN.trans (Nat.mul_left_comm ..)
  have hM : ¬ q ∣ 2^c*(p^a*r) := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  have hout (x) (hx : x ∈ prefixSet A q i.val) (y) (hy : y ∈ A)
      (hne : y ∉ prefixSet A q i.val) : mask (prefixSet B r k) (y-x) = 0 :=
    hort x hx y hy (fun e => hne (e ▸ hx)) (.inl hne)
  have hb' : 1 ≤ b := by omega
  obtain ⟨R,hR⟩ := (cell_structure h.middle.pair hq (hp2.trans hpq) hb' hN' hM
    hβ hpar hout).1
  choose n hn using hR
  let size (j : Fin q) := (cellGroup B q r b k β j).card
  have htr (j) : u * size j = p * (q * n j + R) := by
    have ht := cell_trace_card hp hq hr h.middle.size hsize (cellGroup B q r b k β j)
    rw [hn j] at ht
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have he : (u : ℂ) * (size j : ℂ) = (p : ℂ) * ((q : ℂ) * (n j : ℂ) + R) := by
      unfold size
      rw [← ht, mul_right_comm _ (p : ℂ) (q : ℂ), add_mul, div_mul_cancel₀ _ hq0]
      ring
    exact_mod_cast he
  have hsum : ∑ j, size j = p*q := (cell_total hq hb' hβ hpar).trans hcard
  rcases Nonstar.last_child_dichotomy hp hq hpq hu hup size n R htr hsum with
    ⟨j,hj⟩ | ⟨_,hall⟩
  · have hsub : cellGroup B q r b k β j ⊆ prefixSet B r k := filter_subset _ _
    have heq := eq_of_subset_of_card_le hsub (hcard.trans hj.symm).le
    have hc (z) (hz : z ∈ prefixSet B r k) : z.val % q^b = β+j.val*q^(b-1) :=
      (mem_cellGroup.mp (show z ∈ cellGroup B q r b k β j by rwa [heq])).2.2
    have hne := card_pos.mp (h.middle.first_left i)
    exact (exclude_single h hp hq hr hp2 hpq hqr ha hb hN i hne hline hk hcard hc hort).elim
  · exact fun j => (hall j).1

end TriplePriority
