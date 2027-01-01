module

public import Cui.Triple.CellTrace
public import Cui.Triple.EqualTrace

/-!
# Orthogonality on equal children of one r-class

The compressions have a common defect. Equal cardinality gives trace u/q
below one, so the compressed projections agree. Their sum recovers the
parent projection on the row cut.
-/

@[expose] public section

namespace TriplePriority
open Finset Matrix ZMod

variable {N p q r a b c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem cell_orth (h : CriticalPair A B p q r a b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (_ha : 2 ≤ a) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*(p^a*r))) (i : Fin q) {u : ℕ}
    (hsize : (prefixSet A q i.val).card = r*u) (_hu : 0 < u) (hup : u < p)
    {k β : ℕ} (_hk : k < r) (hβ : β < q^(b-1))
    (hpar : ∀ y ∈ prefixSet B r k, y.val%q^(b-1) = β)
    (hcard : ∀ j : Fin q, (cellGroup B q r b k β j).card = p)
    (hort : ∀ x ∈ prefixSet A q i.val, ∀ y ∈ A, x ≠ y →
      (y ∉ prefixSet A q i.val ∨ x.val%r = y.val%r) →
      mask (prefixSet B r k) (y-x) = 0) :
    ∀ j : Fin q, ∀ x ∈ prefixSet A q i.val, ∀ y ∈ prefixSet A q i.val,
      x ≠ y → x.val%r = y.val%r → mask (cellGroup B q r b k β j) (x-y) = 0 := by
  let M := 2^c*(p^a*r)
  have hq2 := hp2.trans hpq
  have hM : ¬ q ∣ M := hq.coprime_iff_not_dvd.mp
    ((((Nat.coprime_primes hq Nat.prime_two).mpr hq2.ne').pow_right c).mul_right
      ((((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a).mul_right
        ((Nat.coprime_primes hq hr).mpr hqr.ne)))
  have hfac : N = q^b*M := hN.trans (mul_left_comm ..)
  have h1 : 1 ≤ b := by omega
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  let S := rowFibre A q i.val
  let C := cellGroup B q r b k β
  let G := fun j => cutGram S (colProj A (C j))
  obtain ⟨_,hD,hpoly⟩ := cell_structure (i := i.val) h.middle.pair hq hq2 h1 hfac hM hβ hpar
    (fun x hx y hy hn => hort x hx y hy (fun he => hn (he ▸ hx)) (.inl hn))
  have htr (j : Fin q) : (G j).trace = (u : ℂ) / q := by
    have ht := cell_trace_card hp hq hr h.middle.size hsize (cellGroup B q r b k β j)
    rw [hcard j] at ht
    apply (eq_div_iff hq0).mpr
    apply mul_right_cancel₀ hp0
    rw [mul_right_comm]
    exact ht
  have hsame := equal_trace G hq2 hD hpoly (hup.trans hpq) htr
  intro j x hx y hy hne hrxy
  let X : A := ⟨x,(mem_filter.mp hx).1⟩
  let Y : A := ⟨y,(mem_filter.mp hy).1⟩
  have hX : X ∈ S := (mem_rowFibre _ _ _ _).mpr (mem_filter.mp hx).2
  have hY : Y ∈ S := (mem_rowFibre _ _ _ _).mpr (mem_filter.mp hy).2
  have heq (l : Fin q) : colProj A (C l) X Y = colProj A (C j) X Y := by
    have he := congrArg (fun W : Matrix A A ℂ => W X Y) (hsame l j)
    simpa only [G,cutGram_apply,hX,hY,and_self,ite_true] using he
  have hz := hort y hy x X.property hne.symm (.inr hrxy.symm)
  have hsum : (q : ℂ) * colProj A (C j) X Y = 0 := by
    calc
      _ = ∑ _l : Fin q, colProj A (C j) X Y := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ = ∑ l : Fin q, colProj A (C l) X Y := sum_congr rfl fun l _ => (heq l).symm
      _ = colProj A (prefixSet B r k) X Y := by
        rw [← Matrix.sum_apply]
        exact congrArg (fun W : Matrix A A ℂ => W X Y) (cell_projectors A hq h1 hβ hpar)
      _ = 0 := by
        change (A.card : ℂ)⁻¹ * mask (prefixSet B r k) (x-y) = 0
        rw [hz,mul_zero]
  have hA : (A.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x,X.property⟩).ne'
  have hzero := (mul_eq_zero.mp hsum).resolve_left hq0
  rw [colProj_apply] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hA)

end TriplePriority
