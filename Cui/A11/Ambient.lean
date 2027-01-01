module

public import Cui.A11.Finite

/-!
# Odd projection and common complements with unrestricted exponents

Here we constrain the ambient modulus. There is no prescribed prime
support for the point count. In the projection theorem only oddness of
the original count is used. No claim about all pure zero sets is made.
-/

@[expose] public section

namespace A11.Ambient
open Grow Sync TriplePriority

variable {N p q a b c m : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem two_axes (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hN : N = p^a * q^b) (hm : 0 < m) : CommonAt N m := by
  apply Family.common_of_geometry hp hq ne
    ((dvd_mul_right (p^a) (q^b)).trans hN.symm.dvd)
    ((dvd_mul_left (q^b) (p^a)).trans hN.symm.dvd) hm
  intro B hB y hy A hs x hx
  have d := Data.complex hs hp hq ne hN
  have nz : (Fintype.card A : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by simpa only [Fintype.card_coe,hs.1,hB] using hm.ne')
  have sz : Fintype.card A = Fintype.card B := by simpa using hs.1
  obtain ⟨_,g⟩ := arena_of_grid d nz sz (complex_geometry p a q b _ _ d nz sz)
  obtain ⟨L,R,net⟩ := g.network hp hq ne hN ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨L,R,net.geometry hp hq hy hs⟩

theorem certificate (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (op : Odd p) (oq : Odd q)
    (hN : N = 2^c * (p^a*q^b)) (hs : SpectralPair A B) (hm : Odd A.card) :
    Binary.Certificate A B c := by
  have d := Data.binary hs hp hq ne hN op oq
  have nz := (binary_cast (show Odd (Fintype.card A) by simpa using hm)).trans_ne one_ne_zero
  have sz : Fintype.card A = Fintype.card B := by simpa using hs.1
  have p2 : 2 < p := lt_of_le_of_ne hp.two_le (by rintro rfl; exact (by decide : ¬Odd 2) op)
  have q2 : 2 < q := lt_of_le_of_ne hq.two_le (by rintro rfl; exact (by decide : ¬Odd 2) oq)
  obtain ⟨_,g⟩ := arena_of_grid d nz sz (odd_geometry _ a b p2 q2 _ _ d nz sz)
  exact g.certificate hp hq ne op oq hN hs hm

/-- Projection to the odd quotient with no bound on a or b. -/
theorem projected (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (op : Odd p) (oq : Odd q)
    (hN : N = 2^c * (p^a*q^b)) (hs : SpectralPair A B) (hm : Odd A.card) :
    let _ : NeZero (p^a*q^b) := ⟨(Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne'⟩
    let π := ZMod.castHom (show p^a*q^b ∣ N by rw [hN]; exact dvd_mul_left _ _) (ZMod (p^a*q^b))
    Set.InjOn π (A : Set (ZMod N)) ∧ Set.InjOn π (B : Set (ZMod N)) ∧
      TriplePriority.SpectralPair (A.image π) (B.image π) := by
  dsimp only
  let _ : NeZero (p^a*q^b) := ⟨(Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne'⟩
  exact Binary.projected hs hN (op.pow.mul oq.pow) hm (certificate hp hq ne op oq hN hs hm)

theorem odd_size (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (op : Odd p) (oq : Odd q)
    (hN : N = 2^c * (p^a*q^b)) (hm : Odd m) : CommonAt N m := by
  let _ : NeZero (p^a*q^b) := ⟨(op.pow.mul oq.pow).pos.ne'⟩
  refine Binary.common_remove_two hN (op.pow.mul oq.pow) hm ?_ (two_axes hp hq ne rfl hm.pos)
  intro A B hB hs
  exact certificate hp hq ne op oq hN hs (by rwa [hs.1,hB])

end A11.Ambient
