module

public import Cui.A11.PrefixTable
public import Cui.A11.DigitTest

/-!
# From an isolated nonzero centre to an actual right angle

The off-centre row and column only have to vanish in the field. They
need not be empty. Away from both centre lines additivity forces a
nonzero value. In characteristic zero even one such value contradicts
nonnegativity. With at least three labels on each axis three values give
actual points on the same mother.
-/

@[expose] public section

namespace A11.Sync
open Prefix Classical Finset

variable {J K : Type*} [Field K] [Fintype J] {Y : J → ℕ} {y : J}
  {p q t v i j : ℕ}

private theorem table_nat (K : Type*) [Field K] (Y : J → ℕ) (y : J)
    (p q t v i j : ℕ) : ∃ n : ℕ, table K Y y p q t v i j = (n : K) := by
  suffices ∀ S : Set J, ∃ n : ℕ, size K S = (n : K) from this _
  intro S
  unfold size total
  rw [← Finset.sum_filter (s := univ) (p := fun z => z ∈ S) (f := fun _ => (1 : K)), Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ⟨_,rfl⟩


theorem table_realized (nz : table K Y y p q t v i j ≠ 0) :
    ∃ z ∈ piece Y p t y ∩ piece Y q v y, dig Y p t z = i ∧ dig Y q v z = j := by
  by_contra missing
  apply nz
  apply zero
  intro z hz
  exact False.elim (missing ⟨z,hz.1,hz.2⟩)

private theorem spare {p : ℕ} (h : 1 < p) (i : ℕ) :
    ∃ a, a < p ∧ a ≠ i := by
  by_cases e : i = 0
  · exact ⟨1,h,by omega⟩
  exact ⟨0,by omega,by omega⟩

private theorem two_spare {p : ℕ} (h : 2 < p) (i : ℕ) :
    ∃ a b, a < p ∧ b < p ∧ a ≠ i ∧ b ≠ i ∧ b ≠ a := by
  by_cases e : i = 0
  · exact ⟨1,2,by omega,by omega,by omega,by omega,by omega⟩
  by_cases f : i = 1
  · exact ⟨0,2,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨0,1,by omega,by omega,by omega,by omega,by omega⟩

omit [Fintype J] in
private theorem nextAt {z w : J} (hp : p.Prime)
    (hz : z ∈ piece Y p t y) (hw : w ∈ piece Y p t y) :
    w ∈ piece Y p (t+1) z ↔ dig Y p t w = dig Y p t z := by
  rw [next_iff hp]
  exact and_iff_right (Eq.trans hw (Eq.symm hz))

/-- In characteristic zero the hypotheses are inconsistent. In arbitrary
characteristic with p,q at least three, produce three actual points. -/
theorem isolatedCorner (hp : p.Prime) (hq : q.Prime)
    (cases : CharZero K ∨ (2 < p ∧ 2 < q))
    (add : ∀ i i' j j' : ℕ, i < p → i' < p → j < q → j' < q →
      table K Y y p q t v i j - table K Y y p q t v i' j =
      table K Y y p q t v i j' - table K Y y p q t v i' j')
    (nz : table K Y y p q t v (dig Y p t y) (dig Y q v y) ≠ 0)
    (offP : ∀ i, i < p → i ≠ dig Y p t y → table K Y y p q t v i (dig Y q v y) = 0)
    (offQ : ∀ j, j < q → j ≠ dig Y q v y → table K Y y p q t v (dig Y p t y) j = 0) :
    ∃ z ∈ piece Y p t y ∩ piece Y q v y,
    ∃ zp ∈ piece Y p t y ∩ piece Y q v y,
    ∃ zq ∈ piece Y p t y ∩ piece Y q v y,
      zp ∉ piece Y p (t+1) z ∧ zp ∈ piece Y q (v+1) z ∧
      zq ∈ piece Y p (t+1) z ∧ zq ∉ piece Y q (v+1) z := by
  let i₀ := dig Y p t y
  let j₀ := dig Y q v y
  have ip : i₀ < p := Nat.mod_lt _ hp.pos
  have jq : j₀ < q := Nat.mod_lt _ hq.pos
  have value (a b : ℕ) (ha : a < p) (hb : b < q) (ai : a ≠ i₀) (bj : b ≠ j₀) :
      table K Y y p q t v a b = - table K Y y p q t v i₀ j₀ := by
    have eq := add a i₀ b j₀ ha ip hb jq
    rw [offQ b hb bj, offP a ha ai, sub_zero, zero_sub] at eq
    exact eq
  rcases cases with h | ⟨hp3,hq3⟩
  · let _ : CharZero K := h
    obtain ⟨a,ha,ai⟩ := spare hp.one_lt i₀
    obtain ⟨b,hb,bj⟩ := spare hq.one_lt j₀
    have eq := value a b ha hb ai bj
    obtain ⟨n,hn⟩ := table_nat K Y y p q t v a b
    obtain ⟨m,hm⟩ := table_nat K Y y p q t v i₀ j₀
    have zero : (↑(n+m) : K) = 0 := by rw [Nat.cast_add, ← hn, ← hm, eq, neg_add_cancel]
    have mn := Nat.cast_eq_zero.mp zero
    exact False.elim (nz (hm.trans (by rw [show m = 0 by omega, Nat.cast_zero])))
  obtain ⟨a,a',ha,ha',ai,ai',aa⟩ := two_spare hp3 i₀
  obtain ⟨b,b',hb,hb',bj,bj',bb⟩ := two_spare hq3 j₀
  obtain ⟨z,hz,za,zb⟩ := table_realized ((value a b ha hb ai bj).trans_ne (neg_ne_zero.mpr nz))
  obtain ⟨zp,hp',pa,pb⟩ := table_realized ((value a' b ha' hb ai' bj).trans_ne (neg_ne_zero.mpr nz))
  obtain ⟨zq,hq',qa,qb⟩ := table_realized ((value a b' ha hb' ai bj').trans_ne (neg_ne_zero.mpr nz))
  exact ⟨z,hz,zp,hp',zq,hq',
    (nextAt hp hz.1 hp'.1).not.mpr fun e => aa (pa.symm.trans (e.trans za)),
    (nextAt hq hz.2 hp'.2).mpr (pb.trans zb.symm),
    (nextAt hp hz.1 hq'.1).mpr (qa.trans za.symm),
    (nextAt hq hz.2 hq'.2).not.mpr fun e => bb (qb.symm.trans (e.trans zb))⟩

end A11.Sync

