module

public import Cui.A11.Areas

/-! From equal populations of actual digit children to the
multiplicative step in Counts. Only the branching case needs an input. -/

@[expose] public section

namespace A11.Family

open TriplePriority Finset

variable {N p q i j : ℕ} {B : Finset (ZMod N)} {y : ZMod N}

def children (B : Finset (ZMod N)) (y : ZMod N) (p q i j k : ℕ) :
    Finset (ZMod N) :=
  (cell B y p q i j).filter fun z => digit p i z = k

/-- Membership of the chosen endpoint is retained for the caller's interface.
The counting identity itself also holds for an external endpoint. -/
theorem population (hp : p.Prime) (_hy : y ∈ B)
    (full : mark B y p q i j = 1 → ∀ k : Fin p,
      (children B y p q i j k.val).card = (cell B y p q (i+1) j).card) :
    (cell B y p q i j).card = p ^ mark B y p q i j * (cell B y p q (i+1) j).card := by
  classical
  by_cases e : ∃ z ∈ cell B y p q i j, z.val % p^(i+1) ≠ y.val % p^(i+1)
  · have active : mark B y p q i j = 1 := by rw [mark, ite_eq_left e]
    rw [active, pow_one]
    calc
      _ = ∑ k ∈ range p, (children B y p q i j k).card :=
        card_eq_sum_card_fiberwise (s := cell B y p q i j) (t := range p)
          (f := digit p i) fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
      _ = ∑ _k ∈ range p, (cell B y p q (i+1) j).card :=
        sum_congr rfl fun k hk => full active ⟨k, mem_range.mp hk⟩
      _ = _ := by simp
  · have inactive : mark B y p q i j = 0 := by rw [mark, ite_eq_right e]
    rw [inactive, pow_zero, one_mul]
    congr 1
    ext z
    constructor
    · intro hz
      have next : z.val % p^(i+1) = y.val % p^(i+1) :=
        Classical.byContradiction fun h => e ⟨z,hz,h⟩
      obtain ⟨hb,_,other⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hb,next,other⟩
    · intro hz
      obtain ⟨hb,next,other⟩ := mem_filter.mp hz
      have hd := pow_dvd_pow p (Nat.le_succ i)
      exact mem_filter.mpr ⟨hb,by rw [← Nat.mod_mod_of_dvd z.val hd,next,
        Nat.mod_mod_of_dvd _ hd],other⟩

end A11.Family
