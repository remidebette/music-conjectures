module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Multiset.MapFold

/-!
# H₂: a chain of steps raises every part

The bookkeeping of `notes/problems/sandpile-h2-pairs.md`, §4. A **step** there is a surjection
`f : Q′ → Q` of groups (the map `Q_(L′)(N) → Q_L(N)` between the quotients at two lattices)
whose kernel is the 3-torsion `Q′[3]`; Proposition 3 adds that `Q′` and `Q` have as many parts,
`|Q′[3]| = |Q[3]|`. Then every part of `Q` grows by one in `Q′`. The groups need not be finite
(the quotients have a free summand `ℤ₃`): everything is said through the counts
`Nat.card Q[p^j]` of the elements killed by `p^j`, which a free summand does not change.

* `AddCommGroup.card_torsionBy_mul_of_ker_eq`: if `f : G → H` is onto with kernel `G[n]`, then
  `|G[n m]| = |G[n]| · |H[m]|`.
* `Sandpile.card_torsionBy_chain`: along a chain of `k` steps with equal `p`-torsion,
  `|Q_k[p^j]| = |Q_0[p]|^min(j, k) · |Q_0[p^(j − k)]|`.
* `Sandpile.typeCount p λ j = p^(∑ min(λᵢ, j))`, the count `|G[p^j]|` of a group of type `λ`
  (`Z/p^λ₁ × Z/p^λ₂ × ⋯`); `Sandpile.typeCount_map_add` and
  `Sandpile.card_torsionBy_chain_eq_typeCount`: if `Q_0` has the counts of a type `λ` with no
  part zero, then `Q_k` has the counts of `λ` with every part raised by `k`.

Ours (elementary).
-/

@[expose] public section

open AddSubgroup

namespace AddCommGroup

/-- **Counts through a map with kernel `G[n]`.** If `f : G → H` is onto and its kernel is the
`n`-torsion of `G`, the elements of `G` killed by `n m` are counted by those of `G` killed by `n`
and those of `H` killed by `m`. -/
theorem card_torsionBy_mul_of_ker_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hf : Function.Surjective f) {n : ℕ}
    (hker : f.ker = torsionBy G (n : ℤ)) (m : ℕ) :
    Nat.card (torsionBy G ((n * m : ℕ) : ℤ)) =
      Nat.card (torsionBy G (n : ℤ)) * Nat.card (torsionBy H (m : ℤ)) := by
  have hmemker (x : G) : f x = 0 ↔ n • x = 0 := by
    rw [← AddMonoidHom.mem_ker, hker, torsionBy.nsmul_iff]
  set T := torsionBy G ((n * m : ℕ) : ℤ)
  let g : T →+ H := f.comp T.subtype
  have hrange : g.range = torsionBy H (m : ℤ) := by
    ext y
    rw [AddMonoidHom.mem_range, torsionBy.nsmul_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rw [torsionBy.nsmul_iff, mul_comm, ← smul_smul] at hx
      change m • f x = 0
      rw [← map_nsmul, hmemker, smul_smul, mul_comm, ← smul_smul]
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hf y
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [torsionBy.nsmul_iff, ← smul_smul, ← hmemker, map_nsmul]
      exact hy
  have hkerg : Nat.card g.ker = Nat.card (torsionBy G (n : ℤ)) := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, ?_⟩, fun y => ⟨⟨y.1, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [torsionBy.nsmul_iff, ← hmemker]
      exact x.2
    · have hy := (torsionBy.nsmul_iff).1 y.2
      rw [torsionBy.nsmul_iff, mul_comm, ← smul_smul, hy, smul_zero]
    · rw [AddMonoidHom.mem_ker]
      exact (hmemker _).2 ((torsionBy.nsmul_iff).1 y.2)
    · intro x; rfl
    · intro y; rfl
  have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv, hrange, hkerg] at this
  rw [this, mul_comm]

/-- Nothing but `0` is killed by `1`. -/
theorem card_torsionBy_one (G : Type*) [AddCommGroup G] :
    Nat.card (torsionBy G ((1 : ℕ) : ℤ)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, inferInstance⟩
  have hx := (torsionBy.nsmul_iff).1 x.2
  have hy := (torsionBy.nsmul_iff).1 y.2
  rw [one_smul] at hx hy
  rw [hx, hy]

end AddCommGroup

namespace Sandpile

open AddCommGroup

/-- **A chain of steps.** `Q (i + 1) → Q i` onto with kernel the `p`-torsion, and as many
elements killed by `p` at every level: then the counts at level `k` are those at level `0` with
every part raised by `k`, in the form `|Q_k[p^j]| = |Q_0[p]|^min(j, k) · |Q_0[p^(j − k)]|`. -/
theorem card_torsionBy_chain (Q : ℕ → Type*) [∀ i, AddCommGroup (Q i)] (p : ℕ)
    (f : ∀ i, Q (i + 1) →+ Q i) (hf : ∀ i, Function.Surjective (f i))
    (hker : ∀ i, (f i).ker = torsionBy (Q (i + 1)) (p : ℤ))
    (hp : ∀ i, Nat.card (torsionBy (Q (i + 1)) (p : ℤ)) = Nat.card (torsionBy (Q i) (p : ℤ)))
    (k j : ℕ) :
    Nat.card (torsionBy (Q k) ((p ^ j : ℕ) : ℤ)) =
      Nat.card (torsionBy (Q 0) (p : ℤ)) ^ min j k *
        Nat.card (torsionBy (Q 0) ((p ^ (j - k) : ℕ) : ℤ)) := by
  have hr (i : ℕ) : Nat.card (torsionBy (Q i) (p : ℤ)) = Nat.card (torsionBy (Q 0) (p : ℤ)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hp, ih]
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    cases j with
    | zero => simp only [pow_zero, Nat.zero_sub, Nat.zero_min, mul_one, card_torsionBy_one]
    | succ j =>
      rw [pow_succ', card_torsionBy_mul_of_ker_eq (f k) (hf k) (hker k), hr, ih,
        Nat.succ_sub_succ, Nat.succ_min_succ, pow_succ', mul_assoc]

/-- The number of elements killed by `p^j` in a group of type `λ`, that is
`Z/p^λ₁ × Z/p^λ₂ × ⋯`: `p^(∑ min(λᵢ, j))`. -/
def typeCount (p : ℕ) (l : Multiset ℕ) (j : ℕ) : ℕ :=
  p ^ (l.map fun a => min a j).sum

/-- Raising every part by `k`. -/
theorem typeCount_map_add (p : ℕ) (l : Multiset ℕ) (k j : ℕ) :
    typeCount p (l.map (· + k)) j = (p ^ Multiset.card l) ^ min j k * typeCount p l (j - k) := by
  unfold typeCount
  rw [Multiset.map_map, ← pow_mul, ← pow_add]
  congr 1
  have : (fun a => min a j) ∘ (· + k) = fun a => min j k + min a (j - k) := by
    funext a; simp only [Function.comp_apply]; omega
  rw [this, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
    mul_comm]

/-- With no part zero, the elements killed by `p` count the parts. -/
theorem typeCount_one {p : ℕ} {l : Multiset ℕ} (hl : 0 ∉ l) :
    typeCount p l 1 = p ^ Multiset.card l := by
  unfold typeCount
  congr 1
  rw [Multiset.map_congr rfl (g := fun _ => 1), Multiset.map_const', Multiset.sum_replicate,
    smul_eq_mul, mul_one]
  intro a ha
  have : a ≠ 0 := fun h => hl (h ▸ ha)
  omega

/-- **A chain of steps raises the type.** If level `0` has the counts of a type `λ` with no
part zero, level `k` has the counts of `λ` with every part raised by `k`. -/
theorem card_torsionBy_chain_eq_typeCount (Q : ℕ → Type*) [∀ i, AddCommGroup (Q i)] (p : ℕ)
    (f : ∀ i, Q (i + 1) →+ Q i) (hf : ∀ i, Function.Surjective (f i))
    (hker : ∀ i, (f i).ker = torsionBy (Q (i + 1)) (p : ℤ))
    (hp : ∀ i, Nat.card (torsionBy (Q (i + 1)) (p : ℤ)) = Nat.card (torsionBy (Q i) (p : ℤ)))
    {l : Multiset ℕ} (hl : 0 ∉ l)
    (h0 : ∀ j, Nat.card (torsionBy (Q 0) ((p ^ j : ℕ) : ℤ)) = typeCount p l j) (k j : ℕ) :
    Nat.card (torsionBy (Q k) ((p ^ j : ℕ) : ℤ)) = typeCount p (l.map (· + k)) j := by
  have h1 : Nat.card (torsionBy (Q 0) (p : ℤ)) = p ^ Multiset.card l := by
    simpa [typeCount_one hl] using h0 1
  rw [card_torsionBy_chain Q p f hf hker hp, h1, h0, typeCount_map_add]

end Sandpile
