module

public import MusicConjectures.Paths.EightNeighbours
public import MusicConjectures.Paths.OrderFiveSheets
public import MusicConjectures.Paths.OrderFourSheets
public import MusicConjectures.Paths.OrderSixSheets
public import MusicConjectures.Paths.OrderSixSheetsTwelve

/-!
# Eight neighbours: a step of order 4, 5 or 6 with few classes

`S` is a set of eight elements of a finite commutative group that generates it, with the opposite
of each element, and none is its own opposite. `y` is one of them, and the six others are in six
different classes modulo the multiples of `y`, none of them the class of 0. Then there are at least
7 classes (`EightSteps.seven_le_index`). The graph splits into four Hamilton cycles in these cases:

* **`EightSteps.isHamiltonDecomposableInto_of_order_four_of_own`**: `y` has order 4;
* **`EightSteps.isHamiltonDecomposableInto_of_order_five_of_own`**: `y` has order 5;
* **`EightSteps.isHamiltonDecomposableInto_of_order_six_of_own`**: `y` has order 6 and there are at
  most 12 classes.

For 7 to 12 classes the kernel checks a list of groups with four closed walks each
(`SmallLifts.lean`, `EightSteps.isHamiltonDecomposableInto_of_sheets`). On 28 notes, the steps 1, 2, 3 and 7 are such a
set for the first, with 7 as `y`; on 35 notes, the steps 1, 2, 3 and 7 for the second; on 42 notes,
the steps 1, 2, 3 and 7 for the third.

These are parts of the case of eight neighbours of a question of B. Alspach (Research problem 59,
*Discrete Math.* 50 (1984) p. 115, doi:10.1016/0012-365X(84)90041-4); `EightNeighbours.lean` says
what else is claimed. The method is our own.
-/

@[expose] public section

namespace EightSteps

open SimpleGraph SymmetricSteps PaperLib.SimpleGraph FourWalks FourWalks.Sheet

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- Six steps in six different classes, none of them the class of 0: there are 7 classes or more. -/
theorem seven_le_index [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (own : ∀ x ∈ S, x + x ≠ 0) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) 
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x') :
    7 ≤ (AddSubgroup.zmultiples y).index := by
  have zero : 0 ∉ S := fun h => own 0 h (add_zero 0)
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy fun h => own y hy (eq_neg_iff_add_eq_zero.1 h)
  exact (LiftedTours.exists_three_bundles (m := addOrderOf y) six negL
    (fun z => addOrderOf_dvd_iff_zsmul_eq_zero.symm) out sep (closure_insert_rest gen y)).1

/-- Eight neighbours, a step of order `k`, `n` classes, and a list that the kernel has checked. -/
theorem isHamiltonDecomposableInto_of_sheets [DecidableEq A] {S : Finset A} {n k : ℕ}
    {T : List Sheet}
    (eight : S.card = 8) (own : ∀ x ∈ S, x + x ≠ 0) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (order : addOrderOf y = k)
    (hk : 3 ≤ k) (size : T.all (fun R => R.a * R.b * R.c == n) = true) (h1 : reach n T = true)
    (h2 : T.all (covers k) = true) (h3 : T.all (good k) = true)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x')
    (index : (AddSubgroup.zmultiples y).index = n) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have zero : 0 ∉ S := fun h => own 0 h (add_zero 0)
  obtain ⟨six, -, negL, -⟩ := rest eight zero neg hy fun h => own y hy (eq_neg_iff_add_eq_zero.1 h)
  rw [circulantGraph_sdiff_pair zero hy (neg y hy)]
  exact Sheet.isHamiltonDecomposableInto hk size h1 h2 h3 six negL
    (fun x hx => own x (Finset.mem_sdiff.1 hx).1) order index out sep (closure_insert_rest gen y)

/-- **Eight neighbours, one step has order 4 and no step is its own opposite**, whatever the index.
The six others are in six different classes modulo the multiples of `y`, none of them the class of
0. The graph splits into four Hamilton cycles. -/
theorem isHamiltonDecomposableInto_of_order_four_of_own [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (own : ∀ x ∈ S, x + x ≠ 0) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (four : addOrderOf y = 4)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x') :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rcases Nat.lt_or_ge 12 (AddSubgroup.zmultiples y).index with index | index
  · exact isHamiltonDecomposableInto_of_order_four eight (fun h => own 0 h (add_zero 0)) neg gen hy
      four index out sep
  have seven := seven_le_index eight own neg gen hy out sep
  have close := fun n L h0 h1 h2 h3 => isHamiltonDecomposableInto_of_sheets (n := n) (T := L) eight
    own neg gen hy four (by omega) h0 h1 h2 h3 out sep
  obtain ⟨n, hn⟩ : ∃ n, (AddSubgroup.zmultiples y).index = n := ⟨_, rfl⟩
  rw [hn] at seven index
  interval_cases n
  · exact close _ _ four7_size four7_reach four7_covers four7_good hn
  · exact close _ _ four8_size four8_reach four8_covers four8_good hn
  · exact close _ _ four9_size four9_reach four9_covers four9_good hn
  · exact close _ _ four10_size four10_reach four10_covers four10_good hn
  · exact close _ _ four11_size four11_reach four11_covers four11_good hn
  · exact close _ _ four12_size four12_reach four12_covers four12_good hn

/-- **The same for a step of order 5**, whatever the index. -/
theorem isHamiltonDecomposableInto_of_order_five_of_own [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (own : ∀ x ∈ S, x + x ≠ 0) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (five : addOrderOf y = 5)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x') :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  rcases Nat.lt_or_ge 12 (AddSubgroup.zmultiples y).index with index | index
  · exact isHamiltonDecomposableInto_of_odd_step eight (fun h => own 0 h (add_zero 0)) neg gen hy
      (five ▸ by decide) (by omega) out sep
  have seven := seven_le_index eight own neg gen hy out sep
  have close := fun n L h0 h1 h2 h3 => isHamiltonDecomposableInto_of_sheets (n := n) (T := L) eight
    own neg gen hy five (by omega) h0 h1 h2 h3 out sep
  obtain ⟨n, hn⟩ : ∃ n, (AddSubgroup.zmultiples y).index = n := ⟨_, rfl⟩
  rw [hn] at seven index
  interval_cases n
  · exact close _ _ five7_size five7_reach five7_covers five7_good hn
  · exact close _ _ five8_size five8_reach five8_covers five8_good hn
  · exact close _ _ five9_size five9_reach five9_covers five9_good hn
  · exact close _ _ five10_size five10_reach five10_covers five10_good hn
  · exact close _ _ five11_size five11_reach five11_covers five11_good hn
  · exact close _ _ five12_size five12_reach five12_covers five12_good hn

/-- **The same for a step of order 6**, with at most 12 classes. -/
theorem isHamiltonDecomposableInto_of_order_six_of_own [DecidableEq A] {S : Finset A}
    (eight : S.card = 8) (own : ∀ x ∈ S, x + x ≠ 0) (neg : ∀ x ∈ S, -x ∈ S)
    (gen : AddSubgroup.closure (S : Set A) = ⊤) {y : A} (hy : y ∈ S) (order : addOrderOf y = 6)
    (out : ∀ x ∈ S \ {y, -y}, x ∉ AddSubgroup.zmultiples y)
    (sep : ∀ x ∈ S \ {y, -y}, ∀ x' ∈ S \ {y, -y}, x - x' ∈ AddSubgroup.zmultiples y → x = x')
    (index : (AddSubgroup.zmultiples y).index ≤ 12) :
    IsHamiltonDecomposableInto (circulantGraph (S : Set A)) 4 := by
  have seven := seven_le_index eight own neg gen hy out sep
  have close := fun n L h0 h1 h2 h3 => isHamiltonDecomposableInto_of_sheets (n := n) (T := L) eight
    own neg gen hy order (by omega) h0 h1 h2 h3 out sep
  obtain ⟨n, hn⟩ : ∃ n, (AddSubgroup.zmultiples y).index = n := ⟨_, rfl⟩
  rw [hn] at seven index
  interval_cases n
  · exact close _ _ six7_size six7_reach six7_covers six7_good hn
  · exact close _ _ six8_size six8_reach six8_covers six8_good hn
  · exact close _ _ six9_size six9_reach six9_covers six9_good hn
  · exact close _ _ six10_size six10_reach six10_covers six10_good hn
  · exact close _ _ six11_size six11_reach six11_covers six11_good hn
  · exact close _ _ six12_size six12_reach six12_covers six12_good hn

end EightSteps
