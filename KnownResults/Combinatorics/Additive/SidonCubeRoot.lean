module

public import KnownResults.Combinatorics.Additive.BabaiSosSidon
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.Index

/-!
# Sidon sets of cube-root size in every finite abelian group

Every finite abelian group `G` has a Sidon set `S` in the sense of Babai and Sós with
`|G| ≤ (4 / 3) |S| ^ 3`. On a note clock: there is always a chord with no interval twice whose
number of notes is at least about the cube root of the number of notes of the clock.

A note `x` is refused by `S` for one of two reasons: `x + a = b + c`, or `x + x = b + c` with
`b ≠ c`. The first refuses at most `|S| * (|S| choose 2)` notes. The second can refuse `t` notes for
each pair `{b, c}`, where `t` is the number of solutions of `x + x = 0`, and `t` can be large. Two
greedy choices are compared:

* a largest Sidon set, where `|G| ≤ |S| + (|S| choose 2) * (|S| + t)`: good when `t` is small;
* a largest Sidon set `R` whose elements lie in distinct cosets of `2 G`. There `b + c` is never a
  double, so the second reason never occurs, and `R` refuses in addition the `|R| * |G| / t`
  elements of its own cosets: good when `t` is large.

Main statements:

* `Finset.IsBabaiSosSidon.natCard_le_of_forall_not_insert`: the bound for a Sidon set that cannot be
  extended, in any finite abelian group;
* `Finset.exists_isBabaiSosSidon_cosets`: the bound for the choice in distinct cosets of `2 G`;
* `Finset.exists_isBabaiSosSidon_three_mul_natCard_le`: `3 |G| ≤ 4 |S| ^ 3` for some `S`;
* `Finset.exists_isBabaiSosSidon_sqrt_le`: so `0.01 √|G| ≤ |S|` for some `S` when
  `|G| ≤ 5.625 * 10 ^ 11`. For all finite abelian groups this last statement is open.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Definition 1.1 p. 102 for the notion, Remark 3.3 p. 104 for the upper bound. Babai and Sós obtain
  the cube-root order for all groups by a counting argument over random subsets (Proposition 4.1
  and Theorem 4.2, p. 105); here two greedy choices are compared.
* B. Green, *100 open problems*, problem 31, for the question with `0.01 √n`.

## Lean: what exists

* `KnownResults/Combinatorics/Additive/SidonGreedy.lean` has `|G| ≤ |S| ^ 3` when `|G|` is odd, for
  every strict Sidon set that cannot be extended.
* formal-conjectures states the question for all finite abelian groups, without a proof
  (`Green31.green_31.variants.abelian`, `FormalConjectures/GreensOpenProblems/31.lean`).
-/

@[expose] public section

namespace Finset

variable {G : Type*} [AddCommGroup G]

/-- If adding `x` to a Sidon set `S` in the sense of Babai and Sós breaks the property, then
`x + a = b + c` with `a`, `b`, `c` in `S`, or `x + x = b + c` with `b ≠ c` in `S`. -/
theorem IsBabaiSosSidon.exists_of_not_insert [DecidableEq G] {S : Finset G}
    (hS : S.IsBabaiSosSidon) {x : G} (hx : ¬ (insert x S).IsBabaiSosSidon) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x + a = b + c) ∨
      ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧ x + x = b + c := by
  by_contra! hne
  obtain ⟨h1, h2⟩ := hne
  have h2' : ∀ b ∈ S, ∀ c ∈ S, x + x = b + c → b = c := fun b hb c hc h =>
    by_contra fun hbc => h2 b hb c hc hbc h
  refine hx fun a ha b hb c hc d hd h => ?_
  rw [mem_insert] at ha hb hc hd
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with rfl | hc <;>
    rcases hd with rfl | hd
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, add_left_cancel h⟩
  · exact .inr (.inl ⟨rfl, add_right_cancel h⟩)
  · exact .inr (.inr ⟨rfl, h2' c hc d hd h⟩)
  · exact .inl ⟨rfl, add_left_cancel h⟩
  · exact .inl ⟨rfl, add_left_cancel h⟩
  · exact .inr (.inl ⟨rfl, add_left_cancel (h.trans (add_comm _ _))⟩)
  · exact absurd h (h1 b hb c hc d hd)
  · exact .inl ⟨add_right_cancel h, rfl⟩
  · exact .inr (.inl ⟨add_right_cancel (h.trans (add_comm _ _)), rfl⟩)
  · exact .inl ⟨add_right_cancel h, rfl⟩
  · exact absurd ((add_comm _ _).trans h) (h1 a ha c hc d hd)
  · exact .inr (.inr ⟨h2' a ha b hb h.symm, rfl⟩)
  · exact absurd h.symm (h1 d hd a ha b hb)
  · exact absurd ((add_comm _ _).trans h.symm) (h1 c hc a ha b hb)
  · exact hS a ha b hb c hc d hd h

/-- The elements `b + c - a` with `a`, `b`, `c` in `S` and `a` different from `b` and `c`. -/
def sidonBlocked [DecidableEq G] (S : Finset G) : Finset G :=
  S.biUnion fun a => (S.erase a).sym2.image fun p =>
    Sym2.lift ⟨fun b c => b + c, fun b c => add_comm b c⟩ p - a

/-- There are at most `|S| * (|S| choose 2)` elements `b + c - a`. -/
theorem card_sidonBlocked_le [DecidableEq G] (S : Finset G) :
    #S.sidonBlocked ≤ #S * (#S).choose 2 := by
  refine card_biUnion_le_card_mul _ _ _ fun a ha => card_image_le.trans ?_
  rw [card_sym2, card_erase_of_mem ha, Nat.sub_add_cancel (card_pos.2 ⟨a, ha⟩)]

/-- If `x` is not in `S` and `x + a = b + c` with `a`, `b`, `c` in `S`, then `a` differs from `b`
and `c`, so `x` is one of the elements counted in `sidonBlocked`. -/
theorem mem_sidonBlocked [DecidableEq G] {S : Finset G} {x a b c : G} (hx : x ∉ S) (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (h : x + a = b + c) : x ∈ S.sidonBlocked := by
  have hba : b ≠ a := by
    rintro rfl
    exact hx (add_right_cancel (h.trans (add_comm _ _)) ▸ hc)
  have hca : c ≠ a := by
    rintro rfl
    exact hx (add_right_cancel h ▸ hb)
  refine mem_biUnion.2 ⟨a, ha, mem_image.2 ⟨s(b, c), ?_, ?_⟩⟩
  · exact mk_mem_sym2_iff.2 ⟨mem_erase.2 ⟨hba, hb⟩, mem_erase.2 ⟨hca, hc⟩⟩
  · simp [← h]

/-- The equation `x + x = y` has at most as many solutions as `x + x = 0`. -/
theorem natCard_double_fiber_le [Finite G] (y : G) :
    Nat.card {x : G // x + x = y} ≤ Nat.card {x : G // x + x = 0} := by
  rcases isEmpty_or_nonempty {x : G // x + x = y} with h | ⟨⟨z, hz⟩⟩
  · simp
  · refine Nat.card_le_card_of_injective
      (fun x : {x : G // x + x = y} => (⟨x.1 - z, by
        rw [sub_add_sub_comm, x.2, hz, sub_self]⟩ : {x : G // x + x = 0})) fun x x' h => ?_
    exact Subtype.ext (sub_left_injective (congrArg Subtype.val h))

/-- **The greedy bound in any finite abelian group.** If no element can be added to the Sidon set
`S` in the sense of Babai and Sós, then `|G| ≤ |S| + (|S| choose 2) * (|S| + t)`, where `t` is the
number of solutions of `x + x = 0`. -/
theorem IsBabaiSosSidon.natCard_le_of_forall_not_insert [Finite G] [DecidableEq G] {S : Finset G}
    (hS : S.IsBabaiSosSidon) (hmax : ∀ x ∉ S, ¬ (insert x S).IsBabaiSosSidon) :
    Nat.card G ≤ #S + (#S).choose 2 * (#S + Nat.card {x : G // x + x = 0}) := by
  have := Fintype.ofFinite G
  let P : Finset G := (S.offDiag.image fun p => s(p.1, p.2)).image
    (Sym2.lift ⟨fun b c => b + c, fun b c => add_comm b c⟩)
  let D : Finset G := P.biUnion fun y => univ.filter fun x => x + x = y
  have hP : #P ≤ (#S).choose 2 := card_image_le.trans (Sym2.card_image_offDiag S).le
  have hD : #D ≤ (#S).choose 2 * Nat.card {x : G // x + x = 0} := by
    refine (card_biUnion_le_card_mul _ _ _ fun y _ => ?_).trans (Nat.mul_le_mul_right _ hP)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_double_fiber_le y
  have hcover : (univ : Finset G) ⊆ S ∪ (S.sidonBlocked ∪ D) := by
    intro x _
    by_cases hx : x ∈ S
    · exact mem_union_left _ hx
    refine mem_union_right _ ?_
    rcases hS.exists_of_not_insert (hmax x hx) with
      ⟨a, ha, b, hb, c, hc, h⟩ | ⟨b, hb, c, hc, hbc, h⟩
    · exact mem_union_left _ (mem_sidonBlocked hx ha hb hc h)
    · refine mem_union_right _ (mem_biUnion.2 ⟨x + x, ?_, by simp⟩)
      exact mem_image.2 ⟨s(b, c), mem_image.2 ⟨(b, c), mem_offDiag.2 ⟨hb, hc, hbc⟩, rfl⟩, h.symm⟩
  calc Nat.card G = #(univ : Finset G) := by rw [Nat.card_eq_fintype_card, card_univ]
    _ ≤ #S + (#S.sidonBlocked + #D) :=
      (card_le_card hcover).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
    _ ≤ #S + (#S * (#S).choose 2 + (#S).choose 2 * Nat.card {x : G // x + x = 0}) := by
      gcongr; exact card_sidonBlocked_le S
    _ = _ := by ring

/-- **The greedy bound in distinct cosets of `2 G`.** Some Sidon set `R` in the sense of Babai and
Sós satisfies `|G| ≤ |R| * |2 G| + |R| * (|R| choose 2)`. -/
theorem exists_isBabaiSosSidon_cosets [Finite G] :
    ∃ R : Finset G, R.IsBabaiSosSidon ∧
      Nat.card G ≤ #R * Nat.card (nsmulAddMonoidHom (α := G) 2).range + #R * (#R).choose 2 := by
  classical
  have := Fintype.ofFinite G
  set H := (nsmulAddMonoidHom (α := G) 2).range with hH
  have hdouble (x : G) : x + x ∈ H := ⟨x, by simp [two_nsmul]⟩
  obtain ⟨R, hR, hmax⟩ := exists_max_image (univ.filter fun R : Finset G =>
    R.IsBabaiSosSidon ∧ ∀ a ∈ R, ∀ b ∈ R, a - b ∈ H → a = b) card
    ⟨∅, by rw [mem_filter_univ]; simp [IsBabaiSosSidon]⟩
  rw [mem_filter_univ] at hR
  obtain ⟨hR, hRH⟩ := hR
  refine ⟨R, hR, ?_⟩
  let C : Finset G := R.biUnion fun a => univ.filter fun x => x - a ∈ H
  have hC : #C ≤ #R * Nat.card H := by
    refine card_biUnion_le_card_mul _ _ _ fun a _ => ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun x : {x : G // x - a ∈ H} => (⟨x.1 - a, x.2⟩ : H))
      fun x x' h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))
  have hcover : (univ : Finset G) ⊆ C ∪ R.sidonBlocked := by
    intro x _
    by_cases hxC : ∃ a ∈ R, x - a ∈ H
    · obtain ⟨a, ha, h⟩ := hxC
      exact mem_union_left _ (mem_biUnion.2 ⟨a, ha, by simpa using h⟩)
    push Not at hxC
    have hx : x ∉ R := fun hx => hxC x hx (by simp [H.zero_mem])
    have hins : ¬ (insert x R).IsBabaiSosSidon := by
      intro h
      have hle := hmax (insert x R) (by
        rw [mem_filter_univ]
        refine ⟨h, fun a ha b hb hab => ?_⟩
        rw [mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact absurd hab (hxC b hb)
        · exact absurd (by simpa using H.neg_mem hab) (hxC a ha)
        · exact hRH a ha b hb hab)
      rw [card_insert_of_notMem hx] at hle
      omega
    refine mem_union_right _ ?_
    rcases hR.exists_of_not_insert hins with ⟨a, ha, b, hb, c, hc, h⟩ | ⟨b, hb, c, hc, hbc, h⟩
    · exact mem_sidonBlocked hx ha hb hc h
    · refine absurd (hRH b hb c hc ?_) hbc
      have : b - c = (x + x) - (c + c) := by rw [h]; abel
      rw [this]
      exact H.sub_mem (hdouble x) (hdouble c)
  calc Nat.card G = #(univ : Finset G) := by rw [Nat.card_eq_fintype_card, card_univ]
    _ ≤ #C + #R.sidonBlocked := (card_le_card hcover).trans (card_union_le _ _)
    _ ≤ _ := Nat.add_le_add hC (card_sidonBlocked_le R)

/-- The number of solutions of `x + x = 0` times the number of doubles is the order of the group. -/
theorem natCard_torsion_mul_natCard_double [Finite G] :
    Nat.card {x : G // x + x = 0} * Nat.card (nsmulAddMonoidHom (α := G) 2).range = Nat.card G := by
  have h : Nat.card {x : G // x + x = 0} = Nat.card (nsmulAddMonoidHom (α := G) 2).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [AddMonoidHom.mem_ker, two_nsmul])
  rw [h, AddSubgroup.card_ker_mul_card_range]

/-- **The cube-root bound.** Every finite abelian group `G` has a Sidon set `S` in the sense of
Babai and Sós with `|G| ≤ (4 / 3) |S| ^ 3`. -/
theorem exists_isBabaiSosSidon_three_mul_natCard_le [Finite G] :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ 3 * Nat.card G ≤ 4 * #S ^ 3 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨S, hS, hmax⟩ :=
    exists_max_image (univ.filter fun S : Finset G => S.IsBabaiSosSidon) card
      ⟨∅, by rw [mem_filter_univ]; simp [IsBabaiSosSidon]⟩
  rw [mem_filter_univ] at hS
  refine ⟨S, hS, ?_⟩
  have h1 := hS.natCard_le_of_forall_not_insert fun x hx h => by
    have := hmax (insert x S) (by simpa using h)
    rw [card_insert_of_notMem hx] at this
    omega
  obtain ⟨R, hR, h2⟩ := exists_isBabaiSosSidon_cosets (G := G)
  have hRS : #R ≤ #S := hmax R (by simpa using hR)
  have htq := natCard_torsion_mul_natCard_double (G := G)
  have hch (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]; linarith [ih]
  have hs := hch #S
  have hr := hch #R
  have hpow : #R ^ 3 ≤ #S ^ 3 := Nat.pow_le_pow_left hRS 3
  generalize Nat.card {x : G // x + x = 0} = t at *
  generalize Nat.card (nsmulAddMonoidHom (α := G) 2).range = q at *
  generalize Nat.card G = n at *
  generalize (#S).choose 2 = C at *
  generalize (#R).choose 2 = D at *
  generalize #S = s at *
  generalize #R = r at *
  rcases le_or_gt (5 * r) (3 * t) with hrt | hrt
  · have h3 : 5 * r * q ≤ 3 * t * q := Nat.mul_le_mul_right q hrt
    have h4 : r * (2 * D) ≤ r * r ^ 2 := Nat.mul_le_mul_left r (by omega)
    nlinarith
  · have h3 : C * (3 * t) ≤ C * (5 * s) := Nat.mul_le_mul_left C (by omega)
    have h4 : s * (2 * C + s) = s * s ^ 2 := by rw [hs]
    have h5 : s ≤ s ^ 2 := by omega
    nlinarith

/-- **A Sidon set of size `0.01 √n` up to `n = 5.625 * 10 ^ 11`.** Every abelian group of order
`n ≤ 562500000000` has a Sidon set in the sense of Babai and Sós with at least `0.01 √n` elements.
The statement for all `n` is open (B. Green, *100 open problems*, problem 31). -/
theorem exists_isBabaiSosSidon_sqrt_le [Finite G] (hG : Nat.card G ≤ 562500000000) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ 0.01 * √(Nat.card G : ℝ) ≤ #S := by
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_three_mul_natCard_le (G := G)
  refine ⟨S, hS, ?_⟩
  have key : Nat.card G ≤ (100 * #S) ^ 2 := by
    rcases le_or_gt #S 7500 with h7 | h7
    · have := Nat.mul_le_mul_right (#S ^ 2) h7
      nlinarith
    · nlinarith
  have : √(Nat.card G : ℝ) ≤ 100 * #S := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast key⟩
  linarith

end Finset
