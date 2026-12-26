module

public import KnownResults.Combinatorics.Graph.CyclicCuts
public import KnownResults.Combinatorics.Graph.HaarInduction

/-!
# Every connected cyclic Haar graph is Hamiltonian, given a count of cyclic permutations

`HasManyCuts` (`CyclicCuts.lean`) says that for `m ≥ 3` and any `a`, one of the shifts `a`, `a + 1`, `a + 2` has more than
half of `Fin m` in the set of the `j` and `j + 1` for which `cutShift m (a + k) j` is one cycle.

* `HaarPath.cubicFolds_four`: then, for a minimal set of three elements in a finite cyclic group,
  every element of the coset is a sum of four ends of Hamilton paths.
* **`SimpleGraph.isHamiltonian_cyclicHaar_of_hasManyCuts`**: then every connected cyclic Haar graph
  is Hamiltonian, for every `n ≥ 2`.

`HasManyCuts` is proved in `CyclicHaarAll.lean`; for odd `m` it is Proposition 3.2, p. 5 of the source.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Lemma 3.8, pp. 13–14. They need three ends and take the third from a study of residue classes
(Lemmas 3.9–3.11, pp. 14–17). Here four are allowed, and two pairs in two directions are enough.
-/

@[expose] public section

/-- Every element is a sum of two elements of a set larger than half of the group. -/
theorem exists_add_of_lt_two_mul_ncard {m : ℕ} [NeZero m] {F : Set (Fin m)} (hF : m < 2 * F.ncard)
    (x : Fin m) : ∃ a ∈ F, ∃ b ∈ F, a + b = x := by
  by_contra! h
  have hd : Disjoint F ((fun b => x - b) '' F) := Set.disjoint_left.2 fun a ha ⟨b, hb, e⟩ =>
    h a ha b hb (by simp only at e; rw [← e, sub_add_cancel])
  have h1 := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ sub_right_injective] at h1
  have h2 := Set.ncard_le_ncard (Set.subset_univ (F ∪ (fun b => x - b) '' F)) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_fin] at h2
  omega

namespace HaarPath

variable {A : Type*} [AddCommGroup A] [Finite A]

omit [Finite A] in
/-- The differences of `S` have as many elements as those without `t`, times the number of steps. -/
theorem card_diffSpan {S : Set A} {t r : A} (ht : t ∈ S) (hr : r ∈ S \ {t}) :
    Nat.card (diffSpan S) = Nat.card (diffSpan (S \ {t})) * steps S t r := by
  set B := diffSpan (S \ {t}) with hB
  have hle : B ≤ diffSpan S := diffSpan_mono Set.sdiff_subset
  let f : diffSpan S →+ A ⧸ B := (QuotientAddGroup.mk' B).comp (diffSpan S).subtype
  have hker : f.ker = B.addSubgroupOf (diffSpan S) := by
    ext x
    simp [f, AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  have hrange : f.range = AddSubgroup.zmultiples (QuotientAddGroup.mk (t - r) : A ⧸ B) := by
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype, diffSpan_eq_sup ht hr, ← hB,
      AddSubgroup.map_sup, AddMonoidHom.map_zmultiples, QuotientAddGroup.map_mk'_self, bot_sup_eq]
    rfl
  rw [← AddSubgroup.card_mul_index f.ker, AddSubgroup.index_ker, hrange, Nat.card_zmultiples, hker,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv]
  rfl

/-- **Lemma 3.8, pp. 13–14 of the preprint**: when `u` needs at least three steps, every element of
`2 • u + ⟨s - t⟩` is a sum of two ends. -/
theorem exists_two_ends (H : HasManyCuts) {s t u : A} (hst : s ≠ t) (hus : u ≠ s) (hut : u ≠ t)
    (h2 : 2 < addOrderOf (s - t)) (h3 : 3 ≤ steps {s, t, u} u s) {x : A}
    (hx : x - 2 • u ∈ diffSpan (({s, t, u} : Set A) \ {u})) :
    ∃ a ∈ ends {s, t, u} (diffSpan {s, t, u}), ∃ b ∈ ends {s, t, u} (diffSpan {s, t, u}),
      a + b = x := by
  set S : Set A := {s, t, u} with hS
  have hSu : S \ {u} = {s, t} := by
    ext z
    simp only [hS, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hz⟩ <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨.inl rfl, hus.symm⟩
      · exact ⟨.inr (.inl rfl), hut.symm⟩
  have hs : s ∈ S := by simp [hS]
  have ht : t ∈ S := by simp [hS]
  have hu : u ∈ S := by simp [hS]
  have hsu : s ∈ S \ {u} := ⟨hs, hus.symm⟩
  have hB : diffSpan (S \ {u}) = AddSubgroup.zmultiples (s - t) := by
    refine le_antisymm (diffSpan_le (r := t) ?_) ?_
    · rw [hSu]
      rintro z (rfl | rfl)
      · exact AddSubgroup.mem_zmultiples _
      · rw [sub_self]; exact AddSubgroup.zero_mem _
    · rw [AddSubgroup.zmultiples_le]
      exact sub_mem_diffSpan hsu ⟨ht, hut.symm⟩
  set δ := s - t with hδ
  set m := addOrderOf δ with hm
  have : NeZero m := ⟨(addOrderOf_pos δ).ne'⟩
  set h := steps S u s with hh
  have hstep : ∀ i : ℕ, i • (u - s) ∈ AddSubgroup.zmultiples δ ↔
      i • (QuotientAddGroup.mk (u - s) : A ⧸ diffSpan (S \ {u})) = 0 := fun i => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hB]
  obtain ⟨α, hα⟩ : ∃ α : ℕ, α • δ = h • (u - s) := by
    have := (hstep h).2 (addOrderOf_nsmul_eq_zero _)
    rwa [← mem_multiples_iff_mem_zmultiples] at this
  have hcard : Nat.card (diffSpan S) = m * h := by
    rw [card_diffSpan hu hsu, hB, Nat.card_zmultiples]
  obtain ⟨k, hk, hF⟩ := H m h2 α
  have key : ∀ y ∈ cutEnds m (α + k), u + y.val • δ ∈ ends S (diffSpan S) := by
    rintro y ⟨j, hj, hy⟩
    obtain ⟨-, h1, h2⟩ := mem_ends_of_isCycleOn (S := S) (C := diffSpan S) hs ht hu rfl rfl rfl
      ((Nat.zero_lt_succ 2).trans_le h3) (fun i h0 h1 h' => absurd (addOrderOf_le_of_nsmul_eq_zero h0 ((hstep i).1 h'))
        (not_le.2 h1)) hα.symm (sub_mem_diffSpan hs ht) (sub_mem_diffSpan hu hs) hcard
      (hk.trans_le h3) hj
    rcases hy with rfl | rfl
    · exact h1
    · convert h2 using 2
      have := mod_addOrderOf_nsmul δ (j.val + 1)
      rw [← this, Fin.val_add, show ((1 : Fin m) : ℕ) = 1 % m from Fin.val_ofNat .., Nat.add_mod_mod]
  rw [hB, ← mem_multiples_iff_mem_zmultiples] at hx
  obtain ⟨e, he⟩ := hx
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_lt_two_mul_ncard hF (Fin.ofNat m e)
  refine ⟨_, key a ha, _, key b hb, ?_⟩
  have h1 : (a.val + b.val) • δ = e • δ := by
    have := congrArg Fin.val hab
    rw [Fin.val_add, Fin.val_ofNat] at this
    rw [← mod_addOrderOf_nsmul δ (a.val + b.val), ← mod_addOrderOf_nsmul δ e]
    exact congrArg (· • δ) this
  simp only at he
  rw [show u + a.val • δ + (u + b.val • δ) = (a.val + b.val) • δ + 2 • u by
    rw [add_smul, two_smul]; abel, h1, he, sub_add_cancel]

/-- The same for a minimal set of three elements in a cyclic group. -/
theorem exists_two_ends_of_isMinimal [IsAddCyclic A] (H : HasManyCuts) {S : Set A} {s t u : A}
    (hS : S = {s, t, u}) (hmin : IsMinimal S) (hst : s ≠ t) (hus : u ≠ s) (hut : u ≠ t)
    (h3 : 3 ≤ steps S u s) {x : A} (hx : x - 2 • u ∈ diffSpan (S \ {u})) :
    ∃ a ∈ ends S (diffSpan S), ∃ b ∈ ends S (diffSpan S), a + b = x := by
  have hs : s ∈ S := by simp [hS]
  have ht : t ∈ S := by simp [hS]
  have hu : u ∈ S := by simp [hS]
  refine hS ▸ exists_two_ends H hst hus hut ?_ (hS ▸ h3) (hS ▸ hx)
  -- the numbers of steps of `s` and `t` divide the order of `s - t`, and are coprime
  have hB : Nat.card (diffSpan (S \ {u})) ∣ addOrderOf (s - t) := by
    rw [← Nat.card_zmultiples]
    refine AddSubgroup.card_dvd_of_le (diffSpan_le (r := t) ?_)
    rintro z ⟨hz, hzu⟩
    rw [hS] at hz
    rcases hz with rfl | rfl | rfl
    · exact AddSubgroup.mem_zmultiples _
    · rw [sub_self]; exact AddSubgroup.zero_mem _
    · exact absurd rfl hzu
  have dvd : ∀ {w z : A}, w ∈ S → z ∈ S → z ≠ w → z ≠ u → w ≠ u → steps S w z ∣ addOrderOf (s - t) := by
    intro w z hw hz hzw hzu hwu
    refine Dvd.dvd.trans ?_ hB
    refine (coprime_steps hwu hw hu hz hzw hzu).dvd_of_dvd_mul_right ?_
    rw [← card_diffSpan hu ⟨hz, hzu⟩, card_diffSpan hw ⟨hz, hzw⟩]
    exact Dvd.intro_left _ rfl
  have d1 := dvd hs ht hst.symm hut.symm hus.symm
  have d2 := dvd ht hs hst hus.symm hut.symm
  have c := coprime_steps hst hs ht hu hus hut
  rw [steps_congr (r := u) (r' := t) ⟨hu, hus⟩ ⟨ht, hst.symm⟩,
    steps_congr (r := u) (r' := s) ⟨hu, hut⟩ ⟨hs, hst⟩] at c
  have l1 := one_lt_steps hmin hs ⟨ht, hst.symm⟩
  have l2 := one_lt_steps hmin ht ⟨hs, hst⟩
  have := (c.mul_dvd_of_dvd_of_dvd d1 d2)
  have := Nat.le_of_dvd (addOrderOf_pos _) this
  nlinarith

/-- **Four ends are enough** for a minimal set of three elements in a finite cyclic group: two in
each of two directions. -/
theorem cubicFolds_four [IsAddCyclic A] (H : HasManyCuts) : CubicFolds A 4 := by
  intro S hc hmin r hr
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Set.ncard_eq_three.1 hc
  have ha : a ∈ S := by simp [hS]
  have hb : b ∈ S := by simp [hS]
  have hc : c ∈ S := by simp [hS]
  let Two : A → Prop := fun u => ∀ x, x - 2 • u ∈ diffSpan (S \ {u}) →
    ∃ a ∈ ends S (diffSpan S), ∃ b ∈ ends S (diffSpan S), a + b = x
  -- two directions give everything
  have both : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → u ≠ v → w ≠ u → w ≠ v → Two u → Two v →
      (ends S (diffSpan S)).Nonempty ∧ Folds (ends S (diffSpan S)) (diffSpan S) r 4 := by
    intro u v w hu hv hw huv hwu hwv h1 h2
    refine ⟨?_, fun x hx => ?_⟩
    · obtain ⟨a, ha, -⟩ := h1 (2 • u) (by simp)
      exact ⟨a, ha⟩
    · have hx' : x - 2 • u - 2 • v ∈ diffSpan S := by
        have := AddSubgroup.add_mem _ hx (AddSubgroup.add_mem _
          (AddSubgroup.nsmul_mem _ (sub_mem_diffSpan hr hu) 2)
          (AddSubgroup.nsmul_mem _ (sub_mem_diffSpan hr hv) 2))
        rwa [show x - 4 • r + (2 • (r - u) + 2 • (r - v)) = x - 2 • u - 2 • v by
          rw [show 4 • r = 2 • r + 2 • r by rw [← add_smul], smul_sub, smul_sub]; abel] at this
      obtain ⟨p, hp, q, hq, hpq⟩ := AddSubgroup.mem_sup.1 (diffSpan_le_sup huv hw hwu hwv hx')
      obtain ⟨a, ha, a', ha', e⟩ := h1 (2 • u + p) (by simpa using hp)
      obtain ⟨b, hb, b', hb', e'⟩ := h2 (2 • v + q) (by simpa using hq)
      refine ⟨[a, a', b, b'], rfl, by simp [ha, ha', hb, hb'], ?_⟩
      simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [← add_assoc, e, e', show 2 • u + p + (2 • v + q) = p + q + 2 • u + 2 • v by abel, hpq]
      abel
  have ta : 3 ≤ steps S a b → Two a := fun h x hx =>
    exists_two_ends_of_isMinimal H (s := b) (t := c) (by rw [hS]; ext; simp; tauto) hmin hbc hab hac
      h hx
  have tb : 3 ≤ steps S b a → Two b := fun h x hx =>
    exists_two_ends_of_isMinimal H (s := a) (t := c) (by rw [hS]; ext; simp; tauto) hmin hac
      hab.symm hbc h hx
  have tc : 3 ≤ steps S c a → Two c := fun h x hx =>
    exists_two_ends_of_isMinimal H (s := a) (t := b) hS hmin hab hac.symm hbc.symm h hx
  have la := one_lt_steps hmin ha ⟨hb, hab.symm⟩
  have lb := one_lt_steps hmin hb ⟨ha, hab⟩
  have lc := one_lt_steps hmin hc ⟨ha, hac⟩
  have cab := coprime_steps hab ha hb hc hac.symm hbc.symm
  have cac := coprime_steps hac ha hc hb hab.symm hbc
  have cbc := coprime_steps hbc hb hc ha hab hac
  rw [steps_congr (r := c) (r' := b) ⟨hc, hac.symm⟩ ⟨hb, hab.symm⟩,
    steps_congr (r := c) (r' := a) ⟨hc, hbc.symm⟩ ⟨ha, hab⟩] at cab
  rw [steps_congr (S := S) (t := c) (r := b) (r' := a) ⟨hb, hbc⟩ ⟨ha, hac⟩] at cac
  -- at most one of the three numbers is `2`
  have two : ∀ {i j : ℕ}, 1 < i → 1 < j → i.Coprime j → 3 ≤ i ∨ 3 ≤ j := by
    intro i j hi hj hij
    by_contra! h
    obtain ⟨rfl, rfl⟩ : i = 2 ∧ j = 2 := by omega
    exact absurd hij (by decide)
  rcases two la lb cab with h | h
  · rcases two lb lc cbc with h' | h'
    · exact both a b c ha hb hc hab hac.symm hbc.symm (ta h) (tb h')
    · exact both a c b ha hc hb hac hab.symm hbc (ta h) (tc h')
  · rcases two la lc cac with h' | h'
    · exact both a b c ha hb hc hab hac.symm hbc.symm (ta h') (tb h)
    · exact both b c a hb hc ha hbc hab hac (tb h) (tc h')

end HaarPath

/-- **Every connected cyclic Haar graph is Hamiltonian, given `HasManyCuts`**: for every `n ≥ 2` and
any number of offsets. -/
theorem SimpleGraph.isHamiltonian_cyclicHaar_of_hasManyCuts (H : HasManyCuts) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {S : Set (ZMod n)} (hconn : (cyclicHaar S).Connected) :
    (cyclicHaar S).IsHamiltonian :=
  isHamiltonian_cyclicHaar_of_folds hn (l := 4)
    (fun a b c ha hb hc h1 h2 h3 h4 h5 h6 => by
      have := HaarPath.enoughSteps_five n a b c ha hb hc h1 h2 h3 h4 h5 h6
      omega)
    (HaarPath.cubicFolds_four H) hconn
