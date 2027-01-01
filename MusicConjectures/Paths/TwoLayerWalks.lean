module

public import MusicConjectures.Paths.FillingStep
public import MusicConjectures.Paths.LiftedOdd
public import MusicConjectures.Paths.WalkSwitch

/-!
# Two layers whose three cycles are lifts of closed walks modulo the step between them

A step `s` goes from one layer to the other and back, and the layer is a commutative group `T`.
Let the edges of the layer be shared out between the lifts of three closed walks modulo the
multiples of `s` (`ClassWalks.lean`), each moved after one round by a generator of these multiples.
Each lift is then one Hamilton cycle of the layer, and `s` takes it to itself.

* `isHamiltonianCycleSubgraph_lift`: such a lift is a Hamilton cycle.
* **`isHamiltonDecomposableInto_of_three_walks`**: if the classes modulo `s` are an odd number,
  3 or more, and `s` has order 5 or more, the two layers split into four Hamilton cycles.

The first walk gives the path that `FillingStep.lean` asks for
(`isHamiltonDecomposableInto_of_path`): all its places of one round but the last, which `s` takes
to another path of the same cycle. The second walk gives an edge from the class left out, and the
third one an edge between two classes of the same colour, which exists because it goes round an odd
number of classes.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers ClassWalks

universe u

variable {T : Type u} [AddCommGroup T] {s : T}

/-- **The lift of a closed walk modulo `s` is a Hamilton cycle**, if the walk is moved after one
round by a generator of the multiples of `s`. -/
theorem isHamiltonianCycleSubgraph_lift [Finite T] {G : SimpleGraph T} {n : ℕ} {q : ℤ → T} {t : T}
    {c : ℤ} (W : Walk (AddSubgroup.zmultiples s) n q t) (hn : 3 ≤ n) (ht : t = c • s)
    (co : Int.gcd c (addOrderOf s) = 1) (le : lift (AddSubgroup.zmultiples s) q ≤ G) :
    PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (lift (AddSubgroup.zmultiples s) q) := by
  have order : ∀ y : ℤ, y • s = 0 ↔ ((addOrderOf s : ℕ) : ℤ) ∣ y := fun y =>
    addOrderOf_dvd_iff_zsmul_eq_zero.symm
  have Tr : LiftedTours.Tour s (addOrderOf s) n q c :=
    LiftedTours.tour_of_classes order (fun i => by rw [W.shift, ht]) W.surj fun i j h => W.inj h
  rw [Tr.lift_eq hn] at le ⊢
  exact PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
    ⟨inferInstance, ⟨0⟩, ⟨fun x y h => le h, fun x => LiftedTours.encard_graph Tr hn x⟩,
      LiftedTours.connected_graph Tr hn co⟩

/-- Round an odd number of places with two colours, two places next to each other have the same
colour. -/
theorem exists_same_colour {g : ℕ → Bool} {n : ℕ} (odd : Odd n) (h : g n = g 0) :
    ∃ i, g i = g (i + 1) := by
  by_contra no
  push Not at no
  have flip : ∀ j : ℕ, g j = (g 0 ^^ decide (j % 2 = 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := no j
      have h3 : g (j + 1) = !g j := by
        cases h4 : g (j + 1) <;> cases h5 : g j <;> simp_all
      rw [h3, ih]
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · have : (j + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (j + 1) % 2 = 0 := by omega
        simp [h, this]
  have h1 := flip n
  obtain ⟨m, hm⟩ := odd
  have h3 : n % 2 = 1 := by omega
  rw [h, h3] at h1
  cases h4 : g 0 <;> simp [h4] at h1

/-- **Two layers, three walks.** The edges of a layer are the lifts of three closed walks modulo
the step `s` between the layers, each moved after one round by a generator of the multiples of
`s`. The classes modulo `s` are an odd number, and `s` has order 5 or more. -/
theorem isHamiltonDecomposableInto_of_three_walks [Fintype T] [DecidableEq T] {n : ℕ}
    {q : Fin 3 → ℤ → T} {t : Fin 3 → T} {c : Fin 3 → ℤ}
    (W : ∀ r, Walk (AddSubgroup.zmultiples s) n (q r) (t r)) (n3 : 3 ≤ n) (odd : Odd n)
    (ht : ∀ r, t r = c r • s) (co : ∀ r, Int.gcd (c r) (addOrderOf s) = 1)
    (hd : ∀ r r', r ≠ r' → Disjoint (lift (AddSubgroup.zmultiples s) (q r))
      (lift (AddSubgroup.zmultiples s) (q r')))
    (five : 5 ≤ addOrderOf s) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, lift (AddSubgroup.zmultiples s) (q r)) 2 ⊔ steep (Equiv.addRight s) 2) 4 := by
  classical
  have hs : s ≠ 0 := by
    rintro rfl
    simp at five
  have sK : s ∈ AddSubgroup.zmultiples s := AddSubgroup.mem_zmultiples s
  have hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (⨆ r, lift (AddSubgroup.zmultiples s) (q r)) (lift (AddSubgroup.zmultiples s) (q r)) :=
    fun r => isHamiltonianCycleSubgraph_lift (W r) n3 (ht r) (co r)
      (le_iSup (fun r => lift (AddSubgroup.zmultiples s) (q r)) r)
  obtain ⟨l, -, cls⟩ := exists_labels s
  -- two places have the same label if they differ by a multiple of `s`
  have mem : ∀ {x x'}, l x = l x' ↔ x' - x ∈ AddSubgroup.zmultiples s := fun {x x'} => by
    rw [cls, ← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff]
    refine exists_congr fun j => ?_
    rw [eq_sub_iff_add_eq', eq_comm]
  have lk : ∀ {x k}, k ∈ AddSubgroup.zmultiples s → l (x + k) = l x := fun {x k} hk =>
    (mem.2 (by rwa [add_sub_cancel_left])).symm
  obtain ⟨z, rfl⟩ : ∃ z, n = z + 2 := ⟨n - 2, by omega⟩
  have adj : ∀ r (i : ℤ) {k}, k ∈ AddSubgroup.zmultiples s →
      (lift (AddSubgroup.zmultiples s) (q r)).Adj (q r i + k) (q r (i + 1) + k) :=
    fun r i k hk => ((W r).lift_adj n3 hk).2 (Or.inl rfl)
  have linj : ∀ r {i j : ℤ}, l (q r i) = l (q r j) → ((z + 2 : ℕ) : ℤ) ∣ j - i := fun r {i j} h =>
    (W r).inj (mem.1 h)
  have small : ∀ {i j : ℕ}, i < z + 2 → j < z + 2 → ((z + 2 : ℕ) : ℤ) ∣ (j : ℤ) - i → i = j := by
    intro i j hi hj h
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  let f : ℕ → T := fun i => q 0 i
  have finj : ∀ i j, i ≤ z → j ≤ z → l (f i) = l (f j) → i = j := fun i j hi hj h =>
    small (by omega) (by omega) (linj 0 h)
  -- the class left out, and an edge of the second cycle from it
  obtain ⟨i₁, k₁, hk₁, e₁⟩ := (W 1).exists_place (q 0 ((z + 1 : ℕ) : ℤ))
  obtain ⟨e, he, hq⟩ : ∃ e ∈ AddSubgroup.zmultiples s, ∀ i ≤ z, q 1 (i₁ + 1) + k₁ + e ≠ f i := by
    by_cases h : ∃ i ≤ z, q 1 (i₁ + 1) + k₁ = f i
    · obtain ⟨i, hi, h⟩ := h
      refine ⟨s, sK, fun i' hi' h' => ?_⟩
      have h1 : l (f i') = l (f i) := by rw [← h', ← h, lk sK]
      obtain rfl := finj i' i hi' hi h1
      rw [h] at h'
      exact hs (add_eq_left.1 h')
    · exact ⟨0, zero_mem _, fun i hi h' => h ⟨i, hi, by rwa [add_zero] at h'⟩⟩
  have hke := add_mem hk₁ he
  obtain ⟨p, hp⟩ : ∃ p, p = q 1 i₁ + (k₁ + e) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = q 1 (i₁ + 1) + (k₁ + e) := ⟨_, rfl⟩
  have lp : l p = l (q 0 ((z + 1 : ℕ) : ℤ)) := by
    rw [hp, e₁, lk hke, lk hk₁]
  have pp' : l p ≠ l p' := fun h => by
    rw [hp, hp', lk hke, lk hke] at h
    have h1 := linj 1 h
    rw [add_sub_cancel_left] at h1
    have := Int.le_of_dvd one_pos h1
    omega
  have hpf : ∀ i ≤ z, l p ≠ l (f i) := fun i hi h => by
    rw [lp] at h
    have := small (by omega) (by omega) (linj 0 h)
    omega
  have hq' : ∀ i ≤ z, p' ≠ f i := fun i hi => by
    rw [hp', ← add_assoc]
    exact hq i hi
  have cover : ∀ x, l x = l p ∨ ∃ i ≤ z, l x = l (f i) := fun x => by
    obtain ⟨i, hi⟩ := (W 0).surj x
    have d0 : (0 : ℤ) < ((z + 2 : ℕ) : ℤ) := by omega
    have h0 := Int.emod_nonneg i d0.ne'
    have h1 := Int.emod_lt_of_pos i d0
    have h2 : l x = l (q 0 (i % ((z + 2 : ℕ) : ℤ))) := by
      refine (mem.2 ?_).symm
      have := add_mem hi ((W 0).sub_emod_mem i)
      rwa [sub_add_sub_cancel] at this
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hj] at h1 h2
    rcases Nat.lt_or_ge j (z + 1) with h3 | h3
    · exact Or.inr ⟨j, by omega, h2⟩
    · obtain rfl : j = z + 1 := by omega
      exact Or.inl (h2.trans lp.symm)
  -- two colours
  let o : T → Prop := fun x => ∃ i ≤ z, i % 2 = 1 ∧ l x = l (f i)
  let κ : T → Bool := fun x => if l x = l p then !decide (o p') else decide (o x)
  have κK : ∀ x {k}, k ∈ AddSubgroup.zmultiples s → κ (x + k) = κ x := fun x k hk => by
    simp only [κ, o, lk hk]
  have κf : ∀ i ≤ z, κ (f i) = decide (i % 2 = 1) := fun i hi => by
    simp only [κ, o, (hpf i hi).symm, ↓reduceIte]
    refine decide_eq_decide.2 ⟨?_, fun h => ⟨i, hi, h, rfl⟩⟩
    rintro ⟨j, hj, h1, h2⟩
    rwa [finj i j hi hj h2]
  have κp : κ p ≠ κ p' := by
    simp only [κ, pp'.symm, ↓reduceIte]
    cases decide (o p') <;> simp
  -- an edge of the third cycle between two classes of one colour
  obtain ⟨i₂, h₂⟩ : ∃ i : ℕ, κ (q 2 i) = κ (q 2 ((i : ℤ) + 1)) := by
    have h2 := (W 2).shift 0
    rw [zero_add] at h2
    obtain ⟨i, hi⟩ := exists_same_colour (g := fun i : ℕ => κ (q 2 i)) odd
      (by rw [h2, κK _ (W 2).mem, Nat.cast_zero])
    exact ⟨i, by simpa only [Nat.cast_succ] using hi⟩
  -- moved away from the path and from the edge of the second cycle
  let F : Finset T := (Finset.range (z + 1)).image f ∪ {p, p'}
  have two : ∀ x, (F.filter fun y => l y = l x).card ≤ 2 := fun x => by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_)
    · refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      rw [Finset.mem_range] at hi hj
      rw [finj i j (by omega) (by omega) (ha'.trans hb'.symm)]
    · refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd (ha'.trans hb'.symm) pp'
      · exact absurd (hb'.trans ha'.symm) pp'
      · rfl
  have bad : ∀ x, ((Finset.range 5).filter fun j : ℕ => x + j • s ∈ F).card ≤ 2 := fun x => by
    refine (Finset.card_le_card_of_injOn (fun j : ℕ => x + j • s) (fun j hj => ?_)
      fun j hj j' hj' h => ?_).trans (two x)
    · obtain ⟨-, h⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h, lk (nsmul_mem sK j)⟩)
    · have hj := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).1
      exact nsmul_injOn_Iio_addOrderOf (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega))
        (add_left_cancel h)
  obtain ⟨j, hju, hjw⟩ : ∃ j : ℕ, q 2 i₂ + j • s ∉ F ∧ q 2 ((i₂ : ℤ) + 1) + j • s ∉ F := by
    by_contra no
    push Not at no
    have sub : Finset.range 5 ⊆
        ((Finset.range 5).filter fun j : ℕ => q 2 i₂ + j • s ∈ F) ∪
          (Finset.range 5).filter fun j : ℕ => q 2 ((i₂ : ℤ) + 1) + j • s ∈ F := fun j hj => by
      by_cases h : q 2 i₂ + j • s ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, no j h⟩)
    have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h2 := bad (q 2 i₂)
    have h3 := bad (q 2 ((i₂ : ℤ) + 1))
    rw [Finset.card_range] at h1
    omega
  have off : ∀ {x}, x ∉ F → (∀ i ≤ z, x ≠ f i) ∧ x ≠ p ∧ x ≠ p' := fun {x} hx => by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, not_or, not_exists, not_and] at hx
    exact ⟨fun i hi h => hx.1 i (by omega) h.symm, hx.2.1, hx.2.2⟩
  have js := nsmul_mem sK j
  obtain ⟨zodd⟩ : z % 2 = 1 ∧ True := ⟨by obtain ⟨m, hm⟩ := odd; omega, trivial⟩
  refine isHamiltonDecomposableInto_of_path (k := 0) (z := z) (f := f) (l := l) (p := p) (q := p')
    hC hd hs cls (by omega) (Or.inl rfl) (fun i hi => ?_) (fun i hi => ?_) finj hpf cover pp'
    (Or.inl zodd) (Or.inr ⟨⟨0, rfl⟩, ?_, hq', κ, fun x => κK x sK, fun i hi => ?_, κp,
      q 2 i₂ + j • s, q 2 ((i₂ : ℤ) + 1) + j • s, adj 2 i₂ js, ?_, ?_, (off hju).2.1, (off hju).2.2,
      (off hjw).2.1, (off hjw).2.2⟩)
  · have := adj 0 i (zero_mem _)
    simpa [f] using this
  · have := adj 0 i sK
    simpa [f] using this
  · rw [hp, hp']
    exact adj 1 i₁ hke
  · rw [κf i (by omega), κf (i + 1) (by omega)]
    intro h
    have := decide_eq_decide.1 h
    omega
  · rw [κK _ js, κK _ js]
    exact h₂
  · exact fun i hi => ⟨(off hju).1 i hi, (off hjw).1 i hi⟩

end LayerStages
