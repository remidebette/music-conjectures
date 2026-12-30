module

public import MusicConjectures.Paths.BundleMatching

/-!
# Six edges with twelve ends, on 13 classes or more

`f` and `g` go round the same classes, as two Hamilton cycles without a common edge.

* **`exists_spread`**: on 13 classes or more, three edges of `f` and three of `g` have twelve
  different ends.
* `exists_spread_of_many`: the same on 24 classes or more, where `f` and `g` may have common edges.

Every second edge of a cycle (`Round.exists_mates`) puts the classes in pairs, but for one class if
their number is odd. `mate` goes from a class to the other one of its pair. Going along the pairs of
`f` and of `g` in turn (`exists_chain`), three pairs of `f` meet few pairs of `g`, and three pairs
of `g` are left. If the number of classes is odd, the way starts at the class that `g` leaves out.
It must not stop at the class that `f` leaves out, and at most 7 starts are bad.
-/

@[expose] public section

namespace LiftedTours

variable {Q : Type*} [DecidableEq Q] {f g : Equiv.Perm Q} {A : Finset Q}

/-- The other end of the edge of `A` along `g` at `q`, or `q` itself if there is none. -/
def mate (g : Equiv.Perm Q) (A : Finset Q) (q : Q) : Q :=
  if q ∈ A then g q else if g.symm q ∈ A then g.symm q else q

theorem mate_of_mem {q : Q} (h : q ∈ A) : mate g A q = g q := by simp [mate, h]

theorem mate_apply (dis : Disjoint A (A.image g)) {q : Q} (h : q ∈ A) : mate g A (g q) = q := by
  have : g q ∉ A := fun h' => Finset.disjoint_left.1 dis h' (Finset.mem_image_of_mem _ h)
  simp [mate, h, this]

theorem mate_of_notMem {q : Q} (h : q ∉ ends g A) : mate g A q = q := by
  have h1 : q ∉ A := fun h' => h (mem_ends.2 (Or.inl h'))
  have h2 : g.symm q ∉ A := fun h' => h (mem_ends.2 (Or.inr ⟨_, h', by simp⟩))
  simp [mate, h1, h2]

theorem mate_mate (dis : Disjoint A (A.image g)) (q : Q) : mate g A (mate g A q) = q := by
  by_cases h : q ∈ ends g A
  · rcases mem_ends.1 h with h' | ⟨e, h', rfl⟩
    · rw [mate_of_mem h', mate_apply dis h']
    · rw [mate_apply dis h', mate_of_mem h']
  · rw [mate_of_notMem h, mate_of_notMem h]

theorem mate_cases (dis : Disjoint A (A.image g)) (q : Q) :
    q ∉ ends g A ∧ mate g A q = q ∨ mate g A q = g q ∨ g (mate g A q) = q := by
  by_cases h : q ∈ ends g A
  · rcases mem_ends.1 h with h' | ⟨e, h', rfl⟩
    · exact Or.inr (Or.inl (mate_of_mem h'))
    · exact Or.inr (Or.inr (by rw [mate_apply dis h']))
  · exact Or.inl ⟨h, mate_of_notMem h⟩

/-- In a set closed under `mate`, half of the classes begin an edge. -/
theorem exists_edges (dis : Disjoint A (A.image g)) {R : Finset Q} (sub : R ⊆ ends g A)
    (closed : ∀ q ∈ R, mate g A q ∈ R) {k : ℕ} (hk : 2 * k ≤ R.card) :
    ∃ E : Finset Q, E.card = k ∧ Disjoint E (E.image g) ∧ ends g E ⊆ R := by
  have h1 : R ⊆ ends g (A ∩ R) := fun q hq => by
    rcases mem_ends.1 (sub hq) with h | ⟨e, h, rfl⟩
    · exact mem_ends.2 (Or.inl (Finset.mem_inter.2 ⟨h, hq⟩))
    · have := closed _ hq
      rw [mate_apply dis h] at this
      exact mem_ends.2 (Or.inr ⟨e, Finset.mem_inter.2 ⟨h, this⟩, rfl⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := Finset.card_image_le (s := A ∩ R) (f := g)
  obtain ⟨E, hE, card⟩ := Finset.exists_subset_card_eq (show k ≤ (A ∩ R).card by omega)
  have hA := hE.trans Finset.inter_subset_left
  refine ⟨E, card, dis.mono hA (Finset.image_subset_image hA), fun q hq => ?_⟩
  rcases mem_ends.1 hq with h | ⟨e, h, rfl⟩
  · exact (Finset.mem_inter.1 (hE h)).2
  · rw [← mate_of_mem (g := g) (hA h)]
    exact closed _ (Finset.mem_inter.1 (hE h)).2

/-- Every second edge of a cycle: all classes are ends, but one, `w`, if their number is odd. -/
theorem Round.exists_mates [Fintype Q] (hg : Round g) (w : Q) :
    ∃ A : Finset Q, Disjoint A (A.image g) ∧
      ∀ q, q ∉ ends g A ↔ Odd (Fintype.card Q) ∧ q = w := by
  classical
  obtain ⟨idx, N⟩ := hg.exists_numbered w
  set n := Fintype.card Q
  let A : Finset Q := Finset.univ.filter fun q => (idx q + n) % 2 = 0 ∧ idx q + 1 < n
  have hA : ∀ q, q ∈ A ↔ (idx q + n) % 2 = 0 ∧ idx q + 1 < n := fun q => by simp [A]
  have val : ∀ q, idx (g q) = idx q + 1 ∨ idx q + 1 = n ∧ g q = w := fun q => by
    have := N.lt q
    rcases Nat.lt_or_ge (idx q + 1) n with h | h
    · exact Or.inl (N.succ q h)
    · exact Or.inr ⟨by omega, N.last q (by omega)⟩
  refine ⟨A, Finset.disjoint_left.2 fun q h1 h2 => ?_, fun q => ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h2
    rw [hA] at h1 he
    rcases val e with h | h <;> omega
  · have h0 := N.zero
    have hlt := N.lt q
    have hp := val (g.symm q)
    have hl := N.lt (g.symm q)
    rw [Equiv.apply_symm_apply] at hp
    have e1 : q ∈ ends g A ↔ q ∈ A ∨ g.symm q ∈ A := by
      rw [mem_ends]
      refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, h, by simp⟩⟩
      rintro ⟨e, he, rfl⟩
      simpa using he
    have e2 : q = w ↔ idx q = 0 := ⟨fun h => h ▸ h0, fun h => N.inj (h.trans h0.symm)⟩
    rw [e1, hA, hA, e2, Nat.odd_iff]
    rcases hp with h | ⟨h, h'⟩
    · omega
    · have := e2.1 h'
      omega

/-- What is left of two pairings: six edges with twelve ends. -/
theorem spread_of_closed [Fintype Q] {A₁ A₂ V : Finset Q} (d1 : Disjoint A₁ (A₁.image f))
    (d2 : Disjoint A₂ (A₂.image g)) (sub : V ⊆ ends f A₁) (closed : ∀ q ∈ V, mate f A₁ q ∈ V)
    (six : 6 ≤ V.card)
    (few : ((V ∪ V.image (mate g A₂)) ∪ (ends g A₂)ᶜ).card + 6 ≤ Fintype.card Q) :
    ∃ E₁ E₂ : Finset Q, E₁.card = 3 ∧ E₂.card = 3 ∧ Spread f g E₁ E₂ := by
  obtain ⟨E₁, c1, e1, s1⟩ := exists_edges (k := 3) d1 sub closed (by omega)
  obtain ⟨E₂, c2, e2, s2⟩ := exists_edges (k := 3) d2
    (R := ((V ∪ V.image (mate g A₂)) ∪ (ends g A₂)ᶜ)ᶜ) (fun q hq => by
      simp only [Finset.mem_compl, Finset.mem_union, not_or, not_not] at hq; exact hq.2)
    (fun q hq => by
      have mm := mate_mate d2
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, not_or, not_not,
        not_exists, not_and] at hq ⊢
      refine ⟨⟨fun h => hq.1.2 _ h (mm q), fun x hx h => hq.1.1 ?_⟩, ?_⟩
      · rw [← mm q, ← h, mm]; exact hx
      · by_contra h
        have := mate_of_notMem h
        rw [mm] at this
        exact h (this ▸ hq.2))
    (by rw [Finset.card_compl]; omega)
  refine ⟨E₁, E₂, c1, c2, e1, e2, Finset.disjoint_left.2 fun q h1 h2 => ?_⟩
  exact Finset.mem_compl.1 (s2 h2)
    (Finset.mem_union_left _ (Finset.mem_union_left _ (s1 h1)))

/-- Three pairs of `φ` in a row, joined by two of `γ`. -/
theorem exists_chain {φ γ : Q → Q} (hφ : ∀ q, φ (φ q) = q) (hγ : ∀ q, γ (γ q) = q)
    (ne : ∀ q, φ q ≠ q → φ q ≠ γ q) {p : Q} (n1 : φ p ≠ p) (n2 : γ (φ p) ≠ φ p)
    (n3 : φ (γ (φ p)) ≠ γ (φ p)) (n4 : γ (φ (γ (φ p))) ≠ φ (γ (φ p)))
    (n5 : φ (γ (φ (γ (φ p)))) ≠ γ (φ (γ (φ p)))) (n6 : γ (φ (γ (φ p))) ≠ p) :
    ∃ V : Finset Q, ∃ e, V.card = 6 ∧ (∀ q ∈ V, φ q ∈ V ∧ φ q ≠ q) ∧ p ∈ V ∧
      ∀ q ∈ V, γ q ∈ insert (γ p) (insert e V) := by
  obtain ⟨c, hc⟩ : ∃ c, φ p = c := ⟨_, rfl⟩
  rw [hc] at n1 n2 n3 n4 n5 n6
  obtain ⟨b, hb⟩ : ∃ b, γ c = b := ⟨_, rfl⟩
  rw [hb] at n2 n3 n4 n5 n6
  obtain ⟨a, ha⟩ : ∃ a, φ b = a := ⟨_, rfl⟩
  rw [ha] at n3 n4 n5 n6
  obtain ⟨d, hd⟩ : ∃ d, γ a = d := ⟨_, rfl⟩
  rw [hd] at n4 n5 n6
  obtain ⟨e, he⟩ : ∃ e, φ d = e := ⟨_, rfl⟩
  rw [he] at n5
  have hc' : φ c = p := by rw [← hc, hφ]
  have hb' : γ b = c := by rw [← hb, hγ]
  have ha' : φ a = b := by rw [← ha, hφ]
  have hd' : γ d = a := by rw [← hd, hγ]
  have he' : φ e = d := by rw [← he, hφ]
  have bp : b ≠ p := fun h => ne c (by rw [hc']; exact n1.symm) (by rw [hc', hb, h])
  have ap : a ≠ p := fun h => n2 (by rw [← ha', h, hc])
  have ac : a ≠ c := fun h => bp (by rw [← ha', h, hc'])
  have dc : d ≠ c := fun h => n3 (by rw [← hd', h, hb])
  have db : d ≠ b := fun h => ne a (by rw [ha']; exact n3.symm) (by rw [ha', hd, h])
  have ep : e ≠ p := fun h => dc (by rw [← he', h, hc])
  have ec : e ≠ c := fun h => n6 (by rw [← he', h, hc'])
  have eb : e ≠ b := fun h => n4 (by rw [← he', h, ha])
  have ea : e ≠ a := fun h => db (by rw [← he', h, ha'])
  refine ⟨{p, c, b, a, d, e}, γ e, ?_, ?_, by simp, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exacts [n5.symm, ⟨n4.symm, ea.symm⟩, ⟨n3.symm, db.symm, eb.symm⟩,
      ⟨n2.symm, ac.symm, dc.symm, ec.symm⟩, ⟨n1.symm, bp.symm, ap.symm, n6.symm, ep.symm⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [by simp [hc, n1], by simp [hc', n1.symm], by simp [ha, n3], by simp [ha', n3.symm],
      by simp [he, n5], by simp [he', n5.symm]]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [by simp, by simp [hb], by simp [hb'], by simp [hd], by simp [hd'], by simp]

/-- **Six edges with twelve ends**, three on each of two cycles without a common edge, on 13
classes or more. -/
theorem exists_spread [Fintype Q] (hf : Round f) (hg : Round g) (nc : NoCommon f g)
    (hn : 13 ≤ Fintype.card Q) :
    ∃ E₁ E₂ : Finset Q, E₁.card = 3 ∧ E₂.card = 3 ∧ Spread f g E₁ E₂ := by
  have sf := fun q => (hf.simple (by omega) q).1
  have sg := fun q => (hg.simple (by omega) q).1
  have mov : ∀ {k : Equiv.Perm Q} {A : Finset Q}, Disjoint A (A.image k) → (∀ q, k q ≠ q) →
      ∀ q, q ∈ ends k A ↔ mate k A q ≠ q := by
    intro k A dA hk q
    refine ⟨fun h e => ?_, fun h => by_contra fun h' => h (mate_of_notMem h')⟩
    rcases mate_cases dA q with h1 | h1 | h1
    · exact h1.1 h
    · exact hk q (by rw [← h1, e])
    · rw [e] at h1; exact hk q h1
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u⟩ := this
  obtain ⟨A₁, d1, m1⟩ := hf.exists_mates u
  have hφ := mate_mate d1
  have v1 := mov d1 sf
  have ne : ∀ {A₂ : Finset Q}, Disjoint A₂ (A₂.image g) →
      ∀ q, mate f A₁ q ≠ q → mate f A₁ q ≠ mate g A₂ q := by
    intro A₂ d2 q h e
    have a1 := nc q
    have a2 := nc (mate f A₁ q)
    rcases mate_cases d1 q with h1 | h1 | h1
    · exact h h1.2
    all_goals rcases mate_cases d2 q with h2 | h2 | h2
    · exact h (e.trans h2.2)
    · exact a1.1 (h1.symm.trans (e.trans h2))
    · rw [← e] at h2; exact a2.2 (by rw [h2, ← h1])
    · exact h (e.trans h2.2)
    · rw [← e] at h2; exact a1.2 (by rw [← h2, h1])
    · rw [← e] at h2; exact a2.1 (h1.trans h2.symm)
  rcases Nat.even_or_odd (Fintype.card Q) with ev | od
  · -- an even number of classes: the two pairings leave no class out
    have no : ¬ Odd (Fintype.card Q) := Nat.not_odd_iff_even.2 ev
    obtain ⟨A₂, d2, m2⟩ := hg.exists_mates u
    have hγ := mate_mate d2
    have v2 := mov d2 sg
    have e1 : ∀ q, q ∈ ends f A₁ := fun q => by_contra fun h => no ((m1 q).1 h).1
    have e2 : ∀ q, q ∈ ends g A₂ := fun q => by_contra fun h => no ((m2 q).1 h).1
    have n14 : 14 ≤ Fintype.card Q := by rw [Nat.even_iff] at ev; omega
    have e3 : (ends g A₂)ᶜ = ∅ := by ext q; simp [e2 q]
    have w1 := fun q => (v1 q).1 (e1 q)
    have w2 := fun q => (v2 q).1 (e2 q)
    set φ := mate f A₁ with eφ
    set γ := mate g A₂ with eγ
    by_cases h : γ (φ (γ (φ u))) = u
    · -- a circle of four classes, and any other edge
      let V : Finset Q := {u, φ u, γ (φ u), φ (γ (φ u))}
      have cV : V.card ≤ 4 := Finset.card_le_four
      have cl1 : ∀ q ∈ V, φ q ∈ V := by simp [V, hφ]
      have cl2 : ∀ q ∈ V, γ q ∈ V := by
        have : γ u = φ (γ (φ u)) := by rw [← hγ (φ (γ (φ u))), h]
        simp [V, hγ, h, this]
      have cV' : V.card = 4 := by
        have bp : γ (φ u) ≠ u := fun h' => ne d2 (φ u) (w1 _) (by rw [hφ]; exact h'.symm)
        have ac : φ (γ (φ u)) ≠ φ u := fun h' => bp (by rw [← hφ (γ (φ u)), h', hφ])
        have ap : φ (γ (φ u)) ≠ u := fun h' => w2 (φ u) (by rw [← hφ (γ (φ u)), h'])
        simp only [V]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exacts [(w1 _).symm, ⟨(w2 _).symm, ac.symm⟩, ⟨(w1 _).symm, bp.symm, ap.symm⟩]
      obtain ⟨q, hq⟩ : ∃ q, q ∉ V := by
        by_contra H
        push Not at H
        have := Finset.eq_univ_iff_forall.2 H
        rw [this, Finset.card_univ] at cV
        omega
      have hq' : φ q ∉ V := fun h => hq (by simpa [hφ] using cl1 _ h)
      refine spread_of_closed d1 d2 (V := insert q (insert (φ q) V)) (fun q _ => e1 q) ?_ ?_ ?_
      · rw [← eφ]
        intro x hx
        simp only [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hx
        exacts [Or.inr (Or.inl rfl), Or.inl (hφ _), Or.inr (Or.inr (cl1 _ hx))]
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hq', cV']
        simp only [Finset.mem_insert, not_or]
        exact ⟨(w1 q).symm, hq⟩
      · rw [e3, Finset.union_empty, ← eγ]
        have : insert q (insert (φ q) V) ∪ (insert q (insert (φ q) V)).image γ ⊆
            {q, φ q, γ q, γ (φ q)} ∪ V := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image,
            Finset.mem_singleton] at hx ⊢
          rcases hx with (rfl | rfl | hx) | ⟨y, rfl | rfl | hy, rfl⟩
          exacts [by simp, by simp, Or.inr hx, by simp, by simp, Or.inr (cl2 _ hy)]
        have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have := Finset.card_le_four (a := q) (b := φ q) (c := γ q) (d := γ (φ q))
        omega
    · obtain ⟨V, e, card, cl, hu, hV⟩ := exists_chain hφ hγ (ne d2) (w1 u) (w2 _) (w1 _) (w2 _)
        (w1 _) h
      refine spread_of_closed d1 d2 (V := V) (fun q _ => e1 q) (fun q hq => (cl q hq).1)
        (by omega) ?_
      rw [e3, Finset.union_empty, ← eγ]
      have : V ∪ V.image γ ⊆ insert (γ u) (insert e V) := Finset.union_subset
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
        (Finset.image_subset_iff.2 hV)
      have := Finset.card_le_card this
      have := Finset.card_insert_le (γ u) (insert e V)
      have := Finset.card_insert_le e V
      omega
  · -- an odd number: `φ` leaves `u` out, and `γ` another class, chosen now
    set φ := mate f A₁ with eφ
    have fu : ∀ q, φ q = q ↔ q = u := fun q => by
      have := v1 q
      have := m1 q
      tauto
    let S : Finset Q := {u, φ (g u), φ (g.symm u)} ∪ {φ (g (φ (g u))), φ (g.symm (φ (g u))),
      φ (g (φ (g.symm u))), φ (g.symm (φ (g.symm u)))}
    have cS : S.card ≤ 7 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_le_three Finset.card_le_four)
    obtain ⟨p, hp⟩ : ∃ p, p ∉ S := by
      by_contra H
      push Not at H
      have := Finset.eq_univ_iff_forall.2 H
      rw [this, Finset.card_univ] at cS
      omega
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨⟨p0, p1, p2⟩, p3, p4, p5, p6⟩ := hp
    obtain ⟨A₂, d2, m2⟩ := hg.exists_mates p
    have hγ := mate_mate d2
    have v2 := mov d2 sg
    have cas := mate_cases d2
    set γ := mate g A₂ with eγ
    have fp : ∀ q, γ q = q ↔ q = p := fun q => by
      have := v2 q
      have := m2 q
      tauto
    have two : ∀ {q r}, γ q = r → q ≠ p → q = g r ∨ q = g.symm r := by
      rintro q r rfl hq
      rcases cas q with h | h | h
      · exact absurd ((fp q).1 h.2) hq
      · exact Or.inr (by rw [h, Equiv.symm_apply_apply])
      · exact Or.inl h.symm
    have n1 : φ p ≠ p := fun h => p0 ((fu p).1 h)
    have n2 : γ (φ p) ≠ φ p := fun h => n1 ((fp _).1 h)
    have b1 : γ (φ p) ≠ u := fun h => by
      rcases two h n1 with h | h
      · exact p1 (by rw [← h, hφ])
      · exact p2 (by rw [← h, hφ])
    have n3 : φ (γ (φ p)) ≠ γ (φ p) := fun h => b1 ((fu _).1 h)
    have ap : φ (γ (φ p)) ≠ p := fun h => n2 (by rw [← hφ (γ (φ p)), h])
    have n4 : γ (φ (γ (φ p))) ≠ φ (γ (φ p)) := fun h => ap ((fp _).1 h)
    have b2 : γ (φ (γ (φ p))) ≠ u := fun h => by
      have h1 := two h ap
      have h2 := two (r := γ (φ p)) rfl n1
      have h3 := hφ (γ (φ p))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h3 <;> rw [← h3] at h2
      · exact p3 (by rw [← h2, hφ])
      · exact p4 (by rw [← h2, hφ])
      · exact p5 (by rw [← h2, hφ])
      · exact p6 (by rw [← h2, hφ])
    have n5 : φ (γ (φ (γ (φ p)))) ≠ γ (φ (γ (φ p))) := fun h => b2 ((fu _).1 h)
    have n6 : γ (φ (γ (φ p))) ≠ p := fun h => ap (by
      rw [← hγ (φ (γ (φ p))), h]; exact (fp p).2 rfl)
    obtain ⟨V, e, card, cl, hu, hV⟩ := exists_chain hφ hγ (ne d2) n1 n2 n3 n4 n5 n6
    refine spread_of_closed d1 d2 (V := V) (fun q hq => (v1 q).2 (cl q hq).2)
      (fun q hq => (cl q hq).1) (by omega) ?_
    rw [← eγ]
    have : V ∪ V.image γ ∪ (ends g A₂)ᶜ ⊆ insert e V := by
      have pp : γ p = p := (fp p).2 rfl
      rw [pp, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hu)] at hV
      refine Finset.union_subset (Finset.union_subset (Finset.subset_insert _ _)
        (Finset.image_subset_iff.2 hV)) fun q hq => ?_
      rw [((m2 q).1 (Finset.mem_compl.1 hq)).2]
      exact Finset.mem_insert_of_mem hu
    have := Finset.card_le_card this
    have := Finset.card_insert_le e V
    omega

/-- Edges of a cycle, `k` of them, with different ends away from a small set. -/
theorem exists_apart_edges [Fintype Q]
    (fix : ∀ q, f q ≠ q) (X : Finset Q) : ∀ k : ℕ, 2 * X.card + 4 * k ≤ Fintype.card Q →
      ∃ E : Finset Q, E.card = k ∧ Disjoint E (E.image f) ∧ Disjoint (ends f E) X
  | 0, _ => ⟨∅, rfl, by simp, by simp [ends]⟩
  | k + 1, h => by
    obtain ⟨E, cE, dE, dX⟩ := exists_apart_edges fix X k (by omega)
    set W := X ∪ ends f E
    have cW : W.card ≤ X.card + 2 * k := by
      have h1 := Finset.card_union_le X (ends f E)
      have h2 := Finset.card_union_le E (E.image f)
      have h3 := Finset.card_image_le (s := E) (f := f)
      change W.card ≤ _ at h1
      change (ends f E).card ≤ _ at h2
      omega
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := W ∪ W.image f.symm) (t := Finset.univ) (by
        have h1 := Finset.card_union_le W (W.image f.symm)
        have h2 := Finset.card_image_le (s := W) (f := f.symm)
        rw [Finset.card_univ]
        omega)
    have q1 : q ∉ W := fun h => hq (Finset.mem_union_left _ h)
    have q2 : f q ∉ W := fun h => hq (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨_, h, f.symm_apply_apply q⟩))
    simp only [W, Finset.mem_union, mem_ends, not_or, not_exists, not_and] at q1 q2
    refine ⟨insert q E, by rw [Finset.card_insert_of_notMem q1.2.1, cE], ?_, ?_⟩
    · rw [Finset.image_insert, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨fun h => ?_, q2.2.1, dE⟩
      rcases Finset.mem_insert.1 h with h | h
      · exact fix q h.symm
      · obtain ⟨e, he, h⟩ := Finset.mem_image.1 h
        exact q1.2.2 e he h
    · rw [Finset.disjoint_left] at dX ⊢
      intro v hv
      rcases mem_ends.1 hv with h | ⟨e, he, rfl⟩
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact q1.1
        · exact dX (mem_ends.2 (Or.inl h))
      · rcases Finset.mem_insert.1 he with rfl | h
        · exact q2.1
        · exact dX (mem_ends.2 (Or.inr ⟨e, h, rfl⟩))

/-- **Six edges with twelve ends**, three on each of two cycles on 24 classes or more. The cycles
may have common edges. -/
theorem exists_spread_of_many [Fintype Q]
    (hf : Round f) (hg : Round g) (hn : 24 ≤ Fintype.card Q) :
    ∃ E₁ E₂ : Finset Q, E₁.card = 3 ∧ E₂.card = 3 ∧ Spread f g E₁ E₂ := by
  obtain ⟨E₁, c1, d1, -⟩ := exists_apart_edges (fun q => (hf.simple (by omega) q).1) ∅ 3
    (by simp; omega)
  have c : (ends f E₁).card ≤ 6 := by
    have h2 := Finset.card_union_le E₁ (E₁.image f)
    have h3 := Finset.card_image_le (s := E₁) (f := f)
    change (ends f E₁).card ≤ _ at h2
    omega
  obtain ⟨E₂, c2, d2, h⟩ := exists_apart_edges (fun q => (hg.simple (by omega) q).1) (ends f E₁) 3
    (by omega)
  exact ⟨E₁, E₂, c1, c2, d1, d2, h.symm⟩

end LiftedTours
