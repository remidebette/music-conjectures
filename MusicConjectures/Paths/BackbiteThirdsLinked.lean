module

public import MusicConjectures.Paths.BackbiteThirds

/-!
# Steps 3 and 4: backbites link all rows

**From 44 notes on, backbites link all rows of the steps 3 and 4** (`backbiteLinked_thirds_of_le`).
From 25 notes on it is enough that the cases of the two books hold for the number of notes
(`linked_of_books`): `BackbiteThirdsAll` treats all numbers.

Backbites lead from any row to a full one, which has every rail (step of 3) but those across a seam
(`exists_full`).

* When 3 does not divide `n`, the rails make one ring, and a full row has at most two steps of 4
  (`joints_le_two`): two joints are never too many (`loopsLinked_two`).
* When 3 divides `n`, the rails make three rings. A full row leaves each of them open, and has two
  steps of 4 at the seam, always the same (`stepList_of_free`): it is the only one with this seam,
  up to its direction. Five backbites at most bring it to the one of the next seam
  (`exists_free_next`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph

/-! ### Steps of a row -/

section

variable {V : Type*} {l m : List V} {u v w x : V}

theorem con_iff_mem_stepList : Tree.Con u v l ↔ s(u, v) ∈ stepList l := by
  rw [mem_stepList_iff]
  constructor
  · rintro ⟨s, t, rfl | rfl⟩
    · exact .inl ⟨s, t, by simp⟩
    · exact .inr ⟨s, t, by simp⟩
  · rintro (⟨s, t, rfl⟩ | ⟨s, t, rfl⟩)
    · exact ⟨s, t, .inl (by simp)⟩
    · exact ⟨s, t, .inr (by simp)⟩

/-- A note of a row has at most two neighbours in it. -/
theorem con_three (hl : l.Nodup) (h₁ : Tree.Con v u l) (h₂ : Tree.Con v w l) (huw : u ≠ w)
    (h₃ : Tree.Con v x l) : x = u ∨ x = w := by
  have hv : v ∈ l := by obtain ⟨s, t, rfl | rfl⟩ := h₁ <;> simp
  obtain ⟨s, t, rfl⟩ := append_of_mem hv
  have a := Share.con_middle hl h₁
  have b := Share.con_middle hl h₂
  have c := Share.con_middle hl h₃
  grind

/-- A set of notes that contains the neighbours of its notes, in the row, contains the row. -/
theorem forall_mem_of_con {S : Set V} (h : ∀ u v, Tree.Con u v l → u ∈ S → v ∈ S) (hu : u ∈ l)
    (hS : u ∈ S) : ∀ v ∈ l, v ∈ S := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · obtain rfl := mem_singleton.mp hu
      simpa using hS
    have h' : ∀ u v, Tree.Con u v (b :: l) → u ∈ S → v ∈ S := fun u v hc =>
      h u v (Share.Con.append_left hc [a])
    have hab : Tree.Con a b (a :: b :: l) := ⟨[], l, .inl rfl⟩
    have hb : b ∈ S := by
      rcases mem_cons.mp hu with rfl | hu
      · exact h _ _ hab hS
      · exact ih h' hu hS b (by simp)
    intro v hv
    rcases mem_cons.mp hv with rfl | hv
    · exact h _ _ (Share.Con.symm hab) hb
    · exact ih h' (by simp) hb v hv

/-- A row is given by its steps, up to its direction. -/
theorem eq_or_eq_reverse_of_con (hl : l.Nodup) (hm : m.Nodup) (h : ∀ v, v ∈ l ↔ v ∈ m)
    (hc : ∀ u v, Tree.Con u v l → Tree.Con u v m) : l = m ∨ l = m.reverse := by
  induction m generalizing l with
  | nil => exact .inl (eq_nil_iff_forall_not_mem.mpr fun v hv => by simpa using (h v).mp hv)
  | cons a m ih =>
    -- when `a` comes first in `l`
    have key : ∀ l' : List V, (a :: l').Nodup → (∀ v, v ∈ a :: l' ↔ v ∈ a :: m) →
        (∀ u v, Tree.Con u v (a :: l') → Tree.Con u v (a :: m)) → a :: l' = a :: m := by
      intro l' hl h hc
      have ha := (nodup_cons.mp hl).1
      have ha' := (nodup_cons.mp hm).1
      have h' : ∀ v, v ∈ l' ↔ v ∈ m := fun v => by
        have := h v
        simp only [mem_cons] at this
        constructor <;> intro hv
        · exact (this.mp (.inr hv)).resolve_left fun e => ha (e ▸ hv)
        · exact (this.mpr (.inr hv)).resolve_left fun e => ha' (e ▸ hv)
      have hc' : ∀ u v, Tree.Con u v l' → Tree.Con u v m := fun u v hu => by
        have hul : u ∈ l' ∧ v ∈ l' := by obtain ⟨s, t, rfl | rfl⟩ := hu <;> simp
        rcases Share.con_append (l₁ := [a]) (hc u v (Share.Con.append_left hu [a])) with
          h1 | h1 | ⟨h1, -⟩ | ⟨h1, -⟩
        · obtain ⟨s, t, h1 | h1⟩ := h1 <;> have := congrArg length h1 <;> simp at this <;> omega
        · exact h1
        · exact absurd (by simpa using h1 : a = u) fun e => ha (e ▸ hul.1)
        · exact absurd (by simpa using h1 : a = v) fun e => ha (e ▸ hul.2)
      rcases ih (nodup_cons.mp hl).2 (nodup_cons.mp hm).2 h' hc' with rfl | rfl
      · rfl
      · -- both begin with the neighbour of `a`
        rcases m with _ | ⟨b, m⟩
        · rfl
        rcases hr : (b :: m).reverse with _ | ⟨c, t⟩
        · simp at hr
        have hac : Tree.Con a c (a :: b :: m) := hc a c (by rw [hr]; exact ⟨[], t, .inl rfl⟩)
        have hbc : b = c := by
          simpa using Share.con_middle (l₁ := []) hm hac
        subst hbc
        have h3 : (b :: m).getLast? = some b := by rw [← head?_reverse, hr]; rfl
        rcases eq_nil_or_concat m with rfl | ⟨m', d, rfl⟩
        · simpa using hr.symm
        · have : d = b := by
            rw [concat_eq_append, ← cons_append, getLast?_append] at h3
            simpa using h3
          subst this
          simp at hm
    have hal : a ∈ l := (h a).mpr (by simp)
    obtain ⟨s, t, rfl⟩ := append_of_mem hal
    rcases eq_nil_or_concat s with rfl | ⟨s, x, rfl⟩
    · exact .inl (key t hl h hc)
    rcases t with _ | ⟨y, t⟩
    · right
      have := key (s ++ [x]).reverse (by simpa using nodup_reverse.mpr hl)
        (fun v => by rw [← h v]; simp only [concat_eq_append, mem_cons, mem_reverse,
          mem_append, not_mem_nil, or_false]; tauto)
        fun u v hu => hc u v (by simpa using Share.Con.reverse hu)
      rw [← this]; simp
    · exfalso
      have h1 := Share.con_middle (l₁ := []) hm
        (hc a x (⟨s, y :: t, .inr (by simp)⟩ : Tree.Con a x _))
      have h2 := Share.con_middle (l₁ := []) hm
        (hc a y (⟨s ++ [x], t, .inl (by simp)⟩ : Tree.Con a y _))
      have h3 : x = y := by
        simp only [getLast?_nil, reduceCtorEq, false_or] at h1 h2
        exact Option.some.inj (h1.symm.trans h2)
      subst h3
      simp [nodup_append] at hl

theorem Linked.of_con {G : SimpleGraph V} (hl : IsHamPath G l) (hm : IsHamPath G m)
    (hc : ∀ u v, Tree.Con u v l → Tree.Con u v m) : Linked G l m := by
  rcases eq_or_eq_reverse_of_con hl.1 hm.1 (fun v => by simp [hl.2.1 v, hm.2.1 v]) hc with rfl | rfl
  · exact .refl
  · simpa using Linked.reverse (G := G) m.reverse

end

namespace Thirds

open Backbite.Tree Backbite.Share

variable {n : ℕ} {G D : SimpleGraph (ZMod n)} {f : ℤ → ZMod n} {l m : List (ZMod n)}

theorem ne_of_lt (h : Line n 3 4 G D f) {i j : ℤ} (h1 : i < j) (h2 : j < i + n) : f i ≠ f j :=
  fun e => by
    have := Int.eq_zero_of_abs_lt_dvd (h.eq.mp e) (by rw [abs_lt]; omega)
    omega

/-- Every note is an `f a`, with `a` from `1` to `n`. -/
theorem exists_eq (hn : 0 < n) (h : Line n 3 4 G D f) (v : ZMod n) :
    ∃ a : ℤ, 1 ≤ a ∧ a ≤ n ∧ f a = v := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, f b = v := by
    obtain ⟨s, hs | hs⟩ := h.seen
    · exact ⟨((v - s).val : ℤ), by rw [hs]; simp⟩
    · exact ⟨((s - v).val : ℤ), by rw [hs]; simp⟩
  have h1 := Int.emod_nonneg (b - 1) (by omega : (n : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (b - 1) (by omega : (0 : ℤ) < n)
  refine ⟨(b - 1) % n + 1, by omega, by omega, hb ▸ h.eq.mpr ?_⟩
  have := Int.emod_add_mul_ediv (b - 1) n
  exact ⟨-((b - 1) / n), by linear_combination this⟩

/-- The rails of a full row, as edges. -/
noncomputable def railSet (n : ℕ) (f : ℤ → ZMod n) : Finset (Sym2 (ZMod n)) :=
  open Classical in (Finset.Ioc (0 : ℤ) (n - 3)).image fun i => s(f i, f (i + 3))

theorem card_railSet (hn : 7 ≤ n) (h : Line n 3 4 G D f) : (railSet n f).card = n - 3 := by
  classical
  rw [railSet, Finset.card_image_of_injOn, Int.card_Ioc]
  · omega
  intro i hi j hj e
  simp only [Finset.coe_Ioc, Set.mem_Ioc] at hi hj
  rcases Sym2.eq_iff.mp e with ⟨e, -⟩ | ⟨e1, e2⟩
  · rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd e (ne_of_lt h h1 (by omega))
    · exact h1
    · exact absurd e.symm (ne_of_lt h h1 (by omega))
  · exfalso
    obtain ⟨a, ha⟩ := h.eq.mp e1
    obtain ⟨b, hb⟩ := h.eq.mp e2
    have : (n : ℤ) ∣ 6 := ⟨b - a, by linear_combination hb - ha⟩
    have := Int.le_of_dvd (by norm_num) this
    have h6 : (n : ℤ) ≠ 7 := by omega
    omega

theorem railSet_subset (hF : Free n 0 f l) {e : Sym2 (ZMod n)} (he : e ∈ railSet n f) :
    e ∈ stepList l := by
  classical
  simp only [railSet, Finset.mem_image, Finset.mem_Ioc] at he
  obtain ⟨i, hi, rfl⟩ := he
  exact con_iff_mem_stepList.mp (hF i (by exact_mod_cast hi.1) hi.2)

theorem length_row (hn : 0 < n) (hl : IsHamPath G l) : l.length = n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [← toFinset_card_of_nodup hl.1,
    show l.toFinset = Finset.univ by ext v; simp [hl.2.1 v], Finset.card_univ, ZMod.card]

/-! ### When 3 does not divide the number of notes -/

/-- A full row has at most two steps of 4. -/
theorem joints_le_two (hn : 7 ≤ n) (h : Line n 3 4 G D f) (hl : IsHamPath G l)
    (hF : Free n 0 f l) : joints D l ≤ 2 := by
  classical
  have h1 : (railSet n f).card ≤ (stepList l).countP fun e => e ∈ D.edgeSet := by
    rw [countP_eq_length_filter, ← toFinset_card_of_nodup ((nodup_stepList hl.1).filter _)]
    refine Finset.card_le_card fun e he => ?_
    simp only [mem_toFinset, mem_filter, decide_eq_true_eq]
    refine ⟨railSet_subset hF he, ?_⟩
    simp only [railSet, Finset.mem_image, Finset.mem_Ioc] at he
    obtain ⟨i, -, rfl⟩ := he
    exact (h.rail.mpr (.inl rfl) : D.Adj (f i) (f (i + 3)))
  have h2 := length_eq_countP_add_countP (fun e => decide (e ∈ D.edgeSet)) (l := stepList l)
  rw [length_stepList, length_row (by omega) hl] at h2
  rw [card_railSet hn h] at h1
  rw [joints_eq_countP]
  simp only [decide_eq_true_eq] at h2 ⊢
  simp only [decide_not] at h2 ⊢
  omega

/-- The rails make one ring when 3 does not divide `n`. -/
theorem isLoop_rails (hn : 7 ≤ n) (h3 : n.Coprime 3) : IsLoop (rails n 3) := by
  have : NeZero n := ⟨by omega⟩
  have adj {v w : ZMod n} := adj_rails (n := n) (v := v) (w := w) (p := 3) (by omega) (by omega)
  refine ⟨connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun v => ?_⟩, fun v => ?_⟩
  · have key : ∀ k : ℕ, (rails n 3).Reachable 0 ((3 : ℕ) * k : ZMod n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => exact ih.trans (adj.mpr (Or.inl (by push_cast; ring))).reachable
    have := key (v * ((3 : ℕ) : ZMod n)⁻¹).val
    rwa [ZMod.natCast_zmod_val, mul_left_comm, ZMod.coe_mul_inv_eq_one 3 h3.symm, mul_one] at this
  · refine Set.ncard_eq_two.mpr ⟨v + (3 : ℕ), v - (3 : ℕ), fun h => ?_, by ext w; exact adj⟩
    have h2 : ((6 : ℕ) : ZMod n) = 0 := by push_cast at h ⊢; linear_combination h
    exact cast_ne_zero (by omega) (by omega) h2

/-! ### When 3 divides the number of notes -/

section

variable (hn : 25 ≤ n) (h3 : 3 ∣ n) (h : Line n 3 4 G D f) (hl : IsHamPath G l)
  (hF : Free n 0 f l)

include h in
theorem con_shift {a b c d : ℤ} (hc : Con (f a) (f b) l) (h1 : a = c + n) (h2 : b = d + n) :
    Con (f c) (f d) l := by
  rwa [← eq_of_shift h h1, ← eq_of_shift h h2]

include hn h3 h hl hF in
/-- No rail crosses the seam: it would close a ring. -/
theorem not_con_seam {a : ℤ} (h1 : n - 3 < a) (h2 : a ≤ n) : ¬Con (f a) (f (a + 3)) l := by
  intro hc
  obtain ⟨k, hk⟩ := h3
  have hall : ∀ j : ℤ, 3 ∣ j - a → Con (f j) (f (j + 3)) l := by
    rintro j ⟨x, hx⟩
    have h4 := Int.emod_nonneg (j - 1) (by omega : (n : ℤ) ≠ 0)
    have h5 := Int.emod_lt_of_pos (j - 1) (by omega : (0 : ℤ) < n)
    have h6 := Int.emod_add_mul_ediv (j - 1) n
    obtain ⟨i, hi⟩ : ∃ i, i = (j - 1) % n + 1 := ⟨_, rfl⟩
    have e : f j = f i := h.eq.mpr ⟨(j - 1) / n, by linear_combination -hi - h6⟩
    have e' : f (j + 3) = f (i + 3) := h.eq.mpr ⟨(j - 1) / n, by linear_combination -hi - h6⟩
    rw [e, e']
    rcases le_or_gt i (n - 3) with h7 | h7
    · exact hF i (by push_cast; omega) h7
    · have h8 : (3 : ℤ) ∣ i - a := by
        refine ⟨x - k * ((j - 1) / n), ?_⟩
        have hk' : (n : ℤ) = 3 * k := by exact_mod_cast hk
        have h9 : i - a = (j - a) - n * ((j - 1) / n) := by linear_combination hi + h6
        rw [h9, hx]; nth_rewrite 1 [hk']; ring
      obtain rfl : i = a := by omega
      exact hc
  have hS := forall_mem_of_con (S := {v | ∃ j : ℤ, 3 ∣ j - a ∧ v = f j}) (l := l) (u := f a)
    (by
      rintro u v hu ⟨j, hj, rfl⟩
      have h4 := hall j hj
      have h5 := hall (j - 3) (by omega)
      rw [sub_add_cancel] at h5
      rcases con_three hl.1 h4 (Share.Con.symm h5)
        (fun e => ne_of_lt h (by omega : j - 3 < j + 3) (by omega) e.symm) hu with e | e
      · exact ⟨j + 3, by omega, e⟩
      · exact ⟨j - 3, by omega, e⟩) (hl.2.1 _) ⟨a, by simp, rfl⟩ (f (a + 1)) (hl.2.1 _)
  obtain ⟨j, ⟨x, hx⟩, e⟩ := hS
  obtain ⟨y, hy⟩ := h.eq.mp e
  have hk' : (n : ℤ) = 3 * k := by exact_mod_cast hk
  have : (3 : ℤ) ∣ 1 := ⟨x + k * y, by rw [hk'] at hy; linear_combination hx + hy⟩
  omega

include hn h hl hF in
/-- A step of 4 of a full row is at the seam. -/
theorem joint_seam {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ n) (hc : Con (f a) (f (a + 4)) l) :
    a = n - 2 ∨ a = n - 1 := by
  -- the note `f j` has both its rails
  have two : ∀ j : ℤ, 4 ≤ j → j ≤ n - 3 → ∀ i, Con (f j) (f i) l → f i = f (j + 3) ∨
      f i = f (j - 3) := fun j h4 h5 i hi => by
    have h6 := hF (j - 3) (by push_cast; omega) (by omega)
    rw [sub_add_cancel] at h6
    exact con_three hl.1 (hF j (by push_cast; omega) h5) (Share.Con.symm h6)
      (fun e => ne_of_lt h (by omega : j - 3 < j + 3) (by omega) e.symm) hi
  by_contra h0
  rcases le_or_gt a 3 with h4 | h4
  · rcases two (a + 4) (by omega) (by omega) a (Share.Con.symm hc) with e | e
    · exact ne_of_lt h (by omega) (by omega) e
    · exact ne_of_lt h (by omega) (by omega) e
  rcases le_or_gt a (n - 3) with h5 | h5
  · rcases two a (by omega) h5 _ hc with e | e
    · exact ne_of_lt h (by omega) (by omega) e.symm
    · exact ne_of_lt h (by omega) (by omega) e.symm
  obtain rfl : a = n := by omega
  have hc := con_shift h hc (c := 0) (d := 4) (by ring) (by ring)
  rcases two 4 (by omega) (by omega) 0 (Share.Con.symm hc) with e | e
  · exact ne_of_lt h (by omega) (by omega) e
  · exact ne_of_lt h (by omega) (by omega) e

include hn h3 h hl hF in
/-- **The steps of a full row** when 3 divides `n`: the rails but three, and two steps of 4. -/
theorem stepList_of_free (e : Sym2 (ZMod n)) :
    e ∈ stepList l ↔ e ∈ railSet n f ∨ e = s(f (-2), f 2) ∨ e = s(f (-1), f 3) := by
  classical
  let K : Finset (Sym2 (ZMod n)) := railSet n f ∪ {s(f (-2), f 2), s(f (-1), f 3)}
  have hsub : (stepList l).toFinset ⊆ K := by
    have key : ∀ u v, Con u v l → (v = u + 0 → False) → s(u, v) ∈ K := by
      intro u v hc _
      -- the lower end `a`
      obtain ⟨a, h1, h2, h4⟩ : ∃ a : ℤ, 1 ≤ a ∧ a ≤ n ∧
          ((Con (f a) (f (a + 3)) l ∧ s(u, v) = s(f a, f (a + 3))) ∨
            (Con (f a) (f (a + 4)) l ∧ s(u, v) = s(f a, f (a + 4)))) := by
        have hadj : G.Adj u v := by
          have := (isChain_iff_forall_rel_of_append_cons_cons.mp hl.2.2)
          obtain ⟨s, t, e | e⟩ := hc
          · exact this e
          · exact (this e).symm
        obtain ⟨a, h1, h2, rfl⟩ := exists_eq (by omega) h u
        obtain ⟨b, h4, h5, rfl⟩ := exists_eq (by omega) h v
        have back : ∀ d : ℤ, f b = f (a - d) → f a = f (b + d) := fun d e => by
          rw [h.eq] at e ⊢
          rw [← dvd_neg]; convert e using 1; ring
        rcases h.adj.mp hadj with e | e | e | e
        · exact ⟨a, h1, h2, .inl ⟨by push_cast at e; rwa [← e], by push_cast at e; rw [← e]⟩⟩
        · have e := back _ e
          push_cast at e
          exact ⟨b, h4, h5, .inl ⟨by rw [← e]; exact Share.Con.symm hc, by rw [← e, Sym2.eq_swap]⟩⟩
        · exact ⟨a, h1, h2, .inr ⟨by push_cast at e; rwa [← e], by push_cast at e; rw [← e]⟩⟩
        · have e := back _ e
          push_cast at e
          exact ⟨b, h4, h5, .inr ⟨by rw [← e]; exact Share.Con.symm hc, by rw [← e, Sym2.eq_swap]⟩⟩
      rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h5]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_Ioc.mpr
          ⟨by omega, ?_⟩, rfl⟩)
        by_contra h6
        exact not_con_seam hn h3 h hl hF (by omega) h2 h4
      · refine Finset.mem_union_right _ ?_
        rcases joint_seam hn h hl hF h1 h2 h4 with rfl | rfl
        · rw [eq_of_shift h (i := n - 2) (j := -2) (by ring),
            eq_of_shift h (i := n - 2 + 4) (j := 2) (by ring)]
          simp
        · rw [eq_of_shift h (i := n - 1) (j := -1) (by ring),
            eq_of_shift h (i := n - 1 + 4) (j := 3) (by ring)]
          simp
    intro e he
    induction e using Sym2.ind with | _ u v => ?_
    have hc := con_iff_mem_stepList.mpr (mem_toFinset.mp he)
    refine key u v hc fun e => ?_
    rw [add_zero] at e
    subst e
    obtain ⟨s, t, rfl | rfl⟩ := hc <;> have := hl.1 <;> simp [nodup_append] at this
  have hcard : K.card ≤ (stepList l).toFinset.card := by
    rw [toFinset_card_of_nodup (nodup_stepList hl.1), length_stepList, length_row (by omega) hl]
    refine (Finset.card_union_le _ _).trans ?_
    rw [card_railSet (by omega) h]
    have := Finset.card_le_two (a := s(f (-2), f 2)) (b := s(f (-1), f 3))
    omega
  have := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← mem_toFinset, this]
  simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

include hn h3 h hl hF in
/-- Two full rows with the same seam are linked. -/
theorem linked_of_free (hm : IsHamPath G m) (hF' : Free n 0 f m) : Linked G l m :=
  Linked.of_con hl hm fun u v hc => by
    rw [con_iff_mem_stepList, stepList_of_free hn h3 h hm hF',
      ← stepList_of_free hn h3 h hl hF, ← con_iff_mem_stepList]
    exact hc

include hn h3 h hl hF in
/-- Backbites bring a full row to one whose seam is one note higher. -/
theorem exists_free_next : ∃ l', Linked G l l' ∧ Free n 0 (fun i => f (1 + i)) l' := by
  have w : Window (par 23 40) 4 f := window h (by omega) (by omega)
  refine run_spec (P := par 23 40) (K := lastKit) w h (small (by omega) (by omega)) (l := l)
    (fun k r _ _ l' hs _ hf' hL _ hk => ⟨l', hL, fun i h4 h5 => ?_⟩) (fun r hb hr hf' => ?_) hl
    turn_ok (by simp [Inside]) mem_cons_self ⟨l, [], by simp, rfl⟩
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hs
    have seen : ∀ v : ℕ, (24 ≤ v ∧ v ≤ 28) ∨ (32 ≤ v ∧ v ≤ 36) →
        Con (f ((v : ℤ) - 30)) (f ((v : ℤ) - 30 + 3)) l' := by
      intro v hv
      rw [← note_three 23 40 f]
      rcases hv with hv | hv
      · exact (con_spec (every_spec h1 hv.1 (by omega)) hf').2.2
      · exact (con_spec (every_spec h2 hv.1 (by omega)) hf').2.2
    push_cast at h4
    change Con (f (1 + i)) (f (1 + (i + 3))) l'
    rw [← add_assoc]
    rcases le_or_gt (1 + i) 6 with h6 | h6
    · have := seen (1 + i + 30).toNat (by omega)
      rwa [show (((1 + i + 30).toNat : ℕ) : ℤ) - 30 = 1 + i by omega] at this
    rcases lt_or_ge (1 + i) (n - 6 : ℤ) with h7 | h7
    · rcases hk _ _ (hF (1 + i) (by push_cast; omega) (by omega)) with h8 | ⟨a, b, h8, h9, h10, h11⟩
      · exact h8
      · obtain ⟨v, -, h12, h13, h14⟩ := cutTo_rail w (by decide) h8 h9 h10 h11 (line_add h)
        exfalso
        exact ne_of_lt h (show (v : ℤ) - (30 : ℕ) < 1 + i by omega) (by omega) h12.symm
    · have := seen (1 + i - n + 30).toNat (by omega)
      rw [show (((1 + i - n + 30).toNat : ℕ) : ℤ) - 30 = 1 + i - n by omega] at this
      rwa [← eq_of_shift h (i := 1 + i) (by ring),
        ← eq_of_shift h (i := 1 + i + 3) (j := 1 + i - n + 3) (by ring)] at this
  · have J := stepList_of_free hn h3 h hl hF
    have c2 : Con (f (-2)) (f 2) l := con_iff_mem_stepList.mpr ((J _).mpr (.inr (.inl rfl)))
    have c3 : Con (f (-1)) (f 3) l := con_iff_mem_stepList.mpr ((J _).mpr (.inr (.inr rfl)))
    have rail : ∀ v : ℕ, 23 ≤ v → v + 3 ≤ 40 → (Nat.ble v 27 || Nat.ble 31 v) = true →
        Con (note (par 23 40) f v) (note (par 23 40) f (v + 3)) l := by
      intro v h4 h5 h6
      rw [note_three]
      simp only [Bool.or_eq_true, Nat.ble_eq] at h6
      rcases h6 with h6 | h6
      · exact con_shift h (hF ((v : ℤ) - 30 + n) (by push_cast; omega) (by omega)) (by ring)
          (by ring)
      · exact hF ((v : ℤ) - (30 : ℕ)) (by push_cast; omega) (by push_cast; omega)
    refine lacks_spec w hb hr (l₁ := []) hl.1 hf' (fun _ => .inl ⟨rfl, rfl⟩)
      fun a b ha hb' hb'' => ?_
    rcases mem_append.mp hb' with hb' | hb'
    · rcases mem_known hb' with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
      · exact rail a ha.1 hb''.2 h4
      · exact Share.Con.symm (rail b hb''.1 ha.2 h4)
    · have e : (a = 28 ∧ b = 32) ∨ (a = 32 ∧ b = 28) ∨ (a = 29 ∧ b = 33) ∨ (a = 33 ∧ b = 29) := by
        simp only [Bool.cond_eq_ite, Nat.beq_eq] at hb'
        split_ifs at hb' <;> simp_all
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c2
      · exact Share.Con.symm c2
      · exact c3
      · exact Share.Con.symm c3

end

/-- **Steps 3 and 4** on `n ≥ 25` notes: when the cases of the two books hold for `n` notes,
backbites link all rows. -/
theorem linked_of_books {n : ℕ} (hn : 25 ≤ n)
    (hS : StartHolds n (Tree.steps n 3 4) (rails n 3))
    (hW : SweepHolds n (Tree.steps n 3 4) (rails n 3)) : BackbiteLinked (Tree.steps n 3 4) := by
  have L := fun s : ZMod n => line (p := 3) (q := 4) (by omega) (by omega : 3 < n) (by omega)
    (by omega : 4 < n) s
  have full := fun l (hl : IsHamPath (Tree.steps n 3 4) l) =>
    exists_full (G := Tree.steps n 3 4) (D := rails n 3) hn hS hW (fun v => ⟨_, L v, by simp⟩) hl
  by_cases h3 : 3 ∣ n
  · -- the same, with the notes read upwards
    have up : ∀ l, IsHamPath (Tree.steps n 3 4) l → ∃ (s : ZMod n) (l' : _),
        Linked (Tree.steps n 3 4) l l' ∧ Free n 0 (fun a => s + a) l' := by
      intro l hl
      obtain ⟨f, l', hf, hL, hF⟩ := full l hl
      obtain ⟨s, hs | hs⟩ := hf.seen
      · obtain rfl : f = fun a : ℤ => s + a := funext hs
        exact ⟨s, l', hL, hF⟩
      · refine ⟨s - 1, l', hL, fun i h1 h2 => ?_⟩
        have h4 := Share.Con.symm (con_shift hf (hF (n - 2 - i) (by push_cast at h1 ⊢; omega)
          (by push_cast at h1; omega)) (c := -2 - i) (d := 1 - i) (by ring) (by ring))
        rw [hs, hs] at h4
        convert h4 using 1 <;> push_cast <;> ring
    have move : ∀ (k : ℕ) (s : ZMod n) l, IsHamPath (Tree.steps n 3 4) l →
        Free n 0 (fun a => s + a) l → ∃ l', Linked (Tree.steps n 3 4) l l' ∧
          Free n 0 (fun a => s + k + a) l' := by
      intro k
      induction k with
      | zero => exact fun s l _ hF => ⟨l, .refl, by simpa using hF⟩
      | succ k ih =>
        intro s l hl hF
        obtain ⟨l₁, h1, h2⟩ := ih s l hl hF
        obtain ⟨l₂, h4, h5⟩ := exists_free_next hn h3 (L (s + k)) (h1.isHamPath hl) h2
        refine ⟨l₂, h1.trans h4, ?_⟩
        convert h5 using 2
        push_cast; ring
    intro l m hl hm
    obtain ⟨s, l₁, h1, h2⟩ := up l hl
    obtain ⟨t, m₁, h4, h5⟩ := up m hm
    have : NeZero n := ⟨by omega⟩
    obtain ⟨l₂, h6, h7⟩ := move (t - s).val s l₁ (h1.isHamPath hl) h2
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h7
    exact ((h1.trans h6).trans (linked_of_free hn h3 (L t) ((h1.trans h6).isHamPath hl) h7
      (h4.isHamPath hm) h5)).trans (h4.symm hm)
  · have hD : IsLoop (rails n 3) := isLoop_rails (by omega)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
    have hDG : rails n 3 ≤ Tree.steps n 3 4 := fun v w e => by
      rw [adj_rails (by omega) (by omega)] at e
      rw [adj_steps (by omega) (by omega) (by omega) (by omega)]
      tauto
    have key : ∀ l, IsHamPath (Tree.steps n 3 4) l → ∃ l', Linked (Tree.steps n 3 4) l l' ∧
        IsHamPath (rails n 3) l' := by
      intro l hl
      obtain ⟨f, l₁, hf, hL, hF⟩ := full l hl
      have hl₁ := hL.isHamPath hl
      obtain ⟨l₂, h1, h2⟩ := loopsLinked_two _ hD hDG l₁ hl₁ (joints_le_two (by omega) hf hl₁ hF)
      have hl₂ := h1.isHamPath hl₁
      exact ⟨l₂, hL.trans h1, hl₂.1, hl₂.2.1, joints_eq_zero.mp h2⟩
    intro l m hl hm
    obtain ⟨l', h1, h2⟩ := key l hl
    obtain ⟨m', h4, h5⟩ := key m hm
    exact (h1.trans (hD.linked_of_isHamPath hDG h2 h5)).trans (h4.symm hm)

/-- **Steps 3 and 4**, minor and major thirds in semitones: from 44 notes on, backbites link all
rows. -/
theorem _root_.Backbite.backbiteLinked_thirds_of_le {n : ℕ} (hn : 44 ≤ n) :
    BackbiteLinked (Tree.steps n 3 4) :=
  linked_of_books (by omega) (startHolds hn) (sweepHolds hn)

end Thirds

end Backbite
