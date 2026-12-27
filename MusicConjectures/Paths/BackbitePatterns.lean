module

public import MusicConjectures.Paths.BackbiteTwins

/-!
# A finite check for graphs of any size

A **pattern** is a small graph `H`, some of whose vertices are single and the others may each be
replaced by a group of twins of any size (`Backbite.IsBlowUp`). A Hamiltonian path of a graph so
obtained is read as a tour word of `H`, in which only the single vertices come once, so its length
has no bound. `Pattern.check` is a finite computation on `H` that settles them all
(`Pattern.backbiteLinked_of_check`). It has two parts.

* **Crossings** (`Pattern.cross`). Every tour word has a crossing. The search goes along the words
  from the first letter `s` and keeps only the last letter, the letters seen, and the letters that
  come before a neighbour of `s`; it stops as soon as every end left has a crossing.
* **Cycles** (`Pattern.close`). The Hamiltonian paths of `H` itself are linked: some Hamiltonian
  cycles, the centres, are such that each has at most seven edges out of the one before, and every
  Hamiltonian cycle has at most seven out of one of them. Two cycles at most seven edges apart are
  linked (`CrossingProperty.linked_of_card_sdiff_le_seven`).

With no vertex to replace, the check settles `H` alone. The computation is ours.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph HamCycles

/-- A graph on `n` vertices as numbers, with what the kernel check needs. -/
structure Pattern (n : ℕ) where
  /-- The neighbours of each vertex and the vertex itself, as the bits of a number. -/
  near : List ℕ
  /-- The vertices that stay single, as the bits of a number. -/
  single : ℕ
  /-- Some Hamiltonian cycles, each written from one of its vertices. -/
  centres : List (List (Fin n))

namespace Pattern

variable {n : ℕ} (p : Pattern n)

/-- `a` and `b` are equal or joined. -/
def nr (a b : ℕ) : Bool := (p.near.getD a 0).testBit b

/-- The graph of a pattern. -/
def graph : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b => p.nr a b = true

/-- The table is symmetric and has the diagonal. -/
def wf : Bool :=
  (finRange n).all fun a => p.nr a a && (finRange n).all fun b => p.nr a b == p.nr b a

/-- The search along the words: `s` is the first letter, `x` the last one so far, `cov` the letters
seen and `pre` those followed by a letter near `s`. It looks for a word without crossing. -/
def cross (s : ℕ) : ℕ → Fin n → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, x, cov, pre =>
    ((finRange n).all fun y =>
      (y != x && cov.testBit y && p.single.testBit y) || (p.near.getD y 0 &&& pre) != 0) ||
    ((!((finRange n).all fun y => cov.testBit y) || (p.near.getD x 0 &&& pre) != 0) &&
      (finRange n).all fun y =>
        !p.nr x y || y == x || (cov.testBit y && p.single.testBit y) ||
          cross s f y (cov ||| 2 ^ y.val) (if p.nr s y then pre ||| 2 ^ x.val else pre))

/-- The number of edges of the closed path `l` that are not edges of the closed path `c`. -/
def offs (l c : List (Fin n)) : ℕ :=
  (l.zip (l.rotate 1)).countP fun q => !(c.zip (c.rotate 1)).any fun r =>
    (r.1 == q.1 && r.2 == q.2) || (r.1 == q.2 && r.2 == q.1)

/-- The search along the Hamiltonian cycles: each has at most seven edges out of some centre. `l` is
the path so far, from its last vertex `x` back to `o`. -/
def close (o : Fin n) : ℕ → Fin n → ℕ → List (Fin n) → Bool
  | 0, x, _, l => !p.nr x o || p.centres.any fun c => decide (offs l c ≤ 7)
  | f + 1, x, cov, l => (finRange n).all fun y =>
      !p.nr x y || cov.testBit y || close o f y (cov ||| 2 ^ y.val) (y :: l)

variable {p}

theorem nr_iff (h : p.wf = true) {a b : Fin n} : p.nr a b = true ↔ Near p.graph a b := by
  simp only [wf, all_eq_true, mem_finRange, true_imp_iff, Bool.and_eq_true, beq_iff_eq] at h
  rw [Near, graph, SimpleGraph.fromRel_adj, ← (h a).2 b]
  constructor
  · intro hab
    by_cases e : a = b
    · exact Or.inl e
    · exact Or.inr ⟨e, Or.inl hab⟩
  · rintro (rfl | ⟨-, hab | hab⟩)
    · exact (h a).1
    · exact hab
    · exact hab

theorem testBit_or_two_pow (c : ℕ) (a b : Fin n) :
    (c ||| 2 ^ a.val).testBit b = true ↔ c.testBit b = true ∨ b = a := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff, Fin.ext_iff,
    eq_comm]
  exact ⟨fun h => h.imp_right Eq.symm, fun h => h.imp_right Eq.symm⟩

theorem exists_of_land_ne_zero {a b : ℕ} (h : (a &&& b != 0) = true) :
    ∃ q, a.testBit q = true ∧ b.testBit q = true := by
  obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (by simpa using h : a &&& b ≠ 0)
  exact ⟨q, by simpa using hq⟩

theorem cross_sound (hw : p.wf = true) {s : Fin n} : ∀ (f : ℕ) (x : Fin n) (cov pre : ℕ),
    p.cross s f x cov pre = true → cov.testBit x = true → ∀ Y : List (Fin n),
    (x :: Y).IsChain p.graph.Adj →
    (∀ a ∈ Y, p.single.testBit a = true → cov.testBit a = false) →
    (Y.filter fun a : Fin n => p.single.testBit a.val).Nodup →
    (∀ a : Fin n, cov.testBit a = true ∨ a ∈ Y) →
    ∃ t, (x :: Y).getLast? = some t ∧ ((∃ q, p.nr t q = true ∧ pre.testBit q = true) ∨
      ∃ a b : Fin n, [a, b] <:+: x :: Y ∧ p.nr s b = true ∧ p.nr t a = true)
  | 0, _, _, _, h, _, _, _, _, _, _ => by simp [cross] at h
  | f + 1, x, cov, pre, h, hx, Y, hc, hs, hn, ha => by
    rw [cross, Bool.or_eq_true] at h
    rcases h with h | h
    · -- whatever the last letter, it is near one that comes before a letter near `s`
      obtain ⟨t, ht⟩ := exists_last (cons_ne_nil x Y)
      refine ⟨t, ht, Or.inl ?_⟩
      have h1 := all_eq_true.mp h t (mem_finRange t)
      rw [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · simp only [Bool.and_eq_true, bne_iff_ne] at h1
        have htY : t ∈ Y := (mem_cons.mp (mem_of_getLast? ht)).resolve_left h1.1.1
        rw [hs t htY h1.2] at h1
        simp at h1
      · exact exists_of_land_ne_zero h1
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases Y with _ | ⟨y, Z⟩
    · refine ⟨x, rfl, Or.inl ?_⟩
      rcases h1 with h1 | h1
      · have : ((finRange n).all fun y => cov.testBit y) = true :=
          all_eq_true.mpr fun a _ => (ha a).resolve_right (by simp)
        rw [this] at h1
        simp at h1
      · exact exists_of_land_ne_zero h1
    · have hc' := isChain_cons_cons.mp hc
      have h3 := all_eq_true.mp h2 y (mem_finRange y)
      have hxy : p.nr x y = true := (nr_iff hw).mpr (Or.inr hc'.1)
      have hyx : (y == x) = false := by simpa using hc'.1.ne'
      have hy : (cov.testBit y && p.single.testBit y) = false := by
        by_cases h' : p.single.testBit y = true
        · rw [hs y (by simp) h', Bool.false_and]
        · rw [Bool.eq_false_iff.mpr h', Bool.and_false]
      rw [hxy, hyx, hy] at h3
      simp only [Bool.not_true, Bool.false_or] at h3
      have hyZ : p.single.testBit y = true → y ∉ Z := by
        intro h' hyZ
        rw [filter_cons_of_pos (by exact h')] at hn
        exact (nodup_cons.mp hn).1 (mem_filter.mpr ⟨hyZ, h'⟩)
      obtain ⟨t, ht, h4⟩ := cross_sound hw f y _ _ h3
        ((testBit_or_two_pow _ _ _).mpr (Or.inr rfl)) Z hc'.2
        (fun a haZ hSa => by
          rw [Bool.eq_false_iff]
          intro h'
          rcases (testBit_or_two_pow _ _ _).mp h' with h' | rfl
          · rw [hs a (mem_cons_of_mem _ haZ) hSa] at h'
            simp at h'
          · exact hyZ hSa haZ)
        (hn.sublist ((sublist_cons_self y Z).filter _))
        (fun a => by
          rw [testBit_or_two_pow]
          rcases ha a with h' | h'
          · exact Or.inl (Or.inl h')
          · rcases mem_cons.mp h' with h' | h'
            · exact Or.inl (Or.inr h')
            · exact Or.inr h')
      refine ⟨t, by rw [getLast?_cons_cons]; exact ht, ?_⟩
      rcases h4 with ⟨q, h5, h6⟩ | ⟨a, b, h5, h6⟩
      · split at h6
        · next hsy =>
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at h6
          rcases h6 with h6 | rfl
          · exact Or.inl ⟨q, h5, h6⟩
          · exact Or.inr ⟨x, y, ⟨[], Z, rfl⟩, hsy, h5⟩
        · exact Or.inl ⟨q, h5, h6⟩
      · exact Or.inr ⟨a, b, h5.trans (suffix_cons x _).isInfix, h6⟩

theorem nodup_filter_of_once {W : Type*} {S : W → Bool} : ∀ {w : List W},
    (∀ X Y Z a, S a = true → w ≠ X ++ a :: Y ++ a :: Z) → (w.filter S).Nodup
  | [], _ => by simp
  | a :: w, h => by
    have ih := nodup_filter_of_once (w := w) fun X Y Z b hb e => h (a :: X) Y Z b hb (by simp [e])
    by_cases ha : S a = true
    · rw [filter_cons_of_pos ha, nodup_cons]
      refine ⟨fun h' => ?_, ih⟩
      obtain ⟨Y, Z, rfl⟩ := append_of_mem (mem_filter.mp h').1
      exact h [] Y Z a ha (by simp)
    · rwa [filter_cons_of_neg ha]

variable (p)

/-- The check of the crossings. -/
def checkCross : Bool :=
  p.wf && (finRange n).all fun s => p.cross s (2 * n + 2) s (2 ^ s.val) 0

variable {p}

theorem wordCrosses (h : p.checkCross = true) {w : List (Fin n)}
    (hw : IsTourWord p.graph (fun a => p.single.testBit a = true) w) (h2 : 2 ≤ w.length) :
    WordCrosses p.graph w := by
  rw [checkCross, Bool.and_eq_true] at h
  refine wordCrosses_of_steps (fun w hw hc h2 => ?_) hw h2
  match w, hw, hc, h2 with
  | s :: Y, hw, hc, _ =>
    have h1 := all_eq_true.mp h.2 s (mem_finRange s)
    have hbit : ∀ a : Fin n, (2 ^ s.val).testBit a = true ↔ a = s := fun a => by
      rw [Nat.testBit_two_pow, decide_eq_true_iff, Fin.ext_iff, eq_comm]
    have hn := nodup_filter_of_once (S := fun a : Fin n => p.single.testBit a.val) hw.once
    obtain ⟨t, ht, ⟨q, -, h3⟩ | ⟨a, b, h3, h4, h5⟩⟩ := cross_sound h.1 _ _ _ _ h1
      ((hbit s).mpr rfl) Y hc
      (fun a haY hSa => by
        rw [Bool.eq_false_iff, Ne, hbit]
        rintro rfl
        rw [filter_cons_of_pos (by exact hSa)] at hn
        exact (nodup_cons.mp hn).1 (mem_filter.mpr ⟨haY, hSa⟩))
      (hn.sublist ((sublist_cons_self s Y).filter _))
      (fun a => (mem_cons.mp (hw.mem a)).imp_left (hbit a).mpr)
    · simp at h3
    · exact ⟨s, t, a, b, rfl, ht, h3, (nr_iff h.1).mp h4, (nr_iff h.1).mp h5⟩

/-! ### The Hamiltonian cycles -/

theorem close_sound (hw : p.wf = true) {o : Fin n} : ∀ (f : ℕ) (x : Fin n) (cov : ℕ)
    (l : List (Fin n)), p.close o f x cov l = true → ∀ Y : List (Fin n), Y.length = f →
    (x :: Y).IsChain p.graph.Adj → Y.Nodup → (∀ a ∈ Y, cov.testBit a = false) →
    (∀ t, (x :: Y).getLast? = some t → p.graph.Adj t o) →
    ∃ c ∈ p.centres, offs (Y.reverse ++ l) c ≤ 7
  | 0, x, cov, l, h, Y, hY, hc, hn, hs, ht => by
    obtain rfl := eq_nil_of_length_eq_zero hY
    rw [close, (nr_iff hw).mpr (Or.inr (ht x rfl))] at h
    obtain ⟨c, hc, h1⟩ := any_eq_true.mp (by simpa only [Bool.not_true, Bool.false_or] using h)
    exact ⟨c, hc, by simpa using h1⟩
  | f + 1, x, cov, l, h, Y, hY, hc, hn, hs, ht => by
    match Y, hY, hc, hn, hs, ht with
    | y :: Z, hY, hc, hn, hs, ht =>
      have hc' := isChain_cons_cons.mp hc
      have h1 := all_eq_true.mp h y (mem_finRange y)
      rw [(nr_iff hw).mpr (Or.inr hc'.1), hs y (by simp)] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      obtain ⟨c, h2, h3⟩ := close_sound hw f y _ _ h1 Z (by simpa using hY) hc'.2
        (nodup_cons.mp hn).2
        (fun a ha => by
          rw [Bool.eq_false_iff]
          intro h'
          rcases (testBit_or_two_pow _ _ _).mp h' with h' | rfl
          · rw [hs a (mem_cons_of_mem _ ha)] at h'
            simp at h'
          · exact (nodup_cons.mp hn).1 ha)
        (fun t h' => ht t (by rwa [getLast?_cons_cons]))
      exact ⟨c, h2, by simpa using h3⟩

theorem card_sdiff_le_offs (l c : List (Fin n)) :
    ((cycleEdges l).toFinset \ (cycleEdges c).toFinset).card ≤ offs l c := by
  classical
  have h1 : (cycleEdges l).countP (fun e => e ∉ cycleEdges c) = offs l c := by
    rw [show cycleEdges l = (l.zip (l.rotate 1)).map (fun p => s(p.1, p.2)) from rfl,
      countP_map, offs]
    refine countP_congr fun q _ => ?_
    simp only [Function.comp, decide_eq_true_iff, cycleEdges, mem_map, Bool.not_eq_true',
      any_eq_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
    refine forall_congr' fun r => forall_congr' fun _ => ?_
    rw [Sym2.eq_iff]
  rw [← h1, countP_eq_length_filter]
  refine (Finset.card_le_card fun e he => ?_).trans (toFinset_card_le _)
  simpa using he

variable (p)

/-- A centre is a Hamiltonian cycle. -/
def isCycle (c : List (Fin n)) : Bool :=
  decide (c.Nodup) && c.length == n && (c.zip (c.rotate 1)).all fun q => p.nr q.1 q.2 && q.1 != q.2

/-- The check of the Hamiltonian cycles: the centres are cycles, each has at most seven edges out of
the one before, and every cycle has at most seven out of one of them. -/
def checkClose (o : Fin n) : Bool :=
  p.centres.all p.isCycle && decide (p.centres.IsChain fun c d => offs c d ≤ 7) &&
    p.close o (n - 1) o (2 ^ o.val) [o]

variable {p}

theorem isCycle_sound (hw : p.wf = true) (h3 : 3 ≤ n) {c : List (Fin n)} (h : p.isCycle c = true) :
    IsHamPath p.graph c ∧ EndsJoined p.graph c := by
  simp only [isCycle, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  have hadj : ∀ i (hi : i < c.length),
      p.graph.Adj c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have h5 := all_eq_true.mp h4 (c[i], c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) (by
      rw [mem_iff_getElem]
      exact ⟨i, by simpa using hi, by simp [getElem_rotate]⟩)
    rw [Bool.and_eq_true, bne_iff_ne] at h5
    exact ((nr_iff hw).mp h5.1).resolve_left h5.2
  have hmem : ∀ v, v ∈ c := fun v => by
    have : c.toFinset = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, toFinset_card_of_nodup h1, h2, Fintype.card_fin]
    rw [← mem_toFinset, this]
    exact Finset.mem_univ v
  refine ⟨⟨h1, hmem, isChain_iff_getElem.mpr fun i hi => ?_⟩, (endsJoined_iff_getElem c).mpr
    ⟨by omega, ?_⟩⟩
  · have := hadj i (by omega)
    simpa only [Nat.mod_eq_of_lt hi] using this
  · have := hadj (c.length - 1) (by omega)
    simp only [show c.length - 1 + 1 = c.length by omega, Nat.mod_self] at this
    exact this.symm

/-- **The graph of a checked pattern has all its Hamiltonian paths linked.** -/
theorem backbiteLinked (hG : CrossingProperty p.graph) (hw : p.wf = true) (h3 : 3 ≤ n) {o : Fin n}
    (h : p.checkClose o = true) : BackbiteLinked p.graph := by
  simp only [checkClose, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  have hcyc := fun c hc => isCycle_sound hw h3 (all_eq_true.mp h1 c hc)
  have hstep : ∀ {l c}, IsHamPath p.graph l → EndsJoined p.graph l → IsHamPath p.graph c →
      EndsJoined p.graph c → offs l c ≤ 7 → Linked p.graph l c := fun {l c} hl hlj hc hcj h =>
    hG.linked_of_card_sdiff_le_seven hl hlj hc hcj
      (by rw [hl.length_eq hc]
          have := hc.1.length_le_card
          have h5 : (finRange n).length ≤ c.length :=
            (nodup_finRange n).length_le_of_subset fun v _ => hc.2.1 v
          rw [length_finRange] at h5
          omega)
      ((card_sdiff_le_offs l c).trans h)
  -- the centres are linked
  have hcen : ∀ c ∈ p.centres, ∀ d ∈ p.centres, Linked p.graph c d := by
    have key : ∀ L : List (List (Fin n)), (∀ c ∈ L, c ∈ p.centres) →
        L.IsChain (fun c d => offs c d ≤ 7) → ∀ c ∈ L, ∀ d, L.head? = some d →
        Linked p.graph d c := by
      intro L
      induction L with
      | nil => simp
      | cons e L ih =>
        intro hL hc c hcL d hd
        obtain rfl : e = d := by simpa using hd
        rcases mem_cons.mp hcL with rfl | hcL
        · exact .refl
        · obtain ⟨g, hg⟩ := exists_head (ne_nil_of_mem hcL)
          have hgL := mem_of_head? hg
          have h5 := hcyc e (hL e (by simp))
          have h6 := hcyc g (hL g (by simp [hgL]))
          exact (hstep h5.1 h5.2 h6.1 h6.2 ((isChain_cons.mp hc).1 g hg)).trans
            (ih (fun c hc => hL c (by simp [hc])) (isChain_cons.mp hc).2 c hcL g hg)
    intro c hc d hd
    obtain ⟨e, he⟩ := exists_head (ne_nil_of_mem hc)
    have h5 := hcyc e (mem_of_head? he)
    exact ((key _ (fun _ h => h) h2 c hc e he).symm h5.1).trans (key _ (fun _ h => h) h2 d hd e he)
  -- every path is linked to a centre
  have hall : ∀ l, IsHamPath p.graph l → ∃ c ∈ p.centres, Linked p.graph l c := by
    intro l hl
    obtain ⟨A, B, rfl, hAB⟩ := (hG l hl).exists_cut
    obtain ⟨h5, a, b, ha, hb, hab⟩ := hAB.linked
    have hL := h5.isHamPath hl
    generalize A.reverse ++ B = L at *
    obtain ⟨U, T, rfl⟩ := append_of_mem (hL.2.1 o)
    have h6 := linked_rot hL ha hb hab
    have hL2 := h6.isHamPath hL
    -- the turned path is closed too
    have hj : ∀ t, (o :: (T ++ U)).getLast? = some t → p.graph.Adj t o := by
      intro t ht
      rcases U with _ | ⟨u, U⟩
      · obtain rfl : o = a := by simpa using ha
        rw [nil_append] at hb
        rw [append_nil, hb] at ht
        obtain rfl := Option.some.inj ht
        exact hab.symm
      · have h7 : (u :: U).getLast? = some t := by
          rw [show o :: (T ++ u :: U) = (o :: T) ++ (u :: U) by simp, getLast?_append] at ht
          obtain ⟨z, hz⟩ := exists_last (cons_ne_nil u U)
          simpa [hz] using ht
        exact (isChain_append.mp hL.2.2).2.2 t h7 o rfl
    have hlen : (T ++ U).length = n - 1 := by
      have h7 : (o :: (T ++ U)).toFinset = Finset.univ := by
        ext v; simpa using hL2.2.1 v
      have h8 := toFinset_card_of_nodup hL2.1
      rw [cons_append, h7, Finset.card_univ, Fintype.card_fin, length_cons] at h8
      omega
    have hnd := nodup_cons.mp hL2.1
    obtain ⟨c, hc, h7⟩ := close_sound hw _ _ _ _ h4 (T ++ U) hlen hL2.2.2 hnd.2
      (fun a ha => by
        rw [Bool.eq_false_iff, Ne, Nat.testBit_two_pow, decide_eq_true_iff]
        intro e
        exact hnd.1 (Fin.ext e ▸ ha)) hj
    have h8 := (Linked.reverse (G := p.graph) (o :: T ++ U)).isHamPath hL2
    obtain ⟨t, ht⟩ := exists_last (cons_ne_nil o (T ++ U))
    have h9 : EndsJoined p.graph (o :: T ++ U).reverse :=
      ⟨t, o, by rw [head?_reverse]; exact ht, by rw [getLast?_reverse]; rfl, hj t ht⟩
    exact ⟨c, hc, h5.trans (h6.trans ((Linked.reverse _).trans
      (hstep h8 h9 (hcyc c hc).1 (hcyc c hc).2 (by simpa using h7))))⟩
  intro l m hl hm
  obtain ⟨c, hc, h5⟩ := hall l hl
  obtain ⟨d, hd, h6⟩ := hall m hm
  exact (h5.trans (hcen c hc d hd)).trans (h6.symm hm)

variable (p)

/-- The whole check of a pattern. -/
def check : Bool :=
  if h : 3 ≤ n then p.checkCross && p.checkClose ⟨0, by omega⟩ else false

variable {p}

/-- **A checked pattern settles graphs of any size**: backbites link all Hamiltonian paths of every
graph got from it by replacing the vertices that are not single by groups of twins. -/
theorem backbiteLinked_of_check (h : p.check = true) {V : Type*} [Fintype V] {G : SimpleGraph V}
    {φ : V → Fin n} (hG : IsBlowUp G p.graph (fun a => p.single.testBit a = true) φ) :
    BackbiteLinked G := by
  rw [check] at h
  split at h
  · next h3 =>
    rw [Bool.and_eq_true] at h
    have hw : p.wf = true := (Bool.and_eq_true _ _ ▸ h.1 : _ ∧ _).1
    have hid : IsBlowUp p.graph p.graph (fun a => p.single.testBit a = true) id :=
      ⟨Function.surjective_id, fun a b => ⟨fun h => ⟨h.ne, Or.inr h⟩,
        fun h => h.2.resolve_left h.1⟩,
        fun _ _ _ h => h⟩
    have hx := hid.crossingProperty ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
      fun _ hw h2 => wordCrosses h.1 hw h2
    exact IsBlowUp.backbiteLinked (fun _ hw h2 => wordCrosses h.1 hw h2)
      (backbiteLinked hx hw h3 h.2) _ rfl hG
  · simp at h

end Pattern

end Backbite
