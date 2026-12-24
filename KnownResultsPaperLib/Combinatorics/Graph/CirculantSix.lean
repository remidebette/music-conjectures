module

public import KnownResultsPaperLib.Combinatorics.Graph.Layers
public import KnownResultsPaperLib.Combinatorics.Graph.WPath
public import KnownResultsPaperLib.Combinatorics.Graph.SixNeighbours

/-!
# Layers with a W-path, joined

* `SplitW`: the graph of two steps splits into two Hamilton cycles with a W-path;
  `splitW_of_generate`: always, when the steps generate the group and none has order 3 in a group
  of at most 12 elements.
* **`layered`**: layers of a note clock split with a W-path, joined by a step that goes all round,
  split into three Hamilton cycles.
* `all_six`: the same for layers of 6 notes with steps 1 and 2, which have no W-path.

Source: M. Dean, *On Hamilton cycle decomposition of 6-regular circulant graphs*, Graphs Combin.
22 (2006) 331–340, Lemmas 3.1 and 3.2 pp. 336–339.
-/

@[expose] public section

namespace ColourSwitch

open SimpleGraph SwitchedTorus

universe u

/-! ### Two cycles with a W-path -/

section split

variable {A : Type u} [AddCommGroup A] {a b c : A}

/-- Two Hamilton cycles that share out the graph of `a` and `b`, with a W-path whose long step
is `b`. -/
def SplitW (a b : A) : Prop := ∃ C D : SimpleGraph A,
  PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) C ∧
  PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) D ∧
  Disjoint C D ∧ C ⊔ D = circulantGraph {a, b} ∧ ∃ z, WAt C D b a z

theorem splitW_of_switched [Finite A] (st : Steps a b) {S : Set A} (hS : Valid a b S)
    (h1 : (switched a b S).Connected) (h2 : (switched b a S).Connected)
    (hW : HasW (switched a b S) (switched b a S) b a) : SplitW a b := by
  have e := sup_switched (S := S) st
  have key : ∀ {K}, K ≤ circulantGraph {a, b} → (∀ x, (K.neighborSet x).encard = 2) →
      K.Connected → PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph (circulantGraph {a, b}) K :=
    fun h1 h2 h3 =>
      PaperLib.SimpleGraph.isHamiltonianCycleSubgraph_iff_isKFactor_two_and_connected.2
      ⟨‹_›, inferInstance, ⟨h1, h2⟩, h3⟩
  have k1 := key (e ▸ le_sup_left) (encard_neighborSet st hS) h1
  have k2 := key (e ▸ le_sup_right) (encard_neighborSet st.symm hS.symm) h2
  obtain ⟨z, h | h⟩ := hW
  · exact ⟨_, _, k1, k2, disjoint_switched st, e, z, h⟩
  · exact ⟨_, _, k2, k1, (disjoint_switched st).symm, by rw [sup_comm, e], z, h⟩

/-- A grid with enough columns gives both kinds of W-path. -/
theorem Grid.splitW [Finite A] {L c : ℤ} {H : ℕ} (G : Grid a b L H c) (st : Steps a b)
    (hg : Int.gcd c L ≤ H + 1) (hsm : ¬ (L = 3 ∧ H ≤ 3)) : SplitW a b ∧ SplitW b a := by
  have sym : ∀ {S : Set A}, Valid a b S → (switched a b S).Connected → (switched b a S).Connected →
      AllW (switched a b S) (switched b a S) a b → SplitW a b ∧ SplitW b a := fun h1 h2 h3 h4 =>
    ⟨splitW_of_switched st h1 h2 h3 h4.2.2.1, splitW_of_switched st.symm h1.symm h3 h2 h4.1.symm⟩
  rcases G.goodShape st hg with ⟨N, w, S, h1, h2, h3⟩ | ⟨N, w, S, h1, h2, h3⟩
  · exact sym h1 h2 h3 (G.allW_of_shape st hsm S)
  · have W := G.neg.allW_of_shape st.neg hsm S
    have e := switched_neg st (Grid.corners a (-b) N w)
    rw [e.1] at h2 W
    rw [e.2] at h3 W
    refine sym (S := {x | x + b ∈ Grid.corners a (-b) N w}) (fun x hx =>
      ⟨fun hx' => (h1 _ hx).1 ?_, fun hx' => (h1 _ hx').2 ?_⟩) h2 h3 W.neg
    · have : x + a + b ∈ Grid.corners a (-b) N w := hx'
      rwa [add_right_comm] at this
    · have : x + b ∈ Grid.corners a (-b) N w := hx
      simpa using this

/-- Two steps, neither of order 3: the group splits with W-paths. -/
theorem splitW_of_generate [Finite A] (st : Steps a b) (hab : AddSubgroup.closure {a, b} = ⊤)
    (h3 : Nat.card A ≤ 12 → 3 • a ≠ 0 ∧ 3 • b ≠ 0) : SplitW a b := by
  have small : ∀ {a b : A} {L c : ℤ} {H : ℕ}, Grid a b L H c → (Nat.card A ≤ 12 → 3 • a ≠ 0) →
      ¬ (L = 3 ∧ H ≤ 3) := by
    rintro a b L c H G h ⟨rfl, hH⟩
    refine h ?_ (by have := G.period; rwa [show (3 : ℤ) = (3 : ℕ) by rfl, natCast_zsmul] at this)
    have : Function.Surjective fun x : Fin (H + 1) × Fin 3 => place a b x.1 (x.2 : ℕ) := by
      intro x
      obtain ⟨i, hi, j, rfl⟩ := G.surj x
      obtain ⟨h1, h2, h3⟩ := emod_facts (L := 3) (by omega) j
      refine ⟨(⟨i, by omega⟩, ⟨(j % 3).toNat, by omega⟩), ?_⟩
      simp only [Int.toNat_of_nonneg h1]
      exact (periodic_of_dvd (G.place_period i) h3).symm
    have := Nat.card_le_card_of_surjective _ this
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at this
    omega
  obtain ⟨L, H, c, G⟩ := exists_grid st hab
  obtain ⟨L', H', c', G'⟩ := exists_grid st.symm (by rwa [Set.pair_comm])
  by_cases h : Int.gcd c L ≤ H + 1
  · exact (G.splitW st h (small G fun h => (h3 h).1)).1
  · have h1 := Nat.le_of_dvd (by omega) (G.gcd_dvd G')
    have h2 := Nat.le_of_dvd (by omega) (G'.gcd_dvd G)
    exact (G'.splitW st.symm (by omega) (small G' fun h => (h3 h).2)).2

/-- A tour given note by note makes a graph connected. -/
theorem connected_of_tour {T : Type*} {K : SimpleGraph T} (t : List T) (h : t.IsChain K.Adj)
    (hs : ∀ x, x ∈ t) [Nonempty T] : K.Connected := by
  have key : ∀ (t : List T), t.IsChain K.Adj → ∀ x ∈ t, ∀ y ∈ t.head?, K.Reachable y x := by
    intro t
    induction t with
    | nil => simp
    | cons u t ih =>
      intro h x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .rfl
      · cases t with
        | nil => simp at hx
        | cons v t =>
          rw [List.isChain_cons_cons] at h
          exact h.1.reachable.trans (ih h.2 x hx v (by simp))
  refine (connected_iff _).2 ⟨fun x y => ?_, ‹_›⟩
  cases t with
  | nil => exact absurd (hs x) (by simp)
  | cons u t => exact (key _ h x (hs x) u (by simp)).symm.trans (key _ h y (hs y) u (by simp))

/-- The exchange on a finite set of squares, written out for the computer to decide. -/
def swAdj {T : Type*} [AddCommGroup T] [DecidableEq T] (a b : T) (S : Finset T) (x y : T) : Prop :=
  (y = x + a ∧ x ∉ S ∧ x - b ∉ S) ∨ (y = x + b ∧ (x ∈ S ∨ x - a ∈ S)) ∨
    (y = x - a ∧ x - a ∉ S ∧ x - a - b ∉ S) ∨ (y = x - b ∧ (x - b ∈ S ∨ x - b - a ∈ S))

instance {T : Type*} [AddCommGroup T] [DecidableEq T] (a b : T) (S : Finset T) (x y : T) :
    Decidable (swAdj a b S x y) := by unfold swAdj; infer_instance

theorem swAdj_iff {T : Type*} [AddCommGroup T] [DecidableEq T] {a b : T} (st : Steps a b)
    {S : Finset T} {x y : T} : swAdj a b S x y ↔ (switched a b (S : Set T)).Adj x y := by
  rw [switched_adj st, swAdj]; simp only [Finset.mem_coe]

/-- A split given by its switches and its two tours; the W-path is centred at `z`. -/
theorem splitW_of_tours {T : Type*} [AddCommGroup T] [Finite T] [DecidableEq T] {a b : T}
    (st : Steps a b) (S : Finset T) (t t' : List T) (z : T)
    (hS : ∀ x ∈ S, x + a ∉ S ∧ x + b ∉ S) (h : t.IsChain (swAdj a b S)) (hs : ∀ x, x ∈ t)
    (h' : t'.IsChain (swAdj b a S)) (hs' : ∀ x, x ∈ t')
    (hz : swAdj a b S z (z + b) ∧ swAdj a b S z (z - b) ∧ swAdj b a S (z + b) (z + b - a) ∧
      swAdj b a S (z - b) (z - b + a) ∨
      swAdj b a S z (z + b) ∧ swAdj b a S z (z - b) ∧ swAdj a b S (z + b) (z + b - a) ∧
      swAdj a b S (z - b) (z - b + a)) : SplitW a b := by
  have : Nonempty T := ⟨z⟩
  refine splitW_of_switched st (S := (S : Set T)) (by simpa [Valid] using hS)
    (connected_of_tour t (h.imp fun _ _ => (swAdj_iff st).1) hs)
    (connected_of_tour t' (h'.imp fun _ _ => (swAdj_iff st.symm).1) hs') ⟨z, ?_⟩
  simp only [swAdj_iff st, swAdj_iff st.symm] at hz
  exact hz

end split

/-! ### Joining the layers of a note clock -/

section layered

open Layers

theorem alt_mem {T : Type*} (u v : T) (g : ℕ) : alt u v g = u ∨ alt u v g = v := by
  unfold alt; split_ifs <;> simp

/-- In two gaps that follow each other, `alt` takes both values. -/
theorem alt_succ {T : Type*} (u v : T) (g : ℕ) :
    (alt u v g = u ∧ alt u v (g + 1) = v) ∨ (alt u v g = v ∧ alt u v (g + 1) = u) := by
  unfold alt
  rcases Nat.mod_two_eq_zero_or_one g with h | h
  · left; simp [h, show (g + 1) % 2 = 1 by omega]
  · right; simp [h, show (g + 1) % 2 = 0 by omega]

/-- **Dean's Lemma 3.1**: `x ≥ 2` layers of a note clock of `N` notes whose graph of steps `p`
and `q` is split with a W-path, joined by a step that goes all round. -/
theorem layered {N p q x : ℕ} [NeZero N] (hp : 0 < p) (hpq : p < q) (hq : 2 * q < N)
    (hx : 2 ≤ x) (h : SplitW (p : ZMod N) (q : ZMod N)) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(p : ZMod N), (q : ZMod N)}) x ⊔
        steep (Equiv.addRight (1 : ZMod N)) x) 3 := by
  obtain ⟨C, D, hC, hD, hd, e, z, w1, w2, w3, w4⟩ := h
  obtain ⟨d, rfl⟩ : ∃ d, z = d + (q : ZMod N) := ⟨z - q, by simp⟩
  have inj : ∀ k l : ℕ, k < N → l < N → d + (k : ZMod N) = d + l → k = l := fun k l hk hl h => by
    have := (ZMod.natCast_eq_natCast_iff' k l N).1 (add_left_cancel h)
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this
  have e0 : d = d + ((0 : ℕ) : ZMod N) := by simp
  have eb : d + (q : ZMod N) + q = d + ((2 * q : ℕ) : ZMod N) := by push_cast; ring
  have ea : d + (q : ZMod N) + q - p = d + ((2 * q - p : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [add_sub_cancel_right] at w2 w4
  rw [ea, eb] at w3
  rw [eb] at w1
  have ne : ∀ k l : ℕ, k < N → l < N → k ≠ l → d + (k : ZMod N) ≠ d + l :=
    fun k l hk hl h h' => h (inj k l hk hl h')
  have ndc := ne 0 q (by omega) (by omega) (by omega)
  have nde := ne 0 p (by omega) (by omega) (by omega)
  have nda := ne 0 (2 * q - p) (by omega) (by omega) (by omega)
  have ndb := ne 0 (2 * q) (by omega) (by omega) (by omega)
  have nec := ne p q (by omega) (by omega) (by omega)
  have nea := ne p (2 * q - p) (by omega) (by omega) (by omega)
  have neb := ne p (2 * q) (by omega) (by omega) (by omega)
  have nca := ne q (2 * q - p) (by omega) (by omega) (by omega)
  have ncb := ne q (2 * q) (by omega) (by omega) (by omega)
  have nab := ne (2 * q - p) (2 * q) (by omega) (by omega) (by omega)
  rw [← e0] at ndc nde nda ndb
  have hN1 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  rw [← e]
  refine isHamiltonDecomposableInto (p₁ := alt (d + (q : ZMod N)) (d + (q : ZMod N)))
    (q₁ := alt d (d + ((2 * q : ℕ) : ZMod N)))
    (p₂ := alt (d + ((2 * q - p : ℕ) : ZMod N)) d)
    (q₂ := alt (d + ((2 * q : ℕ) : ZMod N)) (d + (p : ZMod N))) hC hD hd hx
    (.inl hN1) ?_ ?_ ?_ ?_ ?_ ?_
  · intro g; unfold alt; split_ifs
    exacts [w2, w1]
  · intro g; unfold alt; split_ifs
    exacts [w3.symm, w4]
  · intro g
    rcases alt_succ d (d + ((2 * q : ℕ) : ZMod N)) g with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> simp only [alt, ite_self, ne_eq, Sym2.eq_iff] <;> tauto
  · intro g
    unfold alt
    rcases Nat.mod_two_eq_zero_or_one g with h | h
    · simp only [h, show (g + 1) % 2 = 1 by omega, ite_true, one_ne_zero, ite_false, ne_eq,
        Sym2.eq_iff]
      tauto
    · simp only [h, show (g + 1) % 2 = 0 by omega, ite_true, one_ne_zero, ite_false, ne_eq,
        Sym2.eq_iff]
      tauto
  · intro g; unfold alt
    split_ifs
    · exact ⟨nca, ncb, nda, ndb⟩
    · exact ⟨ndc.symm, nec.symm, ndb.symm, neb.symm⟩
  · intro α F J
    refine ⟨_, fun i hi t => J.all_five (d := d) (e := d + (p : ZMod N)) hx ?_ ?_ ?_ ?_ ?_ ?_ ?_
      i hi t⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨nde, ndc, nda, ndb⟩, ⟨nec, nea, neb⟩, ⟨nca, ncb⟩, nab⟩
    · intro t
      exact ⟨(t - d).val, by simp⟩
    all_goals
      have arc : ∀ i j : ℕ, i < j → j ≤ N → (∀ m, i < m → m < j →
          m ≠ 0 ∧ m ≠ p ∧ m ≠ q ∧ m ≠ 2 * q - p ∧ m ≠ 2 * q) →
          F (x - 1) (d + (i : ZMod N)) = F 0 (d + (j : ZMod N)) := by
        intro i j hij hj hm
        have := J.arc (Z := {d + ((0 : ℕ) : ZMod N), d + (p : ZMod N), d + (q : ZMod N),
          d + ((2 * q - p : ℕ) : ZMod N), d + ((2 * q : ℕ) : ZMod N)}) ?_ (by omega)
          (d + (i : ZMod N)) (j - i - 1) ?_
        · rw [this, nsmul_one, add_assoc, ← Nat.cast_add, show i + (j - i - 1 + 1) = j by omega]
        · intro g; rw [← e0]; unfold alt; split_ifs <;> simp
        · intro m h1 h2 h3
          rw [nsmul_one, add_assoc, ← Nat.cast_add] at h3
          obtain ⟨m0, m1, m2, m3, m4⟩ := hm (i + m) (by omega) (by omega)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
          rcases h3 with h3 | h3 | h3 | h3 | h3
          · exact m0 (inj _ _ (by omega) (by omega) h3)
          · exact m1 (inj _ _ (by omega) (by omega) h3)
          · exact m2 (inj _ _ (by omega) (by omega) h3)
          · exact m3 (inj _ _ (by omega) (by omega) h3)
          · exact m4 (inj _ _ (by omega) (by omega) h3)
    · have := arc 0 p hp (by omega) (by omega)
      rwa [← e0] at this
    · exact arc p q hpq (by omega) (by omega)
    · exact arc q (2 * q - p) (by omega) (by omega) (by omega)
    · exact arc (2 * q - p) (2 * q) (by omega) (by omega) (by omega)
    · have := arc (2 * q) N hq le_rfl (by omega)
      rwa [ZMod.natCast_self, add_zero] at this

/-- The six places of the exceptional layer: all one component. -/
theorem all_six {α : Type*} {F : ℕ → ZMod 6 → α} {x : ℕ} (hx : 2 ≤ x)
    (J : Joined F x 1 (alt 0 4) (alt 5 3) (alt 2 0) (alt 3 1)) (i : ℕ) (hi : i < x) (t : ZMod 6) :
    F i t = F 0 4 := by
  have ev : ∀ g, g + 1 < x → g % 2 = 0 → F g 0 = F g 5 ∧ F (g + 1) 0 = F (g + 1) 5 ∧
      F g 2 = F g 3 ∧ F (g + 1) 2 = F (g + 1) 3 ∧ F g 1 = F (g + 1) 1 ∧ F g 4 = F (g + 1) 4 :=
    fun g hg h => by
      have h1 := J.one g hg
      have h2 := J.one' g hg
      have h3 := J.two g hg
      have h4 := J.two' g hg
      have h5 := J.vert g hg 1
      have h6 := J.vert g hg 4
      simp only [alt, h, ite_true] at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5 (by decide) (by decide) (by decide) (by decide),
        h6 (by decide) (by decide) (by decide) (by decide)⟩
  have od : ∀ g, g + 1 < x → g % 2 = 1 → F g 4 = F g 3 ∧ F (g + 1) 4 = F (g + 1) 3 ∧
      F g 0 = F g 1 ∧ F (g + 1) 0 = F (g + 1) 1 ∧ F g 2 = F (g + 1) 2 ∧ F g 5 = F (g + 1) 5 :=
    fun g hg h => by
      have h1 := J.one g hg
      have h2 := J.one' g hg
      have h3 := J.two g hg
      have h4 := J.two' g hg
      have h5 := J.vert g hg 2
      have h6 := J.vert g hg 5
      simp only [alt, h, one_ne_zero, ite_false] at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5 (by decide) (by decide) (by decide) (by decide),
        h6 (by decide) (by decide) (by decide) (by decide)⟩
  have link : ∀ i, i + 2 < x → F (i + 1) 2 = F (i + 1) 4 ∧ F (i + 1) 3 = F (i + 1) 4 ∧
      F (i + 1) 5 = F (i + 1) 1 ∧ F (i + 1) 0 = F (i + 1) 1 := fun i hi => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h1 := ev i (by omega) h
      have h2 := od (i + 1) (by omega) (by omega)
      grind
    · have h1 := od i (by omega) h
      have h2 := ev (i + 1) (by omega) (by omega)
      grind
  have mid : ∀ i, i + 1 < x → (i % 2 = 0 → F (i + 1) 4 = F 0 4 ∧ F (i + 1) 1 = F 0 1) ∧
      (i % 2 = 1 → F (i + 1) 2 = F 0 4 ∧ F (i + 1) 5 = F 0 1) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := ev 0 hi rfl
      exact ⟨fun _ => ⟨this.2.2.2.2.2.symm, this.2.2.2.2.1.symm⟩, by omega⟩
    | succ i ih =>
      intro hi
      have l := link i (by omega)
      have ih := ih (by omega)
      constructor
      · intro h
        have := ev (i + 1) hi h
        have := ih.2 (by omega)
        grind
      · intro h
        have := od (i + 1) hi h
        have := ih.1 (by omega)
        grind
  have ends : ∀ t, F 0 t = F 0 4 ∧ F (x - 1) t = F 0 4 := by
    have r0 := J.wrap 0
    have r1 := J.wrap 1
    have r2 := J.wrap 2
    have r3 := J.wrap 3
    have r4 := J.wrap 4
    have r5 := J.wrap 5
    rw [show (0 : ZMod 6) + 1 = 1 by decide] at r0
    rw [show (1 : ZMod 6) + 1 = 2 by decide] at r1
    rw [show (2 : ZMod 6) + 1 = 3 by decide] at r2
    rw [show (3 : ZMod 6) + 1 = 4 by decide] at r3
    rw [show (4 : ZMod 6) + 1 = 5 by decide] at r4
    rw [show (5 : ZMod 6) + 1 = 0 by decide] at r5
    obtain ⟨X, rfl⟩ : ∃ X, x = X + 2 := ⟨x - 2, by omega⟩
    have h0 := ev 0 (by omega) rfl
    have m := mid X (by omega)
    simp only [show X + 2 - 1 = X + 1 by omega] at *
    have : (F 0 0 = F 0 4 ∧ F 0 1 = F 0 4 ∧ F 0 2 = F 0 4 ∧ F 0 3 = F 0 4 ∧ F 0 5 = F 0 4) ∧
        F (X + 1) 0 = F 0 4 ∧ F (X + 1) 1 = F 0 4 ∧ F (X + 1) 2 = F 0 4 ∧ F (X + 1) 3 = F 0 4 ∧
        F (X + 1) 4 = F 0 4 ∧ F (X + 1) 5 = F 0 4 := by
      rcases Nat.mod_two_eq_zero_or_one X with h | h
      · have h1 := ev X (by omega) h
        have := m.1 h
        grind
      · have h1 := od X (by omega) h
        have := m.2 h
        grind
    intro t
    fin_cases t
    exacts [⟨this.1.1, this.2.1⟩, ⟨this.1.2.1, this.2.2.1⟩, ⟨this.1.2.2.1, this.2.2.2.1⟩,
      ⟨this.1.2.2.2.1, this.2.2.2.2.1⟩, ⟨rfl, this.2.2.2.2.2.1⟩,
      ⟨this.1.2.2.2.2, this.2.2.2.2.2.2⟩]
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact (ends t).1
  rcases Nat.lt_or_ge (i + 1) x with h1 | h1
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have l := link j (by omega)
    have m := mid j (by omega)
    have o := (ends 1).1
    have : F (j + 1) 0 = F 0 4 ∧ F (j + 1) 1 = F 0 4 ∧ F (j + 1) 2 = F 0 4 ∧
        F (j + 1) 3 = F 0 4 ∧ F (j + 1) 4 = F 0 4 ∧ F (j + 1) 5 = F 0 4 := by
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · have := m.1 h; grind
      · have := m.2 h; grind
    fin_cases t
    exacts [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  · obtain rfl : i = x - 1 := by omega
    exact (ends t).2

end layered

end ColourSwitch
