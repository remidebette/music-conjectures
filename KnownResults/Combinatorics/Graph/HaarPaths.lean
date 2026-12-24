module

public import KnownResults.Combinatorics.Graph.ArcTransitiveHaar
public import KnownResults.Combinatorics.Graph.DihedralHamiltonian
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# Joining Hamilton paths of Haar graphs coset by coset

The Haar graph of a set `S` in an abelian group `A` has two copies of `A` as vertices, `x` in the
first being joined to `y` in the second when `y - x ∈ S` (for `ZMod n`, `SimpleGraph.cyclicHaar`).
A path from the first copy to the second is written as the list of its pairs `(x, y)`
(`HaarPath`), with the sets of vertices it visits in each copy.

* `HaarPath.append`, `HaarPath.translate`: two paths joined by an edge, and a path moved.
* `HaarPath.ends S B`: the ends of the paths from `0` that visit exactly the component of `0`, for a
  subgroup `B` that contains the differences of `S`.
* **`HaarPath.mem_ends_of_folds`**: if every element of the right coset of `B` is a sum of `l` ends
  for `S`, and one more offset `s` needs at least `l` steps to return to `B`, then every element of
  the coset of `s` is an end for `S` with `s` added.
* `HaarPath.exists_of_seq`, `HaarPath.rotate`: a path that uses the edge of one offset at every
  other step, and Pósa's rotation (L. Pósa, "Hamiltonian circuits in random graphs", Discrete Math.
  14 (1976) 359–364).
* `HaarPath.isHamiltonian_cyclicHaar`: a path that visits everything and ends next to its start
  gives a Hamiltonian cycle.

**Source.** J. Chen, J. Ou, Y.-L. Qin, B. Xia and K. Yuan, "Hamilton cycles in generalized dihedral
Cayley graphs and digraphs", preprint, [arXiv:1810.13311](https://arxiv.org/abs/1810.13311) (v3),
Construction 2.4 and Lemma 2.5, pp. 4–5. They move `S` into `B` first; here `S` lies in any coset.
-/

@[expose] public section

variable {A : Type*} [AddCommGroup A]

/-- A path of the Haar graph of `S` from `a` in the first copy to `b` in the second, as the list of
its pairs, which visits exactly `X` in the first copy and `Y` in the second. -/
structure HaarPath (S X Y : Set A) (a b : A) (l : List (A × A)) : Prop where
  edge : ∀ p ∈ l, p.2 - p.1 ∈ S
  chain : l.IsChain fun p q => p.2 - q.1 ∈ S
  nodup_fst : (l.map Prod.fst).Nodup
  nodup_snd : (l.map Prod.snd).Nodup
  mem_fst : ∀ x, x ∈ l.map Prod.fst ↔ x ∈ X
  mem_snd : ∀ y, y ∈ l.map Prod.snd ↔ y ∈ Y
  head : (l.map Prod.fst).head? = some a
  last : (l.map Prod.snd).getLast? = some b

namespace HaarPath

variable {S T X Y X' Y' : Set A} {a b a' b' : A} {l l' : List (A × A)}

theorem mono (h : HaarPath S X Y a b l) (hST : S ⊆ T) : HaarPath T X Y a b l :=
  { h with
    edge := fun p hp => hST (h.edge p hp)
    chain := h.chain.imp fun _ _ hpq => hST hpq }

/-- Two paths joined by an edge from the end of the first to the start of the second. -/
theorem append (h : HaarPath S X Y a b l) (h' : HaarPath S X' Y' a' b' l') (hj : b - a' ∈ S)
    (hX : Disjoint X X') (hY : Disjoint Y Y') :
    HaarPath S (X ∪ X') (Y ∪ Y') a b' (l ++ l') where
  edge p hp := (List.mem_append.1 hp).elim (h.edge p) (h'.edge p)
  chain := by
    refine List.isChain_append.2 ⟨h.chain, h'.chain, fun p hp q hq => ?_⟩
    have h1 := h.last
    have h2 := h'.head
    rw [List.getLast?_map, Option.mem_def.1 hp] at h1
    rw [List.head?_map, Option.mem_def.1 hq] at h2
    simp only [Option.map_some, Option.some.injEq] at h1 h2
    rwa [h1, h2]
  nodup_fst := by
    rw [List.map_append]
    exact h.nodup_fst.append h'.nodup_fst fun x hx hx' =>
      Set.disjoint_left.1 hX ((h.mem_fst x).1 hx) ((h'.mem_fst x).1 hx')
  nodup_snd := by
    rw [List.map_append]
    exact h.nodup_snd.append h'.nodup_snd fun x hx hx' =>
      Set.disjoint_left.1 hY ((h.mem_snd x).1 hx) ((h'.mem_snd x).1 hx')
  mem_fst x := by rw [List.map_append, List.mem_append, h.mem_fst, h'.mem_fst]; rfl
  mem_snd x := by rw [List.map_append, List.mem_append, h.mem_snd, h'.mem_snd]; rfl
  head := by rw [List.map_append, List.head?_append, h.head]; rfl
  last := by rw [List.map_append, List.getLast?_append, h'.last]; rfl

/-- A path moved by `c`. -/
theorem translate (h : HaarPath S X Y a b l) (c : A) :
    HaarPath S {x | x - c ∈ X} {y | y - c ∈ Y} (a + c) (b + c)
      (l.map fun p => (p.1 + c, p.2 + c)) where
  edge p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simpa using h.edge q hq
  chain := by
    rw [List.isChain_map]
    exact h.chain.imp fun p q hpq => by simpa using hpq
  nodup_fst := by
    have : (l.map fun p => (p.1 + c, p.2 + c)).map Prod.fst = (l.map Prod.fst).map (· + c) := by
      simp
    rw [this]; exact h.nodup_fst.map (add_left_injective c)
  nodup_snd := by
    have : (l.map fun p => (p.1 + c, p.2 + c)).map Prod.snd = (l.map Prod.snd).map (· + c) := by
      simp
    rw [this]; exact h.nodup_snd.map (add_left_injective c)
  mem_fst x := by
    rw [Set.mem_ofPred_eq, ← h.mem_fst]
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    exact exists_congr fun p => and_congr_right fun _ => eq_sub_iff_add_eq.symm
  mem_snd x := by
    rw [Set.mem_ofPred_eq, ← h.mem_snd]
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    exact exists_congr fun p => and_congr_right fun _ => eq_sub_iff_add_eq.symm
  head := by
    have := h.head
    rw [List.head?_map] at this ⊢
    rw [List.head?_map, Option.map_map]
    cases hl : l.head? <;> simp_all
  last := by
    have := h.last
    rw [List.getLast?_map] at this ⊢
    rw [List.getLast?_map, Option.map_map]
    cases hl : l.getLast? <;> simp_all

/-- The ends of the paths from `0` that visit `B` in the first copy and one coset of `B` in the
second. When `B` is generated by the differences of `S`, this is the component of `0`. -/
def ends (S : Set A) (B : AddSubgroup A) : Set A :=
  {b | ∃ l, HaarPath S B {y | y - b ∈ B} 0 b l}

theorem ends_mono {B : AddSubgroup A} (hST : S ⊆ T) : ends S B ⊆ ends T B :=
  fun _ ⟨l, hl⟩ => ⟨l, hl.mono hST⟩

/-- An end is in the coset of `B` that contains `S`. -/
theorem sub_mem_of_mem_ends {B : AddSubgroup A} {r b : A} (hS : ∀ s ∈ S, s - r ∈ B)
    (hb : b ∈ ends S B) : b - r ∈ B := by
  obtain ⟨l, hl⟩ := hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hl.last)
  have h1 : p.1 ∈ B := (hl.mem_fst _).1 (List.mem_map_of_mem hp)
  have := B.add_mem (hS _ (hl.edge p hp)) h1
  rwa [show p.2 - p.1 - r + p.1 = p.2 - r by abel] at this

/-- Every element of the coset `l • r + B` is a sum of `l` elements of `E`. -/
def Folds (E : Set A) (B : AddSubgroup A) (r : A) (l : ℕ) : Prop :=
  ∀ x, x - l • r ∈ B → ∃ L : List A, L.length = l ∧ (∀ b ∈ L, b ∈ E) ∧ L.sum = x

theorem Folds.succ {E : Set A} {B : AddSubgroup A} {r e : A} {l : ℕ} (h : Folds E B r l)
    (he : e ∈ E) (her : e - r ∈ B) : Folds E B r (l + 1) := fun x hx => by
  obtain ⟨L, hL, hLE, hs⟩ := h (x - e) (by
    have := B.sub_mem hx her
    rwa [show x - (l + 1) • r - (e - r) = x - e - l • r by rw [add_smul, one_smul]; abel] at this)
  exact ⟨e :: L, by simp [hL], by simpa [he] using hLE, by simp [hs]⟩

theorem Folds.mono {E : Set A} {B : AddSubgroup A} {r e : A} {l m : ℕ} (h : Folds E B r l)
    (hlm : l ≤ m) (he : e ∈ E) (her : e - r ∈ B) : Folds E B r m := by
  induction hlm with
  | refl => exact h
  | step _ ih => exact ih.succ he her

/-- **Paths joined through successive cosets**: from ends `b₀, b₁, …` for `S`, and an offset `s`
whose first multiples `i • (s - r)` are not in `B`, a path that visits as many cosets as there are
ends, and ends at their sum minus `s` once for each joining edge. -/
theorem exists_join {B : AddSubgroup A} {r s : A} (hS : ∀ t ∈ S, t - r ∈ B) (hsT : s ∈ T)
    (hST : S ⊆ T) :
    ∀ L : List A, L ≠ [] → (∀ b ∈ L, b ∈ ends S B) →
      (∀ i, 0 < i → i < L.length → i • (s - r) ∉ B) →
      ∃ l, HaarPath T {x | ∃ i < L.length, x + i • (s - r) ∈ B}
        {y | ∃ i < L.length, y - r + i • (s - r) ∈ B} 0 (L.sum - (L.length - 1) • s) l := by
  intro L
  induction L using List.reverseRecOn with
  | nil => exact fun h => absurd rfl h
  | append_singleton L b ih =>
    intro _ hb hi
    obtain ⟨l₁, h₁⟩ := hb b (by simp)
    have hbr := sub_mem_of_mem_ends hS (hb b (by simp))
    rcases eq_or_ne L [] with rfl | hL
    · refine ⟨l₁, ?_⟩
      convert h₁.mono hST using 1
      · ext x; simp
      · ext y
        simp only [List.nil_append, List.length_singleton, Nat.lt_one_iff, exists_eq_left,
          zero_smul, add_zero, Set.mem_ofPred_eq]
        exact ⟨fun h => by simpa using B.sub_mem h hbr, fun h => by simpa using B.add_mem h hbr⟩
      · simp
    obtain ⟨l₀, h₀⟩ := ih hL (fun c hc => hb c (by simp [hc]))
      fun i h0 h1 => hi i h0 (by simp; omega)
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
    set k := L.length with hk
    -- the sum of the ends is in the coset `k • r + B`
    have hsum : L.sum - k • r ∈ B := by
      rw [hk]
      have hc : ∀ c ∈ L, c - r ∈ B := fun c hc => sub_mem_of_mem_ends hS (hb c (by simp [hc]))
      clear * - hc
      induction L with
      | nil => simp
      | cons c L ih =>
        have := B.add_mem (hc c (by simp)) (ih fun d hd => hc d (by simp [hd]))
        rwa [show c - r + (L.sum - L.length • r) = (c :: L).sum - (c :: L).length • r by
          simp only [List.sum_cons, List.length_cons, add_smul, one_smul]; abel] at this
    set c := L.sum - k • s with hcdef
    have hcB : c + k • (s - r) ∈ B := by
      rw [hcdef, smul_sub]; simpa using hsum
    have h₂ := (h₁.mono hST).translate c
    have hjoin : L.sum - (k - 1) • s - (0 + c) ∈ T := by
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have : L.sum - (k - 1) • s - (0 + c) = s := by
        rw [hcdef, hj, Nat.add_sub_cancel, add_smul, one_smul]; abel
      rwa [this]
    have hdis : ∀ z, (∃ i < k, z + i • (s - r) ∈ B) → z + k • (s - r) ∉ B := by
      rintro z ⟨i, hik, h⟩ h'
      refine hi (k - i) (by omega) (by simp; omega) ?_
      have := B.sub_mem h' h
      obtain ⟨j, hj⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
      rw [hj, add_smul] at this
      rw [hj, Nat.add_sub_cancel_left]
      simpa using this
    have hX : ∀ x, x - c ∈ B ↔ x + k • (s - r) ∈ B := fun x => by
      rw [show x + k • (s - r) = x - c + (c + k • (s - r)) by abel]
      exact (B.add_mem_cancel_right hcB).symm
    have hY : ∀ y, y - c - b ∈ B ↔ y - r + k • (s - r) ∈ B := fun y => by
      rw [show y - r + k • (s - r) = y - c - b + ((c + k • (s - r)) + (b - r)) by abel]
      exact (B.add_mem_cancel_right (B.add_mem hcB hbr)).symm
    refine ⟨l₀ ++ l₁.map fun p => (p.1 + c, p.2 + c), ?_⟩
    convert h₀.append h₂ hjoin ?_ ?_ using 1
    · ext x
      simp only [List.length_append, List.length_singleton, Set.mem_ofPred_eq, Set.mem_union,
        SetLike.mem_coe, hX, ← hk, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
        exists_eq_left]
    · ext y
      simp only [List.length_append, List.length_singleton, Set.mem_ofPred_eq, Set.mem_union,
        hY, ← hk, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
    · simp only [List.sum_append, List.sum_singleton, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, ← hk, hcdef]
      abel
    · exact Set.disjoint_left.2 fun x hx hx' => hdis x hx ((hX x).1 hx')
    · exact Set.disjoint_left.2 fun y hy hy' => hdis _ hy ((hY y).1 hy')

/-- **One more offset** (Lemma 2.5(a), p. 5 of the preprint). Let `B` contain the differences of `S`,
let `m` be the number of steps `s - r` needs to return to `B`, and `C` the subgroup they generate.
If `l ≤ m` and every element of the coset is a sum of `l` ends for `S`, then every element of
`s + B` is an end for `S` with `s` added. -/
theorem mem_ends_of_folds {B C : AddSubgroup A} {r s x : A} {l m : ℕ}
    (hS : ∀ t ∈ S, t - r ∈ B) (hsT : s ∈ T) (hST : S ⊆ T) (hm : 0 < m) (hms : m • (s - r) ∈ B)
    (hmin : ∀ i, 0 < i → i < m → i • (s - r) ∉ B)
    (hC : ∀ z, z ∈ C ↔ ∃ i < m, z + i • (s - r) ∈ B)
    (hne : (ends S B).Nonempty) (hf : Folds (ends S B) B r l) (hlm : l ≤ m) (hx : x - s ∈ B) :
    x ∈ ends T C := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨L, hL, hLE, hsum⟩ := hf.mono hlm he (sub_mem_of_mem_ends hS he) (x + (m - 1) • s) (by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have := B.add_mem hx hms
    rwa [show x - s + (j + 1) • (s - r) = x + (j + 1 - 1) • s - (j + 1) • r by
      rw [Nat.add_sub_cancel, smul_sub, add_smul j 1 s, one_smul]; abel] at this)
  obtain ⟨p, hp⟩ := exists_join hS hsT hST L (List.ne_nil_of_length_pos (by omega)) hLE
    (by rwa [hL])
  rw [hL, hsum, add_sub_cancel_right] at hp
  refine ⟨p, ?_⟩
  convert hp using 1
  · ext z; exact hC z
  · have hxr : x - r ∈ C := by
      rw [show x - r = x - s + (s - r) by abel]
      refine C.add_mem ((hC _).2 ⟨0, hm, by simpa using hx⟩) ?_
      refine (hC _).2 ⟨m - 1, by omega, ?_⟩
      rwa [← succ_nsmul', Nat.sub_add_cancel hm]
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hC, ← C.add_mem_cancel_right hxr]
    simp

/-- A path along a sequence `y` with every pair `(y i, y i + u)`: an injective sequence in a finite
subgroup `C`, as long as `C` is large, whose steps are differences of `u` and an offset. -/
theorem exists_of_seq {C : AddSubgroup A} [Finite C] {u : A} {N : ℕ} (hu : u ∈ S) (y : ℕ → A)
    (h0 : y 0 = 0) (hN : N + 1 = Nat.card C) (hC : ∀ i ≤ N, y i ∈ C)
    (hinj : ∀ i ≤ N, ∀ j ≤ N, y i = y j → i = j)
    (hstep : ∀ i < N, y i + u - y (i + 1) ∈ S) :
    ∃ l, HaarPath S C {z | z - (y N + u) ∈ C} 0 (y N + u) l ∧ ∀ x ∈ C, (x, x + u) ∈ l := by
  classical
  have hsurj : ∀ x ∈ C, ∃ i ≤ N, y i = x := by
    have : Fintype C := Fintype.ofFinite C
    let f : Fin (N + 1) → C := fun i => ⟨y i, hC i (by omega)⟩
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j h => Fin.ext (hinj i (by omega) j (by omega) (congrArg Subtype.val h)), ?_⟩
      rw [Fintype.card_fin, hN, Nat.card_eq_fintype_card]
    intro x hx
    obtain ⟨i, hi⟩ := hf.2 ⟨x, hx⟩
    exact ⟨i, by omega, congrArg Subtype.val hi⟩
  have hfst : ((List.range (N + 1)).map fun i => (y i, y i + u)).map Prod.fst =
      (List.range (N + 1)).map y := by simp
  have hsnd : ((List.range (N + 1)).map fun i => (y i, y i + u)).map Prod.snd =
      ((List.range (N + 1)).map y).map (· + u) := by simp
  have hnd : ((List.range (N + 1)).map y).Nodup :=
    List.nodup_range.map_on fun i hi j hj h =>
      hinj i (by simpa [Nat.lt_succ_iff] using hi) j (by simpa [Nat.lt_succ_iff] using hj) h
  have hmem : ∀ x, x ∈ (List.range (N + 1)).map y ↔ x ∈ C := fun x => by
    simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hC i hi, hsurj x⟩
  refine ⟨(List.range (N + 1)).map fun i => (y i, y i + u),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hu]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simpa using hstep i (by simpa using hi)
  · rw [hfst]; exact hnd
  · rw [hsnd]; exact hnd.map (add_left_injective u)
  · rw [hfst]; exact hmem
  · intro z
    rw [hsnd, Set.mem_ofPred_eq, List.mem_map, ← C.add_mem_cancel_right (hC N le_rfl)]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using (hmem x).1 hx
    · intro h
      exact ⟨z - u, (hmem _).2 (by simpa [sub_add_eq_sub_sub, sub_right_comm] using h), by simp⟩
  · rw [hfst, List.head?_map, List.head?_range]; simp [h0]
  · rw [hsnd, List.map_map, List.range_succ]; simp
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := hsurj x hx
    exact List.mem_map.2 ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩

/-- The part of a path after a pivot, run backwards. -/
private theorem exists_reverse {y : A} : ∀ (l : List (A × A)) (x₀ x b : A),
    (∀ p ∈ l, p.2 - p.1 ∈ S) → (((x₀, y) :: l).IsChain fun p q => p.2 - q.1 ∈ S) →
      (((x₀, y) :: l).map Prod.snd).getLast? = some b → b - x ∈ S →
      ∃ l' : List (A × A), (∀ p ∈ l', p.2 - p.1 ∈ S) ∧ (l'.IsChain fun p q => p.2 - q.1 ∈ S) ∧
        (l'.map Prod.fst).Perm (x :: l.map Prod.fst) ∧
        (l'.map Prod.snd).Perm (y :: l.map Prod.snd) ∧
        (l'.map Prod.fst).head? = some x ∧ (l'.map Prod.snd).getLast? = some y := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro x₀ x b _ _ hb hx
    obtain rfl : y = b := by simpa using hb
    exact ⟨[(x, y)], by simpa using hx, List.isChain_singleton _, by simp, by simp, rfl, rfl⟩
  | append_singleton l q ih =>
    obtain ⟨z, w⟩ := q
    intro x₀ x b he hc hb hx
    obtain rfl : w = b := by
      rw [← List.cons_append, List.map_append, List.getLast?_append] at hb
      simpa using hb
    rw [← List.cons_append, List.isChain_append] at hc
    obtain ⟨p, hp⟩ : ∃ p, ((x₀, y) :: l).getLast? = some p :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := ih x₀ z p.2 (fun p hp => he p (by simp [hp])) hc.1
      (by rw [List.getLast?_map, hp]; rfl) (hc.2.2 p hp (z, w) (by simp))
    refine ⟨(x, w) :: l', ?_, ?_, ?_, ?_, by simp, ?_⟩
    · rintro r (_ | ⟨_, hr⟩)
      · exact hx
      · exact h1 r hr
    · refine List.isChain_cons.2 ⟨fun r hr => ?_, h2⟩
      rw [List.head?_map, Option.mem_def.1 hr] at h5
      simp only [Option.map_some, Option.some.injEq] at h5
      rw [h5]
      exact he (z, w) (by simp)
    · simp only [List.map_cons, List.map_append, List.map_nil]
      exact (h3.trans (List.perm_append_singleton _ _).symm).cons _
    · simp only [List.map_cons, List.map_append, List.map_nil]
      rw [← List.cons_append]
      exact (h4.cons _).trans (List.perm_append_singleton _ _).symm
    · rw [List.map_cons, List.getLast?_cons, h6]; rfl

/-- **Pósa's rotation**: when the end `b` is next to the `x` of a pair `(x, y)`, the part of the
path after `x` can be run backwards, and the path then ends at `y`. -/
theorem rotate (h : HaarPath S X Y a b l) {x y : A} (hp : (x, y) ∈ l) (hx : b - x ∈ S) :
    ∃ l', HaarPath S X Y a y l' := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
  have hc := List.isChain_append.1 h.chain
  have hlast := h.last
  rw [List.map_append, List.getLast?_append, List.map_cons, List.getLast?_cons, Option.some_or]
    at hlast
  obtain ⟨l', h1, h2, h3, h4, h5, h6⟩ := exists_reverse (y := y) l₂ x x b
    (fun p hp => h.edge p (by simp [hp])) hc.2.1 (by rw [List.map_cons, List.getLast?_cons, hlast])
    hx
  have p1 : ((l₁ ++ l').map Prod.fst).Perm ((l₁ ++ (x, y) :: l₂).map Prod.fst) := by
    simpa using h3.append_left _
  have p2 : ((l₁ ++ l').map Prod.snd).Perm ((l₁ ++ (x, y) :: l₂).map Prod.snd) := by
    simpa using h4.append_left _
  refine ⟨l₁ ++ l', ?_, ?_, p1.nodup_iff.2 h.nodup_fst, p2.nodup_iff.2 h.nodup_snd,
    fun z => p1.mem_iff.trans (h.mem_fst z), fun z => p2.mem_iff.trans (h.mem_snd z), ?_, ?_⟩
  · intro p hp
    exact (List.mem_append.1 hp).elim (fun hp => h.edge p (by simp [hp])) (h1 p)
  · refine List.isChain_append.2 ⟨hc.1, h2, fun p hp q hq => ?_⟩
    rw [List.head?_map, Option.mem_def.1 hq] at h5
    simp only [Option.map_some, Option.some.injEq] at h5
    rw [h5]
    exact hc.2.2 p hp (x, y) (by simp)
  · have := h.head
    rw [List.map_append, List.head?_append] at this ⊢
    rw [h5]; simpa using this
  · rw [List.map_append, List.getLast?_append, h6]; rfl

/-- The vertices of a path, in order. -/
def toVertices {n : ℕ} (l : List (ZMod n × ZMod n)) : List (ZMod n ⊕ ZMod n) :=
  l.flatMap fun p => [.inl p.1, .inr p.2]

theorem isChain_toVertices {n : ℕ} {S : Set (ZMod n)} : ∀ {l : List (ZMod n × ZMod n)},
    (∀ p ∈ l, p.2 - p.1 ∈ S) → (l.IsChain fun p q => p.2 - q.1 ∈ S) →
      (toVertices l).IsChain (SimpleGraph.cyclicHaar S).Adj
  | [], _, _ => .nil
  | [p], h, _ => List.isChain_pair.2 (h p (by simp))
  | p :: q :: l, h, hc => by
    have ih := isChain_toVertices (l := q :: l) (fun x hx => h x (by simp [hx]))
      (List.isChain_cons_cons.1 hc).2
    exact List.isChain_cons_cons.2 ⟨h p (by simp),
      List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 hc).1, ih⟩⟩

/-- **A path that visits everything and ends next to its start gives a Hamiltonian cycle**
(Lemma 2.5(b), p. 5 of the preprint, for `ZMod n`). -/
theorem isHamiltonian_cyclicHaar {n : ℕ} [NeZero n] (hn : 2 ≤ n) {S : Set (ZMod n)} {s : ZMod n}
    (hs : s ∈ S) (h : s ∈ ends S (⊤ : AddSubgroup (ZMod n))) :
    (SimpleGraph.cyclicHaar S).IsHamiltonian := by
  obtain ⟨l, hl⟩ := h
  have hmem : ∀ v : ZMod n ⊕ ZMod n, v ∈ toVertices l := by
    rintro (x | y)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hl.mem_fst x).2 trivial)
      exact List.mem_flatMap.2 ⟨p, hp, by simp⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hl.mem_snd y).2 (AddSubgroup.mem_top _))
      exact List.mem_flatMap.2 ⟨p, hp, by simp⟩
  have hl0 : l.length = n := by
    have := (List.toFinset_card_of_nodup hl.nodup_fst).symm
    rw [List.length_map, Finset.eq_univ_of_forall fun x =>
      List.mem_toFinset.2 ((hl.mem_fst x).2 trivial), Finset.card_univ, ZMod.card] at this
    exact this
  have hlen : (toVertices l).length = Fintype.card (ZMod n ⊕ ZMod n) := by
    simp [toVertices, List.length_flatMap, hl0, ZMod.card, mul_two]
  have hnd : (toVertices l).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup, Multiset.coe_card, hlen,
      Finset.eq_univ_of_forall fun v => Multiset.mem_toFinset.2 (hmem v), Finset.card_univ]
  have hchain := isChain_toVertices hl.edge hl.chain
  have h2 : 2 ≤ (toVertices l).length := by
    rw [hlen, Fintype.card_sum, ZMod.card]; omega
  refine DihedralHamiltonian.isHamiltonian_of_cyclicList _ hnd hlen
    (by rw [hlen, Fintype.card_sum, ZMod.card]; omega) fun q hq => ?_
  obtain ⟨i, hi, rfl⟩ := BrickHamiltonian.mem_zip_rotate_iff_exists_getElem.1 hq
  rcases Nat.lt_or_ge (i + 1) (toVertices l).length with h1 | h1
  · simpa [Nat.mod_eq_of_lt h1] using List.isChain_iff_getElem.1 hchain i h1
  · -- the closing edge
    have hfirst : (toVertices l)[0]? = some (.inl 0) := by
      obtain ⟨p, l', rfl⟩ : ∃ p l', l = p :: l' := List.exists_cons_of_length_pos (by omega)
      have := hl.head
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at this
      simp [toVertices, this]
    have hlast : (toVertices l).getLast? = some (.inr s) := by
      obtain ⟨l', p, rfl⟩ : ∃ l' p, l = l' ++ [p] :=
        ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
      have := hl.last
      simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
        List.getLast?_singleton, Option.some_or, Option.some.injEq] at this
      simp [toVertices, this]
    obtain rfl : i = (toVertices l).length - 1 := by omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at hlast
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hfirst
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ (toVertices l).length), Nat.mod_self, hlast,
      hfirst]
    simpa [SimpleGraph.cyclicHaar] using hs

end HaarPath
