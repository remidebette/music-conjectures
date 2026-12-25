module

public import MusicConjectures.Paths.BackbiteBlocks

/-!
# One more joint, from a tree of certificates

A Hamiltonian path with `J` joints relative to a loop `D` is made of `J + 1` blocks, stretches of `D`
(`Blocks.exists_blocks_long`). The loop goes from the last vertex of a block to an end of another one, so it meets the
blocks in some order, each in one of two directions. A **tree** holds the certificates of
`BackbiteBlocks`: it follows the loop block by block, and a branch ends in a leaf as soon as the edges met are
enough for a certificate. When all are accepted, `J` joints are never too many as soon as
`J - 1` are not (`Blocks.succ_of_tree`).

The path is taken with a longest stretch of `D` in it as long as possible
(`LoopsLinked.succ_of_measure`), and a leaf has one certificate for each block that may be that stretch; when
the longest stretch is not needed, it has one certificate only.
-/

@[expose] public section

namespace Backbite

open List SimpleGraph HamCycles

namespace Blocks

/-- Certificates for all the orders in which the loop meets the blocks. -/
inductive Tree where
  /-- the edges of the loop met so far are enough: one certificate for each choice of the longest
  stretch -/
  | leaf (cs : List Cert)
  /-- the next block of the loop, and its direction -/
  | node (ts : List Tree)

/-- The state at the start: `n` blocks in the order of the path. -/
def start (n : ℕ) (edges : List (ℕ × ℕ × Bool)) (long : List ℕ) : State where
  m := n
  edges := edges ++ (range (n - 1)).map fun i => (2 * i + 1, 2 * (i + 1), false)
  single := []
  path := (range n).map (2 * ·)
  long := long

/-- The states at the start, one for each block that may be the longest (`b`), or one. -/
def starts (b : Bool) (n : ℕ) (edges : List (ℕ × ℕ × Bool)) : List State :=
  if b then (range n).map fun i => start n edges [2 * i] else [start n edges []]

mutual
/-- The tree holds good certificates for all the orders that start as given: the blocks left, the first
item, the last one, and the edges of the loop met so far. -/
def checkTree (b : Bool) (J n : ℕ) : List ℕ → ℕ → ℕ → List (ℕ × ℕ × Bool) → Tree → Bool
  | left, f, e, es, .leaf cs =>
    checkAll J (starts b n (if left.isEmpty then (opp e, f, true) :: es else es)) cs
  | left, f, e, es, .node ts =>
    !left.isEmpty && checkTrees b J n left f e es (left.flatMap fun s => [2 * s, 2 * s + 1]) ts
/-- One tree for each next item. -/
def checkTrees (b : Bool) (J n : ℕ) : List ℕ → ℕ → ℕ → List (ℕ × ℕ × Bool) → List ℕ →
    List Tree → Bool
  | _, _, _, _, [], _ => true
  | _, _, _, _, _ :: _, [] => false
  | left, f, e, es, a :: as, t :: ts =>
    checkTree b J n (left.erase (a / 2)) f a ((opp e, a, true) :: es) t &&
      checkTrees b J n left f e es as ts
end

variable {V : Type*} {G D : SimpleGraph V}

/-- A stretch of a loop that holds all the vertices closes up. -/
theorem _root_.Backbite.IsLoop.adj_of_all (hD : IsLoop D) {X : List V} {x y : V}
    (hc : X.IsChain D.Adj) (hnd : X.Nodup) (hall : ∀ v, v ∈ X) (h3 : 3 ≤ X.length)
    (hx : X.head? = some x) (hy : X.getLast? = some y) : D.Adj y x := by
  obtain ⟨X, rfl⟩ := getLast?_eq_some_iff.mp hy
  obtain ⟨p, hp⟩ := exists_last (l := X) (by rintro rfl; simp at h3)
  obtain ⟨w, hwp, hyw⟩ := hD.exists_other y p
  have hwX : w ∈ X := by
    have := hall w
    have := hyw.ne
    grind
  obtain ⟨A, B, rfl⟩ := append_of_mem hwX
  rcases eq_or_ne A [] with rfl | hA
  · obtain rfl : w = x := by simpa using hx
    exact hyw
  · have hc' : (A ++ w :: (B ++ [y])).IsChain D.Adj := by simpa using hc
    have hnd' : (A ++ w :: (B ++ [y])).Nodup := by simpa using hnd
    rcases hD.mem_of_interior hc' hnd' hA (by simp) hyw.symm with h | h
    · have := mem_of_getLast? h
      grind
    · rcases B with _ | ⟨c, B⟩
      · simp at hp; exact absurd hp hwp
      · obtain rfl : c = y := by simpa using h
        grind

/-- The loop goes on from the end of a stretch to an end of another block. -/
theorem exists_next_block (hD : IsLoop D) {σ : ℕ → List V} {left : List ℕ} {X : List V} {y : V}
    (hc : X.IsChain D.Adj) (hnd : X.Nodup) (hy : X.getLast? = some y)
    (hall : ∀ v, v ∈ X ∨ ∃ s ∈ left, v ∈ σ s) (hdis : ∀ s ∈ left, ∀ v ∈ σ s, v ∉ X)
    (hσ : ∀ s ∈ left, σ s ≠ [] ∧ (σ s).IsChain D.Adj ∧ (σ s).Nodup) (hleft : left ≠ []) :
    ∃ s ∈ left, ∃ a, (a = 2 * s ∨ a = 2 * s + 1) ∧ ∃ w, ent σ a = some w ∧ D.Adj y w := by
  obtain ⟨w, hw, hyw⟩ : ∃ w, w ∉ X ∧ D.Adj y w := by
    obtain ⟨X, rfl⟩ := getLast?_eq_some_iff.mp hy
    rcases eq_or_ne X [] with rfl | hX
    · obtain ⟨w, hw, h⟩ := hD.exists_other y y
      exact ⟨w, by simpa using hw, h⟩
    · obtain ⟨p, hp⟩ := exists_last hX
      obtain ⟨s, hs⟩ := exists_mem_of_ne_nil _ hleft
      obtain ⟨v, hv⟩ := exists_mem_of_ne_nil _ (hσ s hs).1
      exact hD.exists_exit hc hnd hp (hdis s hs v hv)
  obtain ⟨s, hs, hws⟩ := (hall w).resolve_left hw
  have e1 : (2 * s + 1) / 2 = s := by omega
  have e3 : (2 * s + 1) % 2 = 1 := by omega
  rcases hD.end_of_adj (hσ s hs).2.1 (hσ s hs).2.2 hws (v := y)
    (fun h => hdis s hs y h (mem_of_getLast? hy)) hyw.symm with h | h
  · exact ⟨s, hs, 2 * s, Or.inl rfl, w, by simp [ent, rd, h], hyw⟩
  · exact ⟨s, hs, 2 * s + 1, Or.inr rfl, w, by simp [ent, rd, e1, e3, h], hyw⟩

section Tree

variable {σ : ℕ → List V} {b : Bool} {k n t : ℕ} {l : List V}

/-- The blocks of the path at the start. -/
structure Setup (G D : SimpleGraph V) (σ : ℕ → List V) (b : Bool) (n : ℕ) (l : List V) (t : ℕ) :
    Prop where
  three : 3 ≤ l.length
  ne : ∀ s < n, σ s ≠ []
  chain : ∀ s < n, (σ s).IsChain D.Adj
  nodup : ∀ s < n, (σ s).Nodup
  disj : ∀ s < n, ∀ s' < n, s ≠ s' → ∀ v ∈ σ s, v ∉ σ s'
  adj : ∀ i, i + 1 < n → ∃ u v, ent σ (2 * i + 1) = some u ∧ ent σ (2 * (i + 1)) = some v ∧
    G.Adj u v
  path : flat σ ((range n).map (2 * ·)) = l
  long : b = true → ∃ i < n, (σ i).length = t

theorem Setup.model (H : Setup G D σ b n l t) {es : List (ℕ × ℕ × Bool)} {A : List ℕ}
    (hes : ∀ e ∈ es, ∃ u v, ent σ e.1 = some u ∧ ent σ e.2.1 = some v ∧ G.Adj u v ∧
      (e.2.2 = true → D.Adj u v))
    (hA : A ≠ [] → (flat σ A).IsChain D.Adj ∧ (flat σ A).length = t) :
    Model G D (start n es A) σ l t := by
  refine ⟨H.ne, H.chain, fun e he => ?_, fun s hs => by simp [start] at hs, ?_, H.path, hA⟩
  · rcases mem_append.mp he with he | he
    · exact hes e he
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp he
      obtain ⟨u, v, hu, hv, h⟩ := H.adj i (by have := mem_range.mp hi; omega)
      exact ⟨u, v, hu, hv, h, by simp⟩
  · simp only [start, List.map_map]
    rw [show ((fun x : ℕ => x / 2) ∘ fun x => 2 * x) = id by funext x; simp, List.map_id]

/-- What is known of the loop when some blocks are left: `X` is the stretch met so far. -/
structure Partial (G D : SimpleGraph V) (σ : ℕ → List V) (n : ℕ) (left : List ℕ) (f e : ℕ)
    (es : List (ℕ × ℕ × Bool)) (X : List V) : Prop where
  chain : X.IsChain D.Adj
  nodup : X.Nodup
  first : X ≠ [] ∧ X.head? = ent σ f
  last : X.getLast? = ent σ (opp e)
  all : ∀ v, v ∈ X ∨ ∃ s ∈ left, v ∈ σ s
  disj : ∀ s ∈ left, ∀ v ∈ σ s, v ∉ X
  left : (∀ s ∈ left, s < n) ∧ left.Nodup
  edges : ∀ e ∈ es, ∃ u v, ent σ e.1 = some u ∧ ent σ e.2.1 = some v ∧ G.Adj u v ∧
    (e.2.2 = true → D.Adj u v)

theorem Partial.next {left : List ℕ} {f e : ℕ} {es : List (ℕ × ℕ × Bool)} {X : List V}
    (P : Partial G D σ n left f e es X) (H : Setup G D σ b n l t) (hD : IsLoop D) (hDG : D ≤ G)
    (hleft : left ≠ []) : ∃ a ∈ left.flatMap fun s => [2 * s, 2 * s + 1], ∃ X',
      Partial G D σ n (left.erase (a / 2)) f a ((opp e, a, true) :: es) X' := by
  obtain ⟨y, hy⟩ := exists_last P.first.1
  obtain ⟨s, hs, a, ha, w, hw, hyw⟩ := exists_next_block hD P.chain P.nodup hy P.all P.disj
    (fun s hs => ⟨H.ne s (P.left.1 s hs), H.chain s (P.left.1 s hs), H.nodup s (P.left.1 s hs)⟩)
    hleft
  obtain rfl : a / 2 = s := by omega
  have hsn := P.left.1 _ hs
  have hmem : ∀ v, v ∈ rd σ a ↔ v ∈ σ (a / 2) := by
    intro v; unfold rd; split <;> simp
  have hrd : (rd σ a).Nodup := by
    unfold rd; split
    · exact H.nodup _ hsn
    · exact nodup_reverse.mpr (H.nodup _ hsn)
  obtain ⟨u, hu⟩ := exists_ent (σ := σ) (a := opp a) (by rw [opp_div]; exact H.ne _ hsn)
  refine ⟨a, mem_flatMap.mpr ⟨a / 2, hs, by simpa using ha⟩, X ++ rd σ a, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine isChain_append.mpr ⟨P.chain, isChain_rd (H.chain _ hsn), fun c hc d hd => ?_⟩
    obtain rfl : y = c := by rw [hy] at hc; simpa using hc
    obtain rfl : w = d := by rw [← ent, hw] at hd; simpa using hd
    exact hyw
  · refine nodup_append.mpr ⟨P.nodup, hrd, ?_⟩
    rintro c hc d hd rfl
    exact P.disj _ hs c ((hmem c).mp hd) hc
  · refine ⟨by simp [P.first.1], ?_⟩
    obtain ⟨x, hx⟩ := exists_head P.first.1
    rw [← P.first.2, head?_append, hx]; rfl
  · rw [getLast?_append, getLast?_rd, hu]; rfl
  · intro v
    rcases P.all v with h | ⟨s', hs', h⟩
    · exact Or.inl (mem_append_left _ h)
    · by_cases h' : s' = a / 2
      · subst h'; exact Or.inl (mem_append_right _ ((hmem v).mpr h))
      · exact Or.inr ⟨s', (mem_erase_of_ne h').mpr hs', h⟩
  · intro s' hs' v hv hvX
    obtain ⟨h1, h2⟩ := P.left.2.mem_erase_iff.mp hs'
    rcases mem_append.mp hvX with h | h
    · exact P.disj s' h2 v hv h
    · exact H.disj s' (P.left.1 s' h2) _ hsn h1 v hv ((hmem v).mp h)
  · exact ⟨fun s' hs' => P.left.1 s' (mem_of_mem_erase hs'), P.left.2.erase _⟩
  · intro e' he'
    rcases mem_cons.mp he' with rfl | he'
    · exact ⟨y, w, by rw [← P.last, hy], hw, hDG hyw, fun _ => hyw⟩
    · exact P.edges e' he'

mutual
theorem checkTree_sound (hD : IsLoop D) (hDG : D ≤ G) (hG : CrossingProperty G)
    (hl : IsHamPath G l) (hk : LoopsLinked G (k + 1)) (H : Setup G D σ b n l t) :
    ∀ (T : Tree) {left : List ℕ} {f e : ℕ} {es : List (ℕ × ℕ × Bool)} {X : List V},
      Partial G D σ n left f e es X → checkTree b (k + 2) n left f e es T = true →
        Better G D (k + 2) l t
  | .leaf cs, left, f, e, es, X, P, h => by
    simp only [checkTree] at h
    have hes : ∀ e' ∈ (if left.isEmpty then (opp e, f, true) :: es else es), ∃ u v,
        ent σ e'.1 = some u ∧ ent σ e'.2.1 = some v ∧ G.Adj u v ∧
          (e'.2.2 = true → D.Adj u v) := by
      split
      · next h0 =>
        obtain rfl := List.isEmpty_iff.mp h0
        have hall : ∀ v, v ∈ X := fun v => (P.all v).resolve_right (by simp)
        have hlen : X.length = l.length :=
          ((perm_ext_iff_of_nodup P.nodup hl.1).mpr fun v => by
            simp [hall, hl.2.1 v]).length_eq
        obtain ⟨x, hx⟩ := exists_head P.first.1
        obtain ⟨y, hy⟩ := exists_last P.first.1
        have hyx := hD.adj_of_all P.chain P.nodup hall (hlen ▸ H.three) hx hy
        intro e' he'
        rcases mem_cons.mp he' with rfl | he'
        · exact ⟨y, x, by rw [← P.last, hy], by rw [← P.first.2, hx], hDG hyx, fun _ => hyx⟩
        · exact P.edges e' he'
      · exact P.edges
    unfold starts at h
    split at h
    · next hb =>
      obtain ⟨i, hi, hit⟩ := H.long hb
      refine checkAll_sound hDG hG hl hk cs h _ (mem_map.mpr ⟨i, mem_range.mpr hi, rfl⟩)
        (H.model hes fun _ => ?_)
      have : flat σ [2 * i] = σ i := by simp [flat, rd]
      rw [this]; exact ⟨H.chain i hi, hit⟩
    · exact checkAll_sound hDG hG hl hk cs h _ (mem_singleton.mpr rfl)
        (H.model hes fun h => absurd rfl h)
  | .node ts, left, f, e, es, X, P, h => by
    simp only [checkTree, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨a, ha, X', P'⟩ := P.next H hD hDG h.1
    exact checkTrees_sound hD hDG hG hl hk H ts h.2 a ha P'
theorem checkTrees_sound (hD : IsLoop D) (hDG : D ≤ G) (hG : CrossingProperty G)
    (hl : IsHamPath G l) (hk : LoopsLinked G (k + 1)) (H : Setup G D σ b n l t) :
    ∀ (ts : List Tree) {left : List ℕ} {f e : ℕ} {es : List (ℕ × ℕ × Bool)} {as : List ℕ},
      checkTrees b (k + 2) n left f e es as ts = true → ∀ a ∈ as, ∀ {X : List V},
        Partial G D σ n (left.erase (a / 2)) f a ((opp e, a, true) :: es) X →
          Better G D (k + 2) l t
  | _, _, _, _, _, [], _, a, ha, _, _ => by simp at ha
  | [], _, _, _, _, _ :: _, h, _, _, _, _ => by simp [checkTrees] at h
  | T :: ts, _, _, _, _, a' :: as, h, a, ha, X, P => by
    simp only [checkTrees, Bool.and_eq_true] at h
    rcases mem_cons.mp ha with rfl | ha
    · exact checkTree_sound hD hDG hG hl hk H T P h.1
    · exact checkTrees_sound hD hDG hG hl hk H ts h.2 a ha P
end

end Tree

/-! ### Trees written as numbers

A tree is stored as a list of numbers, each holding 40 symbols in base 64, the first one lowest. The symbols are read by a
machine with a stack, so an operation comes after what it works on. Nothing has to be proved about the
reading: the tree it gives is checked. -/

/-- What is read so far, last first: a list of numbers, a chain of paths, certificates, trees. -/
structure Reader where
  /-- the numbers not used yet -/
  cur : List ℕ := []
  /-- the paths of a chain -/
  chain : List (List ℕ) := []
  /-- certificates not used yet -/
  certs : List Cert := []
  /-- trees not used yet -/
  trees : List Tree := []

/-- One symbol: below 55, a number; then the end of a path (55), `d` (56), `x` (57, after its number of
cases and its path), `r` (58), `l` (59), a leaf (60) and a node (61), after their number of parts. -/
def Reader.step (R : Reader) (a : ℕ) : Reader :=
  if a < 55 then { R with cur := a :: R.cur }
  else if a = 55 then { R with cur := [], chain := R.cur.reverse :: R.chain }
  else if a = 56 then { R with chain := [], certs := .d R.chain.reverse :: R.certs }
  else if a = 60 then
    let n := R.cur.headD 0
    { R with cur := [], certs := R.certs.drop n, trees := .leaf (R.certs.take n).reverse :: R.trees }
  else if a = 61 then
    let n := R.cur.headD 0
    { R with cur := [], trees := .node (R.trees.take n).reverse :: R.trees.drop n }
  else if a = 57 then
    let F := R.cur.reverse
    let n := F.headD 0
    { R with cur := [], certs := .x F.tail (R.certs.take n).reverse :: R.certs.drop n }
  else match R.certs with
    | c₂ :: c₁ :: cs =>
      { R with
        cur := []
        certs := (if a = 58 then .r (R.cur.headD 0) c₁ c₂ else .l (R.cur.headD 0) c₁ c₂) :: cs }
    | _ => R

/-- The symbols of one number. -/
def Reader.word : ℕ → ℕ → Reader → Reader
  | 0, _, R => R
  | n + 1, a, R => if a = 0 then R else Reader.word n (a / 64) (R.step (a % 64 - 1))

/-- The tree written in a list of numbers. -/
def readTree (ws : List ℕ) : Tree :=
  (ws.foldl (fun R a => Reader.word 40 a R) {}).trees.headD (.leaf [])

/-! ### Cutting a path at its joints -/

/-- A list is cut at its joints in stretches of `D`. -/
theorem exists_stretches : ∀ {l : List V}, l ≠ [] → ∃ L : List (List V), L.flatten = l ∧
    (∀ B ∈ L, B ≠ [] ∧ B.IsChain D.Adj) ∧ L.length = joints D l + 1
  | [], h => absurd rfl h
  | [a], _ => ⟨[[a]], by simp, by simp, by simp [joints]⟩
  | a :: b :: l, _ => by
    obtain ⟨L, h1, h2, h3⟩ := exists_stretches (l := b :: l) (by simp)
    by_cases h : D.Adj a b
    · rcases L with _ | ⟨B, L⟩
      · simp at h1
      rcases B with _ | ⟨c, B⟩
      · exact absurd rfl (h2 [] (by simp)).1
      obtain rfl : c = b := by simp at h1; exact h1.1
      refine ⟨(a :: c :: B) :: L, by simpa using h1, fun C hC => ?_, ?_⟩
      · rcases mem_cons.mp hC with rfl | hC
        · exact ⟨by simp, isChain_cons_cons.mpr ⟨h, (h2 _ (by simp)).2⟩⟩
        · exact h2 C (by simp [hC])
      · simpa [joints, off_eq_zero.mpr h] using h3
    · refine ⟨[a] :: L, by simp [h1], fun C hC => ?_, ?_⟩
      · rcases mem_cons.mp hC with rfl | hC
        · simp
        · exact h2 C hC
      · simp only [length_cons, h3, joints, off_eq_one h]; omega

/-- The list `l` has a stretch of `D` of `t` vertices. -/
def HasStretch (D : SimpleGraph V) (l : List V) (t : ℕ) : Prop :=
  ∃ T, T <:+: l ∧ T.IsChain D.Adj ∧ T.length = t

open Classical in
/-- The length of a longest stretch of `D` in `l`. -/
noncomputable def longest (D : SimpleGraph V) (l : List V) : ℕ :=
  Nat.findGreatest (HasStretch D l) l.length

theorem le_longest {l T : List V} (h : T <:+: l) (hc : T.IsChain D.Adj) :
    T.length ≤ longest D l := by
  classical
  exact Nat.le_findGreatest h.length_le ⟨T, h, hc, rfl⟩

theorem hasStretch_longest (l : List V) : HasStretch D l (longest D l) := by
  classical
  exact Nat.findGreatest_spec (P := HasStretch D l) (Nat.zero_le _)
    ⟨[], nil_infix, by simp, rfl⟩

/-- A path is cut in blocks, one more than its joints, one of them being a longest stretch. -/
theorem exists_blocks_long {l : List V} (h0 : l ≠ []) : ∃ L : List (List V), L.flatten = l ∧
    (∀ B ∈ L, B ≠ [] ∧ B.IsChain D.Adj) ∧ L.length = joints D l + 1 ∧
      ∃ B ∈ L, B.length = longest D l := by
  obtain ⟨T, ⟨X, Y, hXY⟩, hT, hlen⟩ := hasStretch_longest (D := D) l
  have hT0 : T ≠ [] := by
    rintro rfl
    obtain ⟨a, l, rfl⟩ := exists_cons_of_ne_nil h0
    have := le_longest (D := D) (T := [a]) (l := a :: l) ⟨[], l, by simp⟩ (by simp)
    simp at hlen this; omega
  obtain ⟨x, hx⟩ := exists_head hT0
  obtain ⟨y, hy⟩ := exists_last hT0
  have hr : ∃ L : List (List V), L.flatten = T ++ Y ∧ (∀ B ∈ L, B ≠ [] ∧ B.IsChain D.Adj) ∧
      L.length = joints D (T ++ Y) + 1 ∧ T ∈ L := by
    rcases eq_or_ne Y [] with rfl | hY
    · exact ⟨[T], by simp, by simp [hT0, hT], by simp [joints_eq_zero.mpr hT], by simp⟩
    · obtain ⟨L, h1, h2, h3⟩ := exists_stretches (D := D) hY
      obtain ⟨z, hz⟩ := exists_head hY
      have hyz : ¬D.Adj y z := by
        intro h
        obtain ⟨Y', rfl⟩ := head?_eq_some_iff.mp hz
        have := le_longest (D := D) (T := T ++ [z]) (l := l) ⟨X, Y', by rw [← hXY]; simp⟩
          (isChain_append.mpr ⟨hT, by simp, fun a ha b hb => by
            obtain rfl : y = a := by rw [hy] at ha; simpa using ha
            obtain rfl : z = b := by simpa using hb
            exact h⟩)
        simp at this; omega
      refine ⟨T :: L, by simp [h1], fun B hB => ?_, ?_, by simp⟩
      · rcases mem_cons.mp hB with rfl | hB
        · exact ⟨hT0, hT⟩
        · exact h2 B hB
      · rw [joints_append hy hz, joints_eq_zero.mpr hT, off_eq_one hyz, length_cons, h3]; omega
  obtain ⟨L, h1, h2, h3, h4⟩ := hr
  rcases eq_or_ne X [] with rfl | hX
  · have : T ++ Y = l := by simpa using hXY
    exact ⟨L, by rw [h1, this], h2, by rw [h3, this], T, h4, hlen⟩
  · obtain ⟨L', h1', h2', h3'⟩ := exists_stretches (D := D) hX
    obtain ⟨z, hz⟩ := exists_last hX
    have hzx : ¬D.Adj z x := by
      intro h
      obtain ⟨X', rfl⟩ := getLast?_eq_some_iff.mp hz
      have := le_longest (D := D) (T := [z] ++ T) (l := l) ⟨X', Y, by rw [← hXY]; simp⟩
        (isChain_append.mpr ⟨by simp, hT, fun a ha b hb => by
          obtain rfl : z = a := by simpa using ha
          obtain rfl : x = b := by rw [hx] at hb; simpa using hb
          exact h⟩)
      simp at this; omega
    have hl : l = X ++ (T ++ Y) := by rw [← hXY]; simp
    refine ⟨L' ++ L, by rw [flatten_append, h1, h1', hl], fun B hB => ?_, ?_, T,
      mem_append_right _ h4, hlen⟩
    · rcases mem_append.mp hB with hB | hB
      · exact h2' B hB
      · exact h2 B hB
    · rw [hl, joints_append (b := x) hz (by rw [head?_append, hx]; rfl), off_eq_one hzx,
        length_append, h3, h3']
      omega

/-- The blocks of a path, as asked by the trees of certificates. -/
theorem exists_setup {l : List V} (hl : IsHamPath G l) {k : ℕ} (hj : joints D l = k + 2) (b : Bool) :
    ∃ σ, Setup G D σ b (k + 3) l (longest D l) := by
  have h0 : l ≠ [] := by rintro rfl; simp [joints] at hj
  obtain ⟨L, rfl, h2, h3, B, hB, hBl⟩ := exists_blocks_long (D := D) h0
  have hn : L.length = k + 3 := by omega
  have hget : ∀ {s}, (hs : s < k + 3) → L.getD s [] = L[s]'(by omega) := fun hs => by
    simp [hn, hs]
  have hm : ∀ {s}, (hs : s < k + 3) → L.getD s [] ∈ L := fun hs => by
    rw [hget hs]; exact getElem_mem _
  have hnd := nodup_flatten.mp hl.1
  have hpath : flat (fun s => L.getD s []) ((range (k + 3)).map (2 * ·)) = L.flatten := by
    have : flat (fun s => L.getD s []) ((range (k + 3)).map (2 * ·)) =
        ((range (k + 3)).map fun s => L.getD s []).flatten := by
      simp [flat, rd, flatMap_def, Function.comp_def]
    rw [this]
    congr 1
    refine ext_getElem (by simp [hn]) fun i h1 _ => ?_
    simp only [length_map, length_range] at h1
    simp only [getElem_map, getElem_range]
    exact hget h1
  refine ⟨fun s => L.getD s [], ?_, fun s hs => (h2 _ (hm hs)).1, fun s hs => (h2 _ (hm hs)).2,
    fun s hs => hnd.1 _ (hm hs), fun s hs s' hs' hne v hv hv' => ?_, fun i hi => ?_, hpath,
    fun _ => ?_⟩
  · have : ∀ L : List (List V), (∀ B ∈ L, B ≠ []) → L.length ≤ L.flatten.length := by
      intro L
      induction L with
      | nil => simp
      | cons C L ih =>
        intro h
        have := ih fun B hB => h B (by simp [hB])
        have := length_pos_iff.mpr (h C (by simp))
        simp only [flatten_cons, length_append, length_cons]; omega
    have := this L fun B hB => (h2 B hB).1
    omega
  · simp only [hget hs, hget hs'] at hv hv'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (pairwise_iff_getElem.mp hnd.2 s s' (by omega) (by omega) h) hv hv'
    · exact (pairwise_iff_getElem.mp hnd.2 s' s (by omega) (by omega) h) hv' hv
  · have h1 : i < k + 3 := by omega
    obtain ⟨u, hu⟩ := exists_last (h2 _ (hm h1)).1
    obtain ⟨v, hv⟩ := exists_head (h2 _ (hm hi)).1
    have e1 : (2 * i + 1) / 2 = i := by omega
    have e3 : (2 * i + 1) % 2 = 1 := by omega
    refine ⟨u, v, by simpa [ent, rd, e1, e3] using hu, by simpa [ent, rd] using hv, ?_⟩
    have hs : L = L.take i ++ (L.getD i [] :: L.getD (i + 1) [] :: L.drop (i + 2)) := by
      rw [hget h1, hget hi, ← drop_eq_getElem_cons, ← drop_eq_getElem_cons, take_append_drop]
    have hc := hl.2.2
    rw [hs, flatten_append, flatten_cons, flatten_cons] at hc
    refine (isChain_append.mp (isChain_append.mp hc).2.1).2.2 u hu v ?_
    rw [head?_append, hv]; rfl
  · obtain ⟨i, hi, rfl⟩ := getElem_of_mem hB
    exact ⟨i, by omega, by rw [hget (by omega)]; exact hBl⟩

/-- **One more joint, from a tree of certificates.** -/
theorem succ_of_tree (hG : CrossingProperty G) {k : ℕ} (hk : LoopsLinked G (k + 1)) (b : Bool)
    (T : Tree) (hT : checkTree b (k + 2) (k + 3) ((range (k + 2)).map (· + 1)) 0 0 [] T = true) :
    LoopsLinked G (k + 2) := by
  by_cases hex : ∃ l₀, IsHamPath G l₀
  swap
  · exact fun D _ _ l hl => absurd ⟨l, hl⟩ hex
  obtain ⟨l₀, hl₀⟩ := hex
  refine hk.succ_of_measure longest l₀.length (fun D l hl => ?_) fun D hD hDG l hl hj => ?_
  · obtain ⟨T, hT, -, h⟩ := hasStretch_longest (D := D) l
    rw [← h, ← hl.length_eq hl₀]; exact hT.length_le
  · obtain ⟨σ, H⟩ := exists_setup (G := G) hl hj b
    have hmem : ∀ v, ∃ s < k + 3, v ∈ σ s := by
      intro v
      have := hl.2.1 v
      rw [← H.path] at this
      obtain ⟨a, ha, hv⟩ := mem_flatMap.mp this
      obtain ⟨s, hs, rfl⟩ := mem_map.mp ha
      exact ⟨s, mem_range.mp hs, by simpa [rd] using hv⟩
    have P : Partial G D σ (k + 3) ((range (k + 2)).map (· + 1)) 0 0 [] (σ 0) := by
      refine ⟨H.chain 0 (by omega), H.nodup 0 (by omega), ⟨H.ne 0 (by omega), by simp [ent, rd]⟩,
        by simp [ent, rd, opp], fun v => ?_, fun s hs v hv => ?_, ⟨fun s hs => ?_, ?_⟩, by simp⟩
      · obtain ⟨s, hs, hv⟩ := hmem v
        rcases Nat.eq_zero_or_pos s with rfl | h
        · exact Or.inl hv
        · exact Or.inr ⟨s, mem_map.mpr ⟨s - 1, mem_range.mpr (by omega), by omega⟩, hv⟩
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hs
        have := mem_range.mp hi
        exact H.disj _ (by omega) 0 (by omega) (by omega) v hv
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hs
        have := mem_range.mp hi
        omega
      · exact nodup_range.map (fun a b h => by simpa using h)
    obtain ⟨l', h1, h2⟩ := checkTree_sound hD hDG hG hl hk H T P hT
    refine ⟨l', h1, ?_⟩
    rcases Nat.lt_or_ge (joints D l') (k + 2) with h | h
    · exact Or.inl (by omega)
    · rcases h2 with h2 | ⟨h2, S, h3, h4, h5⟩
      · omega
      · exact Or.inr ⟨by omega, lt_of_lt_of_le h5 (le_longest h3 h4)⟩

end Blocks

end Backbite
