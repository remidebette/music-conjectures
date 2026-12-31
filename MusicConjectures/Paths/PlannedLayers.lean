module

public import MusicConjectures.Paths.AroundLayers

/-!
# Many short layers: exchanges that follow a plan

Three Hamilton cycles on the same places, an odd number `m + 1` of layers of them, and the steps up
from layer to layer, which come back to the first layer moved by a shift `s`. The layers may be
short (16 places, say) if they are many: the theorems of `ShortLayers.lean` choose their edges one gap
after the other and need 29 places for that. Here every edge is named beforehand, by a *plan*:

* the cycle `r` joins steep tours in the gaps below `lo r`, at the edge `μ r g` in the gap `g`
  (`Planned.lab` follows the labels of the tours, as `LayerStages.glue` joins them);
* from the gap `lo r` on, it fills two gaps at a time, at the two edges of a path of two edges:
  `A r` and `B r` in turn (`Planned.path`), three paths apart from each other in each pair of gaps;
* one cycle may also join two tours in the last gap, from the last layer back to the first.

The plan does not depend on the number of layers, so one plan serves for all larger odd numbers.

* `Planned.isHamiltonDecomposableInto_of_plan`: four Hamilton cycles, with no exchange in the last
  gap.
* `Planned.isHamiltonDecomposableInto_of_plan_last`: the same with one exchange in the last gap,
  at an edge that its cycle passes in the same direction as its image by the shift.

The paths of two edges exchanged in turn, the same in all layers, are those of R. Stong, *Hamilton
decompositions of cartesian products of graphs*, Discrete Math. 90 (1991) 169-190, Proposition 2,
p. 175; the proof here is by the exchanges of `LayerStages.lean` and does not follow his.

The proof does not rest on any preprint.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

universe u

variable {T : Type u} [AddCommGroup T] {m : ℕ}

namespace Planned

/-- The cycle of the step `k`: the joins are made gap after gap, and in a gap cycle after cycle. -/
def col (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt k (by decide)⟩

section data

variable [DecidableEq T] (c₀ : T → T) (lo : Fin 3 → ℕ) (μ : Fin 3 → ℕ → T × T)

/-- The labels of the steep tours after the `k` first steps. -/
def lab : ℕ → T → T
  | 0 => c₀
  | k + 1 => if k / 3 < lo (col k) then
      glue (lab k) (μ (col k) (k / 3)).1 (μ (col k) (k / 3)).2 else lab k

/-- The exchanges made after the `k` first steps. -/
def upto (k : ℕ) : Fin 3 → ℕ → Option (T × T) :=
  fun r g => if g < lo r ∧ 3 * g + r.val < k then some (μ r g) else none

omit [AddCommGroup T] [DecidableEq T] in
theorem upto_succ (k : ℕ) : upto lo μ (k + 1) = if k / 3 < lo (col k) then
    put (upto lo μ k) (col k) (k / 3) (μ (col k) (k / 3)).1 (μ (col k) (k / 3)).2
    else upto lo μ k := by
  funext r g
  have val : (col k).val = k % 3 := rfl
  have key : (3 * g + r.val < k + 1) ↔ (3 * g + r.val < k ∨ (r = col k ∧ g = k / 3)) := by
    rw [Fin.ext_iff, val]
    have := r.isLt
    omega
  split_ifs with h
  · simp only [upto, put, key]
    by_cases h1 : r = col k ∧ g = k / 3
    · obtain ⟨rfl, rfl⟩ := h1
      simp [h]
    · simp [h1]
  · simp only [upto, key]
    by_cases h1 : r = col k ∧ g = k / 3
    · obtain ⟨rfl, rfl⟩ := h1
      simp [h]
    · simp [h1]

omit [AddCommGroup T] in
/-- After all the joins the labels stay. -/
theorem lab_add {K : ℕ} (hK : ∀ r, 3 * lo r ≤ K) (k : ℕ) : lab c₀ lo μ (K + k) = lab c₀ lo μ K := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := hK (col (K + k))
    rw [← add_assoc, lab, ite_eq_right (by omega), ih]

omit [AddCommGroup T] in
theorem lab_eq {K K' : ℕ} (hK : ∀ r, 3 * lo r ≤ K) (hK' : ∀ r, 3 * lo r ≤ K') :
    lab c₀ lo μ K = lab c₀ lo μ K' := by
  rw [← lab_add c₀ lo μ hK K', ← lab_add c₀ lo μ hK' K, add_comm]

variable {c₀ lo μ} {C : Fin 3 → SimpleGraph T} {s : T}

/-- **The joins**, one after the other: each edge joins two steep tours. -/
theorem exists_state_upto [Finite T] (c1 : ∀ t, c₀ (t + s) = c₀ t)
    (c2 : ∀ t t', c₀ t = c₀ t' → ∃ k : ℕ, t' = t + k • s) (hlo : ∀ r, lo r ≤ m)
    (adj : ∀ r g, g < lo r → (C r).Adj (μ r g).1 (μ r g).2)
    (apart : ∀ r r' g, r ≠ r' → g < lo r → g < lo r' → (μ r g).1 ≠ (μ r' g).1 ∧
      (μ r g).1 ≠ (μ r' g).2 ∧ (μ r g).2 ≠ (μ r' g).1 ∧ (μ r g).2 ≠ (μ r' g).2)
    (join : ∀ k, k / 3 < lo (col k) →
      lab c₀ lo μ k (μ (col k) (k / 3)).1 ≠ lab c₀ lo μ k (μ (col k) (k / 3)).2) (k : ℕ) :
    ∃ σ δ, State C m ∅ (upto lo μ k) σ ∧ Level m ∅ s (upto lo μ k) σ (lab c₀ lo μ k) δ := by
  induction k with
  | zero =>
    have e0 : upto lo μ 0 = fun _ _ => none := by
      funext r g
      simp [upto]
    rw [e0]
    exact ⟨_, _, State.start, Level.start c1 c2⟩
  | succ k ih =>
    obtain ⟨σ, δ, S, L⟩ := ih
    rw [upto_succ]
    by_cases h : k / 3 < lo (col k)
    · rw [ite_eq_left h, lab, ite_eq_left h]
      have val : (col k).val = k % 3 := rfl
      have h0 : upto lo μ k (col k) (k / 3) = none := by
        simp only [upto, val, ite_eq_right_iff]
        intro h'
        omega
      have ha : ∀ r', r' ≠ col k → ∀ p' q', upto lo μ k r' (k / 3) = some (p', q') →
          (μ (col k) (k / 3)).1 ≠ p' ∧ (μ (col k) (k / 3)).1 ≠ q' ∧
            (μ (col k) (k / 3)).2 ≠ p' ∧ (μ (col k) (k / 3)).2 ≠ q' := by
        intro r' hr p' q' h'
        simp only [upto] at h'
        split_ifs at h' with h1
        have := apart (col k) r' (k / 3) hr.symm h h1.1
        rw [Option.some.inj h'] at this
        exact this
      have hg : k / 3 ≤ m := (hlo (col k)).trans' h.le
      have new : ∀ i' g' p' q', upto lo μ k i' g' = some (p', q') →
          s((μ (col k) (k / 3)).1, (μ (col k) (k / 3)).2) ≠ s(p', q') := fun i' g' p' q' h' k' => by
        have := (L.entry h').1
        rcases Sym2.eq_iff.1 k' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact join k h (by rw [h1, h2, this])
        · exact join k h (by rw [h1, h2, this])
      obtain ⟨w1, w2⟩ := S.whole_pair_of h0 ha hg
      exact ⟨_, _, S.put_of h0 ha hg (adj _ _ h) (by simp) fun g' p' q' _ h' => new _ _ _ _ h',
        L.merge S hg w1 w2 (join k h)⟩
    · rw [ite_eq_right h, lab, ite_eq_right h]
      exact ⟨σ, δ, S, L⟩

end data

/-! ### The paths of two edges -/

/-- The three places of a path of two edges. -/
def verts (P : T × T × T) : List T := [P.1, P.2.1, P.2.2]

/-- The two edges of a path of two edges. -/
def sides (P : T × T × T) : List (Sym2 T) := [s(P.1, P.2.1), s(P.2.1, P.2.2)]

/-- The path of the cycle `r` for the gap `g`: `A r` and `B r` in turn, two gaps each. -/
def path (A B : Fin 3 → T × T × T) (r : Fin 3) (g : ℕ) : T × T × T :=
  if (g / 2) % 2 = 0 then A r else B r

omit [AddCommGroup T] in
theorem mem_verts {P : T × T × T} {p q : T} (h : s(p, q) ∈ sides P) :
    p ∈ verts P ∧ q ∈ verts P := by
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at h
  simp only [verts, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

variable {A B : Fin 3 → T × T × T}

omit [AddCommGroup T] in
theorem path_cases (A B : Fin 3 → T × T × T) (r : Fin 3) (g : ℕ) :
    path A B r g = A r ∨ path A B r g = B r := by
  unfold path
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

omit [AddCommGroup T] in
theorem path_succ (A B : Fin 3 → T × T × T) (r : Fin 3) {g : ℕ} (ev : Even g) :
    path A B r (g + 1) = path A B r g := by
  obtain ⟨j, rfl⟩ := ev
  have : (j + j + 1) / 2 = (j + j) / 2 := by omega
  simp only [path, this]

omit [AddCommGroup T] in
/-- The path changes from a pair of gaps to the next. -/
theorem path_flip (A B : Fin 3 → T × T × T) (r : Fin 3) {g g' : ℕ} (ev : Even g) (h : g = g' + 1) :
    (path A B r g' = A r ∧ path A B r g = B r) ∨ (path A B r g' = B r ∧ path A B r g = A r) := by
  obtain ⟨j, rfl⟩ := ev
  obtain rfl : g' = j + j - 1 := by omega
  have h1 : (j + j - 1) / 2 = j - 1 := by omega
  have h2 : (j + j) / 2 = j := by omega
  simp only [path, h1, h2]
  rcases Nat.mod_two_eq_zero_or_one j with k | k
  · have k' : (j - 1) % 2 = 1 := by omega
    simp [k, k']
  · have k' : (j - 1) % 2 = 0 := by omega
    simp [k, k']

/-- **The paths fit the joins.** `w r` is the edge of the cycle `r` in the last gap, if any. -/
structure Lanes (C : Fin 3 → SimpleGraph T) (m : ℕ) (lo : Fin 3 → ℕ) (μ : Fin 3 → ℕ → T × T)
    (A B : Fin 3 → T × T × T) (w : Fin 3 → Option (T × T)) : Prop where
  evm : Even m
  evlo : ∀ r, Even (lo r)
  le : ∀ r, lo r ≤ m
  pathA : ∀ r, (C r).Adj (A r).1 (A r).2.1 ∧ (C r).Adj (A r).2.1 (A r).2.2 ∧ (A r).1 ≠ (A r).2.2
  pathB : ∀ r, (C r).Adj (B r).1 (B r).2.1 ∧ (C r).Adj (B r).2.1 (B r).2.2 ∧ (B r).1 ≠ (B r).2.2
  apartA : ∀ r r', r ≠ r' → ∀ x ∈ verts (A r), ∀ y ∈ verts (A r'), x ≠ y
  apartB : ∀ r r', r ≠ r' → ∀ x ∈ verts (B r), ∀ y ∈ verts (B r'), x ≠ y
  edge : ∀ r, ∀ a ∈ sides (A r), ∀ b ∈ sides (B r), a ≠ b
  off : ∀ r r' g, r ≠ r' → g < lo r' → lo r ≤ g → ∀ x ∈ verts (path A B r g),
    x ≠ (μ r' g).1 ∧ x ≠ (μ r' g).2
  turn : ∀ r, 0 < lo r → ∀ a ∈ sides (path A B r (lo r)),
    a ≠ s((μ r (lo r - 1)).1, (μ r (lo r - 1)).2)
  top : ∀ r p q, w r = some (p, q) → ∀ a ∈ sides (A r) ++ sides (B r), a ≠ s(p, q)

variable {C : Fin 3 → SimpleGraph T} {lo : Fin 3 → ℕ} {μ : Fin 3 → ℕ → T × T}
  {w : Fin 3 → Option (T × T)} {hi : Fin 3 → ℕ} {e : Fin 3 → ℕ → Option (T × T)} {s : T}
  {σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool}

omit [AddCommGroup T] in
theorem Lanes.apart (La : Lanes C m lo μ A B w) {r r' : Fin 3} (h : r ≠ r') (g : ℕ) :
    ∀ x ∈ verts (path A B r g), ∀ y ∈ verts (path A B r' g), x ≠ y := by
  unfold path
  split_ifs
  exacts [La.apartA r r' h, La.apartB r r' h]

omit [AddCommGroup T] in
theorem Lanes.adj (La : Lanes C m lo μ A B w) (r : Fin 3) (g : ℕ) :
    (C r).Adj (path A B r g).1 (path A B r g).2.1 ∧
      (C r).Adj (path A B r g).2.1 (path A B r g).2.2 ∧
        (path A B r g).1 ≠ (path A B r g).2.2 := by
  rcases path_cases A B r g with h | h <;> rw [h]
  exacts [La.pathA r, La.pathB r]

/-- One steep tour is left; the cycle `r` has made its joins below `lo r`, and has filled the gaps
from `lo r` to `hi r` on its paths. -/
structure Filled (C : Fin 3 → SimpleGraph T) (m : ℕ) (s : T) (lo : Fin 3 → ℕ)
    (μ : Fin 3 → ℕ → T × T) (A B : Fin 3 → T × T × T) (w : Fin 3 → Option (T × T)) (hi : Fin 3 → ℕ)
    (e : Fin 3 → ℕ → Option (T × T))
    (σ : (Fin (m + 1) × T) × Bool → (Fin (m + 1) × T) × Bool) : Prop where
  state : State C m ∅ e σ
  one : One (up m s) σ
  ev : ∀ r, Even (hi r)
  le : ∀ r, lo r ≤ hi r ∧ hi r ≤ m
  low : ∀ r g, g < lo r → e r g = some (μ r g)
  mid : ∀ r g p q, lo r ≤ g → e r g = some (p, q) → g < m → s(p, q) ∈ sides (path A B r g)
  full : ∀ r g, g < hi r → e r g ≠ none
  high : ∀ r g, hi r ≤ g → g < m → e r g = none
  top : ∀ r, e r m = w r

/-- **Two gaps more** for the cycle `r`, on its path for these gaps. -/
theorem Filled.step [Finite T] [DecidableEq T] (La : Lanes C m lo μ A B w)
    (F : Filled C m s lo μ A B w hi e σ) {r : Fin 3} (hr : hi r < m) :
    ∃ e' σ', Filled C m s lo μ A B w (Function.update hi r (hi r + 2)) e' σ' := by
  obtain ⟨g, hgr⟩ : ∃ g, g = hi r := ⟨_, rfl⟩
  have evg : Even g := hgr ▸ F.ev r
  have hg : g + 1 < m := by
    obtain ⟨j, hj⟩ := evg
    obtain ⟨i, hi'⟩ := La.evm
    omega
  have lor : lo r ≤ g := hgr ▸ (F.le r).1
  obtain ⟨a, b, c, hP⟩ : ∃ a b c, path A B r g = (a, b, c) := ⟨_, _, _, rfl⟩
  have hpath : (C r).Adj a b ∧ (C r).Adj b c ∧ a ≠ c := by
    have := La.adj r g
    rwa [hP] at this
  have off : ∀ x ∈ [a, b, c], ∀ g', g' = g ∨ g' = g + 1 → ∀ r', r' ≠ r → ∀ p q,
      e r' g' = some (p, q) → x ≠ p ∧ x ≠ q := by
    intro x hx g' hg' r' hr' p q h
    have same : path A B r g' = (a, b, c) := by
      rcases hg' with rfl | rfl
      exacts [hP, by rw [path_succ A B r evg, hP]]
    have hx' : x ∈ verts (path A B r g') := by
      rw [same]
      exact hx
    by_cases k : g' < lo r'
    · rw [F.low r' g' k] at h
      have := La.off r r' g' hr'.symm k (by omega) x hx'
      rw [Option.some.inj h] at this
      exact this
    · obtain ⟨h1, h2⟩ := mem_verts (F.mid r' g' p q (by omega) h (by omega))
      exact ⟨La.apart hr'.symm g' x hx' p h1, La.apart hr'.symm g' x hx' q h2⟩
  have key : ∀ g' p q, g' = g + 2 ∨ g = g' + 1 → e r g' = some (p, q) →
      ∀ z ∈ sides (path A B r g), z ≠ s(p, q) := by
    intro g' p q hg' h
    rcases hg' with rfl | hg'
    · have top : g + 2 = m := by
        by_contra ne
        rw [F.high r (g + 2) (by omega) (by omega)] at h
        cases h
      rw [top, F.top r] at h
      intro z hz
      refine La.top r p q h z (List.mem_append.2 ?_)
      rcases path_cases A B r g with k | k <;> rw [k] at hz
      exacts [Or.inl hz, Or.inr hz]
    · by_cases k : g' < lo r
      · have e1 : g = lo r := by omega
        rw [F.low r g' k] at h
        intro z hz
        have := La.turn r (by omega) z (by rwa [← e1])
        have e3 : lo r - 1 = g' := by omega
        rw [e3, Option.some.inj h] at this
        exact this
      · have s1 := F.mid r g' p q (by omega) h (by omega)
        intro z hz
        rcases path_flip A B r evg hg' with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · rw [k1] at s1
          rw [k2] at hz
          exact (La.edge r _ s1 _ hz).symm
        · rw [k1] at s1
          rw [k2] at hz
          exact La.edge r _ hz _ s1
  have turn : ∀ g' p q, g' = g + 2 ∨ g = g' + 1 → e r g' = some (p, q) →
      s(a, b) ≠ s(p, q) ∧ s(b, c) ≠ s(p, q) := by
    intro g' p q hg' h
    have := key g' p q hg' h
    rw [hP] at this
    exact ⟨this _ (by simp [sides]), this _ (by simp [sides])⟩
  obtain ⟨u, w', huw, σ', S', h1'⟩ := F.state.pair_at F.one hg (F.high r g hgr.ge (by omega))
    (F.high r (g + 1) (by omega) (by omega)) hpath.1 hpath.2.1 hpath.2.2 off turn (by simp)
  have old : ∀ r' g', ¬ (r' = r ∧ (g' = g ∨ g' = g + 1)) →
      put (put e r g u b) r (g + 1) b w' r' g' = e r' g' := by
    intro r' g' h
    simp only [put]
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, Or.inr h1.2⟩ h
    · exact absurd ⟨h2.1, Or.inl h2.2⟩ h
    · rfl
  have at0 : put (put e r g u b) r (g + 1) b w' r g = some (u, b) := by simp [put]
  have at1 : put (put e r g u b) r (g + 1) b w' r (g + 1) = some (b, w') := by simp [put]
  have upd : ∀ r', Function.update hi r (hi r + 2) r' = if r' = r then g + 2 else hi r' := by
    intro r'
    by_cases h : r' = r
    · subst h
      simp [hgr]
    · simp [h]
  refine ⟨_, σ', ⟨S', h1', fun r' => ?_, fun r' => ?_, fun r' g' h => ?_,
    fun r' g' p q h1 h2 h3 => ?_, fun r' g' h => ?_, fun r' g' h1 h2 => ?_, fun r' => ?_⟩⟩
  · rw [upd]
    split_ifs
    exacts [evg.add even_two, F.ev r']
  · rw [upd]
    have := F.le r'
    split_ifs with h
    · subst h
      omega
    · exact this
  · rw [old r' g' (by rintro ⟨rfl, h'⟩; omega)]
    exact F.low r' g' h
  · by_cases hit : r' = r ∧ (g' = g ∨ g' = g + 1)
    · obtain ⟨rfl, rfl | rfl⟩ := hit
      · rw [at0] at h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [hP]
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sides, Sym2.eq_swap]
      · rw [at1] at h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [path_succ A B r' evg, hP]
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sides, Sym2.eq_swap]
    · rw [old r' g' hit] at h2
      exact F.mid r' g' p q h1 h2 h3
  · rw [upd] at h
    by_cases hit : r' = r ∧ (g' = g ∨ g' = g + 1)
    · obtain ⟨rfl, rfl | rfl⟩ := hit
      · simp [at0]
      · simp [at1]
    · rw [old r' g' hit]
      refine F.full r' g' ?_
      split_ifs at h with k
      · subst k
        have : ¬ (g' = g ∨ g' = g + 1) := fun k => hit ⟨rfl, k⟩
        omega
      · exact h
  · rw [upd] at h1
    have hit : ¬ (r' = r ∧ (g' = g ∨ g' = g + 1)) := by
      rintro ⟨rfl, k⟩
      rw [ite_eq_left rfl] at h1
      omega
    rw [old r' g' hit]
    refine F.high r' g' ?_ h2
    split_ifs at h1 with k
    · subst k
      omega
    · exact h1
  · rw [old r' m (by rintro ⟨-, h'⟩; omega)]
    exact F.top r'

/-- **All the gaps of one cycle.** -/
theorem Filled.colour [Finite T] [DecidableEq T] (La : Lanes C m lo μ A B w) (r : Fin 3) (n : ℕ) :
    ∀ {hi e σ}, Filled C m s lo μ A B w hi e σ → hi r + 2 * n = m →
      ∃ e' σ', Filled C m s lo μ A B w (Function.update hi r m) e' σ' := by
  induction n with
  | zero =>
    intro hi e σ F h
    refine ⟨e, σ, ?_⟩
    have : Function.update hi r m = hi := by
      rw [← h]
      simp
    rwa [this]
  | succ n ih =>
    intro hi e σ F h
    obtain ⟨e₁, σ₁, F₁⟩ := F.step La (r := r) (by omega)
    obtain ⟨e₂, σ₂, F₂⟩ := ih F₁ (by simp only [Function.update_self]; omega)
    rw [Function.update_idem] at F₂
    exact ⟨e₂, σ₂, F₂⟩

/-- **All the gaps.** -/
theorem Filled.all [Finite T] [DecidableEq T] (La : Lanes C m lo μ A B w)
    (F : Filled C m s lo μ A B w lo e σ) : ∃ e' σ', Filled C m s lo μ A B w (fun _ => m) e' σ' := by
  have half : ∀ {hi : Fin 3 → ℕ} {e σ}, Filled C m s lo μ A B w hi e σ → ∀ r,
      ∃ n, hi r + 2 * n = m := by
    intro hi e σ F r
    obtain ⟨j, hj⟩ := F.ev r
    obtain ⟨i, hi'⟩ := La.evm
    have := (F.le r).2
    exact ⟨i - j, by omega⟩
  obtain ⟨n₀, h₀⟩ := half F 0
  obtain ⟨e₀, σ₀, F₀⟩ := Filled.colour La 0 n₀ F h₀
  obtain ⟨n₁, h₁⟩ := half F₀ 1
  obtain ⟨e₁, σ₁, F₁⟩ := Filled.colour La 1 n₁ F₀ h₁
  obtain ⟨n₂, h₂⟩ := half F₁ 2
  obtain ⟨e₂, σ₂, F₂⟩ := Filled.colour La 2 n₂ F₁ h₂
  have : Function.update (Function.update (Function.update lo 0 m) 1 m) 2 m = fun _ => m := by
    funext r
    fin_cases r <;> simp [Function.update]
  rw [this] at F₂
  exact ⟨e₂, σ₂, F₂⟩

/-- **All gaps filled, one steep tour**: four Hamilton cycles. In the last gap there is no exchange,
or one, at an edge `u v`: its cycle passes this edge and its image by `s` in the same direction, and
does not exchange the image in the first gap. -/
theorem Filled.isHamiltonDecomposableInto [Finite T] [DecidableEq T] {G : SimpleGraph T}
    (La : Lanes C m lo μ A B w) (F : Filled C m s lo μ A B w (fun _ => m) e σ)
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 2 ≤ m)
    (hw : (∀ r, w r = none) ∨ ∃ r₀ u v f N, w r₀ = some (u, v) ∧ (∀ r, r ≠ r₀ → w r = none) ∧
      IsRun (C r₀) f N ∧ Dir f N u v ∧ Dir f N (u + s) (v + s) ∧
        (0 < lo r₀ → s(u + s, v + s) ≠ s((μ r₀ 0).1, (μ r₀ 0).2)) ∧
          (lo r₀ = 0 → ∀ a ∈ sides (path A B r₀ 0), a ≠ s(u + s, v + s))) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  have one : ∀ r, ∀ g < m, ∃ p q, (C r).Adj p q ∧ (∃ j, id j = r ∧ e j g = some (p, q)) ∧
      ∀ j p' q', id j = r → e j g = some (p', q') → p' = p ∧ q' = q := fun r g hg => by
    obtain ⟨⟨p, q⟩, h⟩ := Option.ne_none_iff_exists'.1 (F.full r g hg)
    refine ⟨p, q, F.state.adj h, ⟨r, rfl, h⟩, fun j p' q' hj h' => ?_⟩
    obtain rfl : j = r := hj
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    exact ⟨h'.1.symm, h'.2.symm⟩
  have single : ∀ r, w r = none →
      (flat (C r) (m + 1) \ gaveAt (up m s) (rungsAt m id e r) ⊔
        tookAt (up m s) (rungsAt m id e r)).Connected := fun r hr =>
    connected_around_of (π := id) (fun i hi => by
      obtain rfl : i = r := hi
      rw [F.top, hr]) (fun i g p q _ k => (F.state.adj k).ne)
      (connected_single (π := id) (hC r) (by omega) (one r))
  refine F.state.isHamiltonDecomposableInto_around (π := id) (C := C) hC hd (by omega) (Or.inr hm)
    (fun i i' g p q p' q' h h1 h2 => ?_) (fun i p q h => ?_) (fun i i' p q p' q' h h1 h2 => ?_)
    F.one fun r => ?_
  · obtain rfl : i = i' := h
    exact F.state.turn h1 h2
  · rw [F.top i] at h
    rcases hw with hw | ⟨r₀, u, v, f, N, w1, w2, R, d, d', -⟩
    · rw [hw] at h
      cases h
    · by_cases k : i = r₀
      · subst k
        rw [w1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact R.adj_of_dir d'
      · rw [w2 i k] at h
        cases h
  · obtain rfl : i = i' := h
    rw [F.top i] at h1
    rcases hw with hw | ⟨r₀, u, v, f, N, w1, w2, R, d, d', ne, first⟩
    · rw [hw] at h1
      cases h1
    · by_cases k : i = r₀
      · subst k
        rw [w1] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        by_cases k0 : 0 < lo i
        · rw [F.low i 0 k0] at h2
          have := ne k0
          rw [Option.some.inj h2] at this
          exact this
        · exact (first (by omega) _ (F.mid i 0 p' q' (by omega) h2 (by omega))).symm
      · rw [w2 i k] at h1
        cases h1
  · rcases hw with hw | ⟨r₀, u, v, f, N, w1, w2, R, d, d', -⟩
    · exact single r (hw r)
    · by_cases k : r = r₀
      · subst k
        obtain ⟨i, hi'⟩ := La.evm
        refine connected_around_wrap (π := id) R (by omega) (by omega) (one r)
          ⟨r, rfl, by rw [F.top, w1]⟩ (fun j p q hj k => ?_) d d'
        obtain rfl : j = r := hj
        rw [F.top, w1] at k
        simp only [Option.some.injEq, Prod.mk.injEq] at k
        exact ⟨k.1.symm, k.2.symm⟩
      · exact single r (w2 r k)

/-! ### From a plan to the four cycles -/

section plan

variable [Fintype T] [DecidableEq T] {G : SimpleGraph T} {K : ℕ} {c₀ : T → T}

omit [AddCommGroup T] [Fintype T] [DecidableEq T] in
theorem upto_all (hlo : ∀ r, lo r ≤ m) (r : Fin 3) (g : ℕ) :
    upto lo μ (3 * m) r g = if g < lo r then some (μ r g) else none := by
  have := hlo r
  have := r.isLt
  by_cases h : g < lo r
  · simp only [upto, h, true_and, ite_true, ite_eq_left_iff]
    intro h'
    omega
  · simp [upto, h]

/-- **A plan with no exchange in the last gap.** At the start `c₀` gives the same label to two
places on the same steep tour. The cycle `r` joins steep tours at the edges `μ r g`, in the gaps `g`
below `lo r`, and one tour is left; then it follows its paths `A r` and `B r`. The layers are an odd
number `m + 1`, at least all the `lo r`. -/
theorem isHamiltonDecomposableInto_of_plan
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 2 ≤ m)
    (c1 : ∀ t, c₀ (t + s) = c₀ t) (c2 : ∀ t t', c₀ t = c₀ t' → ∃ k : ℕ, t' = t + k • s)
    (La : Lanes C m lo μ A B fun _ => none) (hK : ∀ r, 3 * lo r ≤ K)
    (adj : ∀ r g, g < lo r → (C r).Adj (μ r g).1 (μ r g).2)
    (apart : ∀ r r' g, r ≠ r' → g < lo r → g < lo r' → (μ r g).1 ≠ (μ r' g).1 ∧
      (μ r g).1 ≠ (μ r' g).2 ∧ (μ r g).2 ≠ (μ r' g).1 ∧ (μ r g).2 ≠ (μ r' g).2)
    (join : ∀ k, k / 3 < lo (col k) →
      lab c₀ lo μ k (μ (col k) (k / 3)).1 ≠ lab c₀ lo μ k (μ (col k) (k / 3)).2)
    (all : ∀ t t', lab c₀ lo μ K t = lab c₀ lo μ K t') :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  obtain ⟨σ, δ, S, L⟩ := exists_state_upto (C := C) c1 c2 La.le adj apart join (3 * m)
  have eK : lab c₀ lo μ (3 * m) = lab c₀ lo μ K :=
    lab_eq c₀ lo μ (fun r => by have := La.le r; omega) hK
  have F : Filled C m s lo μ A B (fun _ => none) lo (upto lo μ (3 * m)) σ :=
    { state := S
      one := L.one (count_le_one.2 fun t t' => by rw [eK]; exact all t t')
      ev := La.evlo
      le := fun r => ⟨le_rfl, La.le r⟩
      low := fun r g h => by rw [upto_all La.le, ite_eq_left h]
      mid := fun r g p q h1 h2 _ => by
        rw [upto_all La.le, ite_eq_right (by omega)] at h2
        cases h2
      full := fun r g h => by simp [upto_all La.le, h]
      high := fun r g h _ => by rw [upto_all La.le, ite_eq_right (by omega)]
      top := fun r => by
        have := La.le r
        rw [upto_all La.le, ite_eq_right (by omega)] }
  obtain ⟨e', σ', F'⟩ := F.all La
  exact F'.isHamiltonDecomposableInto La hC hd hm (Or.inl fun _ => rfl)

/-- **A plan with an exchange in the last gap.** The cycle `r₀` joins the two last steep tours
there, at its edge `u v`. It passes this edge and its image by `s` in the same direction; if it
makes no join in the first gap, the image is not on its path there. -/
theorem isHamiltonDecomposableInto_of_plan_last
    (hC : ∀ r, PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph G (C r))
    (hd : ∀ r r', r ≠ r' → Disjoint (C r) (C r')) (hm : 2 ≤ m)
    (c1 : ∀ t, c₀ (t + s) = c₀ t) (c2 : ∀ t t', c₀ t = c₀ t' → ∃ k : ℕ, t' = t + k • s)
    {r₀ : Fin 3} {u v : T}
    (La : Lanes C m lo μ A B fun r => if r = r₀ then some (u, v) else none)
    (hK : ∀ r, 3 * lo r ≤ K)
    (adj : ∀ r g, g < lo r → (C r).Adj (μ r g).1 (μ r g).2)
    (apart : ∀ r r' g, r ≠ r' → g < lo r → g < lo r' → (μ r g).1 ≠ (μ r' g).1 ∧
      (μ r g).1 ≠ (μ r' g).2 ∧ (μ r g).2 ≠ (μ r' g).1 ∧ (μ r g).2 ≠ (μ r' g).2)
    (join : ∀ k, k / 3 < lo (col k) →
      lab c₀ lo μ k (μ (col k) (k / 3)).1 ≠ lab c₀ lo μ k (μ (col k) (k / 3)).2)
    {f : ℕ → T} {N : ℕ} (R : IsRun (C r₀) f N) (d : Dir f N u v) (d' : Dir f N (u + s) (v + s))
    (first : lo r₀ = 0 → ∀ a ∈ sides (path A B r₀ 0), a ≠ s(u + s, v + s))
    (ne : lab c₀ lo μ K u ≠ lab c₀ lo μ K v)
    (all : ∀ t, lab c₀ lo μ K t = lab c₀ lo μ K u ∨ lab c₀ lo μ K t = lab c₀ lo μ K v) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (⨆ r, C r) (m + 1) ⊔ steep (Equiv.addRight s) (m + 1)) 4 := by
  obtain ⟨σ, δ, S, L⟩ := exists_state_upto (C := C) c1 c2 La.le adj apart join (3 * m)
  have eK : lab c₀ lo μ (3 * m) = lab c₀ lo μ K :=
    lab_eq c₀ lo μ (fun r => by have := La.le r; omega) hK
  rw [← eK] at ne all
  have noTop : ∀ r, upto lo μ (3 * m) r m = none := fun r => by
    have := La.le r
    rw [upto_all La.le, ite_eq_right (by omega)]
  have new : ∀ {x y}, lab c₀ lo μ (3 * m) x ≠ lab c₀ lo μ (3 * m) y → ∀ i' g' p' q',
      upto lo μ (3 * m) i' g' = some (p', q') → s(x, y) ≠ s(p', q') :=
    fun {x y} hxy i' g' p' q' h' k' => by
      have := (L.entry h').1
      rcases Sym2.eq_iff.1 k' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hxy this, hxy this.symm]
  have ha : ∀ r', r' ≠ r₀ → ∀ p' q', upto lo μ (3 * m) r' m = some (p', q') →
      u ≠ p' ∧ u ≠ q' ∧ v ≠ p' ∧ v ≠ q' := fun r' _ p' q' h => by
    rw [noTop] at h
    cases h
  obtain ⟨w1, w2⟩ := S.whole_pair_of (noTop r₀) ha le_rfl
  have S' := S.put_of (noTop r₀) ha le_rfl (R.adj_of_dir d) (by simp)
    fun g' p' q' _ h' => new ne _ _ _ _ h'
  have L' := L.merge S (r := r₀) le_rfl w1 w2 ne
  have gl : ∀ t, glue (lab c₀ lo μ (3 * m)) u v t = lab c₀ lo μ (3 * m) u := fun t => by
    unfold glue
    split_ifs with h
    exacts [rfl, (all t).resolve_right h]
  have old : ∀ r g, g < m → put (upto lo μ (3 * m)) r₀ m u v r g = upto lo μ (3 * m) r g :=
    fun r g h => by
      simp only [put]
      rw [ite_eq_right (by omega)]
  have F : Filled C m s lo μ A B (fun r => if r = r₀ then some (u, v) else none) lo
      (put (upto lo μ (3 * m)) r₀ m u v) _ :=
    { state := S'
      one := L'.one (count_le_one.2 fun t t' => by rw [gl, gl])
      ev := La.evlo
      le := fun r => ⟨le_rfl, La.le r⟩
      low := fun r g h => by
        have := La.le r
        rw [old r g (by omega), upto_all La.le, ite_eq_left h]
      mid := fun r g p q h1 h2 h3 => by
        rw [old r g h3, upto_all La.le, ite_eq_right (by omega)] at h2
        cases h2
      full := fun r g h => by
        have := La.le r
        simp [old r g (by omega), upto_all La.le, h]
      high := fun r g h h' => by rw [old r g h', upto_all La.le, ite_eq_right (by omega)]
      top := fun r => by
        simp only [put, and_true]
        split_ifs
        exacts [rfl, noTop r] }
  obtain ⟨e', σ', F'⟩ := F.all La
  refine F'.isHamiltonDecomposableInto La hC hd hm (Or.inr ⟨r₀, u, v, f, N, by simp,
    fun r h => by simp [h], R, d, d', fun k0 => ?_, first⟩)
  refine new ?_ r₀ 0 _ _ (by rw [upto_all La.le, ite_eq_left k0])
  rwa [L.label, L.label]

end plan

end Planned

end LayerStages
