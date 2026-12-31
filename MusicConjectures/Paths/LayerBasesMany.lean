module

public import MusicConjectures.Paths.LayerBases
public import MusicConjectures.Paths.ManyTours

/-!
# Layers with few places and any number of tours: a pattern that repeats

`LayerBases.lean` starts from exchanges found by a search, for layers with two tours each. This file
does the same for layers with any number of tours, one edge of each tour exchanged in every gap.

* `Ends.gapAll`: how the ends of a strip are joined after one gap more, for any number of edges.
* `Stock`: a layer, its tours, a base, a block of two gaps. `Stock.OkIn`: what the kernel checks.
* `Stock.OkIn.isHamiltonDecomposableInto`: with `k` tours in each layer, `k + 1` Hamilton cycles,
  for the layers of the base and any even number more.

`ThreeLayers.lean` applies this to layers with three tours. The method is our own (see
`LayerStages.lean` for the construction it comes from).
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Strands Layers TourDirection

/-! ### Comparisons that the kernel does fast -/

theorem nat_beq {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- `f x`, with the number `x` worked out first: the kernel does not do it again in `f`. -/
def force {α : Type*} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn x (f 0) fun n => f (n + 1)

theorem force_eq {α : Type*} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- `capOne` on a list `M` read once, where `M` joins `a` to `x` and `b` to `y`. -/
def capGo (a b x y : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, z :: M => (bif Nat.beq i a then b else bif Nat.beq i b then a else
      bif Nat.beq z a then y else bif Nat.beq z b then x else z) :: capGo a b x y (i + 1) M

theorem getElem?_capGo {a b x y : ℕ} : ∀ (M : List ℕ) (k i : ℕ), (capGo a b x y k M)[i]? =
    M[i]?.map fun z => if k + i = a then b else if k + i = b then a else
      if z = a then y else if z = b then x else z
  | [], _, _ => by simp [capGo]
  | z :: M, k, 0 => by simp [capGo, cond_eq_ite]
  | z :: M, k, i + 1 => by
    simp only [capGo, List.getElem?_cons_succ, getElem?_capGo M (k + 1) i,
      show k + 1 + i = k + (i + 1) by omega]

/-- `capOne` where `capOk` holds, `none` elsewhere. -/
def capFast (n : ℕ) (M : List ℕ) (a b : ℕ) : Option (List ℕ) :=
  force (M.getD a 0) fun x => force (M.getD b 0) fun y =>
    bif Nat.beq M.length n && Nat.blt a n && Nat.blt b n && !Nat.beq x a && !Nat.beq x b &&
      !Nat.beq y a && !Nat.beq y b then some (capGo a b x y 0 M) else none

theorem capFast_eq {n a b : ℕ} {M M' : List ℕ} (h : capFast n M a b = some M') :
    capOk n M a b = true ∧ M' = capOne n M a b := by
  simp only [capFast, force_eq, cond_eq_ite, Bool.and_eq_true, Bool.not_eq_true', nat_beq,
    Option.ite_none_right_eq_some, Option.some.injEq, ← Bool.not_eq_true, Nat.blt,
    Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, rfl⟩ := h
  refine ⟨by simp only [capOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; tauto, ?_⟩
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_capGo, capOne, List.getElem?_map]
  rcases Nat.lt_or_ge i M.length with h | h
  · simp [h]
  · simp [h]

/-! ### One gap, any number of edges -/

section strip

variable {N s : ℕ} [NeZero N] {F : ℕ → ℕ → Bool}

/-- The places of the edges `y`. -/
def spots (y : List (ℕ × ℕ)) : List ℕ := y.flatMap fun x => [x.1, x.2]

theorem mem_spots {y : List (ℕ × ℕ)} {t : ℕ} : t ∈ spots y ↔ ∃ x ∈ y, t = x.1 ∨ t = x.2 := by
  simp [spots]

/-- `F` does not change along what is left of the steep steps in the gap `g`. -/
structure AlongAll (N : ℕ) (F : ℕ → ℕ → Bool) (g : ℕ) (y : List (ℕ × ℕ)) : Prop where
  vert : ∀ t < N, t ∉ spots y → F g t = F (g + 1) t
  low : ∀ x ∈ y, F g x.1 = F g x.2
  high : ∀ x ∈ y, F (g + 1) x.1 = F (g + 1) x.2

/-- The ends after exchanges at the edges `y` above, if no strand is closed. -/
def capAll (N : ℕ) : List ℕ → List (ℕ × ℕ) → Option (List ℕ)
  | M, [] => some M
  | M, x :: y => force (N + x.1) fun a => force (N + x.2) fun b =>
      (capFast (2 * N) M a b).bind fun M₁ => capAll N M₁ y

omit [NeZero N] in
theorem capAll_sound {G' : ℕ → Bool} : ∀ {y : List (ℕ × ℕ)} {M M' : List ℕ} {G : ℕ → Bool},
    capAll N M y = some M' → (spots y).Nodup →
    (∀ i < 2 * N, M.getD i 0 < 2 * N) → (∀ i < 2 * N, G i = G (M.getD i 0)) →
    (∀ x ∈ y, G (N + x.1) = G (N + x.2)) → (∀ x ∈ y, G' (N + x.1) = G' (N + x.2)) →
    (∀ i < 2 * N, (∀ t ∈ spots y, i ≠ N + t) → G' i = G i) →
    (∀ i < 2 * N, M'.getD i 0 < 2 * N) ∧ (∀ i < 2 * N, G' i = G' (M'.getD i 0)) ∧
      ∀ i < 2 * N, ∃ j < 2 * N, G i = G' j
  | [], M, M', G, h, _, lt, pair, _, _, same => by
    obtain rfl : M = M' := by simpa [capAll] using h
    have e : ∀ i < 2 * N, G' i = G i := fun i hi => same i hi (by simp [spots])
    exact ⟨lt, fun i hi => by rw [e i hi, e _ (lt i hi), pair i hi],
      fun i hi => ⟨i, hi, (e i hi).symm⟩⟩
  | x :: y, M, M', G, h, nd, lt, pair, low, high, same => by
    simp only [capAll, force_eq] at h
    obtain ⟨M₁, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ok, rfl⟩ := capFast_eq h1
    have nd' : x.1 ∉ spots y ∧ x.2 ∉ spots y ∧ (spots y).Nodup := by
      simp only [spots, List.flatMap_cons, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, not_or] at nd
      exact ⟨nd.1.2, nd.2.1, nd.2.2⟩
    let G₁ : ℕ → Bool := fun i => if i = N + x.1 ∨ i = N + x.2 then G' i else G i
    have g0 : ∀ i, i ≠ N + x.1 → i ≠ N + x.2 → G₁ i = G i := fun i n1 n2 => by simp [G₁, n1, n2]
    have g1 : ∀ z ∈ y, G₁ (N + z.1) = G (N + z.1) ∧ G₁ (N + z.2) = G (N + z.2) := by
      intro z hz
      have m1 : z.1 ∈ spots y := mem_spots.2 ⟨z, hz, Or.inl rfl⟩
      have m2 : z.2 ∈ spots y := mem_spots.2 ⟨z, hz, Or.inr rfl⟩
      have a : ∀ t ∈ spots y, G₁ (N + t) = G (N + t) := fun t ht =>
        g0 _ (fun e => nd'.1 (by rwa [← Nat.add_left_cancel e]))
          fun e => nd'.2.1 (by rwa [← Nat.add_left_cancel e])
      exact ⟨a _ m1, a _ m2⟩
    obtain ⟨l1, p1, c1⟩ := cap_sound (G := G) (G' := G₁) ok lt pair (low x (by simp))
      (by simpa [G₁] using high x (by simp)) fun i _ => g0 i
    obtain ⟨l2, p2, c2⟩ := capAll_sound (G := G₁) (G' := G') h nd'.2.2 l1 p1
      (fun z hz => by rw [(g1 z hz).1, (g1 z hz).2]; exact low z (by simp [hz]))
      (fun z hz => high z (by simp [hz])) fun i hi hy => by
        by_cases n : i = N + x.1 ∨ i = N + x.2
        · simp [G₁, n]
        · rw [not_or] at n
          rw [g0 i n.1 n.2]
          refine same i hi fun t ht => ?_
          simp only [spots, List.flatMap_cons, List.cons_append, List.nil_append,
            List.mem_cons] at ht
          rcases ht with rfl | rfl | ht
          exacts [n.1, n.2, hy t ht]
    refine ⟨l2, p2, fun i hi => ?_⟩
    obtain ⟨j, hj, e⟩ := c1 i hi
    obtain ⟨j', hj', e'⟩ := c2 j hj
    exact ⟨j', hj', e.trans e'⟩

/-- **One gap more.** -/
theorem Ends.gapAll {m : ℕ} {M M' : List ℕ} {y : List (ℕ × ℕ)} (H : Ends N F m M)
    (A : AlongAll N F m y) (nd : (spots y).Nodup) (h : capAll N M y = some M') :
    Ends N F (m + 1) M' := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have top : ∀ m t, tip N F m (N + t) = F m t := fun m t => by simp [tip]
  obtain ⟨l, p, c⟩ := capAll_sound (G := tip N F m) (G' := tip N F (m + 1)) h nd H.lt H.pair
    (fun x hx => by rw [top, top]; exact A.low x hx)
    (fun x hx => by rw [top, top]; exact A.high x hx) fun i hi hy => by
      unfold tip
      split_ifs with h1
      · rfl
      · exact (A.vert (i - N) (by omega) fun h2 => hy _ h2 (by omega)).symm
  refine ⟨l, p, fun g hg t ht => ?_⟩
  rcases Nat.lt_or_ge m g with h1 | h1
  · obtain rfl : g = m + 1 := by omega
    exact ⟨N + t, by omega, by simp [top]⟩
  · obtain ⟨i, hi, e⟩ := H.cover g h1 t ht
    obtain ⟨j, hj, e'⟩ := c i hi
    exact ⟨j, hj, e.trans e'⟩

/-- The two lists are the same. -/
def alikeAll : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: l' => Nat.beq a b && alikeAll l l'
  | _, _ => false

theorem eq_of_alikeAll : ∀ {l l' : List ℕ}, alikeAll l l' = true → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [alikeAll, Bool.and_eq_true, nat_beq] at h
    rw [h.1, eq_of_alikeAll h.2]

/-- The gaps `L` on top of ends joined as in `M` give ends joined as in `M'`. -/
def growsAll (N : ℕ) : List ℕ → List (List (ℕ × ℕ)) → List ℕ → Bool
  | M, [], M' => alikeAll M M'
  | M, y :: L, M' => (capAll N M y).any fun M₁ => growsAll N M₁ L M'

/-- **A strip on top of a strip.** -/
theorem Ends.growAll {M' : List ℕ} : ∀ {L : List (List (ℕ × ℕ))} {m : ℕ} {M : List ℕ},
    Ends N F m M → (∀ j (h : j < L.length), AlongAll N F (m + j) L[j]) →
    (∀ y ∈ L, (spots y).Nodup) → growsAll N M L M' = true → Ends N F (m + L.length) M'
  | [], m, M, H, _, _, h => by
    obtain rfl : M = M' := eq_of_alikeAll (by simpa [growsAll] using h)
    exact H
  | y :: L, m, M, H, hL, ha, h => by
    obtain ⟨M₁, h1, h2⟩ := (Option.any_eq_true _ _).1 h
    have := Ends.growAll (H.gapAll (hL 0 (by simp)) (ha y (by simp)) h1)
      (fun j hj => by
        have := hL (j + 1) (by simpa using hj)
        rwa [show m + (j + 1) = m + 1 + j by omega] at this)
      (fun z hz => ha z (by simp [hz])) h2
    rwa [List.length_cons, show m + (L.length + 1) = m + 1 + L.length by omega]

/-- The ends met along the steep tour from the end `i`: `i`, the end joined to it, and so on.
A place `t` of the last layer is joined to the place `add t s` of the first, and `s'` undoes `s`. -/
def walk (N : ℕ) (add : ℕ → ℕ → ℕ) (s s' : ℕ) (M : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, i => force (M.getD i 0) fun j => i :: j :: bif Nat.ble N j then
      force (add (j - N) s) (walk N add s s' M f) else force (add j s') fun t =>
        bif Nat.beq (add t s) j then force (N + t) (walk N add s s' M f) else []

/-- The steep tours close to one: a walk along one of them meets all the ends. -/
def closesAll (N : ℕ) (add : ℕ → ℕ → ℕ) (s : ℕ) (M : List ℕ) : Bool :=
  force (((List.range N).find? fun t => Nat.beq (add t s) 0).getD 0) fun s' =>
    (List.range (2 * N)).all fun i => (walk N add s s' M N 0).any (Nat.beq i)

theorem Ends.closesAll {add : ℕ → ℕ → ℕ} (add_lt : ∀ a b, add a b < N) {m : ℕ} {M : List ℕ}
    (H : Ends N F m M) (h : LayerStages.closesAll N add s M = true)
    (hw : ∀ t < N, F m t = F 0 (add t s)) : ∀ g ≤ m, ∀ t < N, F g t = F 0 0 := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [LayerStages.closesAll, force_eq] at h
  generalize ((List.range N).find? fun t => Nat.beq (add t s) 0).getD 0 = s' at h
  have key : ∀ f i, i < 2 * N → ∀ x ∈ walk N add s s' M f i, tip N F m x = tip N F m i := by
    intro f
    induction f with
    | zero => simp [walk]
    | succ f ih =>
      intro i hi x hx
      simp only [walk, force_eq, List.mem_cons] at hx
      have p := H.pair i hi
      have l := H.lt i hi
      rcases hx with rfl | rfl | hx
      · rfl
      · exact p.symm
      · generalize M.getD i 0 = j at hx p l
        rw [p]
        rcases Nat.lt_or_ge j N with h1 | h1
        · rw [show Nat.ble N j = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega,
            Bool.cond_false] at hx
          cases e : Nat.beq (add (add j s') s) j with
          | false => simp [e] at hx
          | true =>
            rw [e, Bool.cond_true] at hx
            have b := add_lt j s'
            rw [ih _ (by omega) x hx]
            have := hw _ b
            rw [nat_beq.1 e] at this
            simpa [tip, h1] using this
        · rw [show Nat.ble N j = true by simpa using h1, Bool.cond_true] at hx
          have b := add_lt (j - N) s
          rw [ih _ (by omega) x hx]
          have := hw (j - N) (by omega)
          simp only [tip, b, ite_true, Nat.not_lt.2 h1, ite_false, this]
  have all : ∀ i < 2 * N, tip N F m i = F 0 0 := fun i hi => by
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 hi))
    rw [nat_beq.1 e, key N 0 (by omega) x hx]
    simp [tip, hN]
  intro g hg t ht
  obtain ⟨i, hi, e⟩ := H.cover g hg t ht
  rw [e, all i hi]

end strip

/-! ### What the kernel checks

The checks compare numbers with `Nat.beq`, which the kernel does fast, and read each list once. -/

/-- The steps of a closed run. -/
def turns (l : List ℕ) : List (ℕ × ℕ) := l.zip (l.tail ++ l.take 1)

theorem mem_turns {l : List ℕ} {x : ℕ × ℕ} : x ∈ turns l ↔
    ∃ i < l.length, l.getD i 0 = x.1 ∧ l.getD ((i + 1) % l.length) 0 = x.2 := by
  have len : (l.tail ++ l.take 1).length = l.length := by
    rcases l with _ | ⟨a, l⟩ <;> simp
  have get : ∀ i (hi : i < l.length), (l.tail ++ l.take 1)[i]'(len ▸ hi) =
      l.getD ((i + 1) % l.length) 0 := by
    intro i hi
    rcases l with _ | ⟨a, l⟩
    · simp at hi
    · simp only [List.length_cons] at hi ⊢
      rcases Nat.lt_or_ge i l.length with h | h
      · rw [Nat.mod_eq_of_lt (by omega)]
        simp [h]
      · obtain rfl : i = l.length := by omega
        simp
  rw [turns, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi : i < l.length := by simpa [len] using hi
    exact ⟨i, hi, by simp [hi], by simp only [List.getElem_zip, get i hi]⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, by simpa [len] using hi, ?_⟩
    rw [List.getElem_zip, get i hi, h2]
    exact Prod.ext (by rw [← h1]; simp [hi]) rfl

theorem turn_mem {l : List ℕ} {N i : ℕ} (len : l.length = N) (hi : i < N) :
    (l.getD i 0, l.getD ((i + 1) % N) 0) ∈ turns l := by
  subst len
  exact mem_turns.2 ⟨i, hi, rfl, rfl⟩

/-- The same edge of notes. -/
def alike (x y : ℕ × ℕ) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2 y.2 || Nat.beq x.1 y.2 && Nat.beq x.2 y.1

theorem alike_eq (x y : ℕ × ℕ) : alike x y = sameEdge x y := rfl

/-- `x` is an edge of the closed run `l`. -/
def among (l : List ℕ) (x : ℕ × ℕ) : Bool := (turns l).any (alike x)

theorem among_iff {l : List ℕ} {u v : ℕ} : among l (u, v) = true ↔
    ∃ i < l.length, (l.getD i 0 = u ∧ l.getD ((i + 1) % l.length) 0 = v) ∨
      (l.getD i 0 = v ∧ l.getD ((i + 1) % l.length) 0 = u) := by
  simp only [among, List.any_eq_true, mem_turns, alike, Bool.or_eq_true, Bool.and_eq_true,
    nat_beq]
  constructor
  · rintro ⟨x, ⟨i, hi, h1, h2⟩, h⟩
    exact ⟨i, hi, by rw [h1, h2]; tauto⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨(_, _), ⟨i, hi, rfl, rfl⟩, by dsimp only; tauto⟩

/-- No number comes twice. -/
def distinct : List ℕ → Bool
  | [] => true
  | a :: l => !l.any (Nat.beq a) && distinct l

theorem nodup_of_distinct : ∀ {l : List ℕ}, distinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      nat_beq] at h
    exact List.nodup_cons.2 ⟨fun m => h.1 a m rfl, nodup_of_distinct h.2⟩

/-- Exchanges on layers of `N` places with the steps `steps` and the shift `s`: the `k` tours of a
layer, the edges exchanged in the gaps of the base (one of each tour in each gap), those of a block
to put on top of it any number of times, and how the ends are joined. -/
structure Stock (k : ℕ) where
  (N : ℕ)
  (steps : List ℕ)
  (s : ℕ)
  (tours : List (List ℕ))
  (base block : List (List (ℕ × ℕ)))
  (M : List ℕ)

namespace Stock

variable {k : ℕ} (K : Stock k) (add : ℕ → ℕ → ℕ)

/-- The tour `r`. -/
def list (r : ℕ) : List ℕ := K.tours.getD r []

/-- The runs are closed tours of the layer, without a common edge, and use all its edges. -/
def runsOk : Bool :=
  Nat.ble 3 K.N && (List.range k).all (fun r => Nat.beq (K.list r).length K.N &&
      (List.range K.N).all (fun t => (K.list r).any (Nat.beq t)) &&
      (K.list r).all (fun t => Nat.blt t K.N) &&
      (turns (K.list r)).all fun x => K.steps.any fun d =>
        Nat.beq (add x.1 d) x.2 || Nat.beq (add x.2 d) x.1) &&
    (List.range k).all (fun r => (List.range r).all fun r' =>
      (turns (K.list r)).all fun x => !among (K.list r') x) &&
    (List.range K.N).all fun t => K.steps.all fun d =>
      (List.range k).any fun r => among (K.list r) (t, add t d)

/-- The edges of the gap are on the tours, one on each, and do not touch. -/
def gapOk (y : List (ℕ × ℕ)) : Bool :=
  Nat.beq y.length k && ((List.range k).all fun r => among (K.list r) (y.getD r (0, 0))) &&
    distinct (spots y)

end Stock

/-- Two gaps in a row: a different edge for each tour. -/
def FollowsAll (k : ℕ) (y z : List (ℕ × ℕ)) : Prop :=
  ((List.range k).all fun r => !alike (y.getD r (0, 0)) (z.getD r (0, 0))) = true

/-- Each gap can follow the one before. -/
def chained (k : ℕ) : List (List (ℕ × ℕ)) → Bool
  | y :: z :: L => ((List.range k).all fun r => !alike (y.getD r (0, 0)) (z.getD r (0, 0))) &&
      chained k (z :: L)
  | _ => true

theorem isChain_of_chained {k : ℕ} : ∀ {L : List (List (ℕ × ℕ))}, chained k L = true →
    L.IsChain (FollowsAll k)
  | [], _ => .nil
  | [_], _ => .singleton _
  | y :: z :: L, h => by
    rw [chained, Bool.and_eq_true] at h
    exact .cons_cons h.1 (isChain_of_chained h.2)

namespace Stock

variable {k : ℕ} (K : Stock k) (add : ℕ → ℕ → ℕ)

/-- **What the kernel checks.** -/
def OkIn : Prop :=
  K.runsOk add = true ∧ 1 ≤ K.base.length ∧ K.block.length = 2 ∧
    (K.base ++ K.block).all K.gapOk = true ∧
    chained k (K.base ++ K.block ++ K.block.take 1) = true ∧
    growsAll K.N (straight K.N) K.base K.M = true ∧ growsAll K.N K.M K.block K.M = true ∧
    closesAll K.N add K.s K.M = true

instance : Decidable (K.OkIn add) := by unfold OkIn; infer_instance

/-- The same but for the last condition: nothing is said of the last layer and the first. -/
def OpenIn : Prop :=
  K.runsOk add = true ∧ 1 ≤ K.base.length ∧ K.block.length = 2 ∧
    (K.base ++ K.block).all K.gapOk = true ∧
    chained k (K.base ++ K.block ++ K.block.take 1) = true ∧
    growsAll K.N (straight K.N) K.base K.M = true ∧ growsAll K.N K.M K.block K.M = true

instance : Decidable (K.OpenIn add) := by unfold OpenIn; infer_instance

theorem OkIn.toOpenIn {K : Stock k} {add : ℕ → ℕ → ℕ} (h : K.OkIn add) : K.OpenIn add :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- The same for the notes of a note clock. -/
abbrev Ok : Prop := K.OkIn fun a b => (a + b) % K.N

/-! ### Soundness -/

variable {T : Type*} [AddCommGroup T] {c : ℕ → T} {K : Stock k} {add : ℕ → ℕ → ℕ}

/-- The base and `j` blocks on top of it. -/
def gaps (K : Stock k) : ℕ → List (List (ℕ × ℕ))
  | 0 => K.base
  | j + 1 => gaps K j ++ K.block

/-- The edges exchanged in the gaps `L`. -/
def table (c : ℕ → T) (L : List (List (ℕ × ℕ))) (r : Fin k) (g : ℕ) : Option (T × T) :=
  L[g]?.map fun y => note c (y.getD r (0, 0))

/-- The tour `r` as a run of places. -/
def run (K : Stock k) (c : ℕ → T) (r : ℕ) (i : ℕ) : T := c ((K.list r).getD (i % K.N) 0)

/-- The tours of a layer. -/
def tour (K : Stock k) (c : ℕ → T) (r : Fin k) : SimpleGraph T := runGraph (K.run c r) K.N

omit [AddCommGroup T] in
theorem run_mod (r i : ℕ) : K.run c r (i % K.N) = K.run c r i := by simp [run]

theorem OpenIn.three_le (h : K.OpenIn add) : 3 ≤ K.N := by
  have := h.1
  simp only [runsOk, Bool.and_eq_true] at this
  exact Nat.le_of_ble_eq_true this.1.1.1

theorem OpenIn.length_list (h : K.OpenIn add) {r : ℕ} (hr : r < k) : (K.list r).length = K.N := by
  have := h.1
  simp only [runsOk, Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.1.1.2 r (List.mem_range.2 hr)
  simp only [Bool.and_eq_true] at this
  exact Nat.eq_of_beq_eq_true this.1.1.1

theorem OpenIn.run_spec (h : K.OpenIn add) (hc : Coding T K.N add c) {r : ℕ} (hr : r < k) {t : ℕ}
    (ht : t < K.N) : (∃ i < K.N, (K.list r).getD i 0 = t) ∧ (K.list r).getD t 0 < K.N ∧
      ∃ d ∈ K.steps, K.run c r t + c d = K.run c r (t + 1) ∨
        K.run c r (t + 1) + c d = K.run c r t := by
  have len := h.length_list hr
  have := h.1
  simp only [runsOk, Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.1.1.2 r (List.mem_range.2 hr)
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    nat_beq, Bool.or_eq_true] at this
  obtain ⟨⟨⟨-, a1⟩, a2⟩, a3⟩ := this
  have h1 : ∃ i < K.N, (K.list r).getD i 0 = t := by
    obtain ⟨x, hx, rfl⟩ := a1 t ht
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    exact ⟨i, len ▸ hi, by simp [hi, e]⟩
  have h2 : (K.list r).getD t 0 < K.N := by
    have ht' : t < (K.list r).length := len.symm ▸ ht
    have := a2 _ (List.getElem_mem ht')
    simpa [Nat.blt, ht'] using this
  obtain ⟨d, hd, h3⟩ := a3 _ (turn_mem len ht)
  dsimp only at h3
  refine ⟨h1, h2, d, hd, ?_⟩
  simp only [run, Nat.mod_eq_of_lt ht]
  rcases h3 with h3 | h3
  · left; rw [← h3, hc.map_add]
  · right; rw [← hc.map_add, h3]

theorem OpenIn.surj (h : K.OpenIn add) (hc : Coding T K.N add c) (r : Fin k) (t : T) :
    ∃ i < K.N, K.run c r i = t := by
  obtain ⟨a, ha, rfl⟩ := hc.surj t
  obtain ⟨⟨i, hi, e⟩, -⟩ := h.run_spec hc r.2 ha
  exact ⟨i, hi, by rw [run, Nat.mod_eq_of_lt hi, e]⟩

theorem OpenIn.isRun (h : K.OpenIn add) (hc : Coding T K.N add c) (r : Fin k) :
    IsRun (K.tour c r) (K.run c r) K.N :=
  isRun_runGraph h.three_le (run_mod r) (h.surj hc r) hc.card

theorem OpenIn.tour_adj (h : K.OpenIn add) (hc : Coding T K.N add c) (r : Fin k) {i : ℕ}
    (hi : i < K.N) :
    (circulantGraph {t | ∃ d ∈ K.steps, t = c d}).Adj (K.run c r i) (K.run c r (i + 1)) := by
  obtain ⟨-, -, d, hd, h1⟩ := h.run_spec hc r.2 hi
  simp only [circulantGraph, fromRel_adj]
  refine ⟨LayerStages.run_ne h.three_le (run_mod r) (h.surj hc r) hc.card i, ?_⟩
  rcases h1 with h1 | h1
  · right; rw [← h1]; exact ⟨d, hd, by simp⟩
  · left; rw [← h1]; exact ⟨d, hd, by simp⟩

theorem OpenIn.isHamiltonianCycleSubgraph (h : K.OpenIn add) (hc : Coding T K.N add c) (r : Fin k) :
    PaperLib.SimpleGraph.IsHamiltonianCycleSubgraph
      (circulantGraph {t | ∃ d ∈ K.steps, t = c d}) (K.tour c r) :=
  isHamiltonianCycleSubgraph_runGraph h.three_le (run_mod r) (h.surj hc r) hc.card
    fun _ hi => h.tour_adj hc r hi

theorem OpenIn.adj_of_among (h : K.OpenIn add) (hc : Coding T K.N add c) {r : Fin k} {u v : ℕ}
    (h' : among (K.list r) (u, v) = true) : (K.tour c r).Adj (c u) (c v) := by
  rw [among_iff, h.length_list r.2] at h'
  obtain ⟨i, hi, h'⟩ := h'
  have key : ∀ {u v}, (K.list r).getD i 0 = u ∧ (K.list r).getD ((i + 1) % K.N) 0 = v →
      Dir (K.run c r) K.N (c u) (c v) := fun {u v} h1 =>
    ⟨i, hi, by rw [run, Nat.mod_eq_of_lt hi, h1.1], by rw [run, h1.2]⟩
  rcases h' with h' | h'
  · exact (h.isRun hc r).adj_of_dir (key h')
  · exact ((h.isRun hc r).adj_of_dir (key h')).symm

theorem OpenIn.disjoint (h : K.OpenIn add) (hc : Coding T K.N add c) {r r' : Fin k} (hr : r ≠ r') :
    Disjoint (K.tour c r) (K.tour c r') := by
  wlog lt : r' < r generalizing r r'
  · exact (this hr.symm (lt_of_le_of_ne (not_lt.1 lt) hr)).symm
  have h0 := h.1
  simp only [runsOk, Bool.and_eq_true] at h0
  have h0 := List.all_eq_true.1 h0.1.2 r (List.mem_range.2 r.2)
  have h0 := List.all_eq_true.1 h0 r' (List.mem_range.2 lt)
  have key : ∀ i < K.N, ¬ (K.tour c r').Adj (K.run c r i) (K.run c r (i + 1)) := by
    intro i hi h1
    have h2 := List.all_eq_true.1 h0 _ (turn_mem (h.length_list r.2) hi)
    simp only [Bool.not_eq_true'] at h2
    have b : ∀ (r : Fin k) j, (K.list r).getD (j % K.N) 0 < K.N := fun r j =>
      (h.run_spec hc r.2 (Nat.mod_lt j (by have := h.three_le; omega))).2.1
    have bi := b r i
    rw [Nat.mod_eq_of_lt hi] at bi
    have : among (K.list r') ((K.list r).getD i 0, (K.list r).getD ((i + 1) % K.N) 0)
        = true := by
      obtain ⟨-, j, hj, h3⟩ := h1
      have bj := b r' j
      rw [Nat.mod_eq_of_lt hj] at bj
      simp only [run, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3
      rw [among_iff, h.length_list r'.2]
      refine ⟨j, hj, ?_⟩
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨(hc.inj bi bj h3).symm, (hc.inj (b _ _) (b _ _) h4).symm⟩
      · exact Or.inr ⟨(hc.inj (b _ _) bj h4).symm, (hc.inj bi (b _ _) h3).symm⟩
    rw [this] at h2
    exact absurd h2 (by simp)
  rw [disjoint_left]
  rintro t t' ⟨-, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h1
  exacts [key i hi h1, key i hi h1.symm]

theorem OpenIn.sup (h : K.OpenIn add) (hc : Coding T K.N add c) :
    (⨆ r, K.tour c r) = circulantGraph {t | ∃ d ∈ K.steps, t = c d} := by
  have h0 := h.1
  simp only [runsOk, Bool.and_eq_true] at h0
  refine le_antisymm (iSup_le fun r => ?_) ?_
  · rintro t t' ⟨-, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [h.tour_adj hc _ hi, (h.tour_adj hc _ hi).symm]
  · have key : ∀ t : T, ∀ d ∈ K.steps, (⨆ r, K.tour c r).Adj t (t + c d) := by
      intro t d hd
      obtain ⟨a, ha, rfl⟩ := hc.surj t
      have h2 := List.all_eq_true.1 (List.all_eq_true.1 h0.2 a (List.mem_range.2 ha)) d hd
      obtain ⟨r, hr, h3⟩ := List.any_eq_true.1 h2
      rw [iSup_adj]
      exact ⟨⟨r, List.mem_range.1 hr⟩, by
        simpa only [hc.map_add] using h.adj_of_among hc (r := ⟨r, List.mem_range.1 hr⟩) h3⟩
    intro t t' h1
    simp only [circulantGraph, fromRel_adj] at h1
    rcases h1.2 with ⟨d, hd, h2⟩ | ⟨d, hd, h2⟩
    · have := key t' _ hd
      rw [← h2, add_sub_cancel] at this
      exact this.symm
    · have := key t _ hd
      rwa [← h2, add_sub_cancel] at this

/-! ### The gaps of the base and of the blocks -/

theorem OpenIn.length_gaps (h : K.OpenIn add) : ∀ j, (K.gaps j).length = K.base.length + 2 * j
  | 0 => rfl
  | j + 1 => by rw [gaps, List.length_append, h.length_gaps j, h.2.2.1]; ring

theorem OpenIn.gapOk (h : K.OpenIn add) : ∀ j, ∀ y ∈ K.gaps j, K.gapOk y = true
  | 0, y, hy => List.all_eq_true.1 h.2.2.2.1 y (List.mem_append_left _ hy)
  | j + 1, y, hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact h.gapOk j y hy
    · exact List.all_eq_true.1 h.2.2.2.1 y (List.mem_append_right _ hy)

theorem OpenIn.gap (h : K.OpenIn add) (hc : Coding T K.N add c) {j : ℕ} {y : List (ℕ × ℕ)}
    (hy : y ∈ K.gaps j) : y.length = k ∧
    (∀ r < k, ((y.getD r (0, 0)).1 < K.N ∧ (y.getD r (0, 0)).2 < K.N) ∧
      among (K.list r) (y.getD r (0, 0)) = true) ∧ (spots y).Nodup := by
  have := h.gapOk j y hy
  simp only [Stock.gapOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    nat_beq] at this
  refine ⟨this.1.1, fun r hr => ⟨?_, this.1.2 r hr⟩, nodup_of_distinct this.2⟩
  have h1 := this.1.2 r hr
  rw [← Prod.mk.eta (p := y.getD r (0, 0)), among_iff, h.length_list hr] at h1
  obtain ⟨i, hi, h1⟩ := h1
  have b1 := (h.run_spec hc hr hi).2.1
  have b2 := (h.run_spec hc hr (Nat.mod_lt (i + 1) (by omega : 0 < K.N))).2.1
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at b1 <;> rw [h2] at b2
  exacts [⟨b1, b2⟩, ⟨b2, b1⟩]

theorem OpenIn.isChain (h : K.OpenIn add) (j : ℕ) : (K.gaps j).IsChain (FollowsAll k) := by
  obtain ⟨-, -, h2, -, hc, -⟩ := h
  have hc := isChain_of_chained hc
  obtain ⟨b, c, hb⟩ := List.length_eq_two.1 h2
  rw [hb] at hc
  simp only [List.take_succ_cons, List.take_zero, List.append_assoc, List.cons_append,
    List.nil_append] at hc
  obtain ⟨c1, c2, c3⟩ := List.isChain_append.1 hc
  have bc : FollowsAll k b c := by simp_all
  have cb : FollowsAll k c b := by simp_all
  have : (K.gaps j).IsChain (FollowsAll k) ∧ ∀ y ∈ (K.gaps j).getLast?, FollowsAll k y b := by
    induction j with
    | zero => exact ⟨c1, fun y hy => c3 y hy b (by simp)⟩
    | succ j ih =>
      rw [gaps, hb]
      refine ⟨List.isChain_append.2 ⟨ih.1, by simpa using bc, fun y hy z hz => ?_⟩, ?_⟩
      · obtain rfl : b = z := by simpa using hz
        exact ih.2 y hy
      · intro y hy
        obtain rfl : c = y := by simpa using hy
        exact cb
  exact this.1

theorem apart_of_nodup : ∀ {y : List (ℕ × ℕ)} {i j : ℕ}, (spots y).Nodup → i < j →
    j < y.length → (y.getD i (0, 0)).1 ≠ (y.getD j (0, 0)).1 ∧
      (y.getD i (0, 0)).1 ≠ (y.getD j (0, 0)).2 ∧ (y.getD i (0, 0)).2 ≠ (y.getD j (0, 0)).1 ∧
      (y.getD i (0, 0)).2 ≠ (y.getD j (0, 0)).2
  | [], _, _, _, _, h => by simp at h
  | x :: y, i, j, nd, hij, hj => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [spots, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at nd
    have hj' : j < y.length := by simpa using hj
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have m1 : ∀ t, (t = (y.getD j (0, 0)).1 ∨ t = (y.getD j (0, 0)).2) → t ∈ spots y :=
        fun t ht => mem_spots.2 ⟨y.getD j (0, 0), by simp [hj'], ht⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨fun e => nd.1.2 (m1 _ (.inl e)), fun e => nd.1.2 (m1 _ (.inr e)),
        fun e => nd.2.1 (m1 _ (.inl e)), fun e => nd.2.1 (m1 _ (.inr e))⟩
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simpa only [List.getD_cons_succ] using apart_of_nodup nd.2.2 (by omega : i < j) hj'

omit [AddCommGroup T] in
theorem table_some {L : List (List (ℕ × ℕ))} {r : Fin k} {g : ℕ} {p q : T}
    (h : table c L r g = some (p, q)) :
    ∃ hg : g < L.length, p = c (L[g].getD r (0, 0)).1 ∧ q = c (L[g].getD r (0, 0)).2 := by
  obtain ⟨y, h2, h3⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.1 h2
  exact ⟨hg, (Prod.mk.inj h3).1.symm, (Prod.mk.inj h3).2.symm⟩

theorem OpenIn.fit (h : K.OpenIn add) (hc : Coding T K.N add c) (j : ℕ) :
    Fit (K.tour c) (K.gaps j).length ∅ (table c (K.gaps j)) := by
  have ok := fun g (hg : g < (K.gaps j).length) => h.gap hc (List.getElem_mem hg)
  refine ⟨fun h1 => (table_some h1).1.le, ?_, ?_, ?_, by simp⟩
  · intro r g p q h1
    obtain ⟨hg, rfl, rfl⟩ := table_some h1
    exact h.adj_of_among hc ((ok g hg).2.1 r r.2).2
  · intro r r' g p q p' q' hr h1 h2
    obtain ⟨hg, rfl, rfl⟩ := table_some h1
    obtain ⟨-, rfl, rfl⟩ := table_some h2
    obtain ⟨len, b, nd⟩ := ok g hg
    have ne : ∀ {a b : ℕ}, a < K.N → b < K.N → a ≠ b → c a ≠ c b :=
      fun ha hb hab h' => hab (hc.inj ha hb h')
    have b1 := (b r r.2).1
    have b2 := (b r' r'.2).1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with lt | lt
    · obtain ⟨n1, n2, n3, n4⟩ := apart_of_nodup nd lt (by rw [len]; exact r'.2)
      exact ⟨ne b1.1 b2.1 n1, ne b1.1 b2.2 n2, ne b1.2 b2.1 n3, ne b1.2 b2.2 n4⟩
    · obtain ⟨n1, n2, n3, n4⟩ := apart_of_nodup nd lt (by rw [len]; exact r.2)
      exact ⟨ne b1.1 b2.1 n1.symm, ne b1.1 b2.2 n3.symm, ne b1.2 b2.1 n2.symm,
        ne b1.2 b2.2 n4.symm⟩
  · intro r g p q p' q' h1 h2 e
    obtain ⟨hg, rfl, rfl⟩ := table_some h1
    obtain ⟨hg', rfl, rfl⟩ := table_some h2
    have f := List.all_eq_true.1 (List.isChain_iff_getElem.1 (h.isChain j) g hg') r
      (List.mem_range.2 r.2)
    rw [alike_eq, sameEdge_of hc ((ok g hg).2.1 r r.2).1 ((ok (g + 1) hg').2.1 r r.2).1 e] at f
    cases f

/-- The ends after all gaps, for a function that does not change along what is left of the steep
steps and along the edges exchanged. -/
theorem OpenIn.ends (h : K.OpenIn add) (hc : Coding T K.N add c) (j : ℕ) {F' : ℕ → T → Bool}
    (vert : ∀ g < (K.gaps j).length, ∀ t, (∀ (r : Fin k) p q, table c (K.gaps j) r g = some (p, q) →
      t ≠ p ∧ t ≠ q) → F' g t = F' (g + 1) t)
    (pair : ∀ (r : Fin k), ∀ g < (K.gaps j).length, ∀ p q, table c (K.gaps j) r g = some (p, q) →
      F' g p = F' g q ∧ F' (g + 1) p = F' (g + 1) q) :
    Ends K.N (fun g t => F' g (c t)) (K.gaps j).length K.M := by
  have : NeZero K.N := ⟨by have := h.three_le; omega⟩
  let F : ℕ → ℕ → Bool := fun g t => F' g (c t)
  have along : ∀ g (hg : g < (K.gaps j).length), AlongAll K.N F g (K.gaps j)[g] := by
    intro g hg
    obtain ⟨len, b, nd⟩ := h.gap hc (List.getElem_mem hg)
    have tab : ∀ r : Fin k, table c (K.gaps j) r g =
        some (note c ((K.gaps j)[g].getD r (0, 0))) := fun r => by simp [table, hg]
    have at' : ∀ x ∈ (K.gaps j)[g], ∃ r : Fin k, x = (K.gaps j)[g].getD r (0, 0) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, len ▸ hi⟩, by simp [hi]⟩
    have mem : ∀ r : Fin k, (K.gaps j)[g].getD r (0, 0) ∈ (K.gaps j)[g] := fun r => by
      have hr : r.val < (K.gaps j)[g].length := by rw [len]; exact r.2
      simp [hr]
    refine ⟨fun t ht h1 => vert g hg (c t) fun r p q h2 => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [tab] at h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
      exact ⟨fun e => h1 (mem_spots.2 ⟨_, mem r, .inl (hc.inj ht (b r r.2).1.1 e)⟩),
        fun e => h1 (mem_spots.2 ⟨_, mem r, .inr (hc.inj ht (b r r.2).1.2 e)⟩)⟩
    · obtain ⟨r, rfl⟩ := at' x hx
      exact (pair r g hg _ _ (tab r)).1
    · obtain ⟨r, rfl⟩ := at' x hx
      exact (pair r g hg _ _ (tab r)).2
  obtain ⟨-, -, -, -, -, g1, g2⟩ := id h
  have nd : ∀ i, ∀ y ∈ K.gaps i, (spots y).Nodup := fun i y hy => (h.gap hc hy).2.2
  have ends : ∀ i ≤ j, Ends K.N F (K.gaps i).length K.M := by
    intro i
    induction i with
    | zero =>
      intro hi
      have pre : ∀ i, K.base <+: K.gaps i := fun i => by
        induction i with
        | zero => exact List.prefix_rfl
        | succ i ih => exact ih.trans (List.prefix_append _ _)
      have := (ends_straight K.N F).growAll (L := K.base) (fun i hi => by
        have hl := (pre j).length_le
        have := along i (by omega)
        rw [← (pre j).getElem hi] at this
        rwa [Nat.zero_add]) (nd 0) g1
      rwa [Nat.zero_add] at this
    | succ i ih =>
      intro hi
      have pre : ∀ l, K.gaps (i + 1) <+: K.gaps (i + 1 + l) := fun l => by
        induction l with
        | zero => exact List.prefix_rfl
        | succ l ih => exact ih.trans (List.prefix_append _ _)
      have pj := pre (j - (i + 1))
      rw [show i + 1 + (j - (i + 1)) = j by omega] at pj
      have := (ih (by omega)).growAll (L := K.block) (fun l hl => by
        have len := pj.length_le
        have hl' : (K.gaps i).length + l < (K.gaps (i + 1)).length := by
          rw [gaps, List.length_append]; omega
        have := along _ (hl'.trans_le len)
        rw [← pj.getElem hl'] at this
        simpa [gaps] using this) (fun y hy => nd (i + 1) y (List.mem_append_right _ hy)) g2
      rwa [gaps, List.length_append]
  exact ends j le_rfl

theorem OkIn.tied (h : K.OkIn add) (hc : Coding T K.N add c) (j : ℕ) :
    Tied (K.gaps j).length (c K.s) (table (k := k) c (K.gaps j)) := by
  have : NeZero K.N := ⟨by have := h.toOpenIn.three_le; omega⟩
  intro F' L
  let F : ℕ → ℕ → Bool := fun g t => F' g (c t)
  have hcl := h.2.2.2.2.2.2.2
  have all : ∀ g ≤ (K.gaps j).length, ∀ t < K.N, F g t = F 0 0 :=
    (h.toOpenIn.ends hc j L.vert L.pair).closesAll hc.lt hcl fun t ht => by
      rw [L.wrap (c t) fun r p q h2 => absurd (table_some h2).1 (lt_irrefl _), hc.map_add]
  have all' : ∀ g ≤ (K.gaps j).length, ∀ t, F' g t = F' 0 (c 0) := fun g hg t => by
    obtain ⟨a, ha, rfl⟩ := hc.surj t
    exact all g hg a ha
  exact fun g hg t => (all' g hg t).trans (all' 0 (Nat.zero_le _) 0).symm

/-- **A certificate gives one Hamilton cycle more than the layers have**, on the layers of its base
and any even number of layers more. -/
theorem OkIn.isHamiltonDecomposableInto (h : K.OkIn add) (hc : Coding T K.N add c) (j : ℕ)
    (hs : c K.s ≠ 0 ∨ 2 ≤ K.base.length + 2 * j) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {t | ∃ d ∈ K.steps, t = c d}) (K.base.length + 2 * j + 1) ⊔
        steep (Equiv.addRight (c K.s)) (K.base.length + 2 * j + 1)) (k + 1) := by
  classical
  have : Finite T := Nat.finite_of_card_ne_zero (by
    rw [hc.card]; have := h.toOpenIn.three_le; omega)
  have S := (h.toOpenIn.fit hc j).state
  have h1 := S.one (h.tied hc j)
  have h2 := h.2.1
  have := S.isHamiltonDecomposableInto_many (h.toOpenIn.isHamiltonianCycleSubgraph hc)
    (fun r r' hr => h.toOpenIn.disjoint hc hr) (by rw [h.toOpenIn.length_gaps j]; omega)
    (by rwa [h.toOpenIn.length_gaps j]) (fun r g hg => by simp [table, hg])
    (fun r => by simp [table]) h1
  rwa [h.toOpenIn.sup hc, h.toOpenIn.length_gaps j] at this

/-- The case of a note clock. -/
theorem Ok.isHamiltonDecomposableInto (h : K.Ok) (j : ℕ)
    (hs : (K.s : ZMod K.N) ≠ 0 ∨ 2 ≤ K.base.length + 2 * j) :
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {t : ZMod K.N | ∃ d ∈ K.steps, t = d}) (K.base.length + 2 * j + 1) ⊔
        steep (Equiv.addRight (K.s : ZMod K.N)) (K.base.length + 2 * j + 1)) (k + 1) := by
  have : NeZero K.N := ⟨by have := (OkIn.toOpenIn h).three_le; omega⟩
  exact OkIn.isHamiltonDecomposableInto h (coding_zmod K.N) j hs

end Stock

end LayerStages
