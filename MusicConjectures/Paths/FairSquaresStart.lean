module

public import MusicConjectures.Paths.FairSquaresCheck

/-!
# Loops made of squares that grow from a word

A tree of `s` squares has `3 s + 1` cosets (`FairSquares.lean`), so it reaches all the `p` cosets only
when `p` is `1` modulo `3`. For the other primes the squares are put on a loop that is not a tree:
one with `3 s - 1` cosets, two less than a tree. It is given by a word in the generators, walked
from the point `(0, 0)`, and the kernel tests the walk (`startOk`): it closes, meets every point of
its cosets once, and has four edges of `n` for each of its `s` squares.

* `HasLoop.of_closedPairs`: a list of different vertices, each joined to the next and the last to
  the first, is a loop.
* `exists_isSquareLoop_of_startOk`: a word that passes the test is a loop made of squares.
* `hasSquareLoop_of_grownOk`: with a list of squares put on it one by one (`growOk`,
  `FairSquaresCheck.lean`) it gives a loop made of few squares over all the cosets.

Ours (no source): the test and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset SimpleGraph

/-! ### A loop as a list of vertices -/

/-- The pairs of neighbours in the list, and the last one with `z`. -/
def closedPairs {V : Type*} (z : V) : List V → List (V × V)
  | [] => []
  | [x] => [(x, z)]
  | x :: y :: l => (x, y) :: closedPairs z (y :: l)

theorem closedPairs_map {V W : Type*} (f : V → W) (z : V) :
    ∀ l : List V, closedPairs (f z) (l.map f) = (closedPairs z l).map (Prod.map f f)
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    have h := closedPairs_map f z (y :: l)
    simp only [List.map_cons, closedPairs] at h ⊢
    rw [h]; rfl

theorem exists_walk_of_closedPairs {V : Type*} {Gr : SimpleGraph V} (z : V) :
    ∀ (l : List V) (x : V), (∀ e ∈ closedPairs z (x :: l), Gr.Adj e.1 e.2) →
      ∃ (y : V) (P : Gr.Walk x y), P.support = x :: l ∧ Gr.Adj y z ∧
        s(y, z) ::ₘ (P.edges : Multiset (Sym2 V)) =
          (((closedPairs z (x :: l)).map fun e => s(e.1, e.2) : List (Sym2 V)) :
            Multiset (Sym2 V))
  | [], x, h => ⟨x, .nil, rfl, h (x, z) (by simp [closedPairs]), rfl⟩
  | y :: l, x, h => by
    obtain ⟨w, P, h1, h2, h3⟩ := exists_walk_of_closedPairs z l y fun e he =>
      h e (List.mem_cons_of_mem _ he)
    have h4 : Gr.Adj x y := h (x, y) List.mem_cons_self
    refine ⟨w, .cons h4 P, by rw [Walk.support_cons, h1], h2, ?_⟩
    rw [closedPairs, List.map_cons, ← Multiset.cons_coe, ← h3, Walk.edges_cons,
      ← Multiset.cons_coe, Multiset.cons_swap]

/-- **A loop from a list of vertices**, all different, each joined to the next and the last to the
first. -/
theorem HasLoop.of_closedPairs {V : Type*} {Gr : SimpleGraph V} {x : V} {l : List V}
    (hl : (x :: l).Nodup) (h : ∀ e ∈ closedPairs x (x :: l), Gr.Adj e.1 e.2) :
    HasLoop Gr {y | y ∈ x :: l}
      ((closedPairs x (x :: l)).map fun e => s(e.1, e.2) : List (Sym2 V)) := by
  obtain ⟨y, P, h1, h2, h3⟩ := exists_walk_of_closedPairs x l x h
  exact ⟨x, y, h2, P, .mk' (h1 ▸ hl), fun z => by rw [h1]; rfl, h3.symm⟩

/-! ### The test -/

/-- One letter of the word: `0` is one level up, `1` one level down, `2` along the edge of `n` out
of the point, any other along the one into it. -/
def letterStep (p q r : ℕ) (x : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => withValue ((x.2 + 1) % q) fun k => (x.1, k)
  | 1 => withValue ((x.2 + (q - 1)) % q) fun k => (x.1, k)
  | 2 => withValue ((x.1 + r ^ x.2) % p) fun a => (a, x.2)
  | _ => withValue ((x.1 + (p - r ^ x.2 % p)) % p) fun a => (a, x.2)

/-- The points where the letters of the word start, from the point `x`. -/
def wordPoints (p q r : ℕ) : List ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | [], _ => []
  | d :: l, x => x :: wordPoints p q r l (letterStep p q r x d)

/-- `y` is one level above `x`. -/
def isUp (q : ℕ) (x y : ℕ × ℕ) : Bool := y.1 == x.1 && y.2 == (x.2 + 1) % q

/-- `y` is where the edge of `n` out of `x` ends. -/
def isOut (p r : ℕ) (x y : ℕ × ℕ) : Bool := y.1 == (x.1 + r ^ x.2) % p && y.2 == x.2

/-- The number whose binary digits `1` are at the places of the list. -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun v c => withValue (v ||| 1 <<< c) id) 0

/-- No place of the list is a digit `1` of `v` or comes twice. -/
def freshOk : List ℕ → ℕ → Bool
  | [], _ => true
  | c :: l, v => !v.testBit c && withValue (v ||| 1 <<< c) fun v => freshOk l v

/-- The places `k p + a` of the points `(a, k)`. -/
def places (p : ℕ) (L : List (ℕ × ℕ)) : List ℕ := L.map fun x => x.2 * p + x.1

/-- The places of the edges of `c` that the pairs pass, up or down. -/
def upPlaces (p q : ℕ) (Q : List ((ℕ × ℕ) × (ℕ × ℕ))) : List ℕ :=
  places p ((Q.filter fun e => isUp q e.1 e.2).map Prod.fst ++
    (Q.filter fun e => isUp q e.2 e.1).map Prod.snd)

/-- The digits `1` of `m` that are not digits of `t`. -/
def maskDiff (m t : ℕ) : ℕ := m ^^^ (m &&& t)

/-- The test of the points `L` of a word, with the pairs `Q` of neighbours, for `s` squares. -/
def pointsOk (p q r s : ℕ) (L : List (ℕ × ℕ)) (Q : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  (L.all fun x => Nat.blt x.1 p && Nat.blt x.2 q) &&
  (Q.all fun e => isUp q e.1 e.2 || isUp q e.2 e.1 || isOut p r e.1 e.2 || isOut p r e.2 e.1) &&
  freshOk (places p L) 0 &&
  (withValue (maskOf (places p L)) fun m =>
    L.all fun x => (List.range q).all fun k => m.testBit (k * p + x.1)) &&
  (Q.countP fun e => !(e.1.1 == e.2.1)) == 4 * s &&
  Nat.ble (3 * s * q) (L.length + q)

/-- The test of a word `w`, for `s` squares, and of the list `T` of squares put on it. -/
def grownOk (p q s : ℕ) (w : List ℕ) (r : ℕ) (T : List ℕ) : Bool :=
  match wordPoints p q r w (0, 0) with
  | [] => false
  | x :: l => pointsOk p q r s (x :: l) (closedPairs x (x :: l)) &&
      withValue (maskOf ((x :: l).map Prod.fst)) fun v =>
      withValue (maskDiff (maskOf (places p (x :: l)))
        (maskOf (upPlaces p q (closedPairs x (x :: l))))) fun g =>
        growOk p q r (T.flatMap (unpack (p * q + 1) 64)) v g

/-! ### What it says -/

section Proofs

theorem testBit_or_one_shiftLeft (v c i : ℕ) :
    (v ||| 1 <<< c).testBit i = true ↔ v.testBit i = true ∨ i = c := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq,
    eq_comm (a := c)]

theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  have key : ∀ (l : List ℕ) (v : ℕ),
      (l.foldl (fun v c => withValue (v ||| 1 <<< c) id) v).testBit i = true ↔
        v.testBit i = true ∨ i ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro v
      rw [List.foldl_cons, ih, withValue_eq, id, testBit_or_one_shiftLeft, List.mem_cons, or_assoc]
  rw [maskOf, key]
  simp

theorem nodup_of_freshOk : ∀ (l : List ℕ) (v : ℕ), freshOk l v = true →
    l.Nodup ∧ ∀ c ∈ l, v.testBit c = false
  | [], _, _ => by simp
  | c :: l, v, h => by
    simp only [freshOk, withValue_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := nodup_of_freshOk l _ h.2
    have h3 : ∀ d ∈ l, v.testBit d = false ∧ d ≠ c := fun d hd => by
      have h4 := mt (testBit_or_one_shiftLeft v c d).2 (by rw [h2 d hd]; decide)
      rw [not_or, Bool.not_eq_true] at h4
      exact h4
    refine ⟨List.nodup_cons.2 ⟨fun hc => (h3 c hc).2 rfl, h1⟩, fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h.1
    · exact (h3 d hd).1

theorem testBit_maskDiff (m t i : ℕ) :
    (maskDiff m t).testBit i = true ↔ m.testBit i = true ∧ t.testBit i = false := by
  rw [maskDiff, Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit i <;> cases t.testBit i <;> decide

variable {p q : ℕ}

/-- **The points of a word that pass the test are a loop made of squares**, over their cosets. -/
theorem exists_isSquareLoop_of_pointsOk [Fact p.Prime] (hq2 : 2 < q) {r s : ℕ}
    (hr0 : (r : ZMod p) ≠ 0) {x : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : pointsOk p q r s (x :: l) (closedPairs x (x :: l)) = true) :
    ∃ (D : Finset (ZMod p)) (C : Finset (ZMod p × ZMod q)), IsSquareLoop (r : ZMod p) D C s ∧
      3 * s ≤ D.card + 1 ∧
      (∀ a < p, (maskOf ((x :: l).map Prod.fst)).testBit a = true ↔ (a : ZMod p) ∈ D) ∧
      ∀ a < p, ∀ k < q, ((a : ZMod p), (k : ZMod q)) ∈ C →
        (maskDiff (maskOf (places p (x :: l)))
          (maskOf (upPlaces p q (closedPairs x (x :: l))))).testBit (k * p + a) = true := by
  classical
  have hq0 : 0 < q := by omega
  have hqne : NeZero q := ⟨hq0.ne'⟩
  set L := x :: l with hL
  set Q := closedPairs x L with hQ
  simp only [pointsOk, withValue_eq, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq,
    beq_iff_eq, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hlt, hadj⟩, hfresh⟩, hall⟩, hcount⟩, hlen⟩ := h
  -- the points in the group
  let f : ℕ × ℕ → ZMod p × ZMod q := fun y => (y.1, y.2)
  have hcast : ∀ {m a b : ℕ}, a < m → b < m → ((a : ZMod m) = b ↔ a = b) := fun {m a b} ha hb => by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hplace : ∀ {a b k m : ℕ}, a < p → b < p → k * p + a = m * p + b → a = b ∧ k = m := by
    intro a b k m ha hb h
    have h1 := congrArg (· % p) h
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    subst h1
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt ha) (Nat.add_right_cancel h)⟩
  have hmemQ : ∀ (z : ℕ × ℕ) (l : List (ℕ × ℕ)), ∀ e ∈ closedPairs z l, e.1 ∈ l ∧
      (e.2 ∈ l ∨ e.2 = z) := by
    intro z l
    induction l with
    | nil => simp [closedPairs]
    | cons a l ih =>
      cases l with
      | nil => simp [closedPairs]
      | cons b l =>
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · simp
        · obtain ⟨h1, h2⟩ := ih e he
          exact ⟨List.mem_cons_of_mem _ h1, h2.imp_left (List.mem_cons_of_mem _)⟩
  have hQlt : ∀ e ∈ Q, (e.1.1 < p ∧ e.1.2 < q) ∧ e.2.1 < p ∧ e.2.2 < q := fun e he => by
    obtain ⟨h1, h2⟩ := hmemQ x L e he
    exact ⟨hlt _ h1, hlt _ (h2.elim id fun h => h ▸ List.mem_cons_self)⟩
  have hinj : ∀ y ∈ L, ∀ z ∈ L, f y = f z → y = z := fun y hy z hz hyz =>
    Prod.ext ((hcast (hlt y hy).1 (hlt z hz).1).1 (congrArg Prod.fst hyz))
      ((hcast (hlt y hy).2 (hlt z hz).2).1 (congrArg Prod.snd hyz))
  have hnodup : (L.map f).Nodup :=
    (List.Nodup.of_map _ (nodup_of_freshOk _ _ hfresh).1).map_on hinj
  -- every level of a coset that is reached
  have hfull : ∀ y ∈ L, ∀ k < q, (y.1, k) ∈ L := fun y hy k hk => by
    have h1 := (testBit_maskOf _ _).1 (hall y hy k hk)
    obtain ⟨z, hz, h2⟩ := List.mem_map.1 h1
    obtain ⟨h3, h4⟩ := hplace (hlt z hz).1 (hlt y hy).1 h2
    rwa [← h3, ← h4]
  -- what the steps are
  have hup : ∀ y z : ℕ × ℕ, isUp q y z = true → f z = ((f y).1, (f y).2 + 1) := by
    intro y z h
    simp only [isUp, Bool.and_eq_true, beq_iff_eq] at h
    simp [f, h.1, h.2]
  have hrpow : ∀ k < q, (r : ZMod p) ^ ((k : ZMod q)).val = (r : ZMod p) ^ k := fun k hk => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have hout : ∀ y z : ℕ × ℕ, y.2 < q → isOut p r y z = true →
      f z = ((f y).1 + (r : ZMod p) ^ (f y).2.val, (f y).2) := by
    intro y z hy h
    simp only [isOut, Bool.and_eq_true, beq_iff_eq] at h
    simp only [f, h.1, h.2, hrpow _ hy]
    simp
  have hstep : ∀ e ∈ closedPairs (f x) (L.map f), (coordGraph q (r : ZMod p)).Adj e.1 e.2 := by
    rw [closedPairs_map]
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    obtain ⟨h1, h2⟩ := hQlt e he
    simp only [Prod.map]
    rcases hadj e he with ((h3 | h3) | h3) | h3
    · rw [hup _ _ h3]; exact coordGraph_adj_up (by omega) _ _ _
    · rw [hup _ _ h3]; exact (coordGraph_adj_up (by omega) _ _ _).symm
    · rw [hout _ _ h1.2 h3]; exact coordGraph_adj_across (fun k => pow_ne_zero k hr0) _ _
    · rw [hout _ _ h2.2 h3]; exact (coordGraph_adj_across (fun k => pow_ne_zero k hr0) _ _).symm
  have hloop := HasLoop.of_closedPairs (x := f x) (l := l.map f) hnodup hstep
  rw [← List.map_cons, closedPairs_map, List.map_map] at hloop
  set E := (closedPairs x (x :: l)).map ((fun e => s(e.1, e.2)) ∘ Prod.map f f) with hE
  let D : Finset (ZMod p) := (L.map fun y => (f y).1).toFinset
  have hD : ∀ a, a ∈ D ↔ ∃ y ∈ L, (y.1 : ZMod p) = a := fun a => by
    simp only [D, List.mem_toFinset, List.mem_map, f]
  have hD' : ∀ a < p, (a : ZMod p) ∈ D ↔ ∃ y ∈ L, y.1 = a := fun a ha => by
    rw [hD]
    exact exists_congr fun y => and_congr_right fun hy => hcast (hlt y hy).1 ha
  have hset : {y | y ∈ (x :: l).map f} = {y : ZMod p × ZMod q | y.1 ∈ D} := by
    ext ⟨a, k⟩
    simp only [Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨y, hy, h1⟩
      exact (hD _).2 ⟨y, hy, congrArg Prod.fst h1⟩
    · intro ha
      obtain ⟨y, hy, rfl⟩ := (hD _).1 ha
      exact ⟨(y.1, k.val), hfull y hy _ (ZMod.val_lt k), by simp [f]⟩
  rw [hset] at hloop
  refine ⟨D, univ.filter fun y => y.1 ∈ D ∧ s(y, (y.1, y.2 + 1)) ∉ (E : Multiset _),
    ⟨E, hloop, fun a ha k hk => ?_, ?_⟩, ?_, fun a ha => ?_, fun a ha k hk hmem => ?_⟩
  · by_contra h1
    exact hk (mem_filter.2 ⟨mem_univ _, ha, h1⟩)
  · rw [Multiset.coe_countP, hE, List.countP_map, ← hcount]
    refine List.countP_congr fun e he => ?_
    obtain ⟨h1, h2⟩ := hQlt e he
    simp only [Function.comp, Prod.map, isAcross_mk, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne, f, ne_eq, hcast h1.1 h2.1]
  · -- the points are at most `q` for each coset
    have h1 : L.length ≤ D.card * q := by
      rw [← List.length_map (f := f), ← List.toFinset_card_of_nodup hnodup]
      calc _ ≤ (D ×ˢ (univ : Finset (ZMod q))).card := card_le_card fun y hy => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
            exact mem_product.2 ⟨(hD _).2 ⟨z, hz, rfl⟩, mem_univ _⟩
        _ = _ := by rw [card_product, card_univ, ZMod.card]
    refine Nat.le_of_mul_le_mul_right (c := q) ?_ hq0
    rw [add_mul, one_mul]
    omega
  · rw [testBit_maskOf, hD' a ha, List.mem_map]
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hmem
    obtain ⟨y, hy, rfl⟩ := (hD' a ha).1 h1
    rw [testBit_maskDiff, testBit_maskOf]
    refine ⟨List.mem_map.2 ⟨_, hfull y hy k hk, rfl⟩, ?_⟩
    rw [← Bool.not_eq_true, testBit_maskOf]
    intro h3
    refine h2 ?_
    obtain ⟨z, hz, h4⟩ := List.mem_map.1 h3
    rw [Multiset.mem_coe, hE, List.mem_map]
    rcases List.mem_append.1 hz with hz | hz <;> obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz <;>
      obtain ⟨he, h5⟩ := List.mem_filter.1 he
    · obtain ⟨h6, h7⟩ := hplace (hQlt e he).1.1 (hlt y hy).1 h4
      refine ⟨e, he, ?_⟩
      simp only [Function.comp, Prod.map, hup _ _ h5]
      simp only [f, h6, h7]
    · obtain ⟨h6, h7⟩ := hplace (hQlt e he).2.1 (hlt y hy).1 h4
      refine ⟨e, he, ?_⟩
      simp only [Function.comp, Prod.map, hup _ _ h5]
      rw [Sym2.eq_swap]
      simp only [f, h6, h7]

/-- **A word and a list of squares that pass the test** give a loop made of few squares over all the
cosets. -/
theorem hasSquareLoop_of_grownOk [Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q) (hp5 : 5 ≤ p) {r s : ℕ}
    {w : List ℕ} (hr1 : (r : ZMod p) ≠ 1) (hrq : (r : ZMod p) ^ q = 1) {T : List ℕ}
    (h : grownOk p q s w r T = true) : HasSquareLoop p q (r : ZMod p) := by
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hq.pos.ne'] at hrq
    exact zero_ne_one hrq
  unfold grownOk at h
  split at h
  · exact absurd h (by decide)
  · simp only [withValue_eq, Bool.and_eq_true] at h
    obtain ⟨D, C, h1, h2, h3, h4⟩ := exists_isSquareLoop_of_pointsOk (by omega) hr0 h.1
    obtain ⟨D', C', s', h5, h6, h7⟩ := exists_isSquareLoop_of_growOk (by omega) hq (by omega) hr1
      hrq _ _ _ D C s h1 h3 h4 h.2
    refine ⟨D', C', s', h5, ?_, h7⟩
    have h8 : 3 * s' ≤ p + 1 := by omega
    nlinarith [Nat.mul_le_mul hp5 hq5]

end Proofs

end FairOrderPQ
