module

public import MusicConjectures.Paths.ThreeLayers

/-!
# Layers of few notes with six neighbours each: exchanges that serve many shifts

In `ThreeLayers.lean` a certificate is for one shift `s`. Here one certificate serves all the shifts
`s` for which the steep steps alone make the same number of tours, `gcd s N`: the exchanges of the
base join these tours whatever `s` is. A layer of `N` notes then needs few certificates, one for
each choice of three steps up to a unit, each number of tours and each parity of the number of
layers.

* `SettlesMany N`: as `SettlesThree N`, for the shifts with two steep tours or more.
* `JoinedLayer`, `ShiftJoins`: three steps, the three tours of a layer, and for each number of tours
  and parity a base and a block, each gap as three positions along the tours.
* `settlesMany_of`: a list of these settles `N`, if every choice of three steps is a multiple of one
  of them. The kernel checks this (`JoinedLayer.ok`, `coveredMany`).

One steep tour is left out: no base found in the search leaves a single tour for all these shifts,
and a step that goes all round needs no certificate
(`EightSteps.isHamiltonDecomposableInto_of_generator`).

`LayersAnyShift1.lean` and the files after it are the lists, for 19 to 28 notes.
-/

@[expose] public section

namespace LayerStages

open SimpleGraph Layers

/-! ### Numbers that hold a list

The kernel does arithmetic on large numbers fast, and goes through lists slowly. So the checks keep
the ends of the strands in one number, six binary digits for each. -/

/-- The entry `i` of the list held in `B`. -/
def entry (B i : ℕ) : ℕ := Nat.land (Nat.shiftRight B (Nat.mul 6 i)) 63

theorem testBit_entry (B i k : ℕ) :
    (entry B i).testBit k = (decide (k < 6) && B.testBit (6 * i + k)) := by
  change ((B >>> (6 * i)) &&& (2 ^ 6 - 1)).testBit k = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, Bool.and_comm]

theorem entry_lt (B i : ℕ) : entry B i < 2 ^ 6 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The entry `i` changed by `d`. -/
def flip (B i d : ℕ) : ℕ := Nat.xor B (Nat.shiftLeft d (Nat.mul 6 i))

theorem entry_flip {B i d : ℕ} (hd : d < 2 ^ 6) (j : ℕ) :
    entry (flip B i d) j = if j = i then entry B i ^^^ d else entry B j := by
  have big : ∀ k, 6 ≤ k → d.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right two_pos hk))
  refine Nat.eq_of_testBit_eq fun k => ?_
  have e : (flip B i d).testBit (6 * j + k) =
      (B.testBit (6 * j + k) ^^ (decide (6 * i ≤ 6 * j + k) && d.testBit (6 * j + k - 6 * i))) := by
    change (B ^^^ (d <<< (6 * i))).testBit _ = _
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  rw [testBit_entry, e]
  split_ifs with h
  · subst h
    rw [Nat.testBit_xor, testBit_entry]
    by_cases hk : k < 6
    · simp [hk]
    · simp [hk, big k (by omega)]
  · rw [testBit_entry]
    by_cases hk : k < 6
    · rcases Nat.lt_or_gt_of_ne h with h | h
      · simp [show ¬ 6 * i ≤ 6 * j + k by omega]
      · simp [big (6 * j + k - 6 * i) (by omega)]
    · simp [hk]

/-- The number that holds a list. -/
def encode : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.add a (Nat.mul 64 (encode l))

theorem entry_encode : ∀ {l : List ℕ}, l.all (Nat.blt · 64) = true → ∀ i,
    entry (encode l) i = l.getD i 0
  | [], _, i => by
    refine Nat.eq_of_testBit_eq fun k => ?_
    simp [testBit_entry, encode]
  | a :: l, h, i => by
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at h
    have ih := entry_encode (l := l) h.2
    have low : ∀ B i, entry B i = B / 2 ^ (6 * i) % 64 := fun B i => by
      change (B >>> (6 * i)) &&& (2 ^ 6 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    change entry (a + 64 * encode l) i = _
    rcases i with _ | i
    · rw [low, List.getD_cons_zero]
      omega
    · rw [low, List.getD_cons_succ, ← ih i, low, show 6 * (i + 1) = 6 + 6 * i by ring, pow_add,
        ← Nat.div_div_eq_div_mul]
      congr 2
      omega

/-- The first `2 N` entries as a list. -/
def entries (N B : ℕ) : List ℕ := (List.range (2 * N)).map (entry B)

theorem getD_entries {N B i : ℕ} (hi : i < 2 * N) : (entries N B).getD i 0 = entry B i := by
  simp [entries, hi]

/-- The entries join the `2 N` ends in pairs. -/
def Paired (N B : ℕ) : Prop := ∀ i < 2 * N, entry B i < 2 * N ∧ entry B (entry B i) = i

/-- The ends after one exchange at `a` and `b`, if no strand is closed. -/
def capCode (B a b : ℕ) : Option ℕ :=
  force (entry B a) fun x => force (entry B b) fun y =>
    bif Nat.beq a b || Nat.beq x a || Nat.beq x b || Nat.beq y a || Nat.beq y b then none else
      some (flip (flip (flip (flip B a (Nat.xor x b)) b (Nat.xor y a)) x (Nat.xor a y)) y
        (Nat.xor b x))

theorem capCode_spec {N B B' a b : ℕ} (p : Paired N B) (ha : a < 2 * N) (hb : b < 2 * N)
    (h : capCode B a b = some B') : Paired N B' ∧
      capFast (2 * N) (entries N B) a b = some (entries N B') := by
  simp only [capCode, force_eq, cond_eq_ite, Bool.or_eq_true, nat_beq, Option.ite_none_left_eq_some,
    not_or, Option.some.injEq] at h
  obtain ⟨⟨⟨⟨⟨ab, xa⟩, xb⟩, ya⟩, yb⟩, rfl⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, x = entry B a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = entry B b := ⟨_, rfl⟩
  have px : entry B x = a := by rw [hx]; exact (p a ha).2
  have py : entry B y = b := by rw [hy]; exact (p b hb).2
  have x2 : x < 2 * N := hx ▸ (p a ha).1
  have y2 : y < 2 * N := hy ▸ (p b hb).1
  rw [← hx] at xa xb
  rw [← hy] at ya yb
  have xy : x ≠ y := fun e => ab (by rw [← px, ← py, e])
  have a6 : a < 2 ^ 6 := px ▸ entry_lt B x
  have b6 : b < 2 ^ 6 := py ▸ entry_lt B y
  have x6 : x < 2 ^ 6 := hx ▸ entry_lt B a
  have y6 : y < 2 ^ 6 := hy ▸ entry_lt B b
  rw [← hx, ← hy]
  obtain ⟨C, hC⟩ : ∃ C, C = flip (flip (flip (flip B a (Nat.xor x b)) b (Nat.xor y a)) x
    (Nat.xor a y)) y (Nat.xor b x) := ⟨_, rfl⟩
  rw [← hC]
  have val : ∀ i, entry C i = if i = a then b else if i = b then a else if i = x then y else
      if i = y then x else entry B i := by
    intro i
    have d1 : Nat.xor x b < 2 ^ 6 := Nat.xor_lt_two_pow x6 b6
    have d2 : Nat.xor y a < 2 ^ 6 := Nat.xor_lt_two_pow y6 a6
    have d3 : Nat.xor a y < 2 ^ 6 := Nat.xor_lt_two_pow a6 y6
    have d4 : Nat.xor b x < 2 ^ 6 := Nat.xor_lt_two_pow b6 x6
    simp only [hC, entry_flip d1, entry_flip d2, entry_flip d3, entry_flip d4]
    have c : ∀ u v : ℕ, u ^^^ (Nat.xor u v) = v := fun u v => by
      change u ^^^ (u ^^^ v) = v
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    simp only [ya, yb, xa, xb, Ne.symm xy, Ne.symm ab, ite_false, px, py, ← hx, ← hy, c]
    split_ifs <;> first | rfl | (exfalso; omega)
  have back : ∀ i < 2 * N, (entry B i = a ↔ i = x) ∧ (entry B i = b ↔ i = y) := fun i hi =>
    ⟨⟨fun e => by rw [← (p i hi).2, e, hx], fun e => e ▸ px⟩,
      fun e => by rw [← (p i hi).2, e, hy], fun e => e ▸ py⟩
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := p i hi
    obtain ⟨b1, b2⟩ := back i hi
    have b3 : entry B i = x ↔ i = a := ⟨fun e => by rw [← p2, e, px], fun e => by rw [e, hx]⟩
    have b4 : entry B i = y ↔ i = b := ⟨fun e => by rw [← p2, e, py], fun e => by rw [e, hy]⟩
    by_cases i1 : i = a
    · subst i1; simp [val, hb, Ne.symm ab]
    by_cases i2 : i = b
    · subst i2; simp [val, ha, i1]
    by_cases i3 : i = x
    · subst i3; simp [val, y2, i1, i2, ya, yb, Ne.symm xy]
    by_cases i4 : i = y
    · subst i4; simp [val, x2, i1, i2, i3, xa, xb]
    rw [val i]
    simp only [i1, i2, i3, i4, ite_false]
    refine ⟨p1, ?_⟩
    rw [val]
    simp only [b1, b2, b3, b4, i1, i2, i3, i4, ite_false, p2]
  · have len : (entries N B).length = 2 * N := by simp [entries]
    simp only [capFast, force_eq, getD_entries ha, getD_entries hb, len, ← hx, ← hy]
    have t1 : Nat.blt a (2 * N) = true := by simpa [Nat.blt] using ha
    have t2 : Nat.blt b (2 * N) = true := by simpa [Nat.blt] using hb
    have f : ∀ {u v : ℕ}, u ≠ v → Nat.beq u v = false := fun h => by
      rw [← Bool.not_eq_true, nat_beq]; exact h
    simp only [Nat.beq_refl, t1, t2, f xa, f xb, f ya, f yb, Bool.not_false, Bool.and_true,
      Bool.cond_true, Option.some.injEq]
    refine List.ext_getElem? fun i => ?_
    rw [getElem?_capGo, Nat.zero_add]
    rcases Nat.lt_or_ge i (2 * N) with hi | hi
    · obtain ⟨b1, b2⟩ := back i hi
      simp only [entries, List.getElem?_map, List.getElem?_range hi, Option.map_some, val, b1, b2]
    · simp [entries, hi]

/-- The ends after the exchanges `y` of one gap. -/
def capsCode (N : ℕ) : ℕ → List (ℕ × ℕ) → Option ℕ
  | B, [] => some B
  | B, x :: y => force (N + x.1) fun a => force (N + x.2) fun b =>
      (capCode B a b).bind fun B => force B fun B => capsCode N B y

theorem capsCode_spec {N : ℕ} : ∀ {y : List (ℕ × ℕ)} {B B' : ℕ}, Paired N B →
    (∀ x ∈ y, x.1 < N ∧ x.2 < N) → capsCode N B y = some B' →
    Paired N B' ∧ capAll N (entries N B) y = some (entries N B')
  | [], B, B', p, _, h => by
    obtain rfl : B = B' := by simpa [capsCode] using h
    exact ⟨p, rfl⟩
  | x :: y, B, B', p, hy, h => by
    simp only [capsCode, force_eq] at h
    obtain ⟨C, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x1, x2⟩ := hy x (by simp)
    obtain ⟨q, e⟩ := capCode_spec p (by omega) (by omega) h1
    obtain ⟨r, e'⟩ := capsCode_spec q (fun z hz => hy z (by simp [hz])) h2
    exact ⟨r, by simp only [capAll, force_eq, e, Option.bind_some, e']⟩

/-- The ends after the gaps `L`. -/
def topCode (N : ℕ) : ℕ → List (List (ℕ × ℕ)) → Option ℕ
  | B, [] => some B
  | B, y :: L => (capsCode N B y).bind fun B => topCode N B L

theorem alikeAll_self : ∀ l : List ℕ, alikeAll l l = true
  | [] => rfl
  | a :: l => by simp [alikeAll, alikeAll_self l]

theorem topCode_spec {N : ℕ} : ∀ {L : List (List (ℕ × ℕ))} {B B' : ℕ}, Paired N B →
    (∀ y ∈ L, ∀ x ∈ y, x.1 < N ∧ x.2 < N) → topCode N B L = some B' →
    Paired N B' ∧ growsAll N (entries N B) L (entries N B') = true
  | [], B, B', p, _, h => by
    obtain rfl : B = B' := by simpa [topCode] using h
    exact ⟨p, alikeAll_self _⟩
  | y :: L, B, B', p, hL, h => by
    obtain ⟨C, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, e⟩ := capsCode_spec p (hL y (by simp)) h1
    obtain ⟨r, e'⟩ := topCode_spec q (fun z hz => hL z (by simp [hz])) h2
    exact ⟨r, (Option.any_eq_true _ _).2 ⟨_, e, e'⟩⟩

/-! ### One tour -/

/-- The number whose binary digits are 1 at the ends met along a steep tour, as in `walk`. Here `s'`
is `N - s`. -/
def walkCode (N s s' B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, i => force (entry B i) fun j => Nat.lor (Nat.lor (2 ^ i) (2 ^ j))
      (force (bif Nat.ble N j then (j - N + s) % N else N + (j + s') % N) (walkCode N s s' B f))

/-- The steep tours close to one, for the shift `s`. -/
def closesCode (N s B : ℕ) : Bool :=
  Nat.beq (walkCode N s (N - s) B N 0) (2 ^ (2 * N) - 1)

theorem closesAll_of_code {N s B : ℕ} (p : Paired N B) (hs : s < N)
    (h : closesCode N s B = true) :
    closesAll N (fun a b => (a + b) % N) s (entries N B) = true := by
  rw [closesCode, nat_beq] at h
  rw [closesAll, force_eq]
  obtain ⟨s', hs'⟩ : ∃ s', s' =
    ((List.range N).find? fun t => Nat.beq ((t + s) % N) 0).getD 0 := ⟨_, rfl⟩
  have zero : (s' + s) % N = 0 := by
    cases e : (List.range N).find? fun t => Nat.beq ((t + s) % N) 0 with
    | none =>
      refine absurd (List.find?_eq_none.1 e ((N - s) % N) (List.mem_range.2
        (Nat.mod_lt _ (by omega)))) ?_
      rw [not_not, nat_beq, Nat.mod_add_mod, Nat.sub_add_cancel hs.le, Nat.mod_self]
    | some t =>
      rw [hs', e]
      exact nat_beq.1 (List.find?_some (p := fun t => Nat.beq ((t + s) % N) 0) e)
  rw [← hs']
  have key : ∀ f i, i < 2 * N → ∀ k, (walkCode N s (N - s) B f i).testBit k = true →
      k ∈ walk N (fun a b => (a + b) % N) s s' (entries N B) f i := by
    intro f
    induction f with
    | zero => intro i _ k h; simp [walkCode] at h
    | succ f ih =>
      intro i hi k h
      obtain ⟨j2, -⟩ := p i hi
      simp only [walkCode, force_eq] at h
      change ((2 ^ i ||| 2 ^ entry B i) ||| _).testBit k = true at h
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow] at h
      simp only [walk, force_eq, getD_entries hi, List.mem_cons]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      refine Or.inr (Or.inr ?_)
      generalize entry B i = j at h j2
      cases e : Nat.ble N j with
      | true =>
        rw [e, Bool.cond_true] at h
        rw [Bool.cond_true]
        exact ih _ (by have := Nat.mod_lt (j - N + s) (by omega : 0 < N); omega) k h
      | false =>
        rw [e, Bool.cond_false] at h
        rw [Bool.cond_false]
        have jN : j < N := by
          rw [← Bool.not_eq_true, Nat.ble_eq] at e
          omega
        have e1 : (j + (N - s)) % N = (j + s') % N := by
          have h1 : (N - s + s) % N = 0 := by rw [Nat.sub_add_cancel hs.le, Nat.mod_self]
          have h2 : N - s ≡ s' [MOD N] := Nat.ModEq.add_right_cancel' s (h1.trans zero.symm)
          exact h2.add_left j
        have e2 : Nat.beq (((j + s') % N + s) % N) j = true := by
          rw [nat_beq, Nat.mod_add_mod, add_assoc, Nat.add_mod, zero, add_zero, Nat.mod_mod,
            Nat.mod_eq_of_lt jN]
        rw [e2, Bool.cond_true]
        rw [e1] at h
        exact ih _ (by have := Nat.mod_lt (j + s') (by omega : 0 < N); omega) k h
  refine List.all_eq_true.2 fun i hi => List.any_eq_true.2 ⟨i, ?_, nat_beq.2 rfl⟩
  refine key N 0 (by omega) i ?_
  rw [h, Nat.testBit_two_pow_sub_one]
  simpa using hi

/-! ### Certificates -/

/-- The exchanges that join `k` steep tours: the gaps of a base, and a block of two gaps that can be
repeated. Each gap has a position on each of the three tours of a layer. -/
structure ShiftJoins where
  (k : ℕ)
  (base block : List (List ℕ))

/-- Three steps, the three tours of a layer, and the exchanges for each number of steep tours. -/
structure JoinedLayer where
  (steps : List ℕ)
  (tours : List (List ℕ))
  (joins : List ShiftJoins)

/-- The edges at the positions `g` of the tours, held in the numbers `T`. -/
def gapAt (N : ℕ) (T : List ℕ) (g : List ℕ) : List (ℕ × ℕ) :=
  T.zipWith (fun c i => (entry c i, entry c ((i + 1) % N))) g

/-- `f y`, with the numbers of `y` worked out first: the kernel puts an argument in a function as it
stands, and works it out at each use. -/
def forceGap {α : Type*} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], f => f []
  | x :: y, f => force x.1 fun a => force x.2 fun b => forceGap y fun y => f ((a, b) :: y)

theorem forceGap_eq {α : Type*} : ∀ (y : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α), forceGap y f = f y
  | [], _ => rfl
  | x :: y, f => by rw [forceGap, force_eq, force_eq, forceGap_eq]

/-- `f L`, with the numbers of `L` worked out first. -/
def forceGaps {α : Type*} : List (List (ℕ × ℕ)) → (List (List (ℕ × ℕ)) → α) → α
  | [], f => f []
  | y :: L, f => forceGap y fun y => forceGaps L fun L => f (y :: L)

theorem forceGaps_eq {α : Type*} : ∀ (L : List (List (ℕ × ℕ))) (f : List (List (ℕ × ℕ)) → α),
    forceGaps L f = f L
  | [], _ => rfl
  | y :: L, f => by rw [forceGaps, forceGap_eq, forceGaps_eq]

/-- `f l`, with the numbers of `l` worked out first. -/
def forceList {α : Type*} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | a :: l, f => force a fun a => forceList l fun l => f (a :: l)

theorem forceList_eq {α : Type*} : ∀ (l : List ℕ) (f : List ℕ → α), forceList l f = f l
  | [], _ => rfl
  | a :: l, f => by rw [forceList, force_eq, forceList_eq]

namespace JoinedLayer

variable (G : JoinedLayer) (N : ℕ)

/-- The tours, one number for each. -/
def codes : List ℕ := G.tours.map encode

/-- The ends before any exchange. -/
def start : ℕ := encode (straight N)

/-- The certificate for the shift `s`. -/
def stock (J : ShiftJoins) (s : ℕ) : Stock 3 where
  N := N
  steps := G.steps
  s := s
  tours := G.tours
  base := J.base.map (gapAt N G.codes)
  block := J.block.map (gapAt N G.codes)
  M := entries N ((topCode N (start N) (J.base.map (gapAt N G.codes))).getD 0)

/-- What the kernel checks of the exchanges, for all the shifts together. `T` holds the tours, `B₀`
the ends before any exchange. -/
def joinsOk (T : List ℕ) (B₀ : ℕ) (J : ShiftJoins) : Bool :=
  (J.base ++ J.block).all (fun g => Nat.beq g.length 3 && g.all (Nat.blt · N)) &&
  forceGaps (J.base.map (gapAt N T)) fun base => forceGaps (J.block.map (gapAt N T)) fun block =>
    Nat.ble 1 base.length && Nat.beq block.length 2 &&
    (base ++ block).all (fun y => distinct (spots y)) &&
    chained 3 (base ++ block ++ block.take 1) &&
    (topCode N B₀ base).any fun B => force B fun B =>
      (topCode N B block).any (Nat.beq B) && (List.range N).all fun s =>
        !Nat.beq (Nat.gcd s N) J.k || closesCode N s B

/-- Every number of tours from 2 on, and both parities, have their exchanges, as few as can be. If
`N` and the number of tours are even and the steps odd, an odd number of layers is left out. -/
def complete : Bool :=
  (List.range (N + 1)).all fun k => Nat.ble k 1 || !Nat.beq (N % k) 0 || (List.range 2).all fun p =>
    (Nat.beq (N % 2) 0 && G.steps.all (fun d => Nat.beq (d % 2) 1) && Nat.beq (k % 2) 0 &&
      Nat.beq p 1) ||
    G.joins.any fun J => Nat.beq J.k k && Nat.beq ((J.base.length + 1) % 2) p &&
      (!Nat.beq k N || Nat.ble 2 J.base.length) &&
      (Nat.ble J.base.length 2 || Nat.blt (3 * J.base.length) (k + 5))

/-- The ends before any exchange are held in one number, and joined in pairs. -/
def startOk (B₀ : ℕ) : Bool :=
  (straight N).all (Nat.blt · 64) && Nat.beq (straight N).length (2 * N) &&
    (List.range (2 * N)).all fun i => force (entry B₀ i) fun j =>
      Nat.blt j (2 * N) && Nat.beq (entry B₀ j) i

/-- **What the kernel checks** of a choice of three steps. -/
def ok : Bool :=
  forceList G.codes fun T => force (start N) fun B₀ => startOk N B₀ && Nat.beq G.tours.length 3 &&
    G.tours.all (fun l => Nat.beq l.length N && l.all (Nat.blt · 64)) &&
    (G.stock N ⟨0, [], []⟩ 0).runsOk (fun a b => (a + b) % N) && G.joins.all (joinsOk N T B₀) &&
    G.complete N

variable {G N}

theorem startOk_spec (h : startOk N (start N) = true) :
    Paired N (start N) ∧ entries N (start N) = straight N := by
  simp only [startOk, force_eq, Bool.and_eq_true, nat_beq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i hi => ?_, List.ext_getElem (by simp [entries, h2]) fun i hi hi' => ?_⟩
  · have := List.all_eq_true.1 h3 i (List.mem_range.2 hi)
    simpa [Nat.blt, nat_beq] using this
  · have := entry_encode h1 i
    simp only [entries, List.getElem_map, List.getElem_range, start, this]
    simp [hi']

theorem ok_stock (h : G.ok N = true) {J : ShiftJoins} (hJ : J ∈ G.joins) {s : ℕ} (hs : s < N)
    (hk : Nat.gcd s N = J.k) : (G.stock N J s).Ok := by
  simp only [ok, forceList_eq, force_eq, Bool.and_eq_true, nat_beq] at h
  obtain ⟨⟨⟨⟨⟨h0, three⟩, codeOk⟩, runs⟩, joins⟩, -⟩ := h
  obtain ⟨p0, e0⟩ := startOk_spec h0
  have h1 := List.all_eq_true.1 joins J hJ
  simp only [joinsOk, forceGaps_eq, force_eq, Bool.and_eq_true, Nat.ble_eq, nat_beq] at h1
  obtain ⟨pos, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := h1
  obtain ⟨B, hB, b5⟩ := (Option.any_eq_true _ _).1 b5
  rw [Bool.and_eq_true] at b5
  obtain ⟨b5, b6⟩ := b5
  obtain ⟨B', hB', e⟩ := (Option.any_eq_true _ _).1 b5
  obtain rfl := nat_beq.1 e
  have b6 := List.all_eq_true.1 b6 s (List.mem_range.2 hs)
  rw [hk, Nat.beq_refl, Bool.not_true, Bool.false_or] at b6
  have eM : (G.stock N J s).M = entries N B := by simp [stock, hB]
  have eB : (G.stock N J s).base ++ (G.stock N J s).block =
      (J.base ++ J.block).map (gapAt N G.codes) := by simp [stock]
  -- the edges of a gap are on the tours
  have get : ∀ r < 3, ∀ i, entry (G.codes.getD r 0) i = ((G.stock N J s).list r).getD i 0 ∧
      ((G.stock N J s).list r).length = N := by
    intro r hr i
    have hr : r < G.tours.length := by omega
    have := List.all_eq_true.1 codeOk _ (List.getElem_mem hr)
    rw [Bool.and_eq_true, nat_beq] at this
    have e1 : G.codes.getD r 0 = encode G.tours[r] := by simp [codes, hr]
    have e2 : (G.stock N J s).list r = G.tours[r] := by simp [Stock.list, stock, hr]
    rw [e1, e2]
    exact ⟨entry_encode this.2 i, this.1⟩
  have gapGet : ∀ g ∈ J.base ++ J.block, (gapAt N G.codes g).length = 3 ∧ ∀ r < 3, g.getD r 0 < N ∧
      (gapAt N G.codes g).getD r (0, 0) = (((G.stock N J s).list r).getD (g.getD r 0) 0,
        ((G.stock N J s).list r).getD ((g.getD r 0 + 1) % N) 0) := by
    intro g hg
    have := List.all_eq_true.1 pos g hg
    simp only [Bool.and_eq_true, nat_beq, List.all_eq_true, Nat.blt, Nat.ble_eq] at this
    obtain ⟨g3, gN⟩ := this
    have c3 : G.codes.length = 3 := by simp [codes, three]
    refine ⟨by simp [gapAt, c3, g3], fun r hr => ⟨?_, ?_⟩⟩
    · have := gN g[r] (List.getElem_mem _)
      simpa [g3, hr] using this
    · rw [← (get r hr _).1, ← (get r hr _).1]
      simp [gapAt, c3, g3, hr]
  have gaps : ((G.stock N J s).base ++ (G.stock N J s).block).all (G.stock N J s).gapOk = true := by
    rw [eB, List.all_map]
    refine List.all_eq_true.2 fun g hg => ?_
    obtain ⟨g3, gr⟩ := gapGet g hg
    simp only [Function.comp, Stock.gapOk, Bool.and_eq_true, nat_beq]
    refine ⟨⟨g3, List.all_eq_true.2 fun r hr => ?_⟩, ?_⟩
    · have hr := List.mem_range.1 hr
      obtain ⟨g1, g2⟩ := gr r hr
      rw [g2, among_iff, (get r hr 0).2]
      exact ⟨_, g1, Or.inl ⟨rfl, rfl⟩⟩
    · rw [← List.map_append] at b3
      exact List.all_eq_true.1 b3 _ (List.mem_map_of_mem hg)
  have ends : ∀ y ∈ (G.stock N J s).base ++ (G.stock N J s).block, ∀ x ∈ y, x.1 < N ∧ x.2 < N := by
    rw [eB]
    intro y hy x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    obtain ⟨g3, gr⟩ := gapGet g hg
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
    rw [g3] at hr
    obtain ⟨g1, g2⟩ := gr r hr
    have e : (gapAt N G.codes g)[r] = (gapAt N G.codes g).getD r (0, 0) := by simp [g3, hr]
    -- the tours have the places below `N`
    have low : ∀ i < N, ((G.stock N J s).list r).getD i 0 < N := by
      intro i hi
      have h2 := runs
      simp only [Stock.runsOk, Bool.and_eq_true] at h2
      have h2 := List.all_eq_true.1 h2.1.1.2 r (List.mem_range.2 hr)
      simp only [Bool.and_eq_true] at h2
      have il : i < ((G.stock N J s).list r).length := by rw [(get r hr 0).2]; exact hi
      have := List.all_eq_true.1 h2.1.2 _ (List.getElem_mem il)
      have e3 : ((G.stock N J s).list r).getD i 0 = ((G.stock N J s).list r)[i] := by simp [il]
      rw [e3]
      exact Nat.le_of_ble_eq_true this
    rw [e, g2]
    exact ⟨low _ g1, low _ (Nat.mod_lt _ (by omega))⟩
  obtain ⟨p1, g1⟩ := topCode_spec p0 (fun y hy => ends y (List.mem_append_left _ hy)) hB
  obtain ⟨-, g2⟩ := topCode_spec p1 (fun y hy => ends y (List.mem_append_right _ hy)) hB'
  refine ⟨runs, b1, b2, gaps, b4, ?_, ?_, ?_⟩
  · rw [e0] at g1
    rw [eM]; exact g1
  · rw [eM]; exact g2
  · rw [eM]; exact closesAll_of_code p1 hs b6

theorem complete_of_ok (h : G.ok N = true) : G.complete N = true := by
  simp only [ok, forceList_eq, force_eq, Bool.and_eq_true] at h
  exact h.2

end JoinedLayer

/-- As `SettlesThree N`, when the steep steps alone make two tours or more. -/
def SettlesMany (N : ℕ) : Prop :=
  ∀ a b c s x : ℕ, 2 ≤ x → 0 < a → a < b → b < c → 2 * c < N →
    Nat.gcd (Nat.gcd (Nat.gcd a b) c) N = 1 → 2 ≤ Nat.gcd s N → Nat.gcd s N ≤ 3 * x - 2 →
    ¬ (Even N ∧ Odd a ∧ Odd b ∧ Odd c ∧ Even s ∧ Odd x) →
    PaperLib.SimpleGraph.IsHamiltonDecomposableInto
      (flat (circulantGraph {(a : ZMod N), (b : ZMod N), (c : ZMod N)}) x ⊔
        steep (Equiv.addRight (s : ZMod N)) x) 4

/-- Every choice of three steps is a multiple of one of the list. -/
def coveredMany (N : ℕ) (L : List (List ℕ)) : Bool :=
  (List.range N).all fun c => Nat.ble N (2 * c) || (List.range c).all fun b =>
    (List.range b).all fun a => Nat.beq a 0 ||
      !Nat.beq (Nat.gcd (Nat.gcd (Nat.gcd a b) c) N) 1 ||
      L.any fun S => (List.range N).any fun u =>
        WindowTours.sameSteps N u [a, b, c] S && Nat.beq (Nat.gcd u N) 1

theorem settlesMany_of {N : ℕ} {L : List JoinedLayer} (hL : ∀ G ∈ L, G.ok N = true)
    (h : coveredMany N (L.map JoinedLayer.steps) = true) : SettlesMany N := by
  intro a b c s x hx ha hab hbc hc hg hs2 hsx hb
  have hN : 0 < N := by omega
  have h := List.all_eq_true.1 h c (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Nat.ble_eq] at h
  have h := List.all_eq_true.1 (h.resolve_left (by omega)) b (List.mem_range.2 hbc)
  have h := List.all_eq_true.1 h a (List.mem_range.2 hab)
  simp only [hg, Nat.beq_refl, Bool.not_true, Bool.or_false, Bool.or_eq_true, nat_beq] at h
  obtain ⟨S, hS, h⟩ := List.any_eq_true.1 (h.resolve_left (by omega))
  obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hS
  obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, nat_beq] at h
  obtain ⟨same, cop⟩ := h
  have ok := hL G hG
  have gu : Nat.gcd ((u * s) % N) N = Nat.gcd s N := by
    rw [(Nat.mod_modEq _ N).gcd_eq]
    exact Nat.Coprime.gcd_mul_left_cancel s cop
  have dv := Nat.gcd_dvd_right s N
  have full := List.all_eq_true.1 (JoinedLayer.complete_of_ok ok) (Nat.gcd s N)
    (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN dv)))
  simp only [Nat.mod_eq_zero_of_dvd dv, Nat.beq_refl, Bool.not_true, Bool.or_false,
    Bool.or_eq_true, Nat.ble_eq] at full
  have full := List.all_eq_true.1 (full.resolve_left (by omega)) (x % 2)
    (List.mem_range.2 (Nat.mod_lt _ two_pos))
  rw [Bool.or_eq_true] at full
  obtain ⟨J, hJ, full⟩ := List.any_eq_true.1 (full.resolve_left fun h => by
    simp only [Bool.and_eq_true, nat_beq, List.all_eq_true] at h
    obtain ⟨⟨⟨n2, odd⟩, g2⟩, x1⟩ := h
    have s2 : s % 2 = 0 := Nat.mod_eq_zero_of_dvd
      ((Nat.dvd_of_mod_eq_zero g2).trans (Nat.gcd_dvd_left s N))
    have u2 : u % 2 = 1 := by
      by_contra h
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : u % 2 = 0))
        (Nat.dvd_of_mod_eq_zero n2)
      rw [cop] at this
      omega
    simp only [WindowTours.sameSteps, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq] at same
    have key : ∀ d ∈ [a, b, c], Odd d := by
      intro d hd
      obtain ⟨r, hr, h⟩ := same.1 d hd
      have r1 := odd r hr
      rw [Nat.odd_iff]
      have h2 : u * d % 2 = 1 := by
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero n2
        rcases h with h | h
        · have := Nat.mod_mod_of_dvd (u * d) (Dvd.intro m rfl : 2 ∣ 2 * m)
          rw [h] at this; omega
        · have := Nat.mod_mod_of_dvd (u * d + r) (Dvd.intro m rfl : 2 ∣ 2 * m)
          rw [h] at this; omega
      rw [Nat.mul_mod, u2, one_mul, Nat.mod_mod] at h2
      exact h2
    exact hb ⟨Nat.even_iff.2 n2, key a (by simp), key b (by simp), key c (by simp),
      Nat.even_iff.2 s2, Nat.odd_iff.2 x1⟩)
  simp only [Bool.and_eq_true, nat_beq, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq,
    Nat.blt, ← Bool.not_eq_true] at full
  obtain ⟨⟨⟨jk, jp⟩, jN⟩, jl⟩ := full
  let K := G.stock N J (u * s % N)
  have len : K.base.length = J.base.length := by simp [K, JoinedLayer.stock]
  refine isHamiltonDecomposableInto_of_servesThree (L := [(G.steps, [K])]) hN hx hsx ?_ ?_
  · intro G' hG' K' hK'
    obtain rfl := List.mem_singleton.1 hG'
    obtain rfl := List.mem_singleton.1 hK'
    exact JoinedLayer.ok_stock ok hJ (Nat.mod_lt _ hN) (gu.trans jk.symm)
  · refine List.any_eq_true.2 ⟨_, List.mem_singleton_self _, ?_⟩
    refine List.any_eq_true.2 ⟨u, hu, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_cons, List.any_nil,
      Bool.or_false, decide_eq_true_eq, bne_iff_ne]
    refine ⟨⟨cop, same⟩,
      ⟨⟨⟨⟨by simp [K, JoinedLayer.stock], by rw [len]; exact jp⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [len]
      refine jN.imp (fun h h0 => h ?_) id
      change u * s % N = 0 at h0
      rw [← gu, h0, Nat.gcd_zero_left]
    · rw [len, (Nat.mod_modEq s N).gcd_eq]
      omega

end LayerStages
