module

public import MusicConjectures.Paths.BackbiteTree

/-!
# Two steps on a ring: trees of cases that refer to each other

`BackbiteTree` checks a tree of cases: a partial row, questions about it, and a few backbites that
close each case. Here a case may also be closed by an **earlier one**: backbites lead to a row that
contains the partial row of a case already settled. A certificate is then a list of such partial
rows, each with its tree, and the trees stay small.

The machine (`run`) is the same for every use; what may close a case, which steps the backbites may
take away, and what is known of the row beforehand are given by a `Kit`. `run_spec` says what a run
that passes proves.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite.Share

open List SimpleGraph Backbite.Tree

variable {V : Type*} {G D : SimpleGraph V}

/-! ### The machine -/

/-- The rules of a run: `cut z y`, the backbites may take away the step from `z` to `y`;
`stop k r a b`, the row `r`, reached with `a` joints made and `b` taken away, closes the case, for
the reason numbered `k`; `bad r`, no row we look at has the shape of `r`. -/
structure Kit where
  cut : ℕ → ℕ → Bool
  stop : ℕ → Row → ℕ → ℕ → Bool
  bad : Row → Bool

/-- The step from the first note of `r` to the first note of `s` may be taken away. -/
def cutRow (K : Kit) : Row → Row → Bool
  | some z :: _, some y :: _ => K.cut z y
  | _, _ => false

/-- Backbites from `r`, then the reason `k`. They are the pairs of digits of `ms`, from the right:
`v + 1` for a backbite of the first note to `v`, `99` to read the row backwards. -/
noncomputable def play (P : Par) (K : Kit) (k i : ℕ) : ℕ → Row → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ => false)
    (fun _ ih ms r a b =>
      Bool.rec
        (Bool.rec
          (force (Nat.pred (Nat.mod ms 100)) fun y =>
            turn P y r fun s r i j => cutRow K r s &&
              ih (Nat.div ms 100) r (Nat.add a i) (Nat.add b j))
          (forceRow (rev r []) fun r => ih (Nat.div ms 100) r a b)
          (Nat.beq (Nat.mod ms 100) 99))
        (K.stop k r a b) (Nat.beq ms 0)) i

/-- The machine: it reads the operations and keeps a stack of partial rows still to treat. The last
digit of an operation is its kind: `0`, backbites and a reason (four digits); `4`, no row has this
shape; else a question (`ask`). -/
noncomputable def run (P : Par) (K : Kit) (ops : List ℕ) : List Row → Bool :=
  List.rec (fun st => st.isEmpty)
    (fun op _ ih st =>
      match st with
      | [] => false
      | r :: st => forceRow r fun r =>
          Bool.rec
            (Bool.rec
              (force (Nat.div op 10) fun v => ask P (Nat.mod op 10) v r st ih)
              (K.bad r && ih st)
              (Nat.beq (Nat.mod op 10) 4))
            (force (Nat.mod (Nat.div op 10) 10000) (fun k =>
              play P K k 30 (Nat.div op 100000) r 0 0) && ih st)
            (Nat.beq (Nat.mod op 10) 0)) ops

/-! ### The machine is right -/

/-- The rows `l'` keep every step of `l` that may not be taken away. -/
def Keeps (P : Par) (c : ℕ → ℕ → Bool) (f : ℤ → V) (l l' : List V) : Prop :=
  ∀ u v, Con u v l → Con u v l' ∨ ∃ a b, In P a ∧ In P b ∧ c a b = true ∧
    ((u = note P f a ∧ v = note P f b) ∨ (u = note P f b ∧ v = note P f a))

theorem Con.symm {a b : V} {l : List V} (h : Con a b l) : Con b a l := by
  obtain ⟨s, t, h | h⟩ := h
  · exact ⟨s, t, .inr h⟩
  · exact ⟨s, t, .inl h⟩

theorem Con.append_right {a b : V} {l : List V} (h : Con a b l) (m : List V) :
    Con a b (l ++ m) := by
  obtain ⟨s, t, rfl | rfl⟩ := h
  · exact ⟨s, t ++ m, .inl (by simp)⟩
  · exact ⟨s, t ++ m, .inr (by simp)⟩

theorem Con.append_left {a b : V} {l : List V} (h : Con a b l) (m : List V) :
    Con a b (m ++ l) := by
  obtain ⟨s, t, rfl | rfl⟩ := h
  · exact ⟨m ++ s, t, .inl (by simp)⟩
  · exact ⟨m ++ s, t, .inr (by simp)⟩

theorem Con.reverse {a b : V} {l : List V} (h : Con a b l) : Con a b l.reverse := by
  obtain ⟨s, t, rfl | rfl⟩ := h
  · exact ⟨t.reverse, s.reverse, .inr (by simp)⟩
  · exact ⟨t.reverse, s.reverse, .inl (by simp)⟩

/-- A step of `l₁ ++ l₂` is in `l₁`, in `l₂`, or between them. -/
theorem con_append {a b : V} {l₁ l₂ : List V} (h : Con a b (l₁ ++ l₂)) :
    Con a b l₁ ∨ Con a b l₂ ∨ (l₁.getLast? = some a ∧ l₂.head? = some b) ∨
      (l₁.getLast? = some b ∧ l₂.head? = some a) := by
  have key : ∀ (c d : V) (s t : List V), l₁ ++ l₂ = s ++ c :: d :: t →
      (∃ s t, l₁ = s ++ c :: d :: t) ∨ (∃ s t, l₂ = s ++ c :: d :: t) ∨
        (l₁.getLast? = some c ∧ l₂.head? = some d) := by
    intro c d s t e
    rcases append_eq_append_iff.mp e with ⟨u, rfl, h2⟩ | ⟨u, rfl, h2⟩
    · exact .inr (.inl ⟨u, t, h2⟩)
    · rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩
      · exact .inr (.inl ⟨[], t, by simpa using h2.symm⟩)
      · obtain ⟨rfl, rfl⟩ := by simpa using h2
        exact .inr (.inr ⟨by simp, by simp⟩)
      · obtain ⟨rfl, rfl, rfl⟩ := by simpa using h2
        exact .inl ⟨s, u, rfl⟩
  obtain ⟨s, t, e | e⟩ := h
  · rcases key a b s t e with ⟨s, t, h⟩ | ⟨s, t, h⟩ | h
    · exact .inl ⟨s, t, .inl h⟩
    · exact .inr (.inl ⟨s, t, .inl h⟩)
    · exact .inr (.inr (.inl h))
  · rcases key b a s t e with ⟨s, t, h⟩ | ⟨s, t, h⟩ | h
    · exact .inl ⟨s, t, .inr h⟩
    · exact .inr (.inl ⟨s, t, .inr h⟩)
    · exact .inr (.inr (.inr h))

theorem Keeps.refl (P : Par) (c : ℕ → ℕ → Bool) (f : ℤ → V) (l : List V) : Keeps P c f l l :=
  fun _ _ h => .inl h

theorem Keeps.trans {P : Par} {c : ℕ → ℕ → Bool} {f : ℤ → V} {l₁ l₂ l₃ : List V}
    (h : Keeps P c f l₁ l₂) (h' : Keeps P c f l₂ l₃) : Keeps P c f l₁ l₃ :=
  fun u v hu => (h u v hu).elim (h' u v) .inr

theorem Keeps.reverse (P : Par) (c : ℕ → ℕ → Bool) (f : ℤ → V) (l : List V) :
    Keeps P c f l l.reverse :=
  fun _ _ h => .inl (Con.reverse h)

variable [Ring V]

section

variable {P : Par} {K : Kit} {n R : ℕ} {f : ℤ → V}
variable (w : Window P R f) (h : Line n P.p P.q G D f) (hp : P.p ≤ R) (hq : P.q ≤ R)

include w h hp hq in
/-- One backbite. -/
theorem turn_keeps {y : ℕ} {r : Row} {F : Row → ℕ → ℕ → Bool}
    (ht : turn P y r (fun s r i j => cutRow K r s && F r i j) = true)
    (hr : Inside P r) {l : List V} (hf : Fits (note P f) r l) :
    ∃ r' i j l', F r' i j = true ∧ Inside P r' ∧ Linked G l l' ∧ Fits (note P f) r' l' ∧
      joints D l' + j = joints D l + i ∧ Keeps P K.cut f l l' := by
  unfold turn at ht
  split at ht
  · next x r₁ =>
    obtain ⟨hxy, ht⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨t, s, e, ht⟩ := cut_spec ht
    rcases t with _ | ⟨_ | z, t⟩
    · simp at ht
    · simp at ht
    simp only [forceRow_eq, rev_eq, reverse_reverse, append_nil] at ht
    obtain ⟨hzy, ht⟩ := (Bool.and_eq_true _ _).mp ht
    have hzy : K.cut z y = true := hzy
    have e : some x :: r₁ = (some z :: t).reverse ++ some y :: s := by simpa using e
    rw [e] at hf hr
    have hz : In P z := hr z (by simp)
    have hy : In P y := hr y (by simp)
    have hx : In P x := hr x (by rw [← e]; simp)
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := fits_append.mp hf
    have h3 : Fits (note P f) (some z :: t) l₁.reverse := by simpa using h1.reverse
    have h4 : l₁.getLast? = some (note P f z) := by rw [← head?_reverse]; exact h3.head? rfl
    have h5 : l₂.head? = some (note P f y) := h2.head? rfl
    have h6 : l₁.head? = some (note P f x) := by
      have h0 := (e ▸ hf).head? (a := x) rfl
      cases l₁ with
      | nil => simp at h4
      | cons => simpa using h0
    refine ⟨_, _, _, l₁.reverse ++ l₂, ht, fun a ha => hr a ?_,
      linked_front h6 h5 ((isNbr_iff w h hp hq hx hy).mp hxy), fits_append.mpr ⟨_, _, rfl, h3, h2⟩,
      ?_, fun u v hu => ?_⟩
    · simp only [mem_append, mem_reverse]
      exact mem_append.mp (by simpa using ha)
    · rw [joints_append h4 h5, joints_append (by rw [getLast?_reverse]; exact h6) h5,
        joints_reverse, jt_eq w h hp hx hy, jt_eq w h hp hz hy]
      omega
    · rcases con_append hu with hu | hu | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact .inl (Con.append_right (Con.reverse hu) _)
      · exact .inl (Con.append_left hu _)
      · rw [h4] at e1; rw [h5] at e2
        exact .inr ⟨z, y, hz, hy, hzy, .inl ⟨(Option.some.inj e1).symm, (Option.some.inj e2).symm⟩⟩
      · rw [h4] at e1; rw [h5] at e2
        exact .inr ⟨z, y, hz, hy, hzy, .inr ⟨(Option.some.inj e2).symm, (Option.some.inj e1).symm⟩⟩
  · simp at ht

omit [Ring V] in
theorem play_succ (P : Par) (K : Kit) (k i ms : ℕ) (r : Row) (a b : ℕ) :
    play P K k (i + 1) ms r a b =
      bif Nat.beq ms 0 then K.stop k r a b
      else bif Nat.beq (ms % 100) 99 then play P K k i (ms / 100) r.reverse a b
      else turn P (ms % 100 - 1) r fun s r j j' => cutRow K r s &&
        play P K k i (ms / 100) r (a + j) (b + j') := by
  have e : play P K k (i + 1) ms r a b =
      bif Nat.beq ms 0 then K.stop k r a b
      else bif Nat.beq (ms % 100) 99 then
        forceRow (rev r []) fun r => play P K k i (ms / 100) r a b
      else force (ms % 100 - 1) fun y => turn P y r fun s r j j' => cutRow K r s &&
        play P K k i (ms / 100) r (a + j) (b + j') := by
    refine (rec_eq (β := Bool) _ _ _).trans ?_
    congr 1
    exact rec_eq (β := Bool) _ _ _
  rw [e, forceRow_eq, force_eq, rev_eq, append_nil]

/-- What the reasons of a kit give: the row `l₀` has the property `Z`. -/
def Stops (P : Par) (K : Kit) (G D : SimpleGraph V) (f : ℤ → V) (l₀ : List V) (Z : Prop) : Prop :=
  ∀ k r a b l, K.stop k r a b = true → Inside P r → Fits (note P f) r l → Linked G l₀ l →
    joints D l + b = joints D l₀ + a → Keeps P K.cut f l₀ l → Z

include w h hp hq in
theorem play_spec {l₀ : List V} {Z : Prop} (hZ : Stops P K G D f l₀ Z) {k i ms : ℕ} {r : Row}
    {a b : ℕ} (hw : play P K k i ms r a b = true) (hr : Inside P r) {l : List V}
    (hf : Fits (note P f) r l) (hL : Linked G l₀ l) (hj : joints D l + b = joints D l₀ + a)
    (hk : Keeps P K.cut f l₀ l) : Z := by
  induction i generalizing ms r a b l with
  | zero => simp [play] at hw
  | succ i ih =>
    rw [play_succ] at hw
    cases h0 : Nat.beq ms 0 <;> rw [h0] at hw
    swap
    · exact hZ _ _ _ _ _ hw hr hf hL hj hk
    cases h9 : Nat.beq (ms % 100) 99 <;> rw [h9] at hw <;>
      simp only [Bool.cond_true, Bool.cond_false] at hw
    · obtain ⟨r', j, j', l', h1, h2, h3, h4, h5, h6⟩ :=
        turn_keeps (F := fun r j j' => play P K k i (ms / 100) r (a + j) (b + j')) w h hp hq hw hr
          hf
      exact ih h1 h2 h4 (hL.trans h3) (by omega) (hk.trans h6)
    · exact ih hw (fun a ha => hr a (by simpa using ha)) hf.reverse (hL.trans (.reverse l))
        (by rwa [joints_reverse]) (hk.trans (.reverse P K.cut f l))

omit [Ring V] in
theorem run_cons (P : Par) (K : Kit) (op : ℕ) (ops : List ℕ) (r : Row) (st : List Row) :
    run P K (op :: ops) (r :: st) = bif Nat.beq (op % 10) 0 then
        play P K (op / 10 % 10000) 30 (op / 100000) r 0 0 && run P K ops st
      else bif Nat.beq (op % 10) 4 then K.bad r && run P K ops st
      else ask P (op % 10) (op / 10) r st (run P K ops) := by
  have e : run P K (op :: ops) (r :: st) = forceRow r fun r => bif Nat.beq (op % 10) 0 then
        force (op / 10 % 10000) (fun k => play P K k 30 (op / 100000) r 0 0) && run P K ops st
      else bif Nat.beq (op % 10) 4 then K.bad r && run P K ops st
      else force (op / 10) fun v => ask P (op % 10) v r st (run P K ops) := by
    refine Eq.trans ?_ (congrArg (forceRow r) (funext fun r => (rec_eq (β := Bool) _ _ _).trans
      (congrArg (fun x => bif _ then _ else x) (rec_eq (β := Bool) _ _ _))))
    rfl
  rw [e, forceRow_eq, force_eq, force_eq]

include w h in
/-- **A run that passes is right**: a row that fits one of the partial rows of the stack has the
property that the reasons of the kit give. -/
theorem run_spec (hR : Small P R) {l : List V} {Z : Prop} (hZ : Stops P K G D f l Z)
    (hB : ∀ r, K.bad r = true → Inside P r → ¬Fits (note P f) r l)
    (hl : IsHamPath G l) {ops : List ℕ} {st : List Row} (hrun : run P K ops st = true)
    (hst : ∀ x ∈ st, Inside P x) {r : Row} (hr : r ∈ st) (hf : Fits (note P f) r l) : Z := by
  induction ops generalizing st r with
  | nil => cases st <;> simp [run] at hr hrun
  | cons op ops ih =>
    rcases st with _ | ⟨s, st⟩
    · simp at hr
    have hs := hst s (by simp)
    have hst' : ∀ x ∈ st, Inside P x := fun x hx => hst x (by simp [hx])
    rw [run_cons] at hrun
    cases h0 : Nat.beq (op % 10) 0 <;> rw [h0] at hrun <;>
      simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at hrun
    · cases h4 : Nat.beq (op % 10) 4 <;> rw [h4] at hrun <;>
        simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at hrun
      · obtain ⟨st', h1, h2, h3, h4⟩ := ask_spec w h hR hrun hs hst'
        rcases mem_cons.mp hr with rfl | hr
        · obtain ⟨x, h5, h6⟩ := h4 l hl hf
          exact ih h1 h3 h5 h6
        · exact ih h1 h3 (h2 r hr) hf
      · rcases mem_cons.mp hr with rfl | hr
        · exact (hB _ hrun.1 hs hf).elim
        · exact ih hrun.2 hst' hr hf
    · rcases mem_cons.mp hr with rfl | hr
      · exact play_spec w h hR.p hR.q hZ hrun.1 hs hf .refl rfl (.refl P K.cut f l)
      · exact ih hrun.2 hst' hr hf

end

/-! ### Rows inside rows -/

/-- Every row of the shape `r` has the shape of `s`, its notes `a` read as `φ a`; with `true`, of
the shape of `s` after a gap. By recursion on `r`. -/
noncomputable def emb (φ : ℕ → ℕ) (r : Row) : Bool → Row → Bool :=
  List.rec
    (fun _ s => match s with
      | [] => true
      | [none] => true
      | _ => false)
    (fun x _ ih free s =>
      match s with
      | none :: some a :: s => Option.rec (ih true (some a :: s))
          (fun y => Bool.rec (ih true (some a :: s)) (ih false s) (Nat.beq y (φ a))) x
      | [none] => true
      | some a :: s => Option.rec (free && ih true (some a :: s))
          (fun y => Bool.rec (free && ih true (some a :: s)) (ih false s) (Nat.beq y (φ a))) x
      | [] => free
      | _ => false) r

omit [Ring V] in
theorem emb_nil (φ : ℕ → ℕ) (free : Bool) (s : Row) : emb φ [] free s =
    match s with
    | [] => true
    | [none] => true
    | _ => false := rfl

omit [Ring V] in
theorem emb_cons (φ : ℕ → ℕ) (x : Option ℕ) (r : Row) (free : Bool) (s : Row) :
    emb φ (x :: r) free s =
      match s with
      | none :: some a :: s => Option.rec (emb φ r true (some a :: s))
          (fun y => Bool.rec (emb φ r true (some a :: s)) (emb φ r false s) (Nat.beq y (φ a))) x
      | [none] => true
      | some a :: s => Option.rec (free && emb φ r true (some a :: s))
          (fun y => Bool.rec (free && emb φ r true (some a :: s)) (emb φ r false s)
            (Nat.beq y (φ a))) x
      | [] => free
      | _ => false := rfl

omit [Ring V] in
theorem emb_spec {φ : ℕ → ℕ} {g g' : ℕ → V} {r : Row} {free : Bool} {s : Row}
    (H : emb φ r free s = true) (Hg : ∀ a, some a ∈ s → some (φ a) ∈ r → g' a = g (φ a))
    {l : List V} (hf : Fits g r l) : Fits g' (bif free then none :: s else s) l := by
  induction r generalizing free s l with
  | nil =>
    obtain rfl : l = [] := hf
    rw [emb_nil] at H
    split at H
    · cases free
      · rfl
      · exact ⟨[], [], rfl, rfl⟩
    · cases free
      · exact ⟨[], [], rfl, rfl⟩
      · exact ⟨[], [], rfl, [], [], rfl, rfl⟩
    · simp at H
  | cons x r ih =>
    -- after a gap, a token of `r` that is not the next note of `s` falls in the gap
    have skip : ∀ a s, emb φ r true (some a :: s) = true →
        (∀ b, some b ∈ some a :: s → some (φ b) ∈ x :: r → g' b = g (φ b)) →
        Fits g' (none :: some a :: s) l := by
      intro a s he hg
      rcases x with _ | y
      · obtain ⟨u, l', rfl, hf⟩ := hf
        obtain ⟨u', l'', rfl, h2⟩ := ih he (fun b hb hb' => hg b hb (mem_cons_of_mem _ hb')) hf
        exact ⟨u ++ u', l'', by simp, h2⟩
      · obtain ⟨l', rfl, hf⟩ := hf
        obtain ⟨u', l'', rfl, h2⟩ := ih he (fun b hb hb' => hg b hb (mem_cons_of_mem _ hb')) hf
        exact ⟨g y :: u', l'', by simp, h2⟩
    have take : ∀ a s y, x = some y → y = φ a → emb φ r false s = true →
        (∀ b, some b ∈ some a :: s → some (φ b) ∈ x :: r → g' b = g (φ b)) →
        Fits g' (some a :: s) l := by
      rintro a s y rfl rfl he hg
      obtain ⟨l', rfl, hf⟩ := hf
      exact ⟨l', by rw [hg a (by simp) (by simp)], ih (free := false) he
        (fun b hb hb' => hg b (mem_cons_of_mem _ hb) (mem_cons_of_mem _ hb')) hf⟩
    have gap : ∀ {s : Row}, Fits g' s l → Fits g' (none :: s) l := fun h => ⟨[], l, rfl, h⟩
    have wrap : ∀ {s : Row}, Fits g' s l → Fits g' (bif free then none :: s else s) l := by
      intro s h; cases free; exacts [h, gap h]
    have body : ∀ a s, (∀ b, some b ∈ some a :: s → some (φ b) ∈ x :: r → g' b = g (φ b)) →
        ∀ c : Bool, (Option.rec (c && emb φ r true (some a :: s))
          (fun y => Bool.rec (c && emb φ r true (some a :: s)) (emb φ r false s)
            (Nat.beq y (φ a))) x : Bool) = true →
        Fits g' (bif c then none :: some a :: s else some a :: s) l := by
      intro a s hg c he
      rcases x with _ | y
      · obtain ⟨hc, he⟩ := (Bool.and_eq_true _ _).mp he
        rw [hc]
        exact skip a s he hg
      · dsimp only at he
        cases hy : Nat.beq y (φ a) <;> rw [hy] at he
        · obtain ⟨hc, he⟩ := (Bool.and_eq_true _ _).mp he
          rw [hc]
          exact skip a s he hg
        · have := take a s y rfl (Nat.eq_of_beq_eq_true hy) he hg
          cases c
          exacts [this, gap this]
    rw [emb_cons] at H
    split at H
    · next a s =>
      refine wrap (body a s (fun b hb hb' => Hg b (mem_cons_of_mem _ hb) hb') true ?_)
      simpa using H
    · exact wrap ⟨l, [], by simp, rfl⟩
    · next a s => exact body a s Hg free H
    · rw [H]; exact ⟨l, [], by simp, rfl⟩
    · simp at H

/-! ### Notes whose neighbours are known -/

/-- What stands beside a note in a partial row: `0` a gap, `1` the end, `a + 2` the note `a`. -/
def side : Row → ℕ
  | [] => 1
  | none :: _ => 0
  | some a :: _ => a + 2

/-- The note `w`, known to be beside the note between `x` and `y`, is not seen there. -/
def lost (P : Par) (x y w : ℕ) : Bool :=
  inn P w && (Nat.blt 0 x && (Nat.blt 0 y && !(Nat.beq x (w + 2) || Nat.beq y (w + 2))))

/-- The two different notes `w` and `w'` are both missing, with room for one. -/
def lost₂ (P : Par) (x y w w' : ℕ) : Bool :=
  inn P w && (inn P w' && (!Nat.beq w w' && ((Nat.blt 0 x || Nat.blt 0 y) &&
    !(Nat.beq x (w + 2) || (Nat.beq y (w + 2) || (Nat.beq x (w' + 2) || Nat.beq y (w' + 2)))))))

/-- Some note `a` of the row lacks one of the neighbours `need a` it is known to have; `x` is what
stands before the row. -/
noncomputable def lacks (P : Par) (need : ℕ → List ℕ) (r : Row) : ℕ → Bool :=
  List.rec (fun _ => false)
    (fun t s ih x => Option.rec (ih 0)
      (fun a =>
        (match need a with
          | [] => false
          | [w] => lost P x (side s) w
          | w :: w' :: _ => lost P x (side s) w || (lost P x (side s) w' ||
              lost₂ P x (side s) w w')) || ih (Nat.add a 2)) t) r

omit [Ring V] in
/-- In a row without repeats, a note beside `v` is just before it or just after. -/
theorem con_middle {v w : V} {l₁ l₂ : List V} (hn : (l₁ ++ v :: l₂).Nodup)
    (h : Con v w (l₁ ++ v :: l₂)) : l₁.getLast? = some w ∨ l₂.head? = some w := by
  have hv : v ∉ l₁ := fun hc => (nodup_append.mp hn).2.2 _ hc _ (by simp) rfl
  have hv' : v ∉ l₂ := (nodup_cons.mp (nodup_append.mp hn).2.1).1
  have mem : ∀ {l : List V}, Con v w l → v ∈ l := by
    rintro l ⟨s, t, rfl | rfl⟩ <;> simp
  rcases con_append h with h | h | ⟨h, -⟩ | ⟨h, -⟩
  · exact (hv (mem h)).elim
  · rcases con_append (l₁ := [v]) h with h | h | ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨s, t, h | h⟩ := h <;> have := congrArg length h <;> simp at this <;> omega
    · exact (hv' (mem h)).elim
    · exact .inr h
    · exact (hv' (mem_of_mem_head? h)).elim
  · exact (hv (mem_of_getLast? h)).elim
  · exact .inl h

section

variable {P : Par} {K : Kit} {R : ℕ} {f : ℤ → V}

/-- `x` says rightly what stands at the end of `l₁`. -/
def Ends (P : Par) (f : ℤ → V) (x : ℕ) (o : Option V) : Prop :=
  0 < x → (o = none ∧ x = 1) ∨ ∃ a, x = a + 2 ∧ In P a ∧ o = some (note P f a)

omit [Ring V] in
theorem ends_side {r : Row} (hr : Inside P r) {l : List V} (hf : Fits (note P f) r l) :
    Ends P f (side r) l.head? := by
  rcases r with _ | ⟨_ | a, r⟩
  · obtain rfl : l = [] := hf
    exact fun _ => .inl ⟨rfl, rfl⟩
  · exact fun h => absurd h (Nat.lt_irrefl 0)
  · obtain ⟨l', rfl, -⟩ := hf
    exact fun _ => .inr ⟨a, rfl, hr a (by simp), rfl⟩

omit [Ring V] in
theorem Ends.eq {x w : ℕ} {o : Option V} (h : Ends P f x o) (w' : Window P R f) (h0 : 0 < x)
    (hw : In P w) (ho : o = some (note P f w)) : x = w + 2 := by
  rcases h h0 with ⟨rfl, -⟩ | ⟨a, rfl, ha, rfl⟩
  · simp at ho
  · rw [note_inj w' ha hw (Option.some.inj ho)]

omit [Ring V] in
theorem lacks_spec (w : Window P R f) {need : ℕ → List ℕ} {r : Row} {x : ℕ}
    (h : lacks P need r x = true) (hr : Inside P r) {l₁ l : List V} (hn : (l₁ ++ l).Nodup)
    (hf : Fits (note P f) r l) (hx : Ends P f x l₁.getLast?)
    (hN : ∀ a b, In P a → b ∈ need a → In P b → Con (note P f a) (note P f b) (l₁ ++ l)) :
    False := by
  induction r generalizing x l₁ l with
  | nil => simp [lacks] at h
  | cons t r ih =>
    have hr' : Inside P r := fun a ha => hr a (mem_cons_of_mem _ ha)
    rcases t with _ | a
    · obtain ⟨u, l', rfl, hf⟩ := hf
      refine ih (x := 0) h hr' (l₁ := l₁ ++ u) (by simpa using hn) hf
        (fun h => absurd h (Nat.lt_irrefl 0)) (by simpa using hN)
    · obtain ⟨l', rfl, hf⟩ := hf
      have ha : In P a := hr a (by simp)
      have hy := ends_side hr' hf
      have one : ∀ b ∈ need a, lost P x (side r) b = true → False := by
        intro b hb h
        simp only [lost, Bool.and_eq_true, inn_iff, Nat.blt_eq, Bool.not_eq_true',
          Bool.or_eq_false_iff] at h
        obtain ⟨hb', h1, h2, h3, h4⟩ := h
        rcases con_middle hn (hN a b ha hb hb') with e | e
        · exact absurd (hx.eq w h1 hb' e) (Nat.ne_of_beq_eq_false h3)
        · exact absurd (hy.eq w h2 hb' e) (Nat.ne_of_beq_eq_false h4)
      have two : ∀ b ∈ need a, ∀ c ∈ need a, lost₂ P x (side r) b c = true → False := by
        intro b hb c hc h
        simp only [lost₂, Bool.and_eq_true, inn_iff, Nat.blt_eq, Bool.not_eq_true',
          Bool.or_eq_false_iff, Bool.or_eq_true] at h
        obtain ⟨hb', hc', hbc, h1, h2, h3, h4, h5⟩ := h
        have hbc : b ≠ c := Nat.ne_of_beq_eq_false hbc
        have same : ∀ {o : Option V}, o = some (note P f b) → o = some (note P f c) → False :=
          fun e e' => hbc (note_inj w hb' hc' (Option.some.inj (e.symm.trans e')))
        rcases con_middle hn (hN a b ha hb hb') with e | e <;>
          rcases con_middle hn (hN a c ha hc hc') with e' | e'
        · exact same e e'
        · rcases h1 with h1 | h1
          · exact absurd (hx.eq w h1 hb' e) (Nat.ne_of_beq_eq_false h2)
          · exact absurd (hy.eq w h1 hc' e') (Nat.ne_of_beq_eq_false h5)
        · rcases h1 with h1 | h1
          · exact absurd (hx.eq w h1 hc' e') (Nat.ne_of_beq_eq_false h4)
          · exact absurd (hy.eq w h1 hb' e) (Nat.ne_of_beq_eq_false h3)
        · exact same e e'
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · split at h
        · simp at h
        · next b e => exact one b (by simp [e]) h
        · next b c _ e =>
          simp only [Bool.or_eq_true] at h
          rcases h with h | h | h
          · exact one b (by simp [e]) h
          · exact one c (by simp [e]) h
          · exact two b (by simp [e]) c (by simp [e]) h
      · refine ih h hr' (l₁ := l₁ ++ [note P f a]) (by simpa using hn) hf
          (fun _ => .inr ⟨a, rfl, ha, by simp⟩) (by simpa using hN)

end

end Backbite.Share
