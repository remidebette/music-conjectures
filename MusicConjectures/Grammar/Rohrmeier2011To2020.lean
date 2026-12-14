module

public import MusicConjectures.Grammar.Rohrmeier2011

/-!
# From Rohrmeier's 2011 trees to his 2020 trees

**In music.** Rohrmeier's 2020 grammar of jazz harmony (`RohrmeierGrammar.lean`) keeps the
dependencies of his 2011 grammar of tonal harmony (`Rohrmeier2011.lean`) but drops two of its
levels: the phrase level (phrases now belong to form) and the functional level (the regions
`TR DR SR` and the Riemannian functions `t s d tp …`); what is left works with Roman numerals
throughout (2020, §4.2, p. 28, and his Fig. 9, p. 29, which draws one passage both ways). This
module does that to trees: every 2011 symbol is replaced by the degree it stands for, and every
step that then keeps its symbol disappears.

* A piece, a phrase and a tonic region become `I`, a dominant region `V`, a subdominant region `IV`,
  a function the degree that writes it (`fnHead`); a degree stays itself (`headIn`).
* A step to the next level down (piece to phrase, region to function, function to its degree)
  keeps the degree and disappears. Prolonging a region is the 2020 prolongation (rule 1),
  `TR → DR t` is `I → V I` (rule 5), `DR → SR d` is `V → IV V` (rule 6).
* A step that changes the degree becomes a 2020 one-for-one step: the relative major of a minor
  tonic (rule 14), modulation (rule 15), change of mode and borrowing (rules 16, 20).
* The scale-degree steps are the same in both: the diatonic fifth (rule 5) and `V/X` (rule 9).
  The 2011 `V/X` of a minor `X` is the `V` of the *major* key on `X`, the 2020 one the `V` of the
  minor key: the same chord, joined by a borrowing node (`prepWrap`).
* `t → I IV I` (2011 rule 21) is `I → I I`, `I → IV I` (2020 rules 1 and 13); a repeated chord
  (2011 rule 28) is a prolongation.

## Results

* `translate` is total and computable, by recursion on the tree. **It keeps the chords**
  (`yield_translate`), for every tree.
* `frag`: the trees each of whose steps the translation turns into 2020 rules, a decidable
  condition; **a tree of the fragment translates to a valid 2020 tree** (`valid_translate`).
  Step by step: `okStep X ys` says that the 2011 step `X → ys` becomes 2020 rules, and a valid
  2011 tree all of whose steps do so is in the fragment (`frag_of_okSteps`). For a piece in a key
  its translation is topped by the tonic and its chords are a piece of the 2020 grammar in that
  key (`translate_spec`).
* Which steps translate, on every note clock: rules (1)–(5), (7)–(10), (11) in minor, (15), (16)
  for `t s d`, (18), `V/X` of (17) for a major, dominant or minor `X`, (20)–(22), `d → V`, (24)–(27) to
  the degree each names first (the Neapolitan aside), and a
  degree written as a chord or a repeated chord (`okStep_same`, `okStep_pieces`, …,
  `okStep_repeat`). Which do not, on 12 notes in every key: the half cadence (6), the deceptive
  `t → tp` in major (11), the parallels (12)–(14), `d → VII` (23), the Neapolitan (26), (16) on
  the parallels, and `VII/X` and the dominants of a diminished `X` in (17)
  (`not_okStep_halfCadence`, …, `okStep_dominants`). So his Figs. 2 and 4 (first analysis)
  translate, Fig. 4 (second analysis, `s → sp`) and Fig. 5 (`t → tp` in C, `VII/V`) do not
  (`okSteps_figures`).
* His 2020 Fig. 9: the 2011-style analysis, written with our 2011 rules (`Examples.fig9`; his
  figure uses three steps rules (1)–(10) lack, see there), translates to his 2020 tree but for the
  place of the last `G⁷` (`translate_fig9`).
* **The two languages differ** on 12 notes: `C G`, a half cadence, is a piece in C of the 2011
  grammar and not of the 2020 grammar (`halfCadence_separates`): the last chord of a 2020 tree is
  written by a symbol reached from the top by one-for-one rules (`last_chord`), and from the
  tonic of C these reach only the tonics of C, E♭, F♯ and A and their relative majors. The
  deceptive ending `C G Am`, by contrast, is a piece of both (`deceptive_both`): relative major,
  modulation and change of mode, repeated, climb by minor thirds and reach the tonic of A. On 19
  notes six minor thirds make a fifth, and `C G` is a 2020 piece too (`halfCadence_nineteen`).

## Sources

* M. Rohrmeier, "The syntax of jazz harmony: diatonic tonality, phrase structure, and form",
  *Music Theory and Analysis* 7(1) (2020) 1–62: §4.2 "Comparison of Frameworks", p. 28 (the
  phrase level, the regions and the functions dropped), Fig. 9a, p. 29 (one passage analysed in
  both ways); the 2020 rules (1)–(20), pp. 16–23.
* M. Rohrmeier, "Towards a generative syntax of tonal harmony", *J. Math. Music* 5(1) (2011)
  35–53: rules (1)–(28), §3, pp. 39–44.
* The translation, the fragment and the proofs are ours.
-/

@[expose] public section

namespace Rohrmeier2011To2020

open GrammarTree GrammarTree.PTree
open ProgressionClock (iv Chord)
open RohrmeierGrammar (Key Kind keyOn degRoot degKind preps subs)
open Rohrmeier2011 (Region Fn fnDegs psi)

variable {n : ℕ} (g : ZMod n)

/-- A symbol of the 2011 grammar. -/
abbrev S11 (n : ℕ) := Rohrmeier2011.Sym n
/-- A symbol of the 2020 grammar. -/
abbrev S20 (n : ℕ) := RohrmeierGrammar.Sym n
/-- A tree of the 2011 grammar. -/
abbrev T11 (n : ℕ) := Rohrmeier2011.PTree n
/-- A tree of the 2020 grammar. -/
abbrev T20 (n : ℕ) := RohrmeierGrammar.PTree n

/-- The degree that writes a function first, in rules (20) and (22)–(27): `I` for `t`, `IV` for
`s`, `V` for `d`, and the parallels' degrees (`0` for the dominant parallel of a major key,
which has none). -/
def fnHead (minor : Bool) (f : Fn) : Fin 7 :=
  match fnDegs minor f with
  | d :: _ => d
  | [] => 0

/-- **The 2020 symbol of a 2011 symbol.** The phrase level and the tonic region become the tonic
`I`, the dominant region `V`, the subdominant region `IV`, a function the degree that writes it,
and a degree stays itself. A repeated surface chord takes the degree above it, `h`. -/
def headIn (h : S20 n) : S11 n → S20 n
  | .piece k => .deg 0 k
  | .phrase k => .deg 0 k
  | .region .tr k => .deg 0 k
  | .region .dr k => .deg 4 k
  | .region .sr k => .deg 3 k
  | .fn f k => .deg (fnHead k.minor f) k
  | .deg d k => .deg d k
  | .rep _ => h

/-- The 2020 symbol of a 2011 symbol that is not a repeated chord. -/
abbrev head (X : S11 n) : S20 n := headIn (.chrom 0 .dim) X

/-- Whether a 2011 symbol is a repeated surface chord (rule 28). -/
def isRep : S11 n → Bool
  | .rep _ => true
  | _ => false

/-- A tree put under the symbol `h`, unless `h` is already its top: how a 2011 step from one level
to the next (piece to phrase, region to function, function to degree) disappears. -/
def lift (h : S20 n) (c : T20 n) : T20 n :=
  if c.sym = .nonterminal h then c else .node h [c]

/-- An applied dominant before a minor degree. In 2011 it is the `V` of the major key on the
degree's root (rule 19); in 2020 the `V` of the key the degree tonicises, here minor (rule 9).
The two are the same chord, and the 2020 grammar passes from one to the other by borrowing
(rule 20), which is the node added here. -/
def prepWrap (h : S20 n) (c : T20 n) : T20 n :=
  match keyOn g h with
  | some k' => if k'.minor ∧ c.sym = .nonterminal (.deg 4 k'.inv) then .node (.deg 4 k') [c] else c
  | none => c

/-- The 2020 tree over translated subtrees `cs`, for a 2011 node whose 2020 symbol is `h`:
* a repeated chord (rule 28): a prolongation `h → h h` (2020 rule 1), each chord under `h`;
* one subtree: the 2011 step disappears if it keeps the symbol, and is a 2020 one-for-one step
  otherwise (a substitution, modulation or change of mode);
* two subtrees: the same binary step, the applied dominant of a minor degree borrowed;
* three subtrees (`t → I IV I`, rule 21): `I → I I`, `I → IV I` (2020 rules 1 and 13). -/
def build (h : S20 n) (rep : Bool) (cs : List (T20 n)) : T20 n :=
  if rep then .node h (cs.map (lift h)) else
  match cs with
  | [a] => lift h a
  | [a, b] => .node h [prepWrap g h a, b]
  | [a, b, c] => .node h [a, .node h [b, c]]
  | cs => .node h cs

mutual
/-- **The translation** of a 2011 tree, `h` being the 2020 symbol above it (used only by a
repeated chord). -/
def tr (h : S20 n) : T11 n → T20 n
  | .term c => .term c
  | .node X ts => build g (headIn h X) (isRep X) (trAll (headIn h X) ts)
/-- The translation of a list of 2011 trees. -/
def trAll (h : S20 n) : List (T11 n) → List (T20 n)
  | [] => []
  | t :: ts => tr h t :: trAll h ts
end

/-- **The translation of a 2011 tree into a 2020 tree.** -/
def translate (t : T11 n) : T20 n := tr g (.chrom 0 .dim) t

/-! ## The chords are kept -/

theorem yieldAll_map_lift (h : S20 n) (cs : List (T20 n)) :
    yieldAll (cs.map (lift h)) = yieldAll cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, yieldAll, ih, lift]
    split <;> simp [yield, yieldAll]

theorem yield_lift (h : S20 n) (c : T20 n) : (lift h c).yield = c.yield := by
  unfold lift; split <;> simp [yield, yieldAll]

theorem yield_prepWrap (h : S20 n) (c : T20 n) : (prepWrap g h c).yield = c.yield := by
  unfold prepWrap; split
  · split <;> simp [yield, yieldAll]
  · rfl

theorem yield_build (h : S20 n) (rep : Bool) (cs : List (T20 n)) :
    (build g h rep cs).yield = yieldAll cs := by
  unfold build
  split
  · simp [yield, yieldAll_map_lift]
  · match cs with
    | [] => simp [yield, yieldAll]
    | [a] => simp [yield_lift, yieldAll]
    | [a, b] => simp [yield, yieldAll, yield_prepWrap]
    | [a, b, c] => simp [yield, yieldAll]
    | a :: b :: c :: d :: cs => simp [yield, yieldAll]

mutual
theorem yield_tr (h : S20 n) : ∀ t : T11 n, (tr g h t).yield = t.yield
  | .term _ => rfl
  | .node X ts => by
    rw [tr, yield_build, yieldAll_trAll, yield]
theorem yieldAll_trAll (h : S20 n) : ∀ ts : List (T11 n), yieldAll (trAll g h ts) = yieldAll ts
  | [] => rfl
  | t :: ts => by rw [trAll, yieldAll, yieldAll, yield_tr, yieldAll_trAll]
end

/-- **The translation keeps the chords**: a 2011 tree and its 2020 translation have the same
leaves, for every tree, valid or not. -/
theorem yield_translate (t : T11 n) : (translate g t).yield = t.yield := yield_tr g _ t

/-! ## The top symbols -/

/-- The 2020 symbol a translated subtree has on top, read off the 2011 symbol on top. -/
def topSym (h : S20 n) : Symbol (Chord n) (S11 n) → Symbol (Chord n) (S20 n)
  | .terminal c => .terminal c
  | .nonterminal Y => .nonterminal (headIn h Y)

theorem sym_lift (h : S20 n) (c : T20 n) : (lift h c).sym = .nonterminal h := by
  unfold lift; split
  · assumption
  · rfl

theorem sym_build (h : S20 n) (rep : Bool) (cs : List (T20 n)) :
    (build g h rep cs).sym = .nonterminal h := by
  unfold build
  split
  · rfl
  · match cs with
    | [] => rfl
    | [a] => exact sym_lift h a
    | [a, b] => rfl
    | [a, b, c] => rfl
    | a :: b :: c :: d :: cs => rfl

theorem sym_tr (h : S20 n) (t : T11 n) : (tr g h t).sym = topSym h t.sym := by
  cases t with
  | term c => rfl
  | node X ts => rw [tr, sym_build]; rfl

theorem map_sym_trAll (h : S20 n) (ts : List (T11 n)) :
    (trAll g h ts).map sym = (ts.map sym).map (topSym h) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [trAll, List.map_cons, sym_tr, ih]

/-! ## When the translation is a 2020 tree -/

/-- The symbol written by `prepWrap` over a tree with `z` on top. -/
def wrapSym (h : S20 n) (z : Symbol (Chord n) (S20 n)) : Symbol (Chord n) (S20 n) :=
  match keyOn g h with
  | some k' => if k'.minor ∧ z = .nonterminal (.deg 4 k'.inv) then .nonterminal (.deg 4 k') else z
  | none => z

/-- The step `prepWrap` adds is a 2020 rule. -/
def okWrap (h : S20 n) (z : Symbol (Chord n) (S20 n)) : Bool :=
  match keyOn g h with
  | some k' => if k'.minor ∧ z = .nonterminal (.deg 4 k'.inv) then
      decide ([z] ∈ RohrmeierGrammar.rhs g (.deg 4 k')) else true
  | none => true

/-- The step `lift` adds, if any, is a 2020 rule. -/
def okLift (h : S20 n) (z : Symbol (Chord n) (S20 n)) : Bool :=
  decide (z = .nonterminal h) || decide ([z] ∈ RohrmeierGrammar.rhs g h)

/-- **The steps `build` makes are 2020 rules**, read off the symbols on top of the subtrees. -/
def okBuild (h : S20 n) (rep : Bool) (zs : List (Symbol (Chord n) (S20 n))) : Bool :=
  if rep then decide (zs.map (fun _ => .nonterminal h) ∈ RohrmeierGrammar.rhs g h) &&
    zs.all (okLift g h)
  else match zs with
  | [z] => okLift g h z
  | [z₁, z₂] => okWrap g h z₁ && decide ([wrapSym g h z₁, z₂] ∈ RohrmeierGrammar.rhs g h)
  | [z₁, z₂, z₃] => decide ([z₁, .nonterminal h] ∈ RohrmeierGrammar.rhs g h) &&
      decide ([z₂, z₃] ∈ RohrmeierGrammar.rhs g h)
  | zs => decide (zs ∈ RohrmeierGrammar.rhs g h)

theorem sym_prepWrap (h : S20 n) (c : T20 n) : (prepWrap g h c).sym = wrapSym g h c.sym := by
  unfold prepWrap wrapSym; split
  · split <;> rfl
  · rfl

theorem valid_lift (h : S20 n) (c : T20 n) (hc : c.valid (RohrmeierGrammar.rhs g))
    (ho : okLift g h c.sym) : (lift h c).valid (RohrmeierGrammar.rhs g) := by
  unfold lift; split
  · exact hc
  · simp only [okLift, Bool.or_eq_true, decide_eq_true_eq] at ho
    rcases ho with ho | ho
    · contradiction
    · simp [valid, validAll, ho, hc]

theorem valid_prepWrap (h : S20 n) (c : T20 n) (hc : c.valid (RohrmeierGrammar.rhs g))
    (ho : okWrap g h c.sym) : (prepWrap g h c).valid (RohrmeierGrammar.rhs g) := by
  unfold prepWrap; unfold okWrap at ho; split
  · rename_i k' hk
    simp only [hk] at ho
    split
    · rename_i hw
      simp only [hw, and_self, ↓reduceIte, decide_eq_true_eq] at ho
      have : [c.sym] ∈ RohrmeierGrammar.rhs g (.deg 4 k') := by rw [hw.2]; exact ho
      simp [valid, validAll, this, hc]
    · exact hc
  · exact hc

theorem validAll_iff (ts : List (T20 n)) :
    validAll (RohrmeierGrammar.rhs g) ts = true ↔ ∀ t ∈ ts, t.valid (RohrmeierGrammar.rhs g) := by
  induction ts with
  | nil => simp [validAll]
  | cons t ts ih => simp [validAll, ih]

theorem valid_build (h : S20 n) (rep : Bool) (cs : List (T20 n))
    (hc : validAll (RohrmeierGrammar.rhs g) cs) (ho : okBuild g h rep (cs.map sym)) :
    (build g h rep cs).valid (RohrmeierGrammar.rhs g) := by
  rw [validAll_iff] at hc
  unfold build; unfold okBuild at ho
  split
  · rename_i hr
    simp only [hr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_map] at ho
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, validAll_iff, List.mem_map]
    refine ⟨?_, ?_⟩
    · have : (cs.map (lift h)).map sym = (cs.map sym).map (fun _ => .nonterminal h) := by
        simp [Function.comp_def, sym_lift]
      rw [this]; exact ho.1
    · rintro _ ⟨c, hc', rfl⟩
      exact valid_lift g h c (hc c hc') (ho.2 _ ⟨c, hc', rfl⟩)
  · rename_i hr
    simp only [Bool.not_eq_true] at hr
    subst hr
    simp only [Bool.false_eq_true, ↓reduceIte] at ho
    match cs, ho with
    | [], ho => simpa [valid, validAll] using ho
    | [a], ho => exact valid_lift g h a (hc a (by simp)) ho
    | [a, b], ho =>
      simp only [List.map_cons, List.map_nil, Bool.and_eq_true, decide_eq_true_eq] at ho
      simp [valid, validAll, sym_prepWrap, ho.2, valid_prepWrap g h a (hc a (by simp)) ho.1,
        hc b (by simp)]
    | [a, b, c], ho =>
      simp only [List.map_cons, List.map_nil, Bool.and_eq_true, decide_eq_true_eq] at ho
      have h1 : [a.sym, (node h [b, c]).sym] ∈ RohrmeierGrammar.rhs g h := ho.1
      simp [valid, validAll, h1, ho.2, hc a (by simp), hc b (by simp), hc c (by simp)]
    | a :: b :: c :: d :: cs, ho =>
      simp only [List.map_cons, decide_eq_true_eq] at ho
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.map_cons]
      exact ⟨ho, (validAll_iff g _).2 hc⟩

mutual
/-- **The fragment**: the 2011 trees each of whose steps `build` turns into 2020 rules. A
decidable condition on the steps of the tree, `h` being the 2020 symbol above it. -/
def frag (h : S20 n) : T11 n → Bool
  | .term _ => true
  | .node X ts => okBuild g (headIn h X) (isRep X) ((ts.map sym).map (topSym (headIn h X))) &&
      fragAll (headIn h X) ts
/-- Every tree of the list is in the fragment. -/
def fragAll (h : S20 n) : List (T11 n) → Bool
  | [] => true
  | t :: ts => frag h t && fragAll h ts
end

mutual
theorem valid_tr (h : S20 n) : ∀ t : T11 n, frag g h t → (tr g h t).valid (RohrmeierGrammar.rhs g)
  | .term _, _ => rfl
  | .node X ts, hf => by
    simp only [frag, Bool.and_eq_true] at hf
    rw [tr]
    apply valid_build
    · exact validAll_trAll _ ts hf.2
    · rw [map_sym_trAll]; exact hf.1
theorem validAll_trAll (h : S20 n) : ∀ ts : List (T11 n), fragAll g h ts →
    validAll (RohrmeierGrammar.rhs g) (trAll g h ts)
  | [], _ => rfl
  | t :: ts, hf => by
    simp only [fragAll, Bool.and_eq_true] at hf
    simp only [trAll, validAll, Bool.and_eq_true]
    exact ⟨valid_tr h t hf.1, validAll_trAll h ts hf.2⟩
end

/-- **A tree of the fragment translates to a valid 2020 tree.** -/
theorem valid_translate (t : T11 n) (hf : frag g (.chrom 0 .dim) t) :
    (translate g t).valid (RohrmeierGrammar.rhs g) := valid_tr g _ t hf


/-! ## Which 2011 rules translate into 2020 rules

`okStep X ys` says that the 2011 step `X → ys` (`X` not a repeated chord) becomes 2020 rules. A tree
is in the fragment when all its steps are (`frag_of_okSteps` below). The rules that do, on every
note clock, and those that do not, on 12 notes. -/

/-- A repeated chord `c` below the 2020 symbol `h` is a surface chord of `h`. -/
def repOk (h : S20 n) : Symbol (Chord n) (S11 n) → Bool
  | .nonterminal (.rep c) => decide ([.terminal c] ∈ RohrmeierGrammar.rhs g h)
  | _ => true

/-- **The 2011 step `X → ys` becomes 2020 rules**, `X` not a repeated chord. -/
def okStep (X : S11 n) (ys : List (Symbol (Chord n) (S11 n))) : Bool :=
  okBuild g (head X) false (ys.map (topSym (head X))) && ys.all (repOk g (head X))

section rhs2020
open RohrmeierGrammar

theorem mem_rhs_prolong (X : S20 n) : [.nonterminal X, .nonterminal X] ∈ rhs g X := by
  simp [rhs]

theorem mem_rhs_prep {X Y : S20 n} (h : Y ∈ preps g X) : [.nonterminal Y, .nonterminal X] ∈ rhs g X := by
  simp only [rhs, List.mem_append, List.mem_map]
  exact .inl (.inl (.inr ⟨Y, h, rfl⟩))

theorem mem_rhs_sub {X Y : S20 n} (h : Y ∈ subs g X) : [.nonterminal Y] ∈ rhs g X := by
  simp only [rhs, List.mem_append, List.mem_map]
  exact .inl (.inr ⟨Y, h, rfl⟩)

theorem mem_allQualities (q : Progression.Quality) : q ∈ allQualities := by
  cases q <;> decide

theorem mem_rhs_surface (X : S20 n) (q : Progression.Quality) (hq : X.kind.admits q) :
    [.terminal ⟨X.root g, q⟩] ∈ rhs g X := by
  simp only [rhs, List.mem_append, List.mem_map, List.mem_filter]
  exact .inr ⟨q, ⟨mem_allQualities q, hq⟩, rfl⟩

/-- The key the tonic of `k` tonicises is `k`. -/
theorem keyOn_tonic (k : Key n) : keyOn g (.deg 0 k) = some k := by
  obtain ⟨t, m⟩ := k
  cases m <;> simp [keyOn, degKind, Sym.root, degRoot, degChain, majorChain, minorChain, iv]

theorem keyOn_major (d : Fin 7) (k : Key n) (h : degKind k.minor d = .maj ∨ degKind k.minor d = .dom) :
    keyOn g (.deg d k) = some ⟨degRoot g d k, false⟩ := by
  rcases h with h | h <;> simp [keyOn, h, Sym.root]

theorem keyOn_minor (d : Fin 7) (k : Key n) (h : degKind k.minor d = .min) :
    keyOn g (.deg d k) = some ⟨degRoot g d k, true⟩ := by
  simp [keyOn, h, Sym.root]

end rhs2020

/-! ### The 2011 rules that become 2020 rules, on every note clock -/

/-- Rules (1)–(3), (8)–(10) and the function-to-degree rules (20), (22)–(27) for the degree
`fnHead`: a step that keeps the 2020 symbol disappears. -/
theorem okStep_same (X Y : S11 n) (hY : isRep Y = false) (h : head Y = head X) :
    okStep g X [.nonterminal Y] := by
  have : headIn (head X) Y = head Y := by
    cases Y with
    | region R k => cases R <;> rfl
    | rep => simp [isRep] at hY
    | _ => rfl
  have hr : repOk g (head X) (.nonterminal Y) = true := by cases Y <;> simp_all [repOk, isRep]
  simp [okStep, okBuild, okLift, topSym, this, h, hr]

/-- Rule (1), a piece as a phrase and a piece: the 2020 prolongation `I → I I` (rule 1). -/
theorem okStep_pieces (k : Key n) :
    okStep g (.piece k) [.nonterminal (.phrase k), .nonterminal (.piece k)] := by
  simp [okStep, repOk, okBuild, okWrap, wrapSym, topSym, headIn, mem_rhs_prolong, keyOn_tonic]

/-- Rule (7), a region prolonged: the 2020 prolongation (rule 1). -/
theorem okStep_prolong (R : Region) (k : Key n) :
    okStep g (.region R k) [.nonterminal (.region R k), .nonterminal (.region R k)] := by
  obtain ⟨t, m⟩ := k
  cases R <;> cases m <;>
    simp [okStep, repOk, okBuild, okWrap, wrapSym, topSym, headIn, mem_rhs_prolong, keyOn, degKind,
      RohrmeierGrammar.Sym.root]

/-- Rule (4), `TR → DR t`: `I → V I`, the diatonic fifth (2020 rule 5). -/
theorem okStep_cadence (k : Key n) :
    okStep g (.region .tr k) [.nonterminal (.region .dr k), .nonterminal (.fn .t k)] := by
  obtain ⟨t, m⟩ := k
  cases m <;>
    simp [okStep, repOk, okBuild, okWrap, wrapSym, topSym, headIn, fnHead, fnDegs, keyOn_tonic,
      Key.inv] <;>
    exact mem_rhs_prep g (by simp [preps])

/-- Rule (5), `DR → SR d`: `V → IV V` (2020 rule 6). -/
theorem okStep_predominant (k : Key n) :
    okStep g (.region .dr k) [.nonterminal (.region .sr k), .nonterminal (.fn .d k)] := by
  obtain ⟨t, m⟩ := k
  cases m <;>
    simp [okStep, repOk, okBuild, okWrap, wrapSym, topSym, headIn, fnHead, fnDegs, keyOn, degKind,
      RohrmeierGrammar.Sym.root] <;>
    exact mem_rhs_prep g (by simp [preps])

/-- Rule (11) in a minor key, `t → tp`: the relative major of a minor tonic (2020 rule 14). -/
theorem okStep_relative (t : ZMod n) :
    okStep g (.fn .t ⟨t, true⟩) [.nonterminal (.fn .tp ⟨t, true⟩)] := by
  simp [okStep, okBuild, okLift, topSym, headIn, fnHead, fnDegs, repOk]
  exact mem_rhs_sub g (by simp [subs])

/-- Rule (15), modulation: a function other than the tonic becomes the tonic of the key it names
(2020 rule 15). -/
theorem okStep_modulation (f : Fn) (k k' : Key n) (hf : f ≠ .t) (hp : psi g f k = some k') :
    okStep g (.fn f k) [.nonterminal (.region .tr k')] := by
  have key : keyOn g (.deg (fnHead k.minor f) k) = some k' ∧ fnHead k.minor f ≠ 0 := by
    obtain ⟨t, m⟩ := k
    cases f <;> cases m <;> simp_all [psi, fnHead, fnDegs]
  simp only [okStep, okBuild, okLift, topSym, headIn, repOk, List.map, List.all_cons,
    List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true,
    ↓reduceIte]
  exact .inr (mem_rhs_sub g (by simp [subs, key.1, key.2]))

/-- Rule (16) for the tonic, subdominant and dominant: the change of mode of a tonic (2020 rule
16) and borrowing (2020 rule 20). -/
theorem okStep_modeChange (f : Fn) (hf : f = .t ∨ f = .s ∨ f = .d) (k : Key n) :
    okStep g (.fn f k) [.nonterminal (.fn f ⟨k.tonic, !k.minor⟩)] := by
  obtain ⟨t, m⟩ := k
  simp only [okStep, okBuild, okLift, topSym, headIn, repOk, List.map, List.all_cons,
    List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true,
    ↓reduceIte]
  refine .inr (mem_rhs_sub g ?_)
  rcases hf with rfl | rfl | rfl <;> cases m <;> simp [subs, fnHead, fnDegs, Key.inv]

/-- Rule (21), `t → I IV I`: `I → I I` and `I → IV I` (2020 rules 1 and 13). -/
theorem okStep_plagal (k : Key n) :
    okStep g (.fn .t k)
      [.nonterminal (.deg 0 k), .nonterminal (.deg 3 k), .nonterminal (.deg 0 k)] := by
  simp only [okStep, okBuild, topSym, headIn, repOk, fnHead, fnDegs, List.map, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨mem_rhs_prolong g _, mem_rhs_prep g (by simp [preps, keyOn_tonic])⟩

/-- No applied dominant is wrapped before a diatonic fifth. -/
theorem wrap_fifth (d : Fin 7) (k : Key n) :
    wrapSym g (.deg d k) (.nonterminal (.deg (d + 4) k)) = .nonterminal (.deg (d + 4) k) ∧
      okWrap g (.deg d k) (.nonterminal (.deg (d + 4) k)) = true := by
  unfold wrapSym okWrap
  split
  · rename_i k' hk
    by_cases hc : k'.minor = true ∧
        (Symbol.nonterminal (.deg (d + 4) k) : Symbol (Chord n) (S20 n)) =
          .nonterminal (.deg 4 k'.inv)
    · exfalso
      obtain ⟨hm, he⟩ := hc
      simp only [Symbol.nonterminal.injEq, RohrmeierGrammar.Sym.deg.injEq] at he
      have hd : d = 0 := by simpa using he.1
      subst hd
      rw [keyOn_tonic] at hk
      cases hk
      obtain ⟨t, m⟩ := k
      simp_all [Key.inv]
    · exact ⟨by simp only [hc, ↓reduceIte], by simp only [hc, ↓reduceIte]⟩
  · simp

/-- Rule (18), the diatonic fifth: the same in 2020 (rule 5). -/
theorem okStep_fifth (d : Fin 7) (k : Key n) :
    okStep g (.deg d k) [.nonterminal (.deg (d + 4) k), .nonterminal (.deg d k)] := by
  obtain ⟨h1, h2⟩ := wrap_fifth g d k
  simp only [okStep, okBuild, topSym, headIn, repOk, List.map, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, h1, h2,
    true_and]
  exact mem_rhs_prep g (by simp [preps])

/-- Rule (17) with `V/X`, `X` a major or dominant degree: the applied dominant (2020 rule 9). -/
theorem okStep_applied (d : Fin 7) (k : Key n)
    (h : degKind k.minor d = .maj ∨ degKind k.minor d = .dom) :
    okStep g (.deg d k) [.nonterminal (.deg 4 ⟨degRoot g d k, false⟩), .nonterminal (.deg d k)] := by
  have hk := keyOn_major g d k h
  simp only [okStep, okBuild, topSym, headIn, repOk, List.map, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, okWrap,
    wrapSym, hk, false_and, true_and]
  exact mem_rhs_prep g (by simp [preps, hk])

/-- Rule (17) with `V/X`, `X` a minor degree: the 2011 `V` of the major key on `X` is the 2020
`V` of the minor key of `X` (rule 9), borrowed from the major (rule 20). -/
theorem okStep_appliedMinor (d : Fin 7) (k : Key n) (h : degKind k.minor d = .min) :
    okStep g (.deg d k) [.nonterminal (.deg 4 ⟨degRoot g d k, false⟩), .nonterminal (.deg d k)] := by
  have hk := keyOn_minor g d k h
  simp only [okStep, okBuild, topSym, headIn, repOk, List.map, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, okWrap,
    wrapSym, hk, Key.inv, Bool.not_true, and_self]
  exact ⟨mem_rhs_sub g (by simp [subs, Key.inv]), mem_rhs_prep g (by simp [preps, hk])⟩

/-- A degree written as a chord: the same in 2020. -/
theorem okStep_surface (d : Fin 7) (k : Key n) (q : Progression.Quality)
    (hq : (degKind k.minor d).admits q) :
    okStep g (.deg d k) [.terminal ⟨degRoot g d k, q⟩] := by
  have := mem_rhs_surface g (.deg d k) q hq
  simp_all [okStep, okBuild, okLift, topSym, headIn, repOk, RohrmeierGrammar.Sym.root]

/-- Rule (28), a degree written as a repeated chord: a prolongation in 2020 (rule 1). -/
theorem okStep_repeat (d : Fin 7) (k : Key n) (q : Progression.Quality)
    (hq : (degKind k.minor d).admits q) :
    okStep g (.deg d k) [.nonterminal (.rep ⟨degRoot g d k, q⟩)] := by
  have := mem_rhs_surface g (.deg d k) q hq
  simp_all [okStep, okBuild, okLift, topSym, headIn, repOk, RohrmeierGrammar.Sym.root]

/-! ### A valid 2011 tree all of whose steps translate is in the fragment -/

mutual
/-- Every step of the tree, a repeated chord aside, becomes 2020 rules (`okStep`). -/
def okSteps : T11 n → Bool
  | .term _ => true
  | .node X ts => (isRep X || okStep g X (ts.map sym)) && okStepsAll ts
/-- `okSteps` for each tree of a list. -/
def okStepsAll : List (T11 n) → Bool
  | [] => true
  | t :: ts => okSteps t && okStepsAll ts
end

theorem headIn_of_not_rep (h : S20 n) (X : S11 n) (hX : isRep X = false) : headIn h X = head X := by
  cases X with
  | region R k => cases R <;> rfl
  | rep => simp [isRep] at hX
  | _ => rfl

theorem frag_term (h : S20 n) (t : T11 n) (c : Chord n) (ht : t.sym = .terminal c) :
    frag g h t := by
  cases t with
  | term => rfl
  | node => simp [sym] at ht

mutual
theorem frag_of_okSteps (h : S20 n) : ∀ t : T11 n, t.valid (Rohrmeier2011.rhs g) → okSteps g t →
    (∀ c, t.sym = .nonterminal (.rep c) → [.terminal c] ∈ RohrmeierGrammar.rhs g h) → frag g h t
  | .term _, _, _, _ => rfl
  | .node X ts, hv, ho, hr => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [okSteps, Bool.and_eq_true, Bool.or_eq_true] at ho
    simp only [frag, Bool.and_eq_true]
    by_cases hX : isRep X = true
    · obtain ⟨c, rfl⟩ : ∃ c, X = .rep c := by cases X <;> simp_all [isRep]
      have hc : [.terminal c] ∈ RohrmeierGrammar.rhs g h := hr c rfl
      simp only [Rohrmeier2011.rhs, List.mem_cons, List.not_mem_nil, or_false] at hv
      have hsyms : ∀ t ∈ ts, (∃ c', t.sym = .terminal c') ∨ t.sym = .nonterminal (.rep c) := by
        intro t ht
        have : t.sym ∈ ts.map sym := List.mem_map_of_mem ht
        rcases hv.1 with e | e <;> rw [e] at this <;> simp at this
        · exact .inl ⟨_, this⟩
        · rcases this with e' | e'
          · exact .inl ⟨_, e'⟩
          · exact .inr e'
      refine ⟨?_, fragAll_of_okSteps h ts hv.2 ho.2 fun t ht c' hc' => ?_⟩
      · simp only [okBuild, headIn, isRep, ↓reduceIte, Bool.and_eq_true, List.all_eq_true]
        rcases hv.1 with e | e <;> rw [e] <;>
          simp [topSym, okLift, mem_rhs_prolong, hc, headIn]
      · rcases hsyms t ht with ⟨c'', e⟩ | e
        · have := e.symm.trans hc'; simp at this
        · have := e.symm.trans hc'
          simp only [Symbol.nonterminal.injEq, Rohrmeier2011.Sym.rep.injEq] at this
          subst this; simpa [headIn] using hc
    · simp only [Bool.not_eq_true] at hX
      rcases ho.1 with ho1 | ho1
      · simp [hX] at ho1
      simp only [okStep, Bool.and_eq_true, List.all_eq_true] at ho1
      rw [headIn_of_not_rep h X hX, hX]
      refine ⟨ho1.1, fragAll_of_okSteps _ ts hv.2 ho.2 ?_⟩
      intro t ht c hc
      have := ho1.2 _ (List.mem_map_of_mem ht)
      rw [hc] at this
      simpa [repOk] using this
theorem fragAll_of_okSteps (h : S20 n) : ∀ ts : List (T11 n),
    validAll (Rohrmeier2011.rhs g) ts → okStepsAll g ts →
    (∀ t ∈ ts, ∀ c, t.sym = .nonterminal (.rep c) → [.terminal c] ∈ RohrmeierGrammar.rhs g h) →
    fragAll g h ts
  | [], _, _, _ => rfl
  | t :: ts, hv, ho, hr => by
    simp only [validAll, Bool.and_eq_true] at hv
    simp only [okStepsAll, Bool.and_eq_true] at ho
    simp only [fragAll, Bool.and_eq_true]
    exact ⟨frag_of_okSteps h t hv.1 ho.1 (hr t (by simp)),
      fragAll_of_okSteps h ts hv.2 ho.2 fun t' ht' => hr t' (by simp [ht'])⟩
end

/-- **A valid 2011 tree whose steps all translate gives a valid 2020 tree**, with the same chords;
topped by a piece in `k`, the 2020 tree is topped by the tonic of `k`, so its chords are a piece
of the 2020 grammar in `k`. -/
theorem translate_spec [NeZero n] (k : Key n) (t : T11 n)
    (ht : t.sym = .nonterminal (.piece k)) (hv : t.valid (Rohrmeier2011.rhs g))
    (ho : okSteps g t) :
    (translate g t).sym = .nonterminal (.deg 0 k) ∧ (translate g t).yield = t.yield ∧
      (translate g t).valid (RohrmeierGrammar.rhs g) ∧
      t.yield ∈ (RohrmeierGrammar.grammar g k).language := by
  have hs : (translate g t).sym = .nonterminal (.deg 0 k) := by
    rw [translate, sym_tr, ht]; rfl
  have hval := valid_translate g t (frag_of_okSteps g _ t hv ho (by simp [ht]))
  refine ⟨hs, yield_translate g t, hval, ?_⟩
  rw [← yield_translate g t]
  exact RohrmeierGrammar.mem_language g k _ hs hval

/-! ### The 2011 rules that do not become 2020 rules, on 12 notes

On a small note clock several degrees share a root and some of these steps do become 2020 rules
by accident (on one note, everything does); they are stated on 12 notes, in every key. -/

section twelve
open RohrmeierGrammar.Examples (K ch)

/-- Rule (6), the half cadence `TR → TR DR`: `I → I V` is no 2020 rule, every 2020 step ending
on its own symbol (head last). -/
theorem not_okStep_halfCadence : ∀ k : Key 12,
    okStep (7 : ZMod 12) (.region .tr k)
      [.nonterminal (.region .tr k), .nonterminal (.region .dr k)] = false := by
  decide +kernel

/-- Rule (11) in a major key, the deceptive `t → tp`: `I → vi` is no 2020 substitution. -/
theorem not_okStep_deceptive : ∀ t : ZMod 12,
    okStep (7 : ZMod 12) (.fn .t ⟨t, false⟩) [.nonterminal (.fn .tp ⟨t, false⟩)] = false := by
  decide +kernel

/-- Rules (12)–(14), the counter-parallel of the tonic and the parallels of the subdominant and
dominant, and the dominant written as `VII` (23): no 2020 substitution. -/
theorem not_okStep_parallels : ∀ k : Key 12,
    okStep (7 : ZMod 12) (.fn .t k) [.nonterminal (.fn .tcp k)] = false ∧
    okStep (7 : ZMod 12) (.fn .s k) [.nonterminal (.fn .sp k)] = false ∧
    okStep (7 : ZMod 12) (.fn .d k) [.nonterminal (.fn .dp k)] = false ∧
    okStep (7 : ZMod 12) (.fn .d k) [.nonterminal (.deg 6 k)] = false := by
  decide +kernel

/-- Rule (23) in minor, the dominant written as the leading-tone chord (the `VII` of the parallel
major): no 2020 substitution either. (In `not_okStep_parallels` the last step is this rule for a
major key only: in minor `d → ♭VII` is not a 2011 rule.) -/
theorem not_okStep_leadingTone_minor : ∀ t : ZMod 12,
    okStep (7 : ZMod 12) (.fn .d ⟨t, true⟩) [.nonterminal (.deg 6 ⟨t, false⟩)] = false := by
  decide +kernel

/-- Rule (16) on the parallels: no 2020 change of mode. -/
theorem not_okStep_modeChange : ∀ k : Key 12, ∀ f ∈ [Fn.tp, .tcp, .sp, .dp],
    okStep (7 : ZMod 12) (.fn f k) [.nonterminal (.fn f ⟨k.tonic, !k.minor⟩)] = false := by
  decide +kernel

/-- Rule (26) in minor, the Neapolitan `♭II` written as the `VI` of the minor key a fifth down:
no 2020 substitution of the `VI`. -/
theorem not_okStep_neapolitan : ∀ t : ZMod 12,
    okStep (7 : ZMod 12) (.fn .sp ⟨t, true⟩)
      [.nonterminal (.deg 5 ⟨t + iv 7 (-1), true⟩)] = false := by
  decide +kernel

/-- Rule (17) on 12 notes, exactly: a dominant `D(X)` of rule (19) translates when it is `V/X`
and `X` is not diminished; `VII/X`, and the dominants of a diminished `X` (on its missing
fundamental), do not. -/
theorem okStep_dominants : ∀ d : Fin 7, ∀ k : Key 12, ∀ Y ∈ Rohrmeier2011.dominants 7 d k,
    okStep (7 : ZMod 12) (.deg d k) [.nonterminal Y, .nonterminal (.deg d k)] =
      (degKind k.minor d != .hdim && degKind k.minor d != .dim &&
        decide (Y = .deg 4 ⟨degRoot 7 d k, false⟩)) := by
  decide +kernel

end twelve

/-! ## Rohrmeier's 2011 trees, translated -/

namespace Examples

open RohrmeierGrammar.Examples (K ch twoFive)
open Rohrmeier2011.Examples (up)

section
variable {n : ℕ} (g : ZMod n)

/-- Rohrmeier (2020), Fig. 9, the analysis in the style of 2011 (second from top, p. 29), with
the closest rules of the 2011 grammar: `C D⁷ Dm⁷ G⁷ C F D⁷ Dm⁷ G⁷ G⁷ C` (the last A part written
as its tonic, as in `RohrmeierGrammar.Examples.fig9`). His figure uses three steps that rules
(1)–(10) do not have: a piece as two phrases side by side (rule 1 gives `piece → P piece`),
`TR → DR TR` (rule 4 is `TR → DR t`), and functions preparing functions (`d → s d`,
`t → d t`, where rules 4–5 work on regions). Here they are `piece → P piece`, `TR → DR t`,
`DR → SR d` and the prolonged dominant region `DR → DR DR` (rule 7). -/
def fig9 : T11 n :=
  let C := K g 0 false
  let G := K g 1 false
  let V := Rohrmeier2011.Sym.deg 4 C
  let fiveOfFive : T11 n := leaf (.deg 4 G) (ch g 2 .dom7)
  let twoFive : T11 n := binary V (leaf (.deg 1 C) (ch g 2 .min7)) (leaf V (ch g 1 .dom7))
  let tonic : T11 n := up (.fn .t C) (leaf (.deg 0 C) (ch g 0 .maj))
  binary (.piece C)
    (up (.phrase C) <|
      binary (.region .tr C) (up (.region .tr C) tonic)
        (binary (.region .tr C) (up (.region .dr C) (up (.fn .d C) (binary V fiveOfFive twoFive)))
          tonic))
    (up (.piece C) <| up (.phrase C) <|
      binary (.region .tr C)
        (binary (.region .dr C)
          (binary (.region .dr C)
            (up (.region .sr C) (up (.fn .s C) (leaf (.deg 3 C) (ch g (-1) .maj))))
            (up (.fn .d C) (binary V fiveOfFive twoFive)))
          (up (.region .dr C) (up (.fn .d C) (leaf V (ch g 1 .dom7)))))
        tonic)

/-- What the translation gives for Fig. 9: Rohrmeier's 2020 tree
(`RohrmeierGrammar.Examples.fig9`) but for the last `G⁷`, which prolongs the `V` before it instead
of preparing the final tonic. -/
def fig9Translated : T20 n :=
  let C := K g 0 false
  let G := K g 1 false
  let V := RohrmeierGrammar.Sym.deg 4 C
  binary (.deg 0 C)
    (binary (.deg 0 C) (leaf (.deg 0 C) (ch g 0 .maj))
      (binary (.deg 0 C)
        (binary V (leaf (.deg 4 G) (ch g 2 .dom7)) (twoFive g C 0))
        (leaf (.deg 0 C) (ch g 0 .maj))))
    (binary (.deg 0 C)
      (binary V
        (binary V (leaf (.deg 3 C) (ch g (-1) .maj))
          (binary V (leaf (.deg 4 G) (ch g 2 .dom7)) (twoFive g C 0)))
        (leaf V (ch g 1 .dom7)))
      (leaf (.deg 0 C) (ch g 0 .maj)))

/-- The half cadence `C G`: a phrase ending on its dominant (rule 6). -/
def halfCadence : T11 n :=
  let C := K g 0 false
  up (.piece C) <|
    binary (.region .tr C) (up (.region .tr C) (up (.fn .t C) (leaf (.deg 0 C) (ch g 0 .maj))))
      (up (.region .dr C) (up (.fn .d C) (leaf (.deg 4 C) (ch g 1 .maj))))

/-- The deceptive ending `C G Am` in 2011: `TR → DR t`, `t → tp` (rule 11), `tp → VI`. -/
def deceptive2011 : T11 n :=
  let C := K g 0 false
  up (.piece C) <|
    binary (.region .tr C) (up (.region .tr C) (up (.fn .t C) (leaf (.deg 0 C) (ch g 0 .maj))))
      (binary (.region .tr C) (up (.region .dr C) (up (.fn .d C) (leaf (.deg 4 C) (ch g 1 .maj))))
        (up (.fn .t C) (up (.fn .tp C) (leaf (.deg 5 C) (ch g 3 .min)))))

/-- `m` turns of the 2020 one-for-one rules from the major tonic `p` fifths up: change of mode
(rule 16), relative major (rule 14), modulation (rule 15), each turn a minor third up (three
fifths down), over a tree `t` on the tonic of the key reached. -/
def thirds : ℤ → ℕ → T20 n → T20 n
  | _, 0, t => t
  | p, m + 1, t => unary (.deg 0 (K g p false)) <| unary (.deg 0 (K g p true)) <|
      unary (.deg 2 (K g p true)) (thirds (p - 3) m t)

/-- The deceptive ending `C G Am` in 2020: the tonic of C, three minor thirds up, is the tonic of
A (on 12 notes), turned minor and prepared by its backdoor dominant `G` (rule 19). -/
def deceptive2020 : T20 n :=
  let C := K g 0 false
  let Am := K g (-9) true
  binary (.deg 0 C) (leaf (.deg 0 C) (ch g 0 .maj))
    (thirds g 0 3 <| unary (.deg 0 (K g (-9) false)) <|
      binary (.deg 0 Am) (unary (.deg 4 Am) (leaf (.deg 4 C) (ch g 1 .maj)))
        (leaf (.deg 0 Am) (ch g 3 .min)))

/-- The half cadence `C G` in 2020, on a note clock where six minor thirds make a fifth (19
notes): the tonic of C, six minor thirds up, is the tonic of G. -/
def halfCadence19 : T20 n :=
  let C := K g 0 false
  binary (.deg 0 C) (leaf (.deg 0 C) (ch g 0 .maj))
    (thirds g 0 6 (leaf (.deg 0 (K g (-18) false)) (ch g 1 .maj)))

end

/-! ### On 12 notes -/

open RohrmeierGrammar.Examples (K ch)

/-- Fig. 2, Fig. 4 (first analysis) and the Fig. 9 analysis in 2011 style are in the fragment,
so they translate to 2020 trees with the same chords (`translate_spec`); Fig. 4 (second analysis,
`s → sp`) and Fig. 5 (`t → tp` in a major key, and `VII/V`) are not. -/
theorem okSteps_figures :
    okSteps (7 : ZMod 12) (Rohrmeier2011.Examples.fig2 7) = true ∧
    okSteps (7 : ZMod 12) (Rohrmeier2011.Examples.fig4a 7) = true ∧
    okSteps (7 : ZMod 12) (fig9 7) = true ∧
    okSteps (7 : ZMod 12) (Rohrmeier2011.Examples.fig4b 7) = false ∧
    okSteps (7 : ZMod 12) (Rohrmeier2011.Examples.fig5 7) = false := by
  decide +kernel

/-- The Fig. 9 tree in 2011 style is a valid tree of our 2011 grammar. -/
theorem valid_fig9 : (fig9 (7 : ZMod 12)).valid (Rohrmeier2011.rhs 7) = true := by
  decide +kernel

/-- **Fig. 9 translated**: the 2011-style analysis becomes Rohrmeier's 2020 tree up to the
bracketing of the last `G⁷`; both are valid, with the same chords. -/
theorem translate_fig9 :
    translate (7 : ZMod 12) (fig9 7) = fig9Translated 7 ∧
    (fig9Translated (7 : ZMod 12)).valid (RohrmeierGrammar.rhs 7) = true ∧
    (fig9Translated (7 : ZMod 12)).yield = (RohrmeierGrammar.Examples.fig9 7).yield ∧
    fig9Translated (7 : ZMod 12) ≠ RohrmeierGrammar.Examples.fig9 7 := by
  decide +kernel

end Examples

/-! ## The two languages, on 12 notes -/

section languages
open RohrmeierGrammar

/-- The shapes of the 2020 right sides: two symbols ending on the symbol itself, one symbol it
can be rewritten as, or a chord. -/
theorem rhs_cases {X : S20 n} {o : List (Symbol (Chord n) (S20 n))} (h : o ∈ rhs g X) :
    (∃ a, o = [a, .nonterminal X]) ∨ (∃ Y ∈ subs g X, o = [.nonterminal Y]) ∨
      ∃ c, o = [.terminal c] := by
  simp only [rhs, List.mem_append, List.mem_map, List.mem_singleton, List.mem_filter] at h
  rcases h with ((rfl | ⟨Y, -, rfl⟩) | ⟨Y, hY, rfl⟩) | ⟨q, -, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨Y, hY, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)

/-- **The last chord of a 2020 tree** is written by a symbol reached from its top by one-for-one
rules (each binary rule ends on its own symbol): if the top lies in a set closed under those
rules, so does the symbol writing the last chord. -/
theorem last_chord (S : List (S20 n)) (hS : ∀ X ∈ S, ∀ Y ∈ subs g X, Y ∈ S) :
    ∀ m, ∀ t : T20 n, t.size ≤ m → t.valid (rhs g) → ∀ X ∈ S, t.sym = .nonterminal X →
      ∃ c, t.yield.getLast? = some c ∧ ∃ Y ∈ S, [.terminal c] ∈ rhs g Y := by
  intro m
  induction m with
  | zero => intro t ht; cases t <;> simp [size] at ht
  | succ m ih =>
    intro t ht hv X hX hs
    cases t with
    | term => simp [sym] at hs
    | node X' ts =>
      simp only [sym, Symbol.nonterminal.injEq] at hs
      subst hs
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hr, hva⟩ := hv
      rcases rhs_cases g hr with ⟨a, ho⟩ | ⟨Y, hY, ho⟩ | ⟨c, ho⟩
      · match ts, ho, hva, ht with
        | [t₁, t₂], ho, hva, ht =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ho
          simp only [validAll, Bool.and_true, Bool.and_eq_true] at hva
          simp only [size, sizeAll] at ht
          obtain ⟨c, hc, hY⟩ := ih t₂ (by omega) hva.2 X' hX ho.2
          refine ⟨c, ?_, hY⟩
          simp only [yield, yieldAll, List.append_nil, List.getLast?_append, hc]
          rfl
        | _ :: _ :: _ :: _, ho, _, _ => simp at ho
      · match ts, ho, hva, ht with
        | [t₁], ho, hva, ht =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ho
          simp only [validAll, Bool.and_true] at hva
          simp only [size, sizeAll] at ht
          obtain ⟨c, hc, hY'⟩ := ih t₁ (by omega) hva Y (hS X' hX Y hY) ho
          exact ⟨c, by simpa [yield, yieldAll] using hc, hY'⟩
        | _ :: _ :: _, ho, _, _ => simp at ho
      · match ts, ho with
        | [.term c'], ho =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, sym,
            Symbol.terminal.injEq] at ho
          subst ho
          exact ⟨c', by simp [yield, yieldAll], X', hX, by simpa [sym] using hr⟩
        | [.node _ _], ho => simp [sym] at ho

/-- The 2020 symbols one-for-one rules reach from the tonic of C on 12 notes: the tonics of C,
E♭, F♯ and A, each major or minor, and the relative majors of the minor ones. -/
def tonicsOfC : List (S20 12) :=
  [0, -3, -6, -9].flatMap fun p =>
    [.deg 0 (Examples.K 7 p false), .deg 0 (Examples.K 7 p true), .deg 2 (Examples.K 7 p true)]

theorem tonicsOfC_closed : ∀ X ∈ tonicsOfC, ∀ Y ∈ subs (7 : ZMod 12) X, Y ∈ tonicsOfC := by
  decide +kernel

/-- **The half cadence separates the two grammars on 12 notes**: `C G` is a piece in C of the
2011 grammar (rule 6) and not of the 2020 grammar, whose pieces in C end on a chord of `I`, `i`
or `♭III` of C, E♭, F♯ or A. -/
theorem halfCadence_separates :
    [Examples.ch 7 0 .maj, Examples.ch 7 1 .maj] ∈
        (Rohrmeier2011.grammar (7 : ZMod 12) (Examples.K 7 0 false)).language ∧
      [Examples.ch 7 0 .maj, Examples.ch 7 1 .maj] ∉
        (grammar (7 : ZMod 12) (Examples.K 7 0 false)).language := by
  constructor
  · have := Rohrmeier2011.mem_language (7 : ZMod 12) (Examples.K 7 0 false)
      (Examples.halfCadence 7) rfl (by decide +kernel)
    exact this
  · rw [grammar, GrammarTree.mem_language_iff]
    rintro ⟨t, hs, hy, hv⟩
    obtain ⟨c, hc, Y, hY, hYc⟩ := last_chord (7 : ZMod 12) tonicsOfC tonicsOfC_closed _ t le_rfl
      hv _ (by decide) hs
    rw [hy] at hc
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    revert Y
    decide +kernel

/-- **The deceptive ending does not separate them on 12 notes**: `C G Am` is a piece in C of both
grammars, in 2020 through the tonic of A reached by minor thirds. -/
theorem deceptive_both :
    (Examples.deceptive2011 (7 : ZMod 12)).valid (Rohrmeier2011.rhs 7) = true ∧
    (Examples.deceptive2020 (7 : ZMod 12)).valid (rhs 7) = true ∧
    (Examples.deceptive2020 (7 : ZMod 12)).yield = (Examples.deceptive2011 7).yield ∧
    (Examples.deceptive2011 (7 : ZMod 12)).yield =
      [Examples.ch 7 0 .maj, Examples.ch 7 1 .maj, Examples.ch 7 3 .min] := by
  decide +kernel

/-- **On 19 notes the half cadence is a 2020 piece too**: six minor thirds up from C is G, so the
tonic of C reaches the tonic of G by one-for-one rules. -/
theorem halfCadence_nineteen :
    (Examples.halfCadence19 (11 : ZMod 19)).valid (rhs 11) = true ∧
    (Examples.halfCadence19 (11 : ZMod 19)).yield = [Examples.ch 11 0 .maj, Examples.ch 11 1 .maj] := by
  decide +kernel

end languages

end Rohrmeier2011To2020
