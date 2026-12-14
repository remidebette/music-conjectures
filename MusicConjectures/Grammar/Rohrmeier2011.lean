module

public import MusicConjectures.Grammar.RohrmeierGrammar

/-!
# Rohrmeier's 2011 grammar of tonal harmony: phrases, functional regions, scale degrees

**In music.** Before the 2020 grammar of jazz harmony (`RohrmeierGrammar.lean`), Rohrmeier (2011)
proposed a grammar of tonal harmony in four levels. A piece is a row of phrases (*phrase level*);
a phrase grows from a tonic region, and regions of tonic, dominant and subdominant function
prepare and prolong one another (*functional level*, after Riemann's functions); each function is
written as a scale degree, and a degree may be prepared by its own dominant or by its diatonic
fifth (*scale-degree level*); a degree is written as a chord (*surface level*). A function other
than the tonic may become the tonic region of a new key: that is modulation. The 2020 grammar
drops the phrase level and the regions and works with degrees throughout (2020, p. 28).

Here the 2011 rules are a Mathlib context-free grammar on every note clock, with the same keys,
degrees and chords as the 2020 grammar.

## The rules (Rohrmeier 2011, §3–4, pp. 39–44)

* Phrase level: (1) a piece is one or more phrases, (2) a phrase is a tonic region, (3) or a piece
  is a single tonic region (p. 39).
* Functional expansion (p. 40): (4) `TR → DR t`, (5) `DR → SR d`, (6) `TR → TR DR`,
  (7) `XR → XR XR` for each region, (8) `TR → t`, (9) `DR → d`, (10) `SR → s`.
* Substitution by the Riemannian parallels (pp. 40–41): (11) `t → tp`, (12) `t → tcp`,
  (13) `s → sp`, (14) `d → dp`.
* Modulation (p. 41): (15) a function other than the tonic becomes the tonic region of the key it
  names (`ψ`); (16) a function changes mode.
* Scale-degree level (p. 42): (17) `X → D(X) X`, `D(X)` being `V/X` or `VII/X` (for a diminished
  `X`, the dominant of the chord a major third below its root: its missing fundamental), and
  (18) `X → Δ(X) X`, the diatonic fifth.
* Function to degree (pp. 42–43): (20) `t → I`, (21) `t → I IV I`, (22) `s → IV`,
  (23) `d → V | VII`, (24) `tp → VI` in major, `III` in minor, (25) `dp → VII` in minor,
  (26) `sp → II` in major, `VI` or `♭II` in minor, (27) `tcp → III` in major, `VI` in minor.
* Surface (p. 44): a degree is written as a chord on its root (as in `RohrmeierGrammar`), and
  (28) a surface chord may be repeated.

`ψ(f, k)`, the key a function names, is read off its degree as in `RohrmeierGrammar.keyOn`: major on
a major or dominant chord, minor on a minor one (p. 41, with the examples there and in note 4).
The Neapolitan `♭II` of a minor key is written as the sixth degree of the key of its subdominant
(the same chord); `VII/X` is the seventh degree of the major key of `X` (its leading-tone chord).
In a minor key the `VII` of rule (23) is likewise the leading-tone chord, the seventh degree of
the parallel major, and the `VII` of rule (25) is the `♭VII` of the natural minor: read as the same
degree, the two rules would give the dominant and its parallel the same chord.

## Results

* `grammar g k` is a `ContextFreeGrammar`, finitely many rules on a clock of `n ≠ 0` notes, with
  the piece in key `k` as start symbol; `isContextFree`.
* `Examples`: his Figures 2, 4 (both analyses) and 5 are valid derivation trees, on 12, 19 and 31
  notes. His Figures 3 and 6 derive a pivot chord twice, from two branches (p. 45), which is not
  a tree; they are left out.

## Sources

* M. Rohrmeier, "Towards a generative syntax of tonal harmony", *J. Math. Music* 5(1) (2011)
  35–53, doi:10.1080/17459737.2011.573676: rules (1)–(28), pp. 39–44; Figures 2 (p. 37), 4 (p. 45)
  and 5 (p. 46).
* M. Rohrmeier, "The syntax of jazz harmony", *Music Theory and Analysis* 7(1) (2020): the levels
  dropped, p. 28, and his Fig. 9 comparing the two kinds of tree, p. 29.
* The grammar on every note clock and the proofs are ours.
-/

@[expose] public section

namespace Rohrmeier2011

open Progression (Quality)
open ProgressionClock (iv Chord)
open RohrmeierGrammar (Key Kind degKind degRoot allQualities)

variable {n : ℕ}

/-- The functional regions: tonic, dominant, subdominant. -/
inductive Region | tr | dr | sr
  deriving DecidableEq, Repr

/-- The functional terms: tonic, subdominant, dominant and the Riemannian parallels (tonic,
tonic counter-, subdominant and dominant parallels). -/
inductive Fn | t | s | d | tp | tcp | sp | dp
  deriving DecidableEq, Repr

/-- **The symbols** of the four levels, each with its key, and a repeated surface chord. -/
inductive Sym (n : ℕ)
  | piece (k : Key n)
  | phrase (k : Key n)
  | region (R : Region) (k : Key n)
  | fn (f : Fn) (k : Key n)
  | deg (d : Fin 7) (k : Key n)
  | rep (c : Chord n)
  deriving DecidableEq

variable (g : ZMod n)

/-- The degrees of the key that write a function, rules (20) and (22)–(27). Two chords are not
degrees of the key and are added in `rhs`: the `♭II` of (26), and in minor the `VII` of (23), the
leading-tone chord: the seventh degree of a minor key is here its `♭VII`, the dominant parallel of
(25). -/
def fnDegs (minor : Bool) : Fn → List (Fin 7)
  | .t => [0] | .s => [3] | .d => if minor then [4] else [4, 6]
  | .tp => if minor then [2] else [5]
  | .dp => if minor then [6] else []
  | .sp => if minor then [5] else [1]
  | .tcp => if minor then [5] else [2]

/-- The key a function names, `ψ` of rule (15): the key of its (first) degree. -/
def psi (f : Fn) (k : Key n) : Option (Key n) :=
  match fnDegs k.minor f with
  | d :: _ => RohrmeierGrammar.keyOn g (.deg d k)
  | [] => none

/-- The dominants of a degree, `D(X)` of rule (19): `V/X` and `VII/X`, of the major key on the
root of `X`, or on its missing fundamental a major third below when `X` is diminished. -/
def dominants (d : Fin 7) (k : Key n) : List (Sym n) :=
  let r := degRoot g d k
  let base : ZMod n := match degKind k.minor d with
    | .hdim | .dim => r + iv g (-4)
    | _ => r
  [.deg 4 ⟨base, false⟩, .deg 6 ⟨base, false⟩]

/-- **The right sides** of each symbol, rules (1)–(28). -/
def rhs : Sym n → List (List (Symbol (Chord n) (Sym n)))
  | .piece k => [[.nonterminal (.phrase k)], [.nonterminal (.phrase k), .nonterminal (.piece k)],
      [.nonterminal (.region .tr k)]]
  | .phrase k => [[.nonterminal (.region .tr k)]]
  | .region .tr k => [[.nonterminal (.region .dr k), .nonterminal (.fn .t k)],
      [.nonterminal (.region .tr k), .nonterminal (.region .dr k)],
      [.nonterminal (.region .tr k), .nonterminal (.region .tr k)],
      [.nonterminal (.fn .t k)]]
  | .region .dr k => [[.nonterminal (.region .sr k), .nonterminal (.fn .d k)],
      [.nonterminal (.region .dr k), .nonterminal (.region .dr k)],
      [.nonterminal (.fn .d k)]]
  | .region .sr k => [[.nonterminal (.region .sr k), .nonterminal (.region .sr k)],
      [.nonterminal (.fn .s k)]]
  | .fn f k =>
      -- (11)–(14) the parallels
      (match f with
        | .t => [[.nonterminal (.fn .tp k)], [.nonterminal (.fn .tcp k)]]
        | .s => [[.nonterminal (.fn .sp k)]]
        | .d => [[.nonterminal (.fn .dp k)]]
        | _ => []) ++
      -- (20), (22)–(27) the degrees, and (21) `t → I IV I`
      (fnDegs k.minor f).map (fun d => [.nonterminal (.deg d k)]) ++
      (if f = .t then [[.nonterminal (.deg 0 k), .nonterminal (.deg 3 k), .nonterminal (.deg 0 k)]]
        else []) ++
      -- the `VII` of (23) in minor: the leading-tone chord, seventh degree of the parallel major
      (if f = .d ∧ k.minor then [[.nonterminal (.deg 6 ⟨k.tonic, false⟩)]] else []) ++
      -- the `♭II` of (26), the sixth degree of the minor key of the subdominant
      (if f = .sp ∧ k.minor then [[.nonterminal (.deg 5 ⟨k.tonic + iv g (-1), true⟩)]] else []) ++
      -- (15) modulation, (16) change of mode
      (if f = .t then [] else ((psi g f k).map fun k' => [.nonterminal (.region .tr k')]).toList) ++
      [[.nonterminal (.fn f ⟨k.tonic, !k.minor⟩)]]
  | .deg d k =>
      -- (17) the dominants, (18) the diatonic fifth
      (dominants g d k).map (fun Y => [.nonterminal Y, .nonterminal (.deg d k)]) ++
      [[.nonterminal (.deg (d + 4) k), .nonterminal (.deg d k)]] ++
      -- the surface chords, and (28) repeated
      (allQualities.filter ((degKind k.minor d).admits ·)).flatMap (fun q =>
        [[.terminal ⟨degRoot g d k, q⟩], [.nonterminal (.rep ⟨degRoot g d k, q⟩)]])
  | .rep c => [[.terminal c, .terminal c], [.terminal c, .nonterminal (.rep c)]]

/-! ## Finitely many rules on a finite note clock -/

instance : Fintype Region :=
  ⟨⟨{.tr, .dr, .sr}, by decide⟩, fun R => by cases R <;> decide⟩

instance : Fintype Fn :=
  ⟨⟨{.t, .s, .d, .tp, .tcp, .sp, .dp}, by decide⟩, fun f => by cases f <;> decide⟩

instance [NeZero n] : Fintype (Sym n) :=
  Fintype.ofEquiv (Key n ⊕ Key n ⊕ (Region × Key n) ⊕ (Fn × Key n) ⊕ (Fin 7 × Key n) ⊕ Chord n)
    ⟨fun | .inl k => .piece k | .inr (.inl k) => .phrase k | .inr (.inr (.inl p)) => .region p.1 p.2
         | .inr (.inr (.inr (.inl p))) => .fn p.1 p.2
         | .inr (.inr (.inr (.inr (.inl p)))) => .deg p.1 p.2
         | .inr (.inr (.inr (.inr (.inr c)))) => .rep c,
     fun | .piece k => .inl k | .phrase k => .inr (.inl k) | .region R k => .inr (.inr (.inl (R, k)))
         | .fn f k => .inr (.inr (.inr (.inl (f, k))))
         | .deg d k => .inr (.inr (.inr (.inr (.inl (d, k)))))
         | .rep c => .inr (.inr (.inr (.inr (.inr c)))),
     fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr (.inl _)) => rfl
         | .inr (.inr (.inr (.inl _))) => rfl | .inr (.inr (.inr (.inr (.inl _)))) => rfl
         | .inr (.inr (.inr (.inr (.inr _)))) => rfl,
     fun | .piece _ => rfl | .phrase _ => rfl | .region _ _ => rfl | .fn _ _ => rfl
         | .deg _ _ => rfl | .rep _ => rfl⟩

/-- **Rohrmeier's 2011 grammar** on a note clock of `n ≠ 0` notes with generator `g`, for pieces
in the key `k`. -/
noncomputable def grammar [NeZero n] (k : Key n) : ContextFreeGrammar (Chord n) :=
  GrammarTree.grammarOf (rhs g) (.piece k)

/-- The pieces of the 2011 grammar in a key form a context-free language. -/
theorem isContextFree [NeZero n] (k : Key n) : (grammar g k).language.IsContextFree :=
  ⟨grammar g k, rfl⟩

/-- A derivation tree of the 2011 grammar. -/
abbrev PTree (n : ℕ) := GrammarTree.PTree (Chord n) (Sym n)

/-- The chords of a valid tree topped by a piece in `k` are a piece of the language. -/
theorem mem_language [NeZero n] (k : Key n) (t : PTree n) (ht : t.sym = .nonterminal (.piece k))
    (hv : t.valid (rhs g)) : t.yield ∈ (grammar g k).language :=
  GrammarTree.PTree.mem_language (rhs g) _ t ht hv

/-! ## Rohrmeier's 2011 trees, on the chain of fifths (C `0`, G `1`, D `2`, F `-1`, …) -/

namespace Examples

open GrammarTree.PTree
open RohrmeierGrammar.Examples (K ch)

section
variable {n : ℕ} (g : ZMod n)

/-- A region or function written as a single node over a subtree. -/
abbrev up (X : Sym n) (t : PTree n) : PTree n := unary X t

/-- Rohrmeier (2011), Fig. 2, p. 37: `C A⁷ Dm G C` in C; the labels of the tree are ours, his
figure gives only the dependencies. -/
def fig2 : PTree n :=
  let C := K g 0 false
  up (.piece C) <| up (.phrase C) <|
    binary (.region .tr C)
      (up (.region .tr C) (up (.fn .t C) (leaf (.deg 0 C) (ch g 0 .maj))))
      (binary (.region .tr C)
        (up (.region .dr C) (up (.fn .d C)
          (binary (.deg 4 C)
            (binary (.deg 1 C) (leaf (.deg 4 (K g 2 false)) (ch g 3 .dom7))
              (leaf (.deg 1 C) (ch g 2 .min)))
            (leaf (.deg 4 C) (ch g 1 .maj)))))
        (up (.fn .t C) (leaf (.deg 0 C) (ch g 0 .maj))))

/-- Rohrmeier (2011), Fig. 4, analysis 1, p. 45: a chain of diatonic fifths in G minor,
`Cm⁷ F⁷ B♭Δ E♭Δ Amø D⁷ Gm`, all of it preparing the dominant. -/
def fig4a : PTree n :=
  let Gm := K g 1 true
  up (.piece Gm) <|
    binary (.region .tr Gm)
      (up (.region .dr Gm) (up (.fn .d Gm)
        (binary (.deg 4 Gm)
          (binary (.deg 1 Gm)
            (binary (.deg 5 Gm)
              (binary (.deg 2 Gm)
                (binary (.deg 6 Gm) (leaf (.deg 3 Gm) (ch g 0 .min7))
                  (leaf (.deg 6 Gm) (ch g (-1) .dom7)))
                (leaf (.deg 2 Gm) (ch g (-2) .maj7)))
              (leaf (.deg 5 Gm) (ch g (-3) .maj7)))
            (leaf (.deg 1 Gm) (ch g 3 .hdim)))
          (leaf (.deg 4 Gm) (ch g 2 .dom7)))))
      (up (.fn .t Gm) (leaf (.deg 0 Gm) (ch g 1 .min)))

/-- Rohrmeier (2011), Fig. 4, analysis 2, p. 45: the same chords as two cadences, the first in
B♭, the relative major (`t → tp`, then rule 15). -/
def fig4b : PTree n :=
  let Gm := K g 1 true
  let Bb := K g (-2) false
  up (.piece Gm) <|
    binary (.region .tr Gm)
      (up (.region .tr Gm) (up (.fn .t Gm) (up (.fn .tp Gm)
        (binary (.region .tr Bb)
          (binary (.region .dr Bb)
            (up (.region .sr Bb) (up (.fn .s Bb) (up (.fn .sp Bb)
              (leaf (.deg 1 Bb) (ch g 0 .min7)))))
            (up (.fn .d Bb) (leaf (.deg 4 Bb) (ch g (-1) .dom7))))
          (up (.fn .t Bb) (leaf (.deg 0 Bb) (ch g (-2) .maj7)))))))
      (binary (.region .tr Gm)
        (up (.region .dr Gm) (up (.fn .d Gm)
          (binary (.deg 4 Gm)
            (binary (.deg 1 Gm) (leaf (.deg 5 Gm) (ch g (-3) .maj7))
              (leaf (.deg 1 Gm) (ch g 3 .hdim)))
            (leaf (.deg 4 Gm) (ch g 2 .dom7)))))
        (up (.fn .t Gm) (leaf (.deg 0 Gm) (ch g 1 .min))))

/-- Rohrmeier (2011), Fig. 5, p. 46: a phrase in C, `C C⁷ F D⁷ G E⁷ Am F♯° G C`, each of `F G Am
G` prepared by its own dominant. -/
def fig5 : PTree n :=
  let C := K g 0 false
  up (.piece C) <| up (.phrase C) <|
    binary (.region .tr C)
      (up (.region .tr C) (up (.fn .t C) (leaf (.deg 0 C) (ch g 0 .maj))))
      (binary (.region .tr C)
        (binary (.region .tr C)
          (binary (.region .dr C)
            (up (.region .sr C) (up (.fn .s C)
              (binary (.deg 3 C) (leaf (.deg 4 (K g (-1) false)) (ch g 0 .dom7))
                (leaf (.deg 3 C) (ch g (-1) .maj)))))
            (up (.fn .d C)
              (binary (.deg 4 C) (leaf (.deg 4 (K g 1 false)) (ch g 2 .dom7))
                (leaf (.deg 4 C) (ch g 1 .maj)))))
          (up (.fn .t C) (up (.fn .tp C)
            (binary (.deg 5 C) (leaf (.deg 4 (K g 3 false)) (ch g 4 .dom7))
              (leaf (.deg 5 C) (ch g 3 .min))))))
        (binary (.region .tr C)
          (up (.region .dr C) (up (.fn .d C)
            (binary (.deg 4 C) (leaf (.deg 6 (K g 1 false)) (ch g 6 .dim))
              (leaf (.deg 4 C) (ch g 1 .maj)))))
          (up (.fn .t C) (leaf (.deg 0 C) (ch g 0 .maj)))))

/-- All the trees above are valid. -/
def allValid : Bool :=
  (fig2 g).valid (rhs g) && (fig4a g).valid (rhs g) && (fig4b g).valid (rhs g) &&
    (fig5 g).valid (rhs g)

end

/-- Rohrmeier's 2011 trees are derivations of the grammar on 12 notes, and, written on the chain
of fifths, on 19 and 31. -/
theorem allValid_twelve : allValid (7 : ZMod 12) = true := by decide +kernel
theorem allValid_nineteen : allValid (11 : ZMod 19) = true := by decide +kernel
theorem allValid_thirtyOne : allValid (18 : ZMod 31) = true := by decide +kernel

end Examples

end Rohrmeier2011
