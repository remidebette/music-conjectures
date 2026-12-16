module

public import MusicConjectures.Grammar.GrammarCut
public import MusicConjectures.Grammar.RohrmeierContext

/-!
# Rohrmeier's 2020 grammar with costs that see the rule above and the place of each cut

The costs of `RohrmeierContext.lean`, and on top a number `pen i j k` paid each time a step over
the chords `i, …, j - 1` cuts them before the chord `k` (`GrammarCut.lean`). With `pen` read from
the strength of the beat on which each chord starts, the cheapest tree weighs harmony and rhythm
together; on the Jazz Harmony Treebank this is measured by `scripts/TreebankRhythm.lean`
(`notes/problems/harmony-syntax.md`). The grammar itself is unchanged: the rhythm ranks the trees,
it neither adds nor forbids any.

* `cheapestCut`: for any such numbers, the tree `bestCut` returns, its contexts taken out, is a
  tree of the grammar for the chords, and no tree of the grammar for them costs less.
-/

@[expose] public section

namespace RohrmeierContext

open GrammarTree RohrmeierGrammar RohrmeierExtension RohrmeierParse
open ProgressionClock (Chord)

variable {n : ℕ} (g : ZMod n)

/-- The symbols with contexts, grouped by symbol, with their common right sides. -/
def groupsCtx (e : Ext) :
    List (List (Sym n × Ctx) × List (List (Symbol (Chord n) (Sym n × Ctx)))) :=
  (syms2020 n).map fun X => (allCtx.map (X, ·), rhsCtx g e (X, .root))

theorem covers_groupsCtx [NeZero n] (e : Ext) : Covers (rhsCtx g e) (groupsCtx g e) :=
  fun ⟨X, c⟩ => ⟨_, List.mem_map.2 ⟨X, mem_syms2020 X, rfl⟩,
    List.mem_map.2 ⟨c, mem_allCtx c, rfl⟩, fun _ ho => ho⟩

/-- **The cheapest reading under costs that see the rule above and the cuts, certified.** -/
theorem cheapestCut [NeZero n] (e : Ext) (pen : ℕ → ℕ → ℕ → ℕ)
    (cc : Ctx → Sym n → List (GSym n) → ℕ) (k : Key n) (w : List (Chord n)) {c : ℕ}
    {t : GrammarTree.PTree (Chord n) (Sym n × Ctx)}
    (h : bestCut pen (rhsCtx g e) (indexCtx g e) (groupsCtx g e) (costC cc)
      (.deg 0 k, .root) w = some (c, t)) :
    (t.erase.valid (rhsExt g e) = true ∧ t.erase.sym = .nonterminal (.deg 0 k) ∧
        t.erase.yield = w ∧
        t.erase.ccost (childCtx g) cc .root + t.erase.cutCost pen 0 = c) ∧
      ∀ u : PTree n, u.valid (rhsExt g e) = true → u.sym = .nonterminal (.deg 0 k) →
        u.yield = w → t.erase.ccost (childCtx g) cc .root + t.erase.cutCost pen 0 ≤
          u.ccost (childCtx g) cc .root + u.cutCost pen 0 := by
  obtain ⟨⟨hs, hy, hv, hc⟩, hmin⟩ := bestCut_optimal (covers_groupsCtx g e) h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := GrammarTree.PTree.ccost_add_erase_le (childCtx g)
    (rhsExt g e) cc (GrammarTree.PTree.cutCost pen 0) hv hs (fun u hu hus huy => by
      rw [GrammarTree.PTree.cutCost_erase, GrammarTree.PTree.cutCost_erase]
      exact hmin u hu hus (huy.trans hy))
  rw [hy] at h3 h5
  refine ⟨⟨h1, h2, h3, ?_⟩, h5⟩
  rw [h4, GrammarTree.PTree.cutCost_erase, hc]

end RohrmeierContext
