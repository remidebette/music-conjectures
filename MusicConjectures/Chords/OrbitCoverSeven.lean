module

public import MusicConjectures.Chords.OrbitCover

/-!
# Cross-check: on 7 degrees, the edge count of the nerve decides the kind of triad

A cross-check, off the default build (`lake build CrossChecks`): by enumeration of the 35 triads
on 7 degrees, two triads whose nerves have the same number of edges are affinely equivalent
(`affineEquiv_of_faceCount_two_seven`). With `NerveIso.faceCount_eq` this gives the converse of
D. Flieder, *A theory of scales and orbit covers*, arXiv:2604.02373, Corollary 4.1 (p. 14), for
triads on 7 degrees, which `TriadThird.nerveIso_iff_affineEquiv_triad` proves on every number of
degrees.

Ours (no source): the statement and the check.
-/

@[expose] public section

namespace OrbitCover

open Finset

/-- On 7 degrees two triads whose nerves have the same number of edges are affinely
equivalent. With `NerveIso.faceCount_eq` this is **Flieder's Corollary 4.1 (p. 14), for triads on 7
degrees**: isomorphic nerves force affinely equivalent triads. `TriadThird.lean` proves it on every
number of degrees (`nerveIso_iff_affineEquiv_triad`). -/
theorem affineEquiv_of_faceCount_two_seven :
    ∀ A ∈ (univ : Finset (ZMod 7)).powersetCard 3, ∀ B ∈ (univ : Finset (ZMod 7)).powersetCard 3,
      faceCount A 2 = faceCount B 2 → AffineEquiv A B := by
  decide +kernel

end OrbitCover
