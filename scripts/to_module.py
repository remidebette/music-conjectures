"""Turn every Lean file of the three libraries into a module: `module`, `public import`, and
`@[expose] public section` after the module docstring (as Mathlib did)."""
import re, subprocess, sys
# Plain files on purpose: they unfold definitions TauCeti or PaperLib do not expose (or import
# such a file), or are not built here (TwelveHex, BackbiteHex). Convert one only after fixing it.
PLAIN = {
    'KnownResults.lean',
    'KnownResults/Combinatorics/Graph/LeafExchange/BroersmaLi.lean',
    'KnownResults/Combinatorics/Graph/Serre/TreeOfReps/Lift.lean',
    'MusicConjectures.lean',
    'MusicConjectures/Chords/FlipDistance.lean',
    'MusicConjectures/Chords/NerveBetti.lean',
    'MusicConjectures/Paths/BackbiteCycles.lean',
    'MusicConjectures/Paths/BackbiteHex.lean',
    'MusicConjectures/Paths/BackbiteHexChecks0.lean',
    'MusicConjectures/Paths/BackbiteHexChecks1.lean',
    'MusicConjectures/Paths/BackbiteHexChecks2.lean',
    'MusicConjectures/Paths/FairCayley.lean',
    'MusicConjectures/Paths/FairCayleyAverage.lean',
    'MusicConjectures/Paths/FairCayleyPaths.lean',
    'MusicConjectures/Paths/FairDihedral.lean',
    'MusicConjectures/Paths/FairDihedralMoves.lean',
    'MusicConjectures/Paths/FairDihedralPaths.lean',
    'MusicConjectures/Paths/GreedyBaseBridge.lean',
    'MusicConjectures/Regions/FoldedMatrixTree.lean',
    'MusicConjectures/Regions/FoldedSerre.lean',
    'MusicConjectures/Regions/TwelveHex.lean',
    'MusicConjectures/Regions/TwelveHexChecks0.lean',
    'MusicConjectures/Regions/TwelveHexChecks1.lean',
    'MusicConjectures/Regions/TwelveHexChecks10.lean',
    'MusicConjectures/Regions/TwelveHexChecks2.lean',
    'MusicConjectures/Regions/TwelveHexChecks3.lean',
    'MusicConjectures/Regions/TwelveHexChecks4.lean',
    'MusicConjectures/Regions/TwelveHexChecks5.lean',
    'MusicConjectures/Regions/TwelveHexChecks6.lean',
    'MusicConjectures/Regions/TwelveHexChecks7.lean',
    'MusicConjectures/Regions/TwelveHexChecks8.lean',
    'MusicConjectures/Regions/TwelveHexChecks9.lean',
    'MusicConjectures/Regions/TwelveHexData.lean',
}
files = [f for f in subprocess.check_output(['git', 'ls-files', '*.lean'], text=True).split()
         if f.split('/')[0].removesuffix('.lean') in ('MusicConjectures', 'KnownResults', 'KnownResultsPaperLib')]
done = 0
for f in files:
    if f in PLAIN:
        continue
    s = open(f, encoding='utf8').read()
    if re.search(r'^module\s*$', s, re.M):
        continue
    lines = s.split('\n')
    imp = [i for i, l in enumerate(lines) if re.match(r'^import ', l)]
    for i in imp:
        lines[i] = 'public ' + lines[i]
    # where the header (imports, then an optional /-! … -/) ends
    j = (imp[-1] + 1) if imp else 0
    k = j
    while k < len(lines) and lines[k].strip() == '':
        k += 1
    if k < len(lines) and lines[k].startswith('/-!'):
        while '-/' not in lines[k]:
            k += 1
        j = k + 1
    lines.insert(j, '\n@[expose] public section')
    # `module` goes before the imports (after a leading copyright comment, if any)
    first = imp[0] if imp else 0
    lines.insert(first, 'module\n')
    open(f, 'w', encoding='utf8', newline='\n').write('\n'.join(lines))
    done += 1
print(done, 'files')
