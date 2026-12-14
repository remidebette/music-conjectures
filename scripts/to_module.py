"""Turn every Lean file of the three libraries into a module: `module`, `public import`, and
`@[expose] public section` after the module docstring (as Mathlib did)."""
import re, subprocess, sys
# Plain files on purpose: an exposed definition or a `rfl` there unfolds a TauCeti or Mathlib
# definition that is not exposed, which `import all` does not reach (or the root files, which
# import them). Convert one only after fixing it.
PLAIN = {
    'KnownResults.lean',
    'KnownResults/Combinatorics/Graph/LeafExchange/BroersmaLi.lean',
    'MusicConjectures.lean',
    'MusicConjectures/Paths/BackbiteCycles.lean',
    'MusicConjectures/Regions/FoldedSerre.lean',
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
