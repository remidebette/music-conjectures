"""Candidates for a search in (Z/8)^4 by blocks of a difference family: all translates of the blocks
2 u T', T' = {0, 1, w, w^2} the Teichmuller set of the subring GR(4, 2) and u a unit of GR(4, 4), or their
subsets of SUB elements, one per line as integers with 3 bits per digit.

Usage: python3 scripts/sidon_teichmuller_table.py 4 > T4.txt ; python3 scripts/sidon_difference_family_blocks.py SUB > cand.txt
"""
import sys
k=4; T=list(map(int,open('T4.txt').read().split()[1:])); sub=int(sys.argv[1])
dig=lambda x:[(x>>(3*i))&7 for i in range(k)]
pack=lambda d:sum((v%8)<<(3*i) for i,v in enumerate(d))
add=lambda a,b:pack([x+y for x,y in zip(dig(a),dig(b))])
mul=lambda c,a:pack([c*x for x in dig(a)])
Tm=lambda e:0 if e is None else T[e%15]
shapes=set()
for i in range(15):
    for j in [None]+list(range(15)):
        shapes.add(tuple(sorted([0]+[add(mul(2,Tm(i+5*e)),mul(4,Tm(None if j is None else i+j+5*e))) for e in range(3)])))
import itertools
out=set()
for sh in shapes:
    for y in range(4096):
        els=tuple(sorted(add(y,s) for s in sh))
        for c in itertools.combinations(els,sub): out.add(c)
for c in sorted(out): print(*c)
