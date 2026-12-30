"""Twists for the three-orbit Sidon sets of (Z/8)^k (MusicConjectures/Chords/SidonThreeOrbitsTwist.lean).

In Witt coordinates over F = GF(2^k), the set {(t,0,0)} u {(t,0,g t^4)} u {(0,t,0)}, t != 0, is a
Sidon set in the sense of Babai and Sos when g has absolute trace 1 and x^3 + x + g has no root
in F. This lists the number of such g for k = 2..12 and, for k <= 6, checks the set itself by
comparing all sums of two elements (and that every other g fails on a sample).

Usage: python3 scripts/sidon_three_orbits_twist.py
Notes: notes/problems/green31-above-cube-root.md, "The other direction".
"""
import sys
prim={2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011,7:0b10000011,8:0b100011101,9:0b1000010001,10:0b10000001001,11:0b100000000101,12:0b1000001010011}
def mk(k):
    q=1<<k; P=prim[k]
    def mul(a,b):
        r=0
        while b:
            if b&1: r^=a
            a<<=1
            if a&q: a^=P
            b>>=1
        return r
    return q,mul
def tr(x,k,mul):
    s=0;y=x
    for i in range(k): s^=y; y=mul(y,y)
    return s
def good(k):
    q,mul=mk(k)
    img=set(mul(mul(x,x),x)^x for x in range(q))
    return q,mul,[g for g in range(1,q) if tr(g,k,mul)==1 and g not in img]
def brute(k,g):
    q,mul=mk(k)
    p4=lambda t: mul(mul(t,t),mul(t,t))
    S=[(t,0,0) for t in range(1,q)]+[(t,0,mul(g,p4(t))) for t in range(1,q)]+[(0,s,0) for s in range(1,q)]
    def add(a,b):
        s0=a[0]^b[0]; ab=mul(a[0],b[0])
        return (s0, a[1]^b[1]^ab, a[2]^b[2]^mul(a[1],b[1])^mul(ab,a[1]^b[1])^mul(ab,mul(s0,s0)))
    seen={}; dbl=set(add(a,a) for a in S)
    for i in range(len(S)):
        for j in range(i+1,len(S)):
            s=add(S[i],S[j])
            if s in seen or s in dbl: return False
            seen[s]=1
    return True
for k in range(2,13):
    q,mul,G=good(k)
    line=f"k={k} q={q} good gammas {len(G)}"
    if k<=6 and G:
        line+=f" brute(first)={brute(k,G[0])} brute(all)={all(brute(k,g) for g in G) if k<=5 else '-'}"
        bad=[g for g in range(1,q) if g not in G][:6]
        line+=f" brute(bad sample)={[brute(k,g) for g in bad]}"
    print(line)
