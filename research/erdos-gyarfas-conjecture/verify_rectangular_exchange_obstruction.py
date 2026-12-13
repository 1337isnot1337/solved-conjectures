#!/usr/bin/env python3
"""Replay the elementary rectangle exchange certificate."""
from itertools import product

paths = {
    6: "r00 L0 r01 l01 R1 l11 r11".split(),
    8: "r00 L0 r02 l02 R2 l12 r12 L1 r11".split(),
    10: "r00 l00 R0 l20 r20 L2 r21 l21 R1 l11 r11".split(),
    12: "r00 L0 r02 l02 R2 l22 r22 L2 r21 l21 R1 l11 r11".split(),
    14: "r00 L0 r01 l01 R1 l21 r21 L2 r20 l20 R0 l10 r10 L1 r11".split(),
    16: "r00 l00 R0 l10 r10 L1 r12 l12 R2 l02 r02 L0 r01 l01 R1 l11 r11".split(),
    18: "r00 L0 r02 l02 R2 l12 r12 L1 r10 l10 R0 l20 r20 L2 r21 l21 R1 l11 r11".split(),
}
E = set()
def edge(x,y):
    return frozenset((x,y))
for i,j in product(range(3),repeat=2):
    arm=[f"L{i}",f"r{i}{j}",f"l{i}{j}",f"R{j}"]
    E.update(edge(u,v) for u,v in zip(arm,arm[1:]))
def valid(path):
    return len(set(path))==len(path) and all(edge(u,v) in E for u,v in zip(path,path[1:]))
for k,p in paths.items():
    assert valid(p) and len(p)-1==k and p[0]=="r00" and p[-1]=="r11"
P="r00 l00 R0 l10 r10".split()
Q="r01 l01 R1 l11 r11".split()
assert valid(P) and valid(Q) and not (set(P)&set(Q))
dyad={4,8,16,32,64,128}
allowed=[r for r in range(1,24) if not any(2*r+k in dyad for k in paths)]
assert [r for r in allowed if r<14]==[6]
assert 2*(6+6)+len(P)+len(Q)-2==32
checked=0
for r,s,d,z in product(allowed,allowed,(0,1),(0,1)):
    if r==s==6:
        continue
    e=(d==0)+(z==0)
    assert r+s+2+(r-1-d)%2+(s-1-z)%2>=22+e
    checked+=1
print(f"{len(paths)} diagonal core paths and two disjoint column paths verified; {checked} parity cases passed.")
