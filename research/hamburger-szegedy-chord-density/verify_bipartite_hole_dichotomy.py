#!/usr/bin/env python3
"""Verify constructive asymmetric hole/chord certificates on finite fixtures."""
from collections import Counter
from fractions import Fraction
from math import ceil
from random import Random


def solve(G, nr, a, b, rho):
    nl = len(G)
    mr = {x: x for x in range(min(nl,nr)) if x in G[x]}

    def augment(x,seen):
        for y in sorted(G[x]):
            if y not in seen:
                seen.add(y)
                if y not in mr or augment(mr[y],seen):
                    mr[y] = x
                    return True
        return False

    for x in set(range(nl))-set(mr.values()):
        augment(x,set())
    matched = list(sorted((x,y) for y,x in mr.items()))
    M = len(matched)
    T = a+b+ceil(2*rho*min(a,b))
    if M < T+2*(a+b)-3:
        return ("unmatched",
                sorted(set(range(nl))-set(mr.values()))[:a],
                sorted(set(range(nr))-mr.keys())[:b])
    L,R = zip(*matched)
    arcs = [{j for j,y in enumerate(R) if j!=i and y in G[x]} for i,x in enumerate(L)]
    unseen = set(range(M))
    finished = []
    stack = []
    while len(finished) < a:
        if not stack:
            v = min(unseen)
            unseen.remove(v)
            stack.append(v)
        else:
            v = stack[-1]
            targets = unseen & arcs[v]
            if targets:
                w = max(targets)
                unseen.remove(w)
                stack.append(w)
            else:
                finished.append(stack.pop())
    if len(unseen) >= b:
        return ("dfs",[L[i] for i in finished],[R[i] for i in sorted(unseen)[:b]])
    for lo in range(b):
        for hi in range(len(stack)-a,len(stack)):
            if stack[lo] in arcs[stack[hi]]:
                P = stack[lo:hi+1]
                X,Y = [L[i] for i in P],[R[i] for i in P]
                t = len(P)
                assert t >= T
                edges = sum(len(G[x] & set(Y)) for x in X)
                if edges-2*t >= rho*2*t:
                    return "cycle",X,Y
                if a<=b:
                    for j in range(t):
                        I=(X+X)[j:j+a]
                        Z=set(Y)-set.union(*(G[x] for x in I))
                        if len(Z)>=b:
                            return "interval",I,sorted(Z)[:b]
                else:
                    for j in range(t):
                        I=(Y+Y)[j:j+b]
                        Z=[x for x in X if not (G[x] & set(I))]
                        if len(Z)>=a:
                            return "interval",Z[:a],I
                raise AssertionError("no compact hole")
    return ("ends",[L[i] for i in stack[-a:]],[R[i] for i in stack[:b]])


def test(G, nr, a, b, rho):
    kind,X,Y = solve(G,nr,a,b,rho)
    if kind=="cycle":
        assert len(set(X))==len(set(Y))==len(X)
        assert all(y in G[x] for x,y in zip(X,Y))
        assert all(y in G[x] for x,y in zip(X,Y[1:]+Y[:1]))
        assert sum(len(G[x]&set(Y)) for x in X) >= (1+rho)*2*len(X)
    else:
        assert len(set(X))==a and len(set(Y))==b
        assert all(not (G[x]&set(Y)) for x in X)
    return kind


def main():
    rng=Random(642)
    out=Counter()
    for _ in range(1200):
        a,b=rng.randrange(1,5),rng.randrange(1,5)
        rho=rng.choice([Fraction(1,2),Fraction(1),Fraction(2)])
        M=3*(a+b)+ceil(2*rho*min(a,b))-3
        nl,nr=M+a-1,M+b-1
        p=rng.choice([0.04,0.15,0.5,0.8])
        G=[{y for y in range(nr) if rng.random()<p} for _ in range(nl)]
        out[test(G,nr,a,b,rho)]+=1
        G=[{x,(x+1)%M} for x in range(M)]
        G[M-a-1].add(0)
        out[test(G,M,a,b,rho)]+=1
    assert set(out)=={"cycle","interval","unmatched","dfs","ends"}
    print(f"Checked {sum(out.values()):,} certificates: {dict(sorted(out.items()))}")


if __name__=="__main__":
    main()
