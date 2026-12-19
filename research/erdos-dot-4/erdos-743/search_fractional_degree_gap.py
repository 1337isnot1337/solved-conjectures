"""Search fixed labeled degree profile gaps; no claim about unprescribed profiles."""
from functools import reduce
from operator import and_, or_
from itertools import product
from fractions import Fraction
from test_degree_profile_packing import get_table
import numpy as np
from scipy.optimize import linprog
import sys

def propagate(opts,full):
    while True:
        P=[reduce(or_,os) for os in opts]
        R=[reduce(and_,os) for os in opts]
        avail=forced=twice=0
        for p,r in zip(P,R):
            if forced&r:return None
            forced|=r
            twice|=avail&p
            avail|=p
        if avail!=full:return None
        only=avail^twice
        new=[]
        for p,r,os in zip(P,R,opts):
            req=only&p
            ban=forced^r
            ns=tuple(a for a in os if a&ban==0 and a&req==req)
            if not ns:return None
            new.append(ns)
        if new==opts:return new
        opts=new

def integral(opts,left):
    if not opts:return not left
    return any(integral(opts[1:],left^a) for a in opts[0] if left&a==a)

def profiles(T,n,j=0,columns=None,remain=None):
    if columns is None:
        columns=((),)*n
        remain=(n-1,)*n
    ds=(remain,) if j==len(T)-1 else T[j]
    for d in ds:
        if d not in T[j] or any(a>b for a,b in zip(d,remain)):continue
        if any(columns[i]==columns[i+1] and d[i]>d[i+1] for i in range(n-1)):continue
        if j==len(T)-1:yield (d,)
        else:
            for p in profiles(T,n,j+1,tuple(c+(x,) for c,x in zip(columns,d)),
                              tuple(b-a for a,b in zip(d,remain))):
                yield (d,)+p

def fractional(opts,m):
    rows=len(opts)+m
    pairs=[(i,a) for i,os in enumerate(opts) for a in os]
    A=np.zeros((rows,len(pairs)),dtype=int)
    for j,(i,mask) in enumerate(pairs):
        A[i,j]=1
        for e in range(m):
            if mask>>e&1:A[len(opts)+e,j]=1
    lp=linprog(np.zeros(len(pairs)),A_eq=A,b_eq=np.ones(rows),bounds=(0,None),
               method='highs')
    if not lp.success:
        assert lp.status==2,lp.message
        return
    q=[Fraction(float(f)).limit_denominator(10**4) for f in lp.x]
    assert all(sum(x for x,b in zip(q,r) if b)==1 for r in A)
    return [(i,a,w) for (i,a),w in zip(pairs,q) if w]

def screen(n,limit):
    from random import Random
    rng=Random(743)
    E,ts=get_table(n)
    full=(1<<len(E))-1
    fams=list(product(*(ts[k] for k in range(n,1,-1))))
    rng.shuffle(fams)
    examined=survivors=nonintegral=0
    for fam in fams:
        T=[ts[k][sig] for k,sig in zip(range(n,1,-1),fam)]
        for p in profiles(T,n):
            examined+=1
            opts=propagate([tuple(t[d]) for t,d in zip(T,p)],full)
            if opts:
                survivors+=1
                if not integral(sorted(opts,key=len),full):
                    nonintegral+=1
                    q=fractional(opts,len(E))
                    if q is not None:
                        print('fractional gap',n,fam,p,flush=True)
                        for i,a,w in q:
                            print(i,w,tuple(e for j,e in enumerate(E) if a>>j&1),flush=True)
                        print(examined,survivors,nonintegral,flush=True)
                        return
            if examined%limit==0:
                print('Reached profile limit',n,examined,survivors,nonintegral,flush=True)
                return
    print('Exhausted',n,examined,survivors,nonintegral,flush=True)
if __name__=='__main__':screen(int(sys.argv[1]),int(sys.argv[2]))
