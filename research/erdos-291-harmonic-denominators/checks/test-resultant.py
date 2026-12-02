from math import prod, isqrt, lcm
from fractions import Fraction

def derivative(a,b):
    coeff=[1]
    for i in range(a,b+1):
        values=[0]*(1+len(coeff))
        for j,c in enumerate(coeff):
            values[j]+=c*i
            values[j+1]+=c
        coeff=values
    return [i*c for i,c in enumerate(coeff) if i]

def det(matrix):
    rows=[row[:] for row in matrix]; order=len(rows); scale=1; sign=1
    for j in range(order-1):
        if rows[j][j]==0:
            k=next((i for i in range(j+1,order) if rows[i][j]),None)
            if k is None: return 0
            rows[j],rows[k]=rows[k],rows[j];sign=-sign
        pivot=rows[j][j]
        for i in range(j+1,order):
            for k in range(j+1,order):
                num=rows[i][k]*pivot-rows[i][j]*rows[j][k]
                assert num%scale==0
                rows[i][k]=num//scale
        scale=pivot
    return sign*rows[-1][-1]

def sylvester(f,g):
    m,n=len(f)-1,len(g)-1
    return [[0]*i+f+[0]*(n-1-i) for i in range(n)]+[[0]*i+g+[0]*(m-1-i) for i in range(m)]

def evalmod(coeff,x,p):
    val=0
    for c in reversed(coeff): val=(val*x+c)%p
    return val

if __name__ == "__main__":
    primes=[p for p in range(2,1001) if all(p%q for q in range(2,isqrt(p)+1))]
    examples=0
    for h in range(2,11):
        for k in range(2,11):
            F=derivative(1,h); G=derivative(h+1,h+k)
            res=abs(det(sylvester(F,G))); assert res
            for p in primes:
                if p<=max(h,k) or res%p: continue
                r=sum(evalmod(F,d,p)==evalmod(G,d,p)==0 for d in range(p))
                assert res%p**r==0
                examples+=r
    print('81 nonzero resultants; checked shared roots with multiplicity:',examples)

    N=1000
    bad=set()
    for p in primes:
        running=0; bp=[]
        for d in range(1,p):
            running=(running+pow(d,-1,p))%p
            if not running: bp.append(d)
        power=p
        while power<=N:
            for d in bp:
                bad.update(a for a in (d*power,(d+1)*power) if a<=N)
            power*=p
    S=Fraction(0);L=1;old=set();changes=0
    for n in range(1,N+1):
        S+=Fraction(1,n); L=lcm(L,n);q=L//S.denominator
        new={p for p in primes if q%p==0}
        if new!=old:
            assert n in bad and len(old^new)==1
            changes+=1
        old=new
    assert changes==len(bad)
    print('Exact endpoint set equals all',changes,'radical changes through',N)
