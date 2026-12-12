from fractions import Fraction as F
from math import comb
from delete import paths, D, prof
def ratio(alpha,parent,ones):
    # Evaluate density at the vertex consisting of 'ones' times one then zeros
    L=1+sum(parent)
    child=0
    for i in range(ones):
        multiplier=F(1)
        b=alpha
        for l,r in enumerate(parent):
            if l==i:
                multiplier*=(r+1)*(b+F(r+1,2))
            if l>i:
                multiplier*=F(b+1,b)
            b+=r
        child+=multiplier
    b=alpha+sum(parent[:ones])
    multiplier=2*b*(b+F(1,2))
    for r in parent[ones:]:
        multiplier*=F(b+1,b)
        b+=r
    return (child+multiplier)*D(alpha,L-1)/D(alpha,L)/(L*(alpha+F(L,2)))
def check():
    total=0
    for a in (1,2,3,9):
        for L in range(1,10):
            assert prof(a,L)==[1]+[0]*(L-1)
            j=a+L-1
            M=1+F(2*(L-1),2*j+1)
            best=0
            for parent in paths(L-1):
                values=[ratio(a,parent,i) for i in range(len(parent)+1)]
                assert all(x<y for x,y in zip(values,values[1:]))
                total+=len(values)
                best=max(best,values[-1])
            assert best==M,(j,a,L,best,M)
    print(total,"vertices")
if __name__=="__main__":
    check()
