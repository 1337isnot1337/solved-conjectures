from palette import G,S,c,w,rep,E,Z,ff,hcode,ind,D
import json,sys,itertools
from fractions import Fraction as F
from pathlib import Path
import numpy as np
a=json.load(open(sys.argv[1]))
assert (len(G),D)==(622995,307)
def sm(x,idx=ind):
    # separate Python-integer accumulation after bounded, exact index operations
    result=np.zeros(D,dtype=object)
    np.add.at(result,c[idx],np.asarray(x).astype(object))
    return result
b=F(1,25)
H=0
J=0
Z2=0
for i,j in itertools.combinations(range(3),2):
    def event(t):
        return 2*((Z(t)==i)&(Z(t+1)==j))
    # use just i followed by j and multiply by 2? Ordered i,j pair has 
    # expectation a_i a_j, e_ij, so use coefficient one.
    A=event(0)//2
    X=A*E(0,1)
    Y=event(2)//2*E(2,3)
    H+=sm(X)-b*w.astype(object)
    J+=sm(X*Y)-b*sm(X+Y)+b**2*w.astype(object)
    Z2+=sm(A*Y)-b*sm(A)
def signed(t):
    return E(0,t)*(2*(((Z(t)-Z(0))%3)==1)-1)
V=sm(signed(1)*signed(2))
Q=sm(signed(1)*signed(2)*signed(3)*signed(4))
def timesp(x):return sm(x*E(4,5))
second=-timesp(signed(1)*signed(2)*(Z(0)==Z(3)))
for i,j in itertools.combinations(range(3),2):
    A=((Z(0)==i)&(Z(1)==j)).astype(int)
    X=A*E(0,1)
    Y=((Z(2)==i)&(Z(3)==j))*E(2,3)
    second+=timesp(A*Y)-b*timesp(A)+2*(timesp(X*Y)-b*timesp(X+Y)+b**2*timesp(1))
total=second*a['second']
for i,k,m in a['fourth']:
    y,s=F(i,10),F(k,50)
    t=2*s*(1+y+y*y)/(3*(1+y))
    total+=m*((1+y**3)*H+2*(1-y**3)*J/(t*t)-F(3,2)/s*V+F(1,2)/s**3*Q)
def codes(r,key,k):
    ids=np.where(hcode(r)==key)[0]
    return ids,ff(r,range(r,r+k),ids),ff(r,range(r+k,r+2*k),ids)
for key,P,U,m in a['cuts']:
    t,l,r=codes(4,key,1)
    z=np.full(48,-1)
    z[P]=1
    z[U]=0
    h=(z[l]!=0)|(z[r]!=0)
    total+=F(m,25)*sm(h*(E(4,5)[t]*25*(1+z[l]*z[r])-4),t)
print('moments and cuts done',flush=True)
for tag,r,key,T,vecs in a['squares']:
    k=3-r//2 if tag=='1' else 2-r//2
    t,l,u=codes(r,key,k)
    if tag=='1':fac=50
    elif tag=='density':fac=16-50*E(4,5)[t]
    elif tag=='max':fac=25-50*E(0,5)[t]
    elif tag=='min':fac=50*E(0,5)[t]-8
    elif tag=='class':fac=25-50*(Z(5)[t]==0)
    else:
        i,j=sorted(set(range(3))-{int(tag[-1])})
        fac=100*E(4,5)[t]*(Z(4)[t]==i)*(Z(5)[t]==j)-4
    # Contract one integer vector at a time. All larger products use object.
    for row in vecs:
        f=np.zeros(max(T)+1,dtype=np.int64)
        f[T]=row
        assert max(map(abs,row))**2<2**63
        total+=F(1,50)*sm((f[l]*f[u]).astype(object)*fac,t)
res=sorted((a/F(int(b))) for a,b in zip(total,w))
Path('cross-values').write_text(''.join(str(x)+'\n' for x in res))
print(len(res),max(res))
assert max(res)<0
