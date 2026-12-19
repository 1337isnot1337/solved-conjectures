from fractions import Fraction as f
from math import comb
def mat(c,b=1,N=8,alpha=1):
 d=1+b+c
 def B(n,k):return comb(d*n+2*b+c-k,b)
 def C(k,l):return ((l+1)*comb(c+k-l,k+1-l) if l<=k+1 else 0)
 t=[[1]]
 for i in range(N):
    r=t[-1]
    t.append([sum(B(i,k)*C(k,l)*v for k,v in enumerate(r))for l in range(i+2)])
 def prod(U):
    P=[]
    for i in range(N):
        P.append([f(U[i+1][j]-sum(U[i][k]*P[k][j]for k in range(i) if j<len(P[k])),U[i][i]) for j in range(i+2)])
    return P
 u=[[sum(comb(k,l)*r[k]*alpha**(k-l) for k in range(l,len(r)))for l in range(len(r))]for r in t]
 return t,prod(t),u,prod(u)
if __name__=='__main__':
 for c in [1,3,6]:
    for p in mat(c)[1::2]:
        for row in p[:6]:print(' '.join(map(str,row)))
        print()
