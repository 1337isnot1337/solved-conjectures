from simple import *
def run(n=37,m=530,e=3):
 tab=universal(n,m,n*(n-1)//6,n*(n-1)//2)
 C=SQ(n,m,e);C.env=lambda k:max((v for _,v in tab[3*k]),default=0)/1e8 if k>0 else 1
 W=C.zero
 for j in range(2,C.t-e):
  c1=C.psi1(j,.333)*C.env(C.t-j)
  cs=[l/j*C.bound(j,r,l) for r in range(2,e+1)for l in range(1,min(j,r)+1)]
  total=c1+sum(cs)
  print(j,'S',round(C.mx(c1),5),'overlap',[round(C.mx(x),5)for x in cs],'total',round(C.mx(total),5),'noncommon',round(C.mx(sum(l/j*C.bound(j,r,l)for r in range(2,e+1)for l in [1])),5))
  W=W+total
 print('raw',n,m,e,C.mx(W),C.mx(C.pair()))
 return C
if __name__=='__main__':C=run()
