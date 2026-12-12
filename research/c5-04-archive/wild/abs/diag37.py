from simple import *
def dist(n,m,E):
 t=universal(n,m,n*(n-1)//6,n*(n-1)//2)
 C=SQ(n,m,E);C.env=lambda k:max((v for _,v in t[3*k]),default=0)/1e8 if k>0 else 1.
 p,d=lower(n,m,E,0,t)
 print('budget',n,m,E,p,d,2*p-d)
 print('pair',C.mx(C.pair()))
 for j in range(2,C.t-E):
  y=[(r,l,*C.interior(j,0,r,l))for r in range(2,E+1)for l in range(1,min(j,r)+1)]
  print(j,'s',round(C.mx(C.psi1(j,.333))*C.env(C.t-j),6),'c', [round(i+C.mx(z),5)for _,_,i,z in y],flush=True)
 return C
for e in (3,2,4,5):
 try:dist(37,530,e)
 except Exception as e:print('err',repr(e))
