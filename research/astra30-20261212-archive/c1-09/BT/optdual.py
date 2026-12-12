from local import *
from ratio import *
def strength(X,G):
 # 36 W, 15 m, 10 lambda
 R=list(it.combinations(C,2));L=[]
 for j,(a,b)in enumerate(R):
  for c in C:
   h=1<<a|1<<b|1<<c
   if c not in (a,b)and h not in X:continue
   r=np.zeros(61,dtype=int);r[a*6+c]=1;r[b*6+c]=1;r[36+j]=-1
   if h in X and G>>X.index(h)&1==0:r[51+X.index(h)]=1
   L.append(r)
 v=np.zeros(61,dtype=int);v[36:51]=1;v[:36]=-1;L.append(v)
 v=np.zeros(61,dtype=int);v[:36]=diag[:36];L.append(v)
 M=np.array(L);b=np.zeros(len(L));b[-1]=1;w=np.r_[np.ones(36)*1.e-6,np.zeros(15),np.ones(10)]
 res=linprog(w,A_ub=-M,b_ub=-b,method='highs-ds',options={'threads':1})
 assert res.success
 v=integral(res.x);assert np.all(M@v>=b)
 a=v[:36].reshape(6,6);u=v[36:51]
 t=int(a.trace());d=int(sum(v[51:]))
 cost={h:max([0]+[u[i]-a[x,c]-a[y,c]for i,(x,y)in enumerate(R)for c in C if ((1<<x)|(1<<y)|(1<<c))==h])for h in Q}
 assert sum(cost[h]for h in X)==d and all(cost[x]==0 for i,x in enumerate(X) if G>>i&1)
 return Fraction(t,d) if d else 1000,v[:51],(t,tuple(cost[x]for x in Q))
if __name__=='__main__':
 ctr=co.Counter();dct={}
 with open('opts.txt','w')as out:
  for X,mx,_ in check(cv()):
   z=co.Counter()
   for g in sorted(mx):
    v,w,cost=strength(X,g)
    z[v]+=1;ctr[v]+=1
    if cost not in dct:
     print(*w,file=out);dct[cost]=1
   print('=>',min(z),len(z),len(dct),flush=True)
 print('total',min(ctr),len(dct))
