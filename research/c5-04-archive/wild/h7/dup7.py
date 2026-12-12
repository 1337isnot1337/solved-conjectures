from cov7 import *
from itertools import product
@cache
def conditional(n,q,f,h=0):
 # B has q points; f closures (q=3 rooted, q=4 unrooted), h root labels inside B (q=4)
 t=(n-7)//3
 L=n//2
 if q==3:
  counts={(1,1):f,(1,0):3-f,(0,1):3-f,(0,0):n-6+f}
 else:
  counts={(2,0):f,(1,1):h,(1,0):6-2*f-h,(0,1):4-h,(0,0):n-10+f+h}
 def closed(j,b):
  u=b+3*j;beta=u%2;edges=u//2
  res=0
  for (r,a),cnt in counts.items():
   c=q-2*r-a;out=L-r-c
   for i in range(r+1):
    for z in range(c+1):
     k=2*i+z+a*beta
     if k>b or b-k>7-q or not (0<=edges-i-z<=out):continue
     wt=comb(q,k)*comb(7-q,b-k)/comb(7,b)
     v=comb(r,i)*comb(c,z)*comb(out,edges-i-z)
     res+=wt*cnt*v/(comb(q,k)*comb(n-q,u-k))
  return res*comb(t,j)
 return np.array([closed(j,b)for b in (3,0)for j in range(int(b==0),t+1)])
def costs(n,v,c3=0,c4=1,sharp=1,debug=False):
 L=n//2;t=(n-7)//3
 # z=a+w*N+sum beta C
 a=v[0];w=1-a;x=np.r_[np.full(t+1,w),v[1:]]
 slopes={}
 for q in (3,4):
  for z in [2,3]:
   for h in range(0,1 if q==3 else 7-2*z):
    v0=conditional(n,q,z,h)
    wt=w*(c3 if q==3 else c4)
    b=a+v0@x
    p=(2/3)*w*(c3*v0[0]+c4*v0[t])
    if sharp:p-=wt*((2/3)*z-(z-1))/35
    r=wt*(z-1)*(-2*b+p)
    if debug:print('q',q,z,h,round(b,5),round(p,5),round(r,5),'raw',round(v0[:t+1].sum(),5))
    slopes[q,z,h]=r/comb(n,q)
 k4=max(v/comb(z,2)for (q,z,h),v in slopes.items()if q==4)
 k3=(slopes[3,2,0],slopes[3,3,0])
 return k3,k4
def fixed(n,v,c3,c4,show=False):
 types,U,M=cov(n);t=(n-7)//3
 a=v[0];w=1-a;x=np.r_[np.full(t+1,w),v[1:]]
 root=np.array([T[0]==2 for T in types]);K=np.array([T[1:].count(2)for T in types])
 st,sk=costs(n,v,c3,c4,debug=show)
 raw=(a+U@x)**2+x@(M@x).T
 return raw+sk*K*comb(n,2),st,root,raw
def best(n,v,m,c3=0,c4=1,show=False):
 W=comb(n,2)
 cost,(u,vv),root,raw=fixed(n,v,c3,c4,show)
 best=max(cost[~root]);alt=max(cost[root])
 if show:
  ty=cov(n)[0]
  print("worst",best,ty[np.argmax(cost+np.where(root,-10.,0))],alt,ty[np.argmax(cost+np.where(root,0.,-10.))])
  for i in (0,ty.index(((n+1)//2,)),next((j for j,T in enumerate(ty)if T[0]==3 and max(T)<=3),0)):
   print('test',ty[i],raw[i],cost[i])
 def price(z):
  p=(W-m+z)/W
  return best*(1-p)+alt*p+u*(W-m-2*z)+vv*z
 return max(price(max(0,W-2*m)),price((W-m)//2))
def v0(n,typ=None):
 types,mu,M=cov(n)
 t=(n-7)//3
 v=np.zeros(len(mu));v[:t+1]=1
 A=np.vstack((v,np.eye(len(v))[t+1:]))
 B=M[types.index(typ or ((n+1)//2,))]
 m=A@mu
 # offset plus N =1, minimize centered quadratic
 R=np.zeros((len(m)+1,len(m)+1))
 R[0,0]=1;R[0,1:]=R[1:,0]=m;R[1:,1:]=A@B@A.T+np.outer(m,m)
 Y=np.r_[1.,1.,np.zeros(t)]
 D=np.linalg.solve(R,Y)
 return np.delete(D/(Y@D),1)
def test(n):
 w=v0(n)
 for m in (666,600,530,450,333):
  print('result',n,m,[round(float(best(n,w,m,c3,c4,m==666 and (c3,c4)==(0,1))),7)for c3,c4 in [(0,0),(0,1),(.33,1),(.6,1),(1,1)]])
if __name__=='__main__':test(37)

