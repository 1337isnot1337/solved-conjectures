from mark import *
sys.path.append(str(Fdir.parent))
from cut_transfer import rooted
from joint_transfers import supports
supports=cache(supports)
from collections import Counter
@cache
def atom(n,e,j,r,h,mate,last):
 p=(n+1)//2;t=n//3
 a=3*j+e;b=3*r+1;alpha=a%2;beta=b%2
 s=(b+beta)//2;k=a//2
 cap=(p-2*s+h-int(beta+mate==0),2*(s-h)-int(beta+mate==1),h-int(beta+mate==2))
 out,cross,inn=cap;special=last+beta
 ans=Counter()
 for u in range(min(inn,k)+1):
  for v in range(max(0,k-u-out),min(cross,k-u)+1):
   w=k-u-v
   I=2*u+v+alpha*mate
   if I%3!=e:continue
   l=I//3
   if (e==0 and l==0) or j+r-l>t:continue
   count=comb(inn,u)*comb(cross,v)*comb(out,w)
   sub=count*(w,v,u)[special]//cap[special]
   labels=(count*(I-alpha*mate)-beta*sub if e else count*(b-I-mate*(1-alpha))-beta*(count-sub))
   assert labels>=0
   ans[l]+=labels*pp(l)*pp(j-l)*pp(r-l)*pp(t-j-r+l)
 return ans
@cache
def tensor(n,E):
 t=n//3;p=(n+1)//2
 keys=[(e,j,r,l) for e in range(2) for r in range(2,E+1) for j in(range(2,E+1)if e else range(2,t-1)) for l in range(1-e,min(j,r)+1)]
 types=list(rooted(p))
 aa=sorted(set((r,h,mate,last)for ty in types for (s,h,first,mate,last)in supports(ty) for r in range(2,E+1) if 2*s-first==3*r+1))
 ar=np.array([[supports(ty)[((3*r+2)//2,h,(3*r+1)%2,mate,last)] for r,h,mate,last in aa] for ty in types],float)
 br=np.array([[float(F((n-1)*atom(n,e,j,r,h,mate,last)[l],pp(t))) if r==r0 else 0 for e,j,r,l in keys]for r0,h,mate,last in aa])
 return ar@br,keys,types
def blocks(n,m,E,a=None,b=None,verbose=False):
 if a is None:a=m
 if b is None:b=m
 root=prep(n,a,b)
 w=comb(n,2);t=n//3;u=3*t
 @cache
 def env(k):
  if k<=0:return 1.
  q=3*k
  tab=[tuple(map(int,s.split()[1:]))for s in (root/f'root-{q}.txt').read_text().splitlines()]
  return float(cm.table_envelope(tab,*cm.distinct_interval(n,1,n,w,m,q)).top)
 mat,keys,types=tensor(n,E)
 mat=mat*np.array([env(l)*env(r-l)*env(j-l)*env(t-j-r+l)for e,j,r,l in keys])
 sq=np.array([ty[0]==2 for ty in types])
 def mx(arr):
  h=max(arr[sq]);k=max(arr[~sq])
  f=(w-m+((w-m)//2 if h>k else max(0,w-2*m)))/w
  return h*f+k*(1-f)
 for s in range(2,E+1):
  Fsum=np.zeros(len(types));U=np.zeros(len(types));C=0
  for q,h in covered_masses(n)[0]:
   j=t-q//3
   if t-j<=s:continue
   vals=[]
   for d in range(1,j+1):
    sigma=float(h)*prod(min(1.,3/(3*i-2)) for i in range(j-1,j-d,-1))*env(t-j)
    weights=[(1-comb(j-l,d)/comb(j,d)) if not e and i==j and r<=s else 0 for e,i,r,l in keys]
    vec=mat@weights
    vals.append((mx(vec)+sigma,d,sigma,vec))
   v,d,sigma,vec=min(vals,key=lambda row:row[0])
   if verbose and s==3:print(j,'d',d,'cost',round(v,6),'S',round(sigma,6),'Y',round(mx(vec),6),'splits',[round(mx(mat@[int(e==0 and i==j and r<=s and l==l0)for e,i,r,l in keys]),6)for l0 in range(1,min(j,s)+1)])
   C+=sigma;Fsum+=vec
  U=mat@[0.5 if e and max(i,r)<=s else 0. for e,i,r,l in keys]
  def heavy(k):
   L=t-k*s
   if L<=0:return 1.
   return min(comb(t,b)/comb(L,b)*prod(3/(3*i-2) for i in range(t,t-b,-1))for b in range(1,L+1))
  allcost,k=min((heavy(k)+mx(U)/comb(k+1,2),k)for k in range(1,6))
  print('conflict',n,m,s,'total',round(C+mx(Fsum)+2*allcost,6),'S',round(C,6),'Y',round(mx(Fsum),6),'A',round(allcost,6),'k',k,'Ut',round(mx(U),6),flush=True)
if __name__=='__main__':
 for m in map(int,sys.argv[2:]):blocks(int(sys.argv[1]),m,5,verbose=m==903)

