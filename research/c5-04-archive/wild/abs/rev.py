from dtest import *
@cache
def atoms(n,e,j,r,h,mate,last):
 p=(n+1)//2;t=n//3
 a=3*j+e;b=3*r+1;alpha=a%2;beta=b%2
 s=(a+alpha)//2;k=b//2
 cap=(p-2*s+h-int(alpha+mate==0),2*(s-h)-int(alpha+mate==1),h-int(alpha+mate==2))
 out,cross,inn=cap;special=last+alpha
 ans=Counter()
 for u in range(min(inn,k)+1):
  for v in range(max(0,k-u-out),min(cross,k-u)+1):
   w=k-u-v
   I=2*u+v+beta*mate
   if I%3!=e:continue
   l=I//3
   if (e==0 and l==0) or (e and l>=min(j,r)) or j+r-l>t or v==0:continue
   count=comb(inn,u)*comb(cross,v)*comb(out,w)
   sub=count*(w,v,u)[special]//cap[special]
   for other,cnt in enumerate((count-sub,sub)):
    if not cnt:continue
    choices=(I-beta*mate-alpha*other if e else b-I-beta*(1-mate)-(1-alpha)*other)
    if v==1 and (l if e else r-l) and not(other and special==1 and alpha==e):choices-=1
    assert choices>=0
    mass=cnt*pp(l)*pp(j-l)*pp(r-l)*pp(t-j-r+l)
    ans[l,0]+=choices*mass
    ans[l,1]+=min(3,choices)*mass
 return ans
@cache
def rtensor(n,E):
 t=n//3;p=(n+1)//2
 keys=[(e,j,r,l,d)for e in range(2) for r in range(2,E+1) for j in(range(2,E+1)if e else range(2,t-1)) for l in range(1-e,min(j,r)+1-e) for d in ([0] if e else [0,1])]
 types=list(rooted(p))
 aa=sorted(set((2*s-first,h,mate,last)for ty in types for (s,h,first,mate,last)in supports(ty) if 2*s-first>=6 and (2*s-first)%3 in (0,1)))
 ar=np.array([[supports(ty)[((a+1)//2,h,a%2,mate,last)] for a,h,mate,last in aa] for ty in types],float)
 br=np.array([[float(F((n-1)*atoms(n,e,j,r,h,mate,last)[l,d],pp(t))) if 3*j+e==a else 0 for e,j,r,l,d in keys]for a,h,mate,last in aa])
 return ar@br,keys,types
class Count:
 def __init__(self,n,m,E):
  t=n//3
  self.n=n;self.t=t;self.m=m;self.w=comb(n,2);self.E=E
  tab=data(n,m,0)
  @cache
  def env(k):
   if k<=0:return 1.
   return max(r for _,r in tab[3*k])/1e8
  self.env=env
  mat,keys,types=rtensor(n,E)
  self.row={key:x for key,x in zip(keys,mat.T)}
  self.sq=np.array([ty[0]==2 for ty in types])
  self.zero=np.zeros(len(types))
  self.psi={t-q//3:float(h) for q,h in covered_masses(n)[0]}
 def mx(self,arr):
  h=max(arr[self.sq]);k=max(arr[~self.sq]);w=self.w;m=self.m
  f=(w-m+((w-m)//2 if h>k else max(0,w-2*m)))/w
  return float(h*f+k*(1-f))
 def bound(self,j,r,l,e=0,d=0):
  a=self.row[e,j,r,l,d]
  return a*self.env(l)*self.env(r-l)*self.env(j-l)*self.env(self.t-j-r+l)
 def pair(self):
  U=self.zero
  for i in range(2,self.E+1):
   for r in range(2,self.E+1):
    for l in range(min(i,r)):
     U=U+self.bound(i,r,l,e=1)/2
  return U
 def single(self,j,k):
  return self.psi[j]*marked(j-1,k-1)*self.env(self.t-j)
def marked(i,k):
 if k<0 or k>i:raise ArithmeticError()
 return prod(min(1.,3/(3*h-2))for h in range(i,i-k,-1))
def ya(n,rest,r):
 # unmarked triple U, x fixed. Z forbids root-closure of U.
 q=3*rest
 if rest<r-1:return 0
 if r==2:
  return min(1,(3+3*((q-1)//2))*pp(rest-1)/pp(rest))
 if r==3:
  return min(1,((n-4-6)*((q-4)//2)+6*comb((q-2)//2,2))*pp(rest-2)*pp(2)/pp(rest))
 raise ArithmeticError()
def singleY(C,j,r,l):
 q=j-l
 if not q:return C.mx(C.bound(j,r,l))
 # all q remaining triples singleton marked
 cost=min(C.mx(C.bound(j,r,l,d=1))*marked(q-1,q-1),C.mx(C.bound(j,r,l))*marked(q,q))
 if l==1:
  cost=min(cost,j*C.psi[j]*marked(j-1,j-2)*ya(C.n,C.t-j,r)*C.env(C.t-j-r+1))
 return cost
def simple(C,verbose=False):
 E=C.E;t=C.t
 tot=0
 for j in range(2,t-E):
  yy=[(r,l,singleY(C,j,r,l))for r in range(2,E+1)for l in range(1,min(j,r)+1)]
  net,d=min((C.single(j,d)+sum(v*(1-comb(j-l,d)/comb(j,d))for r,l,v in yy),d)for d in range(1,j+1))
  if verbose:print(j,round(net,6),d,round(C.single(j,d),6),[round(v,6)for r,l,v in yy])
  tot+=net
 p=C.mx(C.pair())
 print(C.m,E,'B',round(tot+p,6),'0-1',round(tot,6),'pair',round(p,6),'cap1',round(ya(C.n,12,2),6),round(ya(C.n,12,3),6))
if __name__=='__main__':
 for m in (630,780,903,450):
  for e in (2,3):
   C=Count(43,m,e)
   simple(C,verbose=m==630 and e==3)

