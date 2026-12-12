from conflict import *
def data(n,m,rate,d=0,x=0,a=None,b=None):
 if a is None:a=m
 if b is None:b=m
 root=prep(n,a,b)
 h=(n-6+3*(n//2-2))*m-(n//2-3)*comb(n,2)
 if not x:x=10*d+max((h+9)//10,(h-9*d+1)//2)
 file=root/f'thin{m}_{rate}_{d}_{x}'
 if not file.exists():file.write_text(call([base/'thin',n,m,m,d,d,x,x,rate],root))
 tab={}
 for row in file.read_text().splitlines():
  q,v,l,h=map(int,row.split()); ls=tab.setdefault(q,[])
  while len(ls)<v:ls.append((1,0))
  ls.append((l//10000,(h+9999)//10000))
 return tab
def lower(n,m,e,rate,tab,verbose=False):
 w=comb(n,2);t=n//3;u=3*t
 def env(q):
  return cm.table_envelope(tab[q],min(i for i,row in enumerate(tab[q])if row[0]<=row[1]),len(tab[q])-1)
 full=F(tab[0][m][0],10**8)
 first,loads,p1,p2=metrics(n,e)
 order=min(m*(m-1),m*(m+8)-F(9*m*m,n))
 D=F(0)
 for j,mass,pair in loads:
  q=u-3*j
  if not q:raise ArithmeticError()
  ins=out=F(0)
  for (_,r,i),row in first.items():
   cnt=w if i and r else 3*m-w if i or r else (n-6)*m+w
   ins+=cnt*row.get((j,1),0)*p1
   out+=cnt*row.get((j,0),0)*p1
  bound=env(q)
  mean=out*comb(q-1,2)/mass
  C=mass*bound.upper_mean(mean)
  hit=ins/j
  if ins:
   z=order*pair
   y=z//ins
   hit=max(hit,((2*y+2)*ins-z)/((y+1)*(y+2)))
  C-=bound.bottom*hit
  if j==2:C*=F(100-rate,100)
  D+=C
  if verbose:print('j',j,'raw',float(mass),'hit',float(ins/mass),float(hit/mass),'p',float(bound.bottom),float(bound.upper_mean(mean)),'cost',float(C))

 return float(full),float(D)

def bcost(n,m,E,rate,tab,verbose=False):
 w=comb(n,2);t=n//3
 @cache
 def env(k):
  if k<=0:return 1.
  return max(r for _,r in tab[3*k])/1e8
 mat,keys,types=tensor(n,E)
 mat=mat*np.array([env(l)*env(r-l)*env(j-l)*env(t-j-r+l)*(1-rate/100 if (e==0 and j==2)else 1)for e,j,r,l in keys])
 sq=np.array([ty[0]==2 for ty in types])
 def mx(arr):
  h=max(arr[sq]);k=max(arr[~sq])
  f=(w-m+((w-m)//2 if h>k else max(0,w-2*m)))/w
  return h*f+k*(1-f)
 for s in [E]:
  Fsum=np.zeros(len(types));U=np.zeros(len(types));C=0
  for q,h in covered_masses(n)[0]:
   j=t-q//3
   if t-j<=s:continue
   vals=[]
   for d in range(1,j+1):
    sigma=float(h)*prod(min(1.,3/(3*i-2)) for i in range(j-1,j-d,-1))*env(t-j)*(1-rate/100 if j==2 else 1)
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

  return C+mx(Fsum)+2*allcost,C,mx(Fsum),allcost
if __name__=='__main__':
 n=int(sys.argv[1])
 for m in map(int,sys.argv[2:]):
  for rate in (35,55,25,45,65,75,85):
   tab=data(n,m,rate)
   for E in (2,3):
    P,D=lower(n,m,E,rate,tab,verbose=False)
    B,S,Y,A=bcost(n,m,E,rate,tab)
    print(n,m,rate,E,'P',round(P,5),'D',round(D,5),'budget',round(2*P-D,5),'B',round(B,5),[round(float(i),5)for i in (S,Y,A)],'net',round(2*P-D-B,6),flush=True)

