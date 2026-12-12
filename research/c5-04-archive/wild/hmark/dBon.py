from hprog import *
from hmcheck import get
from scipy.optimize import linprog
def vect(delta,rho):
 return np.array([1-3*delta+rho,3*delta-2*rho,rho-delta])
def dcalc(alpha=.57,weights=None,bon=True):
 c=Cases(2,2)
 v=np.ones(11)if weights is None else weights
 K=v@get(c,False)@v
 H=c.view(3,0);D=c.view(3,3);W=comb(39,2);N=comb(39,3);n=39;t=10
 tg={};kg={};y=np.arange(1,4)
 for p in H:
  x,_=c.blades(p)
  r=bool(x&2)
  d=any((x>>j)&3==3 for j in range(2,40,2))
  nu=y if r and d else 3-y if r or d else n-6+y
  tg[p]=W*y*nu/n/c.depth(p)
  kg[p]=tg[p]*y
 lin=np.zeros(3)+K[0]*n*np.array([1,2,3])
 for p,k in zip(H,K[1:]):lin+=n*t/N*k*c.depth(p)*(-tg[p]/np.arange(1,4) if bon else -2*alpha*tg[p]+alpha*alpha*kg[p])
 names={};rows={q:[]for q in c.entries(3,2)};diag={}
 for p in c.entries(3,3):
  x,y=c.blades(p);i=names.setdefault(min(p,c.canon(y,x)),len(names))
  for f in c.delete(p):rows[f].append((i,c.depth(p)/c.depth(f)))
  if x==y:diag[i]=kg[c.canon(x)]
 A=[];B=[]
 for p,terms in rows.items():
  v=np.zeros(len(names))
  for i,w in terms:v[i]+=w
  x,_=c.blades(p);A.append(v);B.append(3*tg[c.canon(x)])
 for i,z in diag.items():
  A.append(np.eye(len(names))[i]);B.append(z)
 A=np.array(A);B=np.array(B)
 obj=np.zeros(len(names))
 for p,k in zip(D,K[1+len(H):]):
  x,y=c.blades(p);i=names[min(p,c.canon(y,x))]
  obj[i]+=(.5 if bon else alpha*alpha)*n*t*(t-1)*k*c.depth(p)/(N*comb(36,3))
 return lin,obj,A,B
def dupper(delta,rho,alpha=.57,weights=None,bon=True):
 lin,obj,A,B=dcalc(alpha,weights,bon)
 b=vect(delta,rho)
 opt=linprog(-1e7*obj,A_eq=A,b_eq=B@b,method='highs-ds',options={'threads':1})
 if not opt.success:raise ValueError(opt.message)
 cen=lin-opt.eqlin.marginals@B/1e7
 assert abs(cen@b-(lin@b+obj@opt.x))<1e-8
 return cen@b,cen
if __name__=='__main__':
 for delta,rho in [(0,0),(.01,.012),(.1,.15),(.4,.6),(2/3,1)]:
  val,h=dupper(delta,rho)
  print('diag',delta,rho,val,h,flush=True)

