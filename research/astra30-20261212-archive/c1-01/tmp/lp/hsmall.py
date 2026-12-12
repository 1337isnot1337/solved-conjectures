from bins4 import *
from functools import lru_cache
from scipy.sparse import hstack
@lru_cache(None)
def template(ty=0):
 bn=[(-1,-1),(-1,0),(0,0),(0,1),(1,1)] if ty==0 else [(-1,-1),(-1,1),(1,1)]
 H=1;I=range(len(bn));A=len(bn)-1; out=[]
 for t in cwr(I,3):
  lo,hi=zip(*(bn[v]for v in t))
  if sum(lo)>1 or sum(hi)<1:continue
  for mask in product(range(2),repeat=3):
   if any(t[i]==t[i+1]and mask[i]>mask[i+1]for i in (0,1)):continue
   for v,(l,h) in enumerate(bn):
    op=[x<y for x,y in zip(lo,hi)]+[l<h]
    for xx,labels in vertices(0,1,lo,hi,mask,l,h,op):
     out.append((v,t,mask,(1-xx)/2,tuple((1-x)/2 for x in labels)))
 return out,A
@lru_cache(None)
def data(ty=0,mode=0):
 rec,A=template(ty)
 if mode==0:recs=[z for z in rec if z[0]!=0]+rec
 elif mode==1:recs=[z for z in rec if z[0]!=0]
 else:recs=rec
 n=len(recs)
 u0=np.array([j>=n-len(rec) and mode!=1 for j in range(n)],float)
 v,t,ms,x,lab=map(np.array,zip(*recs));t=t.astype(int)
 I=range(A+1);nF=ms.sum(1)
 def block(ary):
  return np.array(ary,float)
 T=sorted(set(map(tuple,t))); et=block([np.all(t==z,axis=1) for z in T])
 mv=block([v==i for i in I])
 mt=block([(t==i).sum(1)/3 for i in I])
 inc=block([((t==i)*ms).sum(1)/3 for i in I])
 cnt=block([a*(t==i).sum(1)for a,z in zip(et,T)for i in set(z)])
 seen=block([a*((t==i)*ms).sum(1)for a,z in zip(et,T)for i in set(z)])
 lbl=block([a*((t==i)*lab).sum(1)for a,z in zip(et,T)for i in set(z)])
 pair=block([mv[i]*mt[j]-mv[j]*mt[i]for i,j in combinations(I,2)])
 edge=block([mv[i]*inc[j]-mv[j]*inc[i]for i,j in combinations(I,2)])
 return recs,A,et,u0,nF,mv,mt,inc,x,cnt,seen,lbl,pair,edge
def fixed(l,m,f,ty=0,mode=0,flags='uqanzA',e=None):
 e=e or 2*(.5-u)/l;r=.5+e/2;b=u-l*(r-u)
 d=2*m-1;T=f*d/e;g=3*(m-b);L=m-g;gp=g/(T-1);dp=(d-T*e)/(2*(T-1))
 C1=1/3+2*d-L;C2=(L-np.sqrt(max(0,L*L-4*d/3)))/2 if L*L>=4*d/3 else 1.
 Cl=max(d,min(C1,C2));Cu=L-d
 recs,A,et,nu,F,V,U,w,x,cnt,obs,lab,pair,edge=data(ty,mode);B=1-nu;n=len(F)
 eq={};ub={};f0=[]
 if mode==0:eq['t']=et*(1-2*nu)
 if mode!=1:
  eq['mp']=nu*(V-U)
  eq['qv']=nu*V*(F-3*(m-g*x))
  eq['pair']=nu*pair
  eq['edge']=nu*edge
  eq['dn']=nu*(obs-m*cnt+g*lab)
  if 'u'in flags:eq['umean']=nu*et*(x-1/3)
  if 'z'in flags:
   eq['zsym']=nu*(V[0]-U[0])
 if mode!=2:
  eq['bv']=B*V*(F-3*(m-g*x))
  eq['db']=B*(obs-(.5-dp)*cnt-gp*lab)
  if 'q'in flags:eq['bmean']=B*et*(g*x-d/2-dp+gp/3)
  if 'A'in flags:ub['bmax']=B*(V[A]-.5-dp)
 if 'a'in flags:
  uu=(1/3+2*d)-U[A]-U[0]
  ub['az']=uu*V;ub['cz']=(Cl-U[0])*V;ub['czup']=(U[0]-Cu)*V
  if 'n'in flags:
   ub['au']=(U[A]-(1/3+Cu))*V
   ub['al']=(max(2*Cl,1/3+2*d-Cu)-U[A])*V
 if 'r'in flags:
  G0=max(d,m-1/3+d-Cu)
  ub['aamax']=nu*V[A]*(G0-w[A])
 return eq,ub
def lp(params,detail=False):
 eq,ub=params
 E=csr_matrix(np.vstack([np.atleast_2d(z)for z in eq.values()]));q,n=E.shape
 G=csr_matrix(np.vstack([np.atleast_2d(z)for z in ub.values()]))if ub else csr_matrix((0,n))
 r=linprog(np.zeros(n),A_eq=vstack([np.ones(n),E]),b_eq=np.r_[1.,np.zeros(q)],A_ub=G,b_ub=np.zeros(G.shape[0]),options={'threads':1,'maxiter':1500})
 if detail:print(n,q,G.shape[0],r.status,r.nit,flush=True)
 return r
test=[(1.60447,.53904,.62525),(1.89452,.53814,.9312),(1.73308,.53727,.6655),(1.59367,.5404,.59219),(1.8873,.53,.85),(1.6,.523,.9),(2.2,.53,.65),(1.8873,.53,.65),(2.4,.526,.70)]
if __name__=='__main__':
 for mode in (0,1,2):
  for ty in (0,1):
   print('test',mode,ty,[lp(fixed(*z,ty=ty,mode=mode)).status for z in test],flush=True)
