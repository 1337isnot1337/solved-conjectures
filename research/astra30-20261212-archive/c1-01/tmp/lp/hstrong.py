from parHF import *
from smallray import dual
def active(z,ty=1,flags='qdpncba',cap=1,omit=(),relax=(),tight=True,case0=False):
 l,m,f=z;pars=par0(*z)
 r,m,L,k,T,cl,cu=pars;d=2*m-1
 eq,ub=hs3(*z,ty=ty,flags=flags,cap=cap,omit=omit)
 c,A,et,F,V,U,w,x,cnt,obs,lab,pair,edge=data3(ty,2 if T>k+1e-9 and cl>(2/3-m)/2 else int(T>k+1.e-9))
 g=np.choose(c,[0.,k,T])
 if tight:
  tab=table(z);bot=tab.min(0);high=tab.max(0);cl=bot[0];cu=high[0];alo=bot[1]
 else:alo=1/3+d
 ub['minAlpha']=V*(alo-U[A])
 ub['maxAlpha']=V*(U[A]-1/3-cu)
 ub['minC']=V*(cl-U[0]);ub['maxC']=V*(U[0]-cu)
 if case0:
  # Every member of the maximum class that sees another is cheap
  ub['allmaxlow']=(alo-g*(V[A]*(c<2)))
  ub['zA']=(alo*w[0]-0.)*0 + (alo-L)*V[0]-U[A]*V[0]
  ub['mulA']=et*(alo-g*V[A])
  ub['mulZ']=et*(cl-g*V[0])
  ub['maxlow']=V[A]*(U[A]-w[A]-(1/3+d)/2) if False else V[A]*(w[A]-U[A]+m-1/3)
 for name in relax:
  if name in eq:
   ub[name]=eq.pop(name)*(-1 if name in ('dp','color') else 1)
 return eq,ub
if __name__=='__main__':
 ls=np.loadtxt('fscanout');rng=np.random.default_rng(214)
 chosen=[*ls[rng.choice(len(ls),110,replace=False),:3],*ls[np.argsort(-ls[:,3])[:10],:3]]
 for ty,flags,case0 in [(1,'qdpncba',False),(1,'qdpncmbsaevu',True),(0,'qdpncmbsaevu',True)]:
  surv=[z for z in chosen if lp(active(z,ty=ty,flags=flags,case0=case0)).status!=2]
  print(ty,flags,len(chosen),len(surv),np.round(surv[:4],6),flush=True)
  chosen=surv
