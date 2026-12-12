from hsmall import *
@lru_cache(None)
def data3(ty=1,restr=0):
 rec,A=template(ty)
 def ok(c,v,t,mask,x,y):
  if v==0 and c!=2:return False
  if c==2 and v==A and (restr==2 or (A in t and any(m and i==A for m,i in zip(mask,t)))):return False
  if 0 in t:
   if c==0 and not mask[0]:return False
   if c==2 and mask[0] and (v!=0 or restr>0):return False
  return True
 take=[(c,i) for c in range(3) for i,z in enumerate(rec)if ok(c,*z)]
 row,A,et,one,F,V,U,w,x,cnt,obs,lab,pair,edge=data(ty,2)
 c,i=np.array(take).T
 return c,A,et[:,i],F[i],V[:,i],U[:,i],w[:,i],x[i],cnt[:,i],obs[:,i],lab[:,i],pair[:,i],edge[:,i]
def par0(l,m,f,e=None):
 e=e or 2*(.5-u)/l;r=.5+e/2;b=u-l*(r-u)
 d=2*m-1;T=f*d/e;g=3*(m-b);L=m-g;k=l*l/T
 C1=1/3+2*d-L;C2=(L-np.sqrt(max(0,L*L-4*d/3)))/2 if L*L>=4*d/3 else 1.
 Cl=max(d,min(C1,C2));Cu=L-d
 return r,m,L,k,T,Cl,Cu
def bounds(r,m,L,k,T,cl,cu):
 d=2*m-1; g=m-L; e=2*r-1;v=(T/k)**.5
 # scalar constraints preserve signs
 return dict(m=m,g=g,r=r,k=k,T=T,cl=cl,cu=cu,amin=1/3+2*d,amlo=max(2*cl,1/3+2*d-cu),amhi=1/3+cu,
   h1=1-r-e,kg=k*r-L,co=r-L/k,Uh=T*(1-r)+m-1+d-T*e,
   zlo=e,tg=1-L-k*(1-r),ss=.5-.5*e,ra=r,Da=m-1/3+d-cu)
def hs3(l,m,f,ty=1,e=None,flags='qdpncmbsa',restr=None,cap=0,omit=()):
 a=par0(l,m,f,e);r,m,L,k,T,cl,cu=a
 bo=bounds(*a)
 if restr==None:restr=2 if T>k+1e-9 and cl>(2/3-m)/2 else int(T>k+1.e-9)
 c,A,et,F,V,U,w,x,cnt,obs,lab,pair,edge=data3(ty,restr)
 g=np.choose(c,[0.,k,T])
 root=m-(m-L)*x
 eq={};ub={}
 if 'q'in flags:
  eq['q']=np.vstack([V*(c==j)*(F-3*root) for j in range(3)])
 if 'd'in flags:eq['dp']=obs-r*cnt
 if 'n'in flags:eq['dn']=g*obs-m*cnt+(m-L)*lab
 if 'c'in flags:
  eq['color']=et*((c==0)-bo['co'])
  eq['tm']=et*(g-1)
 if 'p'in flags:eq['mp']=U-g*V
 if 's'in flags:eq['pair']=g*pair
 if 'b'in flags:eq['edge']=g*edge
 if 'v'in flags:eq['pmean']=et*(root-r)
 if 'u'in flags:eq['vmean']=et*g*(x-1/3)
 if 'y'in flags:
  eq['pri']=g*V*(F-3*root)
  eq['pric']=V*(F-3*root)
 if 'm'in flags:ub['zlo']=bo['zlo']-V[0]
 if 'a'in flags:
  ub['az']=V*(bo['amin']-U[0]-U[A]);ub['cz']=V*(cl-U[0]);ub['czup']=V*(U[0]-cu)
 if 'e'in flags:
  ub['al']=V*(bo['amlo']-U[A]);ub['ah']=V*(U[A]-bo['amhi'])
  ub['vn']=V[A]*(max(2*m-1,bo['Da'])-w[A])
  ub['tan']=V*(bo['amin']-U[0]-U[A])*g
  ub['vc']=V*(cl-U[0])*g
  ub['wtc']=V*(U[0]-cu)*g
 if cap==1:
  ub['h1']=V[A]-V[0]-bo['h1'];ub['h2']=(T-g)*V[A]-bo['Uh']
 return {a:z for a,z in eq.items()if a not in omit},{a:z for a,z in ub.items()if a not in omit}
if __name__=='__main__':
 for ty in (1,0):
  for flags in ('qdpncmbsa','qdpncmbsaevu','qdpncbsa','qdpncb','qdpncba','qdpnca','ydpncba'):
   print(ty,flags,[lp(hs3(*z,ty=ty,flags=flags)).status for z in test],flush=True)
