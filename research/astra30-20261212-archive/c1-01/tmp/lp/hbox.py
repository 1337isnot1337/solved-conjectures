from hc import *
# domain l,v,d,h where l=lambda, v=T/l, d=2M-1, h=l*e
def boxlo(B,it=4):
 (l,v,d,h),(u,w,y,i)=B
 for idx in range(it):
  d=max(d,.024*(1+2/u),v*h)
  y1=.428-.036*l-1.5*(h-.024)
  y=min(y,.75*(y1-d)**2)
  if d>y:return
  i=min(i,y/v,.5/1.5-.024*(1+l)-d/1.5)
  l=max(l,2/(y/.024-1))
  u=min(u,(.5-d-1.5*h-(4*d/3)**.5)/.036-1)
  w=min(w,y/h)
  if l>u or v>w or h>i:return
  L1=.5-d-.036*(1+l)-1.5*h
  L0=max(.5-y-.03615*(1+u)-1.5*i,(4*d/3)**.5)
  e0=h/u;e1=i/l
  r0=.5+e0/2;r1=.5+e1/2
  k0=max(l/w,L0/r1);k1=min(u/v,(1-L0)/(1-r1))
  T0=max(l*v,(y+.024*(u*0+l+1)+h)/(y-e0));T1=min(u*w,y/e0)
  if L0>L1+1e-12 or k0>k1 or T0>T1:return
  c2=2*d/(3*(L1+np.sqrt(max(0,L1*L1-4*d/3))))
  vh=(w if w>v else v)
  ab0=1/3+c2
  m0=.5+d/2;m1=.5+y/2
  Cmax=min(L1-d,(L1+k1*(1-r0))/(2+1/w**2),(1-L0-k0*(1-r1))/(1-1/v**2))
  # upper on active mass via pi sum and Tpi-nu
  ut=T1*(1-r0)+m1-1+y-h*v
  ab1=min(1/3+Cmax,k1*(1-r0+min(Cmax,L1/2)/T0-e0),ut/(v*v-1))
  if ab0>ab1+1e-10:return
  Cmax=min(Cmax,ab1/2,ab1*(ab1-1/3-d)/(2*ab1-1/3-d-L1))
  # a vertex not adjacent to Z needs at most (2/3-M)/2
  if c2>Cmax+1e-10:return
  price0=max(0.,r0-L1/k0);price1=r1-L0/k1
  if price1<0:return
  # tighten l,v variables using restrictions
  v=max(v,T0/u,l/k1)
  w=min(w,T1/l,u/k0)
  l=max(l,T0/w,k0*v);u=min(u,T1/v,k1*w)
  k0=max(k0,ab0/(1-r0+Cmax/T0-e0))
  if w<v or u<l or k0>k1 or (m1-r0)*T1<(m1-L1)/3:return
 return dict(r0=r0,r1=r1,m0=m0,m1=m1,L0=L0,L1=L1,k0=k0,k1=k1,T0=T0,T1=T1,cl=c2,cu=Cmax,alo=ab0,ahi=1/3+Cmax,p0=price0,p1=price1,e0=e0,ut=ut,d=d,ab1=ab1,box=np.array([[l,v,d,h],[u,w,y,i]]))
def mat(box,ty=1,flags='bseg',dtype=float,debug=False):
 v=box
 if not v:return
 r0,r1,m0,m1,L0,L1,k0,k1,T0,T1,cl,cu,alo,ahi,p0,p1,e0,ut,d,ab1,bo=v.values()
 cut=(2 if 2*cl>2/3-m0 else 1)
 c,A,et,F,V,U,w,x,cnt,obs,lab,pair,edge=data3(ty,cut)
 # variables are incidence weight; for sector c = k or T, split into endpoint prices
 a0=np.choose(c,[0.,k0,T0]);a1=np.choose(c,[0.,k1,T1])
 xx=np.r_[np.arange(len(c)),np.where(c!=0)[0]]
 G=np.r_[a0,a1[c!=0]]
 def expand(Z):
  return Z[...,xx]
 def put(k,X):
  # every row has expectation at most 0
  store[k]=np.atleast_2d(X)
 def dual(k,X):
  put(k,X);put('-'+k,-X)
 qmax=m1*(1-x)+L1*x;qmin=m0*(1-x)+L0*x
 store={}
 for j in range(3):
  put('qhi'+str(j),expand(V*(c==j)*(F-3*qmax)))
  put('qlo'+str(j),expand(V*(c==j)*(3*qmin-F)))
 put('phi',expand(obs-r1*cnt));put('plo',expand(r0*cnt-obs))
 put('nhi',expand(obs)*G-expand(m1*(cnt-lab)+L1*lab))
 put('nlo',expand(m0*(cnt-lab)+L0*lab)-expand(obs)*G)
 dual('cm',expand(et)*(G-1))
 put('chi',expand(et*((c==0)-p1))); put('clo',expand(et*(p0-(c==0))))
 dual('mp',expand(U)-expand(V)*G)
 if 'b'in flags:dual('edge',expand(edge)*G)
 if 's'in flags:dual('pair',expand(pair)*G)
 put('alo',expand(V*(alo-U[A])));put('ahi',expand(V*(U[A]-ahi)))
 put('cl',expand(V*(cl-U[0])));put('cu',expand(V*(U[0]-cu)))
 put('cheap',expand(et*alo)-expand(et*V[A]*(c<2))*G)
 put('acost',expand(V[A]-V[0]-(1-r0-e0)))
 put('act',expand(V[A]*(T0))-expand(V[A])*G-ut)
 if 'e'in flags:
  put('cap2',expand(et*((c!=2)*V[A]))*G-expand(et*ab1)) if False else None
  put('aadc',expand(V[A]*(w[A]-U[A]+m0-1/3)))
  put('aadl',expand(V[A]*(max(d,m0-1/3+d-cu,2*cl-L1+d)-w[A])) if False else expand(V[A]*(max(d,m0-1/3+d-cu)-w[A])))
  put('aland',expand(V*(alo-U[A]))*G)
  put('cland',expand(V*(cl-U[0]))*G)
  put('culand',expand(V*(U[0]-cu))*G)
 if 'g'in flags:
  dual('emean',expand(et*(x-1/3))*G)
  put('pmeanM',expand(et*(r0-qmax)));put('pmeanL',expand(et*(qmin-r1)))
 if 'z'in flags:
  put('zroot',expand(et*(cl/T1-V[0])));put('zrootup',expand(et*(V[0]-cu/T0)))
  put('zrootg',expand(et*cl)-expand(et*V[0])*G);put('zrootgup',expand(et*V[0])*G-expand(et*cu))
 if 'a'in flags:
  put('azpaid',expand(V[A]*((c==2)))*G-expand(U[A]-alo))
  put('za',expand(V[A]*(alo-cl)-w[A])) if False else None
  put('at',expand(et*alo)-expand(et*V[A])*G)
  put('ah',expand(et*V[A])*G-expand(et*ahi))
  put('mt',expand(et*(V[A]-(1-r0+cu/T0-e0))))
  put('ma',expand(et*(alo/k1-V[A])))
 X=np.vstack(list(store.values()))
 if debug:return X,store
 return X
def status(z,detail=False):
 if z is None:return -1
 n=z.shape[1]
 r=linprog(np.zeros(n),A_ub=csr_matrix(z),b_ub=np.zeros(len(z)),A_eq=np.ones((1,n)),b_eq=[1.],options={'threads':1,'maxiter':1200})
 if detail:print('lp',z.shape,r.status,r.nit,flush=True)
 return r.status
def bb(z,width):
 l,m,f=z;h=2*(.5-u)
 v=f*(2*m-1)/h
 a=np.array([l,v,2*m-1,h])
 return a+(np.outer([-1.,1.],width))
if __name__=='__main__':
 arr=np.loadtxt('fscanout')
 for w0 in [.0,.005,.02,.1]:
  w=np.array([1.,1.,.02,.005])*w0
  print('width',w,flush=True)
  for ty in [1,0]:
   out=[]
   for z in arr[::750,:3]:
    b0=boxlo(bb(z,w)); out.append(status(mat(b0,ty=ty,flags='bsegza')))
   print(ty,out,flush=True)
