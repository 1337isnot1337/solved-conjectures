from ubetter import *
import highspy
def fresh(p,ty=2,alo=None,ahi=None,Bmin=None,high=None,flags='efazmd',pre=None,detail=False):
 l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[x]for x in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 alo=max(a,C,alo or 0);ahi=ahi or 1/3
 if Bmin is not None:B=max(B,Bmin)
 if 2*C>ahi-a:cut=2
 piR=min(C,L-C)
 pu=min(k*cap,cost/(v*v-1)) if v>1 else k*cap
 pp=dict(p,cut=cut,B=B)
 data=udata(H,ty,cut) if pre is None else pre
 c,A,D,E,F,V,U,w,x,n,o,lab,pa,ed=data
 eq,ub,(_,G,q)=umat(pp,ty,flags,rec=data)
 index=(D+1 if D>=0 else A)
 I=V[1:D].sum(0) if D>=0 else V[1:A].sum(0)*0.
 ub['A0']=V*(alo-U[A]);ub['A1']=V*(U[A]-ahi)
 ub['at0']=E*(alo-V[A]*G);ub['at1']=E*(V[A]*G-ahi)
 ub['aa0']=V*G*(alo-U[A]);ub['aa1']=V*G*(U[A]-ahi)
 ub['colA0']=np.vstack([V*(c==i)*(alo-U[A]) for i in range(3)])
 ub['colA1']=np.vstack([V*(c==i)*(U[A]-ahi) for i in range(3)])
 ub['aloq']=V*(x+1)*(alo-U[A]);ub['ahiq']=V*(x+1)*(U[A]-ahi)
 ub['ra0']=V*(H-x)*(alo-U[A]);ub['ra1']=V*(H-x)*(U[A]-ahi)
 ub['eqp0']=E*(V[A]+C/k-cap)
 ub['cup0']=E*(V[A]*G-ahi)
 ub['K0']=E*(C-G*V[A]*(c!=2))
 ub['Slo']=V[A]*G*(a+U[0]-w[0]-U[A])
 B=min(pu,1/3+C)
 sub=min(1/3-alo,ahi-a,(1/3-a)/2) if P<=b else 0
 Dmax=min(C-d,B-theta+sub)
 if ahi-a<C:
  ub['lossA']=V[A]*G*(U[0]-w[0]-Dmax)
  ub['lossB']=V[A]*(U[0]-w[0]-Dmax)
  ub['cheapK']=E*(V[A]*G*(c==2))
  if D>=0:
   ub['missK']=V[A]*G*(U[0]-w[0]-w[D]+theta-U[A]-sub)
   ub['missp']=V[A]*(U[0]-w[0]-w[D]+theta-U[A]-sub)
 # z-target: paired positions at least C+d at Z. Conditional on Z triple
 pe=(E*((U[0]>0))).sum(0)
 ub['pairedZ']=V[0]*pe*((C+d)/(3*C)-F/3.)
 ub['pairedK']=V[A]*pe*(2-F-(ahi-a)/C)
 ub['pairedKg']=V[A]*G*pe*(2-F-(ahi-a)/C)
 # for any active K, active B potential: loss from C+d
 # if small alpha from scalar, V_A Mark Z cap
 if D>=0:
  for a1 in [1.,v,1/v,(v+1)/2,2/(v+1)]:
   ub['cw'+str(a1)]=2*(U[A]-C)/l-I*((1-x)*a1+(1+x)/a1)/2
  ub['Dinc']=V[D]*(w[A]-U[A])
  ub['Pcheap']=E*(C-G*V[D]*(c!=2))
  ub['AcheapP']=E*(pp['B']-G*(V[D]*(c!=2)+V[A]))
  # i at K when t_i=T cannot see P; color2 implies t>k except if v=1
  # lower bound on beta = R_{K,P} incidence count, every B misses <=C-d
  ub['pkc']=V[A]+V[D]*w[A]/ahi-cap
  ub['pke']=(T-G)*(V[A]+V[D]*w[A]/ahi)-cost
  ub['Bt']=E*(pp['B']-ahi-G*(c!=2)*V[D])
  if cut==2:ub['cheapA']=E*(alo/k-V[A])
  if high==0:
   ub['ind']=E*((l+G)*V[A]+(1+v)*max(C,pp['B']-ahi)-l*(1-r)-1/3+(2/3-M)/v)
  if high==1:
   ub['hi']=E*(V[A]+max(C,pp['B']-ahi)/k-(1-r+piR/T-e))
 # Eq if c=0 and x>1 and repeated constraints etc
 return eq,ub,(V,G,q)
def hp(obj,A,lo,up,tim=30.):
 h=highspy.Highs()
 for key,val in (('output_flag',False),('threads',1),('time_limit',tim),('presolve','on'),('primal_feasibility_tolerance',1e-8),('dual_feasibility_tolerance',1e-8)):
  h.setOptionValue(key,val)
 n,m=A.shape
 inf=highspy.kHighsInf
 h.addRows(n,lo,up,0,np.zeros(n+1,dtype=np.int32),np.zeros(0,dtype=np.int32),np.zeros(0))
 h.addCols(m,obj,np.zeros(m),np.full(m,inf),A.nnz,A.indptr,A.indices,A.data)
 h.run()
 return h
def examine(p,ty=2,alo=None,ahi=None,detail=False,**kw):
 eq,ub,(V,G,q)=fresh(p,ty,alo,ahi,**kw)
 E=csr_matrix(np.vstack([np.atleast_2d(z) for z in eq.values()]))
 R=csr_matrix(np.vstack([np.atleast_2d(z) for z in ub.values()]))
 n=E.shape[1]
 A=vstack([np.ones((1,n)),E,R],format='csc')
 h=hp(np.zeros(n),A,np.r_[1.,np.zeros(E.shape[0]),np.full(R.shape[0],-highspy.kHighsInf)],np.r_[1.,np.zeros(A.shape[0]-1)])
 print('sol',ty,p['H'],h.getModelStatus(),A.shape,h.getInfo().simplex_iteration_count,flush=True)
 if h.getModelStatus()==highspy.HighsModelStatus.kOptimal and detail:
  val=np.array(h.getSolution().col_value)
  print(np.round(np.column_stack([V@val,(V*G)@val,(V*q)@val,(V*G*q)@val]),6),flush=True)
 return h
if __name__=='__main__':
 for j in [0,2,4,5,7,10,12]:
  u=np.loadtxt('gscan2')[j];p=params(u)
  print(j,np.round(u[:5],4),flush=True)
  h=examine(p,2,detail=True)
  if h.getModelStatus()==highspy.HighsModelStatus.kOptimal:
   h=examine(p,1,detail=True)

