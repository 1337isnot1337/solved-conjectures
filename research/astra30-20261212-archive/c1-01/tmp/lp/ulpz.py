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
  if False:
   ub['ind']=E*((l+G)*V[A]+(1+v)*max(C,pp['B']-ahi)-l*(1-r)-1/3+(2/3-M)/v)
  if high==1:
   ub['hi']=E*(V[A]+max(C,pp['B']-ahi)/k-(1-r+piR/T-e))
 # Joint bounds on K and the active P class
 s1=min(1/3-alo,ahi-a,(1/3-a)/2) if P<=b else 0
 req=theta-s1
 if req>L:B0=max(pp['B'],(req+2*C+sqrt(max(0,req*req+4*C*(C-L))))/2)
 else:B0=max(2*C,req)
 allact=ahi-a<C
 if allact:B0=max(B0,alo+C)
 subp=V[A];subn=U[A]
 budg=l*(1-r)+1/3-(2/3-M)/v
 DD=min(C-d,B-req)
 dlow=max(0,2*C-L+(alo-C)*max(0,1-(ahi-a)/C)+(max(C,B0-ahi)-C)*d/C)
 ep=(1+1/v)*(C-dlow)-d-h
 epsp=(C-dlow)/T-e
 epsn=C-dlow-d
 bhi=max(C,B0-ahi)
 # min mass B, fixed and affine
 betas=[C,B0-subn]
 if D>=0:betas.append(V[D]*G*w[A]/ahi)
 sumcap=1-r+epsp
 priceCap=T*(1-r)+M-1+d-v*h
 edz=r*d-e*M
 G0=P-L
 if cut==2: pic=alo/k
 else:pic=C/k
 Xmax=max(0,1-r-pic)
 common=pic-epsp+e-z
 for a1,bet in enumerate(betas):
  key='ex'+str(a1)
  ub[key+'pa']=subp+bet/k-sumcap
  ub[key+'mu']=T*subp-subn+(v*v-1)*bet-priceCap
  ub[key+'xx']=l*subp+subn+(1+v)*bet-l*(1-r)-(1-M)-ep
  if D>=0:
   ub[key+'pb']=bet-G*(c!=2)*V[D]
   ub[key+'bz']=bet*d/C+G*V[A]*max(0,1-(ahi-a)/C)-L
  if high==0:
   ub[key+'ind']=l*subp+subn+(1+v)*bet-budg-ep
   ub[key+'ind2']=T*subp-subn+(v*v-1)*bet-priceCap+G0
   if D>=0:ub[key+'wall']=l*subp+subn+(1+v)*bet-ep-(l+G)*V[A-1:].sum(0)
  if high==1 and D>=0:
   ub[key+'miss']=V[A-1:].sum(0)+bet/k-1+r
   ub[key+'cos']=(T-G)*V[A-1:].sum(0)+(v*v-1)*bet-T*(1-r)-M+1
   ub[key+'costia']=J*bet/k+(P-q)*(V[0]+I)-edz
  if high==2:
   # u high has a high neighbour
   lin=1-T*(1-r)+T*subp-subn+(v*v-1)*bet-d+v*h-(M-G0)
   ub[key+'hm']=lin*max(0,common)+J*bet/k+G0*z-edz-J*max(0,Xmax-common)
   ub[key+'hm0']=0*F+J*bet/k+G0*z-edz-J*max(0,Xmax-common)
   ub[key+'qstar']=lin + M-G0 +subn+bet-epsn-1
 if allact and D>=0:
  ub['strongloss']=V[A]*(C*G-G*w[0]-G*U[0]*0) -DD*V[A]*G
  # L>= integral over K + integral B
  ub['sharpB']=G*V[A]*w[0]/C+bhi*(1-DD/C)-L
  ub['sharpB2']=G*V[A]*w[0]/C+(B0-U[A])*(1-DD/C)-L
  # loss K outside pairs plus total loss on paired
  ua=min(DD,ahi-a)
  ub['slower']=U[A]*(1-ua/C)+(B0-U[A])*(1-DD/C)+ua-L
  # C both, average D bound
  ub['Ccompact']=C+d+(alo-C)*max(0,1-(ahi-a)/C)-L+0*F
 if D>=0:
  ub['lowerB']=V[A]*G*w[0]/C+V[D]*G*w[A]/ahi*d/C-L
  ub['Zfloor']=V[A]*G*w[0]/C+C*0+d-L

 # new compensated high slope and move test
 if D>=0:
  slack=edz
  slope=common-2*(ahi-C)/T
  pcost=G0*subn/T
  qmin=1-T*(1-r)+T*subp-subn+(v*v-1)*bhi-d+v*h
  for a1,bet in enumerate(betas[:2]):
   key='ca'+str(a1)
   if high==2:
    ub[key+'take']=pcost+J*min(slope,bhi/k)-slack
    if slope>=bhi/k:ub[key+'take2']=pcost+J*bhi/k-slack
   if high==0:
    # xV > xB, nuV+nuS <= 1/3
    siglo=min(slope,((1+v)*bhi-1/3+alo-epsn)/l)
    if siglo>0:
     ub[key+'qmin']=pcost+siglo*(qmin-L)-slack
     if G0*alo/T+siglo*G0/2>slack:
      # xEB>xS and xV>xB necessary, B>=all active
      ub[key+'pairw']=2*l*(subp-epsp+bet/k)+subn+2*(subn-epsn+bet)+(subn-epsn-C)/v-2*l*(1-r)-1
      # xEB≤xU outside B, low conjugate costs
      ub[key+'move']=l*subp+subn-ep+(1+v)*bet+(1+1/v)*(subn-epsn-C)-(l*(1-r)+1-P)
      if ty==1:
       ub[key+'move2']=l*subp+subn-ep-(l+G)*V[D-1]

 # Eq if c=0 and x>1 and repeated constraints etc
 return eq,ub,(V,G,q)
def hp(obj,A,lo,up,tim=35.):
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
 for j in [0,2,5,4,7,10,12]:
  u=np.loadtxt('gscan2')[j];p=params(u)
  print('entry',j,np.round(u[:5],4),flush=True)
  data=udata(p['H'],2,p['cut'])
  for a1 in [0,1,2]:
   h=examine(p,2,high=a1,detail=True,pre=data)

