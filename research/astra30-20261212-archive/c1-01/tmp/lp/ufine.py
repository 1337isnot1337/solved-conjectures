from uscan import *
def opt(p,N=200):
 l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[x]for x in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 al=np.linspace(max(a,C),1/3,N)
 active=np.where(al-a<C,al,C)
 # j sees 3 cost s_i 
 su=np.minimum(1/3-al,al-a) if P<=b else np.zeros(N)
 # bound unused K missing P, hence D_i+ D_j <= C-d-(alpha-active)
 # general psi Q >= theta-su, <= 1/3+C; and L>=Q-(Q-C)(Q-theta+su)/C
 delta=d-su
 newa=theta-su
 lowY=np.where(newa>=L,(newa+2*C+np.sqrt(np.maximum(0,newa*newa+4*C*(C-L))))/2,newa)
 # lower on alpha0+beta
 B0=np.maximum(lowY,active+C)
 B1=np.maximum(B0,np.where(al-a<2*C,al+C,0))
 Amax=np.minimum(1/3+C, np.minimum(cap*k,cost/max(1e-9,v*v-1)))
 Amax=np.minimum(Amax,((1+l)-(l*r+M)+(1+1/v)*min(C,L-C)-d-h)/(1+v))
 # lower on L using max Q upper
 D=np.minimum(C-d,Amax-theta+su);Da=np.minimum(D,al-a)
 boundZ1=C+d+(al-C)*(1-np.minimum(C,al-a)/C)
 boundZ2=B0-(B0-C)*D/C
 # min with alpha if all active
 b0=np.maximum(boundZ1,boundZ2)
 b0=np.maximum(b0,np.where(al-a<C,B0-(B0-al)*D/C-(al-C)*Da/C,0))
 # independent/large H cases
 bmin=np.maximum(C,B0-al)
 pu=np.where(al-a<2*C,al/k,(al+(v*v-1)*active)/T)
 kuu=pu*l+al
 epsx=(1+1/v)*min(C,L-C)-d-h
 capind=epsx+l*(1-r)+1/3-(2/3-M)/v -kuu-(1+v)*bmin
 gap=r*d-e*M;G=P-L; zz=min(C,L-C)
 ps=np.maximum(0,pu+e-zz/T)
 mh=np.maximum(0,1-r-pu)
 hi_slack=gap-G*z-J*bmin/k+J*np.maximum(0,mh-ps-e+z)
 # mean budget Cauchy
 almid=np.maximum(0,al-C)/l
 mmax=1-pu-z-bmin/k
 lower=np.maximum(almid/v,(mmax-np.sqrt(np.maximum(0,mmax*mmax-4*almid*almid)))*.5)
 meanSlack=gap-G*(z+lower)
 # common bound if all v in V low: choose V required, piV >= beta/v etc.
 ep=np.maximum(0,zz-d)
 nuV=1-2*al-a+ep
 piV=np.maximum((1+v)/l*bmin-nuV/l,(1+v)*bmin/(l+T))
 # D_i+D_j >= inferred min by L
 dmin=np.maximum(np.maximum(0,2*C-L),C*(al+d-L)/np.maximum(1e-9,al-C))
 dmin=np.where(al-a<C,dmin,np.maximum(0,2*C-L))
 kmiss=pu+e-(C-dmin)/T
 mvi=gap-J*piV-G*z+np.maximum(0,piV-kmiss-e+z)*J
 qstar=np.maximum(L,1-T*(1-r)+T*pu-al+(v*v-1)*bmin-d+v*h)
 excess=qstar-(M-G)
 hn=meanSlack-J*bmin/k # no high
 hm=hi_slack-np.maximum(0,excess)*np.maximum(0,ps+e-z)
 med=np.maximum(hn,np.minimum(hm,mvi))
 low=np.maximum(np.minimum(capind,-excess),med)
 mar=np.minimum.reduce([Amax-B1,L-b0,al-a,1/3-al,low,meanSlack,mmax-2*almid])
 ix=np.argmax(mar)
 return mar.max(),[a,al[ix],B1[ix],Amax,capind[ix],med[ix],excess[ix],G,J]
if __name__=='__main__':
 for x in np.loadtxt('gscan2'):
  p=params(x)
  res,vals=opt(p)
  print(np.round(x[:5],4),'H',round(p['H'],2),round(res,4),np.round(vals,4),flush=True)

