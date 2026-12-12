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
 mar=np.minimum.reduce([Amax-B1,L-b0,al-a,1/3-al])
 ix=np.argmax(mar)
 return mar.max(),[a,al[ix],B1[ix],Amax,b0[ix],L,su[ix]]
if __name__=='__main__':
 for x in np.loadtxt('gscan2'):
  p=params(x)
  res,vals=opt(p)
  print(np.round(x[:5],4),'H',round(p['H'],2),round(res,4),np.round(vals,4),flush=True)

