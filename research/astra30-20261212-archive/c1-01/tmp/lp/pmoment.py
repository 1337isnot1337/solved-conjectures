from uscalar import *
def mom(p,alo):
 l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[x]for x in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 G=P-L
 A=1-L-k*(1-r);Z=k*r-L;f=b-k*r+Z*M-A*L
 low=G*max(0,A-(1-1/v**2)/3)
 high=J*max(0,k*e-L+alo)
 return [H,f,f-low-high,low,high]
ar=np.loadtxt('post4')
mm=np.array([mom(params(w[:6]),w[6])for w in ar]);print('post4',len(mm),sum(mm[:,2]>=0),np.round(np.quantile(mm,[0,.5,1],axis=0),6),flush=True)
for w in ar:
 if w[0]>2.09 and w[0]<2.095 or min(abs(w[0]-z)for z in [1.72749,1.76829,2.05187,1.82034,2.12126])<.00001:
  print(np.round(w[:5],4),np.round(mom(params(w[:6]),w[6]),5))

