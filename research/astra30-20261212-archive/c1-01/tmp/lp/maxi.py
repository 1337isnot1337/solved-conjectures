from post import *
for j,x in enumerate(np.loadtxt('post2')):
 p=params(x);l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[y] for y in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 al,ahi,beta,B0,low,high=x[6:];G=P-L;Sig=r*d-e*M
 dl=max(0,2*C-L+(al-C)*max(0,1-(al-a)/C)+(beta-C)*d/C)
 ps=max((al-C+dl+d)/k,al/k-(C-dl)/T+e);sn=al-C+dl+d; xb=(1+v)*beta
 slope=ps+e-z-2*(al-C)/T
 pv=(xb+sn-1/3)/l
 qmin=1-T*(1-r)+(v*v-1)*(al+beta)-d+v*h
 R=Sig-G*al/T
 xs=(l*ps+sn)/(1+l);D=(l*r+M)/(1+l);P0=(l*r+P)/(1+l);X=(1+1/v)*C/(1+l);t=(l*r+t)/(1+l);s=G/(2*(1+l))
 print('row',j,'xs',round(xs,3),'test',round(1-D-P0+X+6*s,4),flush=True)
 for aa in [P0-X,1-D]:
  kk=1-aa;c=t-aa
  R=.5-aa*D-kk*t
  print(np.round([aa,c,R/s,c/(2*s)*(D-t+R/kk),aa-xs,kk-D+6*s],5))
