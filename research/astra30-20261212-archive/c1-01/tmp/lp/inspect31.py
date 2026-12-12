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
 print('row',j,'G',round(G,3),'J',round(J,3),'Snu,pi,Bnu,pi,Vpi,qmin,gmin,gmaxlo,mid,R,Eneed,Emax,pmiss')
 print(np.round([sn,ps,beta,beta/k,pv,qmin,qmin-L,R/max(.001,min(slope,max(pv,beta/k))),G/2,R,(l*ps+sn-(al-C+1-3*al))/l,1-r-beta/k-(sn-C)/T,1-r-al/k-pv],5))
