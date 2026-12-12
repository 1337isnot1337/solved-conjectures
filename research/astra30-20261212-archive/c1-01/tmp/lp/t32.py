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
 p=P0;u=(D-(l*r+L)/(1+l))/2;g=s;zz=D+p-1;v0=u-zz
 B0=p*zz/2-(.5-p)**2-u*zz
 yb=xb/(1+l);F=p-zz-xs
 # B >= yb, A≥p-1+D
 ss=np.linspace(0,B0/u,250)[:,None];x=ss+zz
 w=(B0-u*ss)/g
 N=np.linspace(0,F,151)[None,:]
 a0=np.minimum(.5*N,F-.5*N)
 ok=(N<=2*ss)&(N<=2*(F-ss))&(w<=1-p-yb)&(w>=0)
 m=x-g
 delta=np.where(N>=4*np.minimum(m,g),np.minimum(m,g),(8*m*g*N-(m+g)*N*N)/(16*m*g-N*N))
 H=x*(-v0)-p*zz/2+w*(m-delta)+u*(N-.5*N*N/F)
 H[~ok]=-1
 print('row',j,'u,g,z,F,ss,w,N,m,budget,max0,max',np.round([u,g,zz,F,ss[np.unravel_index(H.argmax(),H.shape)[0],0],w[np.unravel_index(H.argmax(),H.shape)[0],0],N[0,np.unravel_index(H.argmax(),H.shape)[1]],m[np.unravel_index(H.argmax(),H.shape)[0],0],B0,max(H[:,0]),H.max()],6))
