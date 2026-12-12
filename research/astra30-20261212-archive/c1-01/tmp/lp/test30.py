from post import *
ar=np.loadtxt("post4")
def stats(x):
 p=params(x);l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[y] for y in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 al,ahi,beta,B0,low,high=x[6:]
 G=P-L;Sig=r*d-e*M; E=b-k*r+(k*r-L)*M-(1-L-k*(1-r))*L; 
 price=G*max(0,1-L-k*(1-r)-(1-1/v**2)/3)+J*max(0,al-L+k*e)
 price2=J*(1/3-L+k*e)-(J-G)*(1-1/v**2)*(1/3-al)
 return [l,v,d,J,C,M,P,L,b,al,ahi,beta,B0,Sig-G*al/T,E-price,E-price2 if P<=b else E-price, (al/k+beta/k),al-a,low,high]
for arr in ['post2','post4','last-gscan']:
 A=np.array([stats(x)for x in np.loadtxt(arr)])
 print(arr,len(A));print(A.shape,'initial price',sum(A[:,14]>=0),'more',sum((A[:,14]>=0)&(A[:,15]>=0)),flush=True)
 if arr=='post2':
  for x in A:print(' '.join('%5.3f'%y for y in x))
