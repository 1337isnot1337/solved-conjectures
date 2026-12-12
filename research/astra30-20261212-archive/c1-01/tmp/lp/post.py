from ulpz import *
from uscalar import acheck
ar=np.loadtxt('last-gscan')
def evalp(x,ty=2,debug=False):
 u=x[:6];p=params(u)
 l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[y] for y in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 if b-k*r+(k*r-L)*M-(1-L-k*(1-r))*L<0:return 'price'
 al0,al1,bmin,Bmin,LW,HW=x[6:]
 if al1-a<2*C:cut=2
 rec=udata(H,ty,cut);arr=[]
 for i in ([0] if LW else [])+([1,2]if HW else []):
  eq,ub,(V,G,q)=fresh(p,ty,al0-1e-6,al1+1e-6,Bmin-1e-6,i,pre=rec)
  X=np.vstack([np.atleast_2d(vv)for vv in eq.values()]);X=np.vstack([X,-X]+[np.atleast_2d(vv)for vv in ub.values()])
  y=fast_ray(X,15.)
  if y is None:arr.append(i)
  if debug:print('case',i,'m',X.shape,'margin',-1 if y is None else np.round((y@X).min(),7),flush=True)
 return str(arr)
if __name__=='__main__':
 from collections import Counter
 st=time.process_time();start=time.time()
 test=[x for x in ar if abs(x[0]-2.002412)<.000005]
 for x in test:print(x,evalp(x,4,True),evalp(x,2,True),flush=True)
 out=Counter();lst=[]
 for j,x in enumerate(ar):
  k=evalp(x,4)
  out[k]+=1
  if k not in ('[]','price'):lst.append(x)
  if j in (80,300,len(ar)-1):print('run1',j,out,round(time.process_time()-st,3),round(time.time()-start,2),flush=True)
 np.savetxt('post4',lst)
 out=Counter();found=[]
 for j,x in enumerate(lst[:35]):
  k=evalp(x,2);out[k]+=1
  if k not in ('[]','price'):print('left',k,np.round(x,5),flush=True);found.append(x)
 print('run2',j,out,round(time.process_time()-st,3),round(time.time()-start,2),flush=True)
 np.savetxt('post2',found)

