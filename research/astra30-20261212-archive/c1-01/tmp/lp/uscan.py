from umat import *
def ucut(x,verbose=0):
 p=params(x)
 l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[x]for x in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 if min(C-d,L-C-d,2/3-M,P-L,d-v*h,M-r)<0:return 0
 g=r*d-e*M
 if min(T*g-(M-b-J*M),T*g-C*(P-L),L+k*(1-r-C/T)-2*C,1-L-(1-r)*k-C*(1-1/v**2),k*r-L)<0:return 0
 if H<3 and (3*L*L<4*d or C<(L-sqrt(max(0,L*L-4*d/3)))/2 or B>1/3+C+1e-7):return 0
 Bmin=max(B,a+C if cut==2 else 0)
 if min(cap*k-Bmin,cost-Bmin*(v*v-1), (1+l)-(l*r+M)+(1+1/v)*min(C,L-C)-d-h-Bmin*(1+v))<0:return 0
 return 1
def randoms(n=50000,seed=2251,hmax=gam):
 rng=np.random.default_rng(seed)
 l,v,d,J,C,h=rng.uniform(size=(6,n))
 l=1+l*2.5;v=1+2*v;d=v*gam+.038*d
 C=d+C*np.maximum(0,.428-.036*l-3*d)
 J=J*(1/3-d)
 if hmax>gam:h=gam+h*np.minimum(hmax-gam,d/v-gam)
 else:h=h*0+gam
 r=.5+.5*h/l; L=.5-d-1.5*(gam*(1+l)+h)
 M=(1+d+J)*.5;P=M-J
 mask=(L>0)&(L<C*5)&(L<P)&(l/v*(1-r)+C*(1-1/v**2)<=1-L)&(C<=L-d)
 ary=np.array([l,v,d,J,C,h])[:,mask].T
 return np.array([x for x in ary if ucut(x)])
def test(u,ty=4,flags='efaz',show=0,avoid=(),extended=False):
 p=params(u)
 eq,ub,(V,G,q)=umat(p,ty,flags)
 store={k:np.atleast_2d(z)for k,z in eq.items()if k not in avoid}
 store.update({'!'+k:-np.atleast_2d(z)for k,z in eq.items()if k not in avoid})
 store.update({k:np.atleast_2d(z)for k,z in ub.items()if k not in avoid})
 X=np.vstack(list(store.values()))
 y=fast_ray(X)
 if show:
  print('entry',np.round(u[:5],4),'H',round(p['H'],2),'cut',p['cut'],flush=True)
  if y is None:
   print('possible',flush=True)
  else:
   names=[k+str(i)for k,x in store.items()for i in range(len(x))]
   print([(n,round(q,4))for n,q in zip(names,y)if q>1.e-8],round((y@X).min(),6),flush=True)
 if y is None:return (0,[])
 labels=[k.lstrip('!')for k,x in store.items()for i in range(len(x))]
 return (float((y@X).min()),[k for k,z in zip(labels,y)if z>1.e-7])
def search(u,ty=4,flags='efaz',count=100):
 from collections import Counter
 n=0;unknown=[];freq=Counter();v=[];start=time.process_time()
 for x in u[:count]:
  z,lab=test(x,ty,flags)
  n+=1;freq.update(set(lab))
  if not z:unknown.append(x)
  else:v.append(z)
 print('tested',ty,flags,n,len(unknown),'quant',np.round(np.quantile(v,[0,.1,.5,.9,1]),6)if v else [],round(time.process_time()-start,3),flush=True)
 print(freq,flush=True)
 if len(unknown):print(np.round(np.array(unknown[:5]),6),flush=True)
 return unknown
if __name__=='__main__':
 u=randoms(180000,2255)
 print('sample',len(u),flush=True)
 np.savetxt('gscan',u)
 for x in u[:4]:test(x,4,'efaz',True)
 z=search(u,4,'efaz',250)
 if z:
  np.savetxt('gscan4',z)
  z=search(z,2,'efazmd',40)
  if z:np.savetxt('gscan2',z)

