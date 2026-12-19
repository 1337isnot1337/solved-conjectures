from trees import *
def qlen(s,t):
 u=np.tan(t/2)
 return np.cumsum(np.array(s)*2*u),np.cumsum(2*u*(1+u*u))
def qlog(s,t):
 u=np.tan(t/2);m=np.cumsum(np.array(s)*2*u)
 return m,np.zeros_like(t)
def test(s,t,verbose=False):
 x=np.cumsum(t);C,o,v=mat(s)
 G,Hess,l,d=H(C,x)
 slack=1-max(d[o[:,-1]>1])
 eig=np.linalg.eigvalsh(Hess)
 out=[]
 for f in (qlen,qlog):
  q,qq=f(s,t)
  z=q@Hess@q+G@qq
  w=C*np.exp(1j*np.r_[0,x]);p=w/w.sum(axis=1)[:,None];b=(p@np.r_[0,q])**2-p@np.r_[0,q*q-1j*qq];b=b.real
  out.append((z,b[o[:,2]==1].min(),b[o[:,2]==1].sum(),b[o[:,2]==0].sum()))
  if verbose:
   A=np.where(o[:,2]==1,'x','=');print(' '.join('%d%d%s%.2f'%(a,c,e,h) for (a,c,_,m),e,h in zip(o,A,b) if m>1))
 return slack,eig[-1],out
def multiple():
 np.random.seed(1337)
 for n in range(4,11):
  nt=n-2;mine=[1.e9]*3;count=0;bad=Counter();worst=[None]*3
  for j in range(500):
   s=tuple(np.random.choice([-1,1],size=nt));t=np.random.rand(nt)+.1;t*=np.random.uniform(.95,pi)/sum(t)
   if len(set(s))==1 or max(t)>=pi/3: continue
   r,e,a=test(s,t)
   if r<=0:continue
   count+=1
   for k,v in enumerate([e,a[0][0],a[1][0]]):
    if v<0:bad[k]+=1
    if v<mine[k]:
     mine[k]=round(float(v),5);worst[k]=(''.join('+' if z==1 else '-' for z in s),np.round(t,3))
  print(n,count,mine,dict(bad),worst[1] if bad[1]>0 else '',flush=True)
if __name__=='__main__':
 for s in [(1,-1,1,-1),(1,-1,-1,1,1,-1),(1,-1,-1,1,1,-1,-1,1)]:
  C,o,v=mat(s);r=root(C,np.arange(1,len(s)+1)*pi/(len(s)+2));t=np.diff(np.r_[0,r[0]])
  print(s,t,test(s,t),flush=True)
 multiple()
