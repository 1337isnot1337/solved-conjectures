from curve import *
def cv(s,t,c=1,d=1):
 C,o,v=mat(s);x=np.r_[0,np.cumsum(t)]
 w=C*np.exp(1j*x);p=w/w.sum(axis=1)[:,None]
 z=v@np.exp(1j*x)
 K=o[:,-1]>1;p=p[K];o=o[K]
 def quadr(q):return ((p@q)**2-p@(q*q)).real
 def acc(q):return -(p@q).imag
 y=np.r_[0,np.cumsum(t*np.array(s))]
 q=np.r_[0,np.cumsum(np.exp(1j*(c*(x[1:]+x[:-1])/2+d*(y[1:]+y[:-1])/2))*np.array(s)*np.sqrt(t*np.sin(t)))]
 b=quadr(q.real)+quadr(q.imag)+acc(x)
 return b,o,z,p,x
if __name__=='__main__':
 for s in [(1,-1),(1,1,-1),(1,-1,1),(1,-1,1,-1),(1,-1,-1,1,1,-1)]:
  t=np.full(len(s),.3)
  for c,d in [(1,0),(1,1),(0,1),(1.1,0)]:
   b,o,z,p,x=cv(s,t,c,d)
   print(''.join(['+' if i==1 else '-' for i in s]),c,d,sorted([(int(k),round(float(bb),6)) for k,bb in zip(o[:,-1],b) if k>2]),flush=True)

