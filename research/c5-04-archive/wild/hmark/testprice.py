from outerAM import *
import sys
def inputs(p,z,w):
 f,m,t=features(p,w)
 h,k,u,v=np.array(list(w.values())).T
 S=np.stack([(1482*10/9139)*(-h+.5*g*9/7140*W0)for g,W0 in enumerate([k,u,v],1)])
 return p,z,f,m,t,S
def setup(slope=.00565,beta=.0142):
 return np.array([0.,beta+slope,2*beta+3*slope])
def test(data,shift=0,beta=.0142,theta=.00565):
 p,z,f,m,t,S=data
 cost=1.e8*(S-setup(theta-shift,beta)[:,None]/741)
 n=f.shape[1]
 obj=-np.ravel(cost*t)
 H=sp.hstack([sp.eye(n)]*3,format='csr');G=sp.vstack([sp.hstack([j*f for j in [1,2,3]]),H[m>0]],format='csr')
 y=np.r_[np.full(f.shape[0],3.),np.ones(np.count_nonzero(m))]
 res=linprog(obj,A_eq=G,b_eq=y,A_ub=H,b_ub=np.ones(n),bounds=[(0,int(j>=v))for j in (1,2,3)for v in m],method='highs-ds',options={'threads':1})
 if not res.success:raise ValueError(res.message)
 upper=z*1482-res.fun/1.e8-shift*int(p[0]==2)
 prices=-res.eqlin.marginals[:f.shape[0]]*1.e-8
 x=res.x.reshape((3,-1))@t/741
 return upper,prices,x
if __name__=='__main__':
 group=[inputs(*v)for v in priced(sys.argv[1])]
 for shift in [-.005,0,.002,.004,.005,.006,.007,.008,.01,.012]:
  results=[test(f,shift) for f in group]
  print(shift,np.round([x[0]for x in results],7),'hist',np.round([x[2]for x in results[:3:2]],4).ravel(),flush=True)

