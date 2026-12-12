from hmopt import *
def report(m,a=.57):
 c=m.C;v=np.ones(11);z=m.K[0].sum()*m.mult
 loc={p:i for i,p in enumerate(c.view(3,0))}
 ij=np.array([[loc[c.canon(q)]for q in c.blades(p)] for p in c.view(3,3)])
 j=m.d1
 u=m.K[1:j].sum(axis=(1,2))*m.mult
 p=m.K[j:].sum(axis=(1,2))*m.mult
 r=p+z-u[ij].sum(axis=1)
 y=m.w[j:]/90.
 print('case',c.base,'std',np.sqrt(y@(r*r)),'l1',y@abs(r),'max',r.max(),'min',r.min())
 x=np.load('m_0.57_%d.npy'%c.base)
 w=m.w[1:j]*x[m.j[1:j]];g=m.w[j:]*x[m.j[j:]]
 print('linear',w@u/w.sum(),'res',g@r/g.sum())
 # Top positive fraction bound
 ii=(-r).argsort();s=np.cumsum(y[ii])
 for f in [.001,.00656,.08]:
  print('mean top',f,y[ii][s<=f]@r[ii][s<=f]/f)
 # Max over T distributions and conditional second design
 u0=m.w[1:j]/10.
 P=np.bincount(ij[:,0],y*np.maximum(r,0),minlength=len(u))/u0
 for factor in [0,.0002,.001,.003]:
  q=np.bincount(ij[:,0],y*np.maximum(r-factor,0),minlength=len(u))/u0
  W=np.zeros(len(m.j));W[1:j]=u0*(q/.08+factor)
  print('top conditional',factor,m.optimize(W)[0]/(3/37))
 print('raw P',u0@P)
if __name__=='__main__':report(Model(Cases(8,4)))

