from mtest2 import *
from scipy.optimize import differential_evolution as de
bnds=[(1.,7.3),(1.,4.7),(0,.111),(0,1.),(0,1.),(0.,1.)]
def cand(x,hm):
 l,v,dd,f,J0,h0=x[:6]
 d=v*gam+dd
 h=gam+hm*h0*(d/v-gam)
 L=.5-d-1.5*(gam*(1+l)+h)
 C=d+np.maximum(0,L-2*d)*f
 J=J0*(1/3-d)
 return np.array([l,v,d,J,C,h]).T
def test(x,hm=0,typ=0,report=False):
 ar=cand(x,hm)
 z=model(ar,n=19)
 base=z['base']
 y=z['mx3'] if typ==0 else z['mx']
 if report:
  print('x',np.round(x.T[0],7),'cand',np.round(ar[0],7))
  print(' '.join(k+'='+str(round(z[k][0],7)) for k in ['mx3','mx','base','J','G','L','u','g','B0','Dm','dd','xs','xsum','ew','price','priceA','extra','priceC','spill','mspill','cost']if k in z),flush=True)
 return -y + np.maximum(0,-base)*.75
for j in range(12):
 hm=j%2;typ=0
 b0=bnds[:]
 b0[0]=(1.,3.6);b0[1]=(1.,2.9);b0[2]=(0,.067)
 if j%4>=2:b0[4]=(0,.35)
 if j%8>=4:b0[4]=(.35,1.)
 sol=de(test,b0,args=(hm,typ),seed=77+j,vectorized=True,maxiter=175,popsize=14,tol=.0005,polish=False,updating='deferred')
 print('round',j,round(sol.fun,8),flush=True)
 test(sol.x[:,None],hm,typ,True)

