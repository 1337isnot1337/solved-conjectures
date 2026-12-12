import numpy as np,warnings
from scipy.optimize import linprog
warnings.filterwarnings('ignore')
def phase(p=.29,t=.36,m=.08,q=53,detail=False):
 z=np.arange(q//2+1)/q
 w=np.where((z==0)|(z==.5),1.,2.)/(p*q)
 D=np.arange(1,len(z))
 F=np.cos(2*np.pi*D[:,None]*z[None,:])
 if q%2==1:w[len(z)//1-1]=2./(p*q)
 floors=2*m/p-1
 Y=np.array([1.-4.*np.minimum((k*z)%1,(-k*z)%1) for k in D])
 A=[F,-Y,-F+F[0]]
 b=[[t]*len(D),[-floors]*len(D),[0.]*len(D)]
 # trianglefree on all differences => w/(...). For i with positive mass every two fibers bound
 # require convolution nonnegative via each 2: a_j>=0 and sections.
 r=linprog(F[0],A_ub=np.vstack(A),b_ub=np.concatenate(b),A_eq=np.ones((1,len(z))),b_eq=[1.],bounds=list(zip(w*0.,w)),method='highs',options={'threads':1})
 if r.success:
  if detail:print((F@r.x)[:7].round(3))
  return -r.fun
 return -1
if __name__=='__main__':
 for t in (.22,.30,.35,.4,.45,.50):
  print('t',t)
  a=[phase(t=t,q=q) for q in range(2,51)]
  print(np.round(a[:18],4),np.argmax(a)+2,max(a),max(a[18:]),flush=True)
