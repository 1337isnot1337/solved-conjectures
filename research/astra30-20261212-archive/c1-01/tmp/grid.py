import numpy as np,sys,math
from scipy.optimize import minimize
from itertools import product
N=12.842
def obj(v,par):
 S,Y=v;A,B,b,e,M=par
 R=A+b;V=B+e
 H=N-S-Y
 C=2+R*S+V*Y
 L=C+H;F=S*(C+H*R);J=Y*(C+H*V)
 return .75*(L+F+J)-H*(S*A+Y*B+M*S*Y)-(J-F)**2/(16*L)
def pars(points):
 h=[(x,x) for x in points]+list(zip(points,points[1:]))
 return np.array([(x*y,1-(x+y)/2)for x,y in h])
def tests(n,k=None):
 ps=pars(np.linspace(0,1,n+1));qs=pars(np.linspace(0,1,(k or n)+1))
 a,b,d,e=np.ix_(np.arange(len(ps)),np.arange(len(qs)),np.arange(len(ps)),np.arange(len(qs)))
 A=1-ps[a,0];B=1-ps[d,0]
 M=A*B-ps[a,1]*qs[b,1]*ps[d,1]*qs[e,1]
 par=[A,B,qs[b,0],qs[e,0],M]
 gridvals=np.full(M.shape,100.)
 for S,Y in [(1.3,4.125),(2.4,2.4),(2.,2.8),(1.6,3.5)]:
  gridvals=np.minimum(gridvals,obj([S,Y],par))
 i=np.unravel_index(np.argmin(gridvals),M.shape)
 j=np.broadcast_arrays(*par)
 p=[x[i]for x in j]
 print(n,k,np.count_nonzero(gridvals<-.001),np.round(i,3),np.round(p,5),np.round([ps[i[0]],qs[i[1]],ps[i[2]],qs[i[3]]],4).reshape(-1),round(gridvals[i],6),flush=True)
if __name__=='__main__':
 for n in (2,3,4,5,6,7,8,10,12,16):tests(n)
