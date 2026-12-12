from marked import *
def extra():
 def side(x):return np.where(Z(x)==1,1,-1)
 def vals():
  a=I(0)
  b=E(0,N-2);d=E(0,N-1)
  yield a
  yield b*a
  yield b*d*a
  yield b*d*a*side(N-2)*side(N-1)
 yield tuple(local(N-2,vals,True,True))
 def locv():
  a=I(0)
  b=E(0,N-4);d=E(0,N-3)
  yield a
  yield b*a
  yield b*d*a*side(N-4)*side(N-3)
  yield b*d*a*side(N-4)*side(N-3)*E(0,N-2)*E(0,N-1)*side(N-2)*side(N-1)
 yield tuple(local(N-4,locv,True,True))
def em():
 f=Path(prefix+'-mom')
 if f.exists():
  with open(f,'rb') as h:return pickle.load(h)
 e=list(extra())
 with open(f,'wb') as h:pickle.dump(e,h,protocol=5)
 return e
def moments(mm=.08):
 (q,d,d2,s2),(m,p,h2,h4)=em()
 yield s2-d2+4*mm*d-4*mm**2*q
 yield d2-2*mm*d-s2
 for t in np.arange(1,25)/50.:
  yield t**3*(p-2*mm*m)-1.5*t*t*h2+.5*h4
if __name__=='__main__':
 note('rows',sp.vstack(list(moments())).shape)
