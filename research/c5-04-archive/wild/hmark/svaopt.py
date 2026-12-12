from svopt import *
def basic(path):
 for t,z,w in parse(path):
  c=z*1e-14
  M={k:(h*1e-14,*[1.e-14*((579-u)*(2*h-z)+v)for u in [1,2,3]]) for k,(h,v,b)in w.items()}
  yield t,c,M
if __name__=='__main__':
 for p,z,w in basic(sys.argv[1]):
  Z=single(p,z,w)
  if Z==None:print('root',p,'raw',z*1482)

