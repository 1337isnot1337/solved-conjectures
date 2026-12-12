from exact import *
sys.path.insert(0,'../repo/results/shifted-lonely-runner-counterexamples')
from verify import covers
def asrow(a,D):
 items=[p.split(':') for p in a[6:]]
 v=[int(x)for x,y in items]
 d=[round(D*F(y))%D for x,y in items]
 return v,d
if __name__=='__main__':
 a=next(s.split() for s in open('out2')if s.startswith('82V_6_030 '))
 for D in [10**6,10**5,50000,25000,20000,10000,8192]:
  v,d=asrow(a,D)
  try:w,t=exact(v,d,D,F(1,82))
  except AssertionError: continue
  print(D,w,t,float(1/w),flush=True)
  assert covers(v,[F(x,D)for x in d],w)
  assert endpoints(v,d,D,F(1,82))==sum(v)
  json.dump(dict(n=81,speeds=v,shift_den=D,shift_num=d,gamma=str(w),time=str(t)),open(f'81-{D}.json','w'))
