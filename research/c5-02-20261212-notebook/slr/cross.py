from get81 import *
from math import lcm
def refs():
 c=json.load(open('063.json'))
 yield 63,c["v"],[F(y) for y in c["s"]]
 for c in json.load(open('../prior110/sources/data25010443'))['certificates']:
  yield c['n'],c['speeds'],[F(y,c['shift_den']) for y in c['shift_num']]
 for n in [65,67,79,80,82,83]:
  z=json.load(open(f'0{n}.json'))
  yield n,[v for v,y in z['runners']],[F(y) for v,y in z['runners']]
for n,v,s in refs():
 assert len(v)==len(set(v))==len(s)==n and all(type(a)==int and a>0 for a in v)
 D=lcm(*(x.denominator for x in s));ds=[int(D*x)%D for x in s]
 w,t=exact(v,ds,D,F(1,n+1))
 assert w<F(1,n+1) and covers(v,s,w)
 m=endpoints(v,ds,D,F(1,n+1))
 print(n,m,w,t,flush=True)
