from itertools import product
import json
from collections import Counter
a=json.load(open('Q8.json'))
E=a['Q8']
U=set(product(*E))
c=Counter()
for r in a['cases']:
 m=r['middles']
 U.remove(tuple(m))
 k=r['kill']
 if k=='same_middle':assert len(set(m))<6
 else:
    x,y=r['relation']
    assert len(set(x+y))==len(x)+len(y) and len(x)==len(y)==(1 if k=='collision' else 2)
    assert r['scale']!=0
    for v in range(8):
        lhs=sum((int(v in e)-3*int(v==p))*l for e,p,l in zip(E,m,r['multipliers']))
        rhs=r['scale']*(int(v in x)-int(v in y))
        assert lhs==rhs
 c[k]+=1
assert not U
print(c)
