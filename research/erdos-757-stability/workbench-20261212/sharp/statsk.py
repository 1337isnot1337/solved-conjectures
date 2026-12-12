from pot import *
import itertools
C=Counter();L=Counter();E={}
for n,m,t,H in cases11():
 k=5*n+3*m+2-18*t
 if k>4 or twin(H):continue
 d=de(H);l=[p for p in d if d[p]==1]
 if not l:continue
 edges=[next(e for e in H if p in e) for p in l]
 a=tuple(sorted(tuple(sorted(d[p] for p in e))for e in edges))
 C[k,n,max(d.values()),a]+=1
 if len(l)==1:
  z=l[0];u,v=edges[0]-{z}; D=dict(d)
  ws=set().union(*(e for e in H if z not in e and ({u,v}&e)))-{u,v}
  w=tuple(sorted(D[x]-sum(j in e and x in e for e in H for j in (u,v)) for x in ws))
  L[k,n,a,w]+=1
  E.setdefault((k,n,a),H)
print(C)
print(L.most_common(26))
for v,H in E.items():
 if v[0]<2: print(v,' '.join('.'.join(map(str,sorted(e))) for e in H))
