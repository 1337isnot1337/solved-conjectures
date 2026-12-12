import numpy as np, itertools as it, networkx as nx, math, pickle
q=8
F3=[sum(1<<i for i in a) for a in it.combinations(range(q),3)]
F4=[sum(1<<i for i in a) for a in it.combinations(range(q),4)]
A=np.array([[(i&j).bit_count()==1 for j in F3] for i in F3],float)
B=np.array([[(i&j).bit_count()==1 for j in F4] for i in F3],float)
A*=.2928/A.sum()/ (.1952/len(F3))
B*=.7072/2/B.sum()/math.sqrt(.1952/len(F3)*.1067/len(F4))
G=nx.Graph(); G.add_nodes_from(range(len(F3))); G.add_edges_from([(i,j) for i,j in it.combinations(range(len(F3)),2) if F3[i]&F3[j]])
def spectral(m):
 return float(np.linalg.eigvalsh(m)[-1])
cs=[];best=0
for C in nx.find_cliques(G):
 possible=[k for k,v in enumerate(F4) if all(v&F3[j] for j in C)]
 D=[];choices=[]
 for k in possible:
  j=len(F4)-1-k
  if j not in possible:D.append(k)
  elif j>k:choices.append((j,k))
 P=A[np.ix_(C,C)]
 Q=B[np.ix_(C,D)]
 Z=B[np.ix_(C,[k for s in choices for k in s])]
 gram=P+Q@Q.T
 bound=spectral(gram+Z@Z.T) if choices else spectral(gram)
 cs.append((bound,len(C),len(choices),C,D,choices))
print('num',len(cs),flush=True)
import collections
print(collections.Counter((k,r,round(b,4)) for b,k,r,*_ in cs).most_common(20),flush=True)
for b,k,r,C,D,cc in sorted(cs,reverse=True):
 if b<=best+1e-8:break
 P=A[np.ix_(C,C)];Q=B[np.ix_(C,D)];gram=P+Q@Q.T
 if r>12:continue
 for ls in it.product(*cc):
  Z=B[np.ix_(C,ls)]
  test=spectral(gram+Z@Z.T)
  if test>best+1e-7:
   best=test
   print('best',test,k,r,[F3[i] for i in C],[F4[i] for i in D+list(ls)],flush=True)
