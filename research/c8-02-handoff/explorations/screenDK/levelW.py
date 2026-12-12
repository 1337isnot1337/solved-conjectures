import numpy as np, networkx as nx,itertools as it
def mat(g):
 n=len(g)
 vs=sorted(g)
 a=nx.to_numpy_array(g,nodelist=vs)+np.eye(n)
 h=nx.complement(g)
 d={}
 for c in nx.enumerate_all_cliques(h):
  if len(c)<3:continue
  d.setdefault(len(c),[]).append(c)
 return a,list(d.values())
def objective(x,a,cliques):
 q=x/(x@a.T)
 y=0
 for C in cliques:
  mass=x[:,C].prod(-1)
  inc=(a[C].sum(axis=1)>0)
  phi=(mass* (q@inc.T)).sum(-1)/mass.sum(-1)-len(C[0])
  m=phi.argmax()
  if phi[m]>1e-8:
   return x[m],len(C[0]),phi[m]
def probe(g,c):
 a,cc=mat(g)
 x=np.exp(np.random.uniform(-c,c,(60,len(g))))
 r=objective(x,a,cc)
 if r is not None:
  print('bad',list(g.edges()),r);return True
for g in nx.graph_atlas_g():
 if len(g)>4 and probe(g,6):break
else:print('weighted atlas sampled ok')
for i in range(6000):
 n=np.random.randint(7,16)
 if probe(nx.gnp_random_graph(n,np.random.uniform(.16,.94)),np.random.choice([1,4,8])):break
else:print('weighted random ok')
