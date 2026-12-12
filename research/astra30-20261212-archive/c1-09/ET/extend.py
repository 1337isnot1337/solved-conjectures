from peel6 import *
import sys
f=sys.argv[1];g=np.fromfile(f+'.scores');I=np.load(f+'.z.npy');seen=np.zeros(len(g),bool);seen[I]=True
T=np.fromfile('danger.npy',dtype=np.int64,offset=128);b=(T[X]==0).any(axis=1)
for c in [0,.0001,.0002,.00028,.000299,.00031,.0004,.0005,.001,.002,.005]:
 u=np.flatnonzero((~seen)&(g<c));j,d=peel((g<c)|seen,True,False)
 print(c,len(u),'ext',len(j),len(np.unique(X[j])),sum(b[j]),np.min(g[(~seen)&(g>=c)]),flush=True)
print('mono',g[0],flush=True)
