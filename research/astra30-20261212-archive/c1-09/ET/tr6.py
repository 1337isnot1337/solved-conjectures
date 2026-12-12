from integer5 import *
import sys,pickle
f=sys.argv[1]
P=triang(f)
with open(f+'.fl','wb')as ff:
 pickle.dump([(i,[(k,int(v.p),int(v.q))for k,v in L.items()])for i,L in P],ff)
