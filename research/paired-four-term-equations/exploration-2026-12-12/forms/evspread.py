from evcomp import *
import scipy
for a,b in [(1,2),(1,3),(1,4),(2,7),(3,11),(4,15),(7,27),(9,35),(10,39),(13,51),(19,75),(21,83),(31,123),(25,101)]:
 for n in [400,800,1600]:
  print(a,b,n,low(a,b,n),flush=True)
