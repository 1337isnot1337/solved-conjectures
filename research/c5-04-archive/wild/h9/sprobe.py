from srun import *
from resource import getrusage
val,sy,L=trial(39,36,(4,)+(2,)*8,9,'E',3)
print('bands',[(a,np.round(v@sy.primal,7).tolist())for a,v in sy.bandres.items()])
print('weights',[(i+28,round(t,5))for i,t in enumerate(L[9].dist@sy.primal) if t>1e-4])
print('mem',getrusage(0).ru_maxrss)
