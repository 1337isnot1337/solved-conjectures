import pickle,time,sys
import numpy as np, scipy.sparse as sp
sys.path.insert(0,'ref')
from flag5_core import Flag5Model, EDGES5
from m3 import ix
Z=np.fromfile('O5.dat',dtype=np.uint8).reshape(-1,10)
col5=[tuple(int(z[ix(a,b)]) for a,b in EDGES5) for z in Z]
t=time.time()
model=Flag5Model(6,orbits=col5)
print('time',time.time()-t,'bal',model.A_bal.shape)
D={'v1':(sp.csr_matrix(model.S5_v1).T.tocsr(),model.v1_pair_mat,model.v1_pair_orbit_sizes)}
for name,b in model.v3_blocks.items():
 D[name]=sp.csr_matrix(b['S5']).T.tocsr(),b['pair_mat'],b['orbit_sizes']
for name,(S,P,o) in D.items():
 print(name,S.shape,S.nnz,P.shape,o.min(),o.max(), sorted(set(S.sum(0).A1)))
 assert (np.bincount(P.ravel())==o).all()
pickle.dump((model.A_bal,D),open('base5.pkl','wb'))

