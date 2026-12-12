import sys, pickle
import numpy as np
q=int(sys.argv[1])
fam,rels,desc,y=pickle.load(open('g%d.1'%q,'rb'))
for j,(m,C,M) in enumerate(fam):
 H=sum((l*np.outer(v,v) for (i,v),l in zip(desc,y) if i==j and l>1e-10),np.zeros((len(C),len(C))))
 if np.trace(H)>1e-4:
  print(m,C, np.linalg.eigvalsh(H)[-3:])
  print('diag', ' '.join('%.4f'%a for a in np.diag(H)))
