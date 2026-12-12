from covh import *
from nocat import trans
types,g,mu,C,M=compute(39,9)
Q=np.stack([M[3,3,j]for j in range(4)],axis=1)@trans(9,3,3)[1][1]
for j in range(2,21):
 ids=[i for i,t in enumerate(types)if t[0]==j]
 if not ids:continue
 print(j,len(ids),round(min(Q[ids]),6),round(max(Q[ids]),6),types[ids[np.argmax(Q[ids])]])

