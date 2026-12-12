import pickle,sys
from collections import defaultdict,Counter
import numpy as np
import m3
sys.path.insert(0,'ref')
from flag5_core import EDGES5,Flag5Model
Z=np.fromfile('O5.dat',dtype=np.uint8).reshape(-1,10)
v=object.__new__(Flag5Model);v.m=6;v.num_types=len(Z)
v.orbits=[tuple(int(z[m3.ix(a,b)]) for a,b in EDGES5)for z in Z]
v._build_balance_matrices()
A,D=pickle.load(open('base5.pkl','rb'))
assert (v.A_bal==A).all()
mp,E,P,R,U=pickle.load(open('m3.pkl','rb'))
g=dict(vars(m3));g['idx']={};g['trip']={}
s=open('m3.py').read().split("if __name__")[0]
s=s.replace('   E+=sorted(eq)','''   for (x,y,j,c),row0 in row.items():
    key=tuple(sorted((k,v0)for k,v0 in row0.items()if v0))
    if key not in idx:idx[key]=(n,h,T[x],T[y],j,c)
   trip[n,h]=(T,look,joint,sym)
   E+=sorted(eq)''')
exec(s,g)
assert g['build']()==(mp,E,P,R,U)
labels=[g['idx'][e]for e in E]
pickle.dump((v.gammas,labels,g['trip'],v.B_bal),open('layout.pkl','wb'))

