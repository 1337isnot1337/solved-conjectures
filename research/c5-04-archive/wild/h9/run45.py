import pickle,sys
sys.path.insert(0,'exact')
from pairs import *
er,forms=pickle.load(open('form45.dat','rb'))
values,ntypes,best=obstruction(forms,er)
print(ntypes,[(key, float(v),c) for key,(v,c) in best.items()])
v={int(m):F(int(s),10**12) for m,s in map(str.split,open('../h7/l45_24.tsv'))}
print('minimum',min((float(v[m]-values[m]),m)for m in v))
pickle.dump((values,ntypes,best),open('value45.dat','wb'))
