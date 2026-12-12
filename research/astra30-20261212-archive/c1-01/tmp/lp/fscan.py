from parHF import *
from hfast import passes
best=[]
for l in np.arange(1.,3.7,.025):
 e=2*(.5-u)/l
 for d in np.arange(.0241+2*e,.083,.001):
  m=(1+d)/2
  for fr in np.arange(.4,1.001,.015):
   z=(l,m,fr)
   if not passes(z):continue
   a=table(z)
   if len(a):best.append([*z,len(a),min(a[:,0]),max(a[:,0]),min(a[:,1]),min(a[:,4])])
if best:
 print(len(best),np.min(best,axis=0),np.max(best,axis=0))
 print(np.round(sorted(best,key=lambda z:-z[3])[:5],6))
else:print('none')
np.savetxt('fscanout',best)
