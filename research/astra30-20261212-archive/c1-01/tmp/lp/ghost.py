from fine import *
from aug import aug
e=.005
f=glitch(H,e)
for flags in ['','s','o','m','d','f','smofd']:
 pr=aug(f,alpha=.3,T=T,flags=flags)
 print('flag',flags,flush=True)
 z=primal(pr,flags=='')
 print(int(z is not None),flush=True)
