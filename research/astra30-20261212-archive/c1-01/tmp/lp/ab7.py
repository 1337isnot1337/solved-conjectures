from ab6 import *
for z in ['xcDX','xCDX','xcX','xDfX']:
 print(z,batch(z),flush=True)
 avoid=[]
 for key in ['z','A','price','pair','edge','mp','q','rv','p','dp','dn']:
  if key=='p':continue
  st=batch(z,avoid+[key])
  if st==[2]*len(pr):avoid.append(key)
  else:print(key,st,flush=True)
 print('final',z,avoid,flush=True)
 if z=='xCDX':break
