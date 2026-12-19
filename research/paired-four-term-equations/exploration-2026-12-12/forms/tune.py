import numpy as np
from pweight import params
for a,b in [(1,5),(1,6),(1,7),(1,8),(2,9),(2,11),(3,13),(3,14),(3,16),(4,19),(4,21),(10,41),(10,43),(10,49),(9,46),(10,51),(30,151)]:
 test,_=params(a,b,128)
 r=b/a
 lst=[]
 for tau in [.25,.40,.5,.6,.7,.8]:
  for k in [.35,.6,.8,.9,.97]:
   for j in [.0001,.01,.05,.15,.5,1]:
    z=test(lambda t,A,B,L:tau*L-(2*k/r)*(np.sin(np.pi*a*t)**2)/(np.sin(np.pi*b*t)**2+j))
    lst.append([z[1],tau,k,j,z[2],z[0]])
 print(a,b,round(r,3),np.round(min(lst),4),flush=True)
