import numpy as np
k=3-2*np.sqrt(2)
s=np.linspace(k,1,501)
for a in [.6,.625,2/3,.72,.8,.9,.99,1,1.1,1.3,1.49,1.5,1.500001,1.6,1.7,1.8,2,2.5,3,4,5,6,7,10,15,20]:
 u=np.arange(1,1+int(a*3)-int(np.ceil(2*a/3)))[:,None]
 if not len(u): continue
 v=2*a/3
 w=np.arange(2,26)[:,None]
 m=np.max((s*w-2)/w**2,axis=0)
 bound=a/3*(s*(2-v%1*(1-v%1)/v)-(1-s)/u)+(a*a-a*(u+v)/3)*m
 res=np.max(bound,axis=0)-a*(s-k)+k
 i=res.argmin()
 print(round(a,5),round(res[i],6),round(s[i],4),u[bound[:,i].argmax(),0])
