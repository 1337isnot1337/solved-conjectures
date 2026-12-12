import numpy as np
for r in [8.334,9,10,11,12,13,14,15,16,17,18,20,25,30,40,50,60,100,200]:
 z=np.arange(0,15.001,.01)
 b=np.arange(.01,16.1,.02)[:,None]
 c0=(393+(25-3*z)*b)/490
 c1=z*(15-z)/(14*r)
 e1=(225-14*b-28*c1)/168
 e2=(225-(r+2)*b-111*c1)/96
 e3=(225-9*b-72*c1)/129
 cap=((15+z)*b+210*c1+280*np.minimum(np.minimum(e1,e2),e3))
 cap[(np.minimum(np.minimum(e1,e2),e3)<0)| (r*b>225)]=-1
 i,j=np.unravel_index(cap.argmax(),cap.shape)
 print(r,round(cap[i,j],2),round(b[i,0],2),z[j],round(c1[j],3))
