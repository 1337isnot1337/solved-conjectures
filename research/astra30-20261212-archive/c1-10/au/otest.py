import numpy as np
s=4/3;u=309/500*1.3;v=1.3;r=(14/15)**6;t=(14/15)**7;h=15/16
def ort(u):return np.array([[1,-u],[u,1]])/np.sqrt(1+u*u)
G=ort(u)@np.diag([1,r])@ort(u).T
C=ort(u)@np.diag([1,t])@ort(v).T
J=np.linalg.solve(G,C); m=np.diag(J.T@C)
p=2*s/(s+1);w=J/C**(p-1)
f=ort(u)@np.diag([1,np.sqrt(r)])@np.array([1,h])/np.sqrt(1+h*h)
hs=np.maximum((np.abs(f)**p)@w,0)**(s+1)
print(C,J,m,w,f,hs,(f@f)**s)
for j in [0,1]:
 l=J[:,j]/C[:,j]
 print(j,m[j]**(1-s)*(f@J[:,j])**(2*s),(f@J[:,j])**2*max(f**2@l,0)**(s-1))
j=1
for d in [1,1.1,1.2,4/3]:
 print(d,np.sum(m[j]*0+C[:,j]*J[:,j]*(f*(f@J[:,j])/C[:,j]*(f**2@l)**(d-1))**(s/d)))
