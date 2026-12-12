from eql import *
import pickle
f='faceB';m=np.zeros(len(X),bool);m[np.load(f+'.z.npy')]=True
T,j,V=equations(m);Y=np.fromfile(f+'.dat');d=Y[V]
print('eq',T.shape,max(abs(T@d)),max(abs(Y[H]-Y)),len(V),len(j),flush=True)
h=np.fromfile(f+'.raw',dtype=np.int32)
print('indices',h[:6],max(abs(V-h[-h[1]:])),flush=True)
P=pickle.load(open(f+'.fl','rb'))
errs=np.array([d[i]-sum(d[k]*a/b for k,a,b in L)for i,L in P])
print('errp',np.quantile(abs(errs),[.001,.5,.75,.9,.99,1]),np.argmax(abs(errs)),flush=True)
z=d.copy()
for i,L in reversed(P):z[i]=sum(z[k]*a/b for k,a,b in L)
print('back',np.quantile(abs(z-d),[.001,.5,.75,.9,.99,1]),max(abs(T@z)),flush=True)
