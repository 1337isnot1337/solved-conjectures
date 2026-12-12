from cface import *
A=sp.vstack(matrices()[:2],format='csr')
T=np.load('cs20123.npy')<.99999;Y=np.load('facecm504y.npy');G=np.load('facecm504g.npy')
for i in range(10):
 T|=G<.099999
 np.save('faceT',T)
 if len(G[T])>1700:break
 if solve(A,T,Y,'ci',iterations=350):break
 G=np.load('facecig.npy');Y=np.load('faceciy.npy')
 if np.min(G[~T])>=.099999:break
