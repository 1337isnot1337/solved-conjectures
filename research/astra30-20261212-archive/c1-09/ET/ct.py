from comm5 import *
A,C,cls=matrices()
G=np.load('cs20123.npy')
P=np.load('TW.npy');Q=np.load('plus.npy')
Z=np.fromfile('O5.dat',dtype=np.uint8).reshape(-1,10)
N=np.load('five_need.npy')
print('TW',sum(P>0),'bad',sum(G<-.001),sum((G<-.001)&N),'required total',sum(G[N]>0.2))
print('res',np.max(abs(C@P)),np.max(abs(A@P)))
for i in np.argsort(G)[:10]:print(i,''.join(map(str,Z[i])), round(G[i],4),N[i],int(Q[i]))
