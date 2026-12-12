from color5 import *
from dprep import q
from fractions import Fraction
y=np.rint(np.load('pch4.npz')['y']*100000000).astype(np.int64)
z=np.load("pch4.npz")
eq=z['c'][:-11].astype(np.int64)*100000000-q.A.astype(np.int64).T@y[:len(q.b)]
i=len(q.b)
tt=[Fraction() for _ in range(11)]
for k in (5,4,3,2):
 D=data(k,q)
 p=y[i:i+D.shape[0]]
 eq-=D[:,:-11].astype(np.int64).T@p
 h=comb(15,k)*(15-k)
 cube=np.rint(-D[:,-11:].toarray()*h/105).astype(np.int64)
 assert np.all(cube.sum(axis=0)==h)
 for j,n in enumerate(cube.T@p):tt[j]+=Fraction(int(n),h)
 i+=len(p)
L=defaultdict(lambda:10**20)
for key,j in q.col.items():
 t=(key[0],len(key))
 L[t]=min(L[t],int(eq[j]))
bd=int(q.b@y[:len(q.b)])+sum(L.values())
print('path lower from column minima',bd)
print(list(zip(cycles,tt)))
print('minimum',min(tt),'rechecked lower',(bd+105*min(tt))*5005/100000000)
assert (bd+105*min(tt))*5005>29*100000000
