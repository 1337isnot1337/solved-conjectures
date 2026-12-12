from sdp5 import *
Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
need=np.load('five_need.npy')
A=sp.load_npz('five_A.npz').tocsr(); M=sp.load_npz('flags.npz').tocsr()
A=sp.diags(1/np.sqrt((A.power(2)).sum(1).A1))@A
M=M*.07
X=np.load('last-p5.npy')
U=np.load('W6.npy')+np.load('W12.npy')
D=np.concatenate([((v[:,e<0]*e[e<0])@v[:,e<0].T).ravel()for H in blocks(M@X)for e,v in [la.eigh(H)]])
g=A.T@(A@X)+M.T@D
print('cert',X@g,g.min(),g.max(),np.sum(g[need]),sum((X-need)>1e-4),sum(U>0))
for mask in [X-need>1e-4,X-need<=1e-4,U>0,need]:
 print(np.percentile(g[mask],[0,10,50,90,100]))
for J in [np.argsort(-g)[:12],np.argsort(-X)[:14]]:
 for i in J:print(i,''.join(map(str,Z[i])),round(X[i],3),round(g[i],4),int(need[i]),int(U[i]))
