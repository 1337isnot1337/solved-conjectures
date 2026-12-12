from sdp5 import *
A=sp.load_npz('flags.npz')
for x in ['W6','W12','feas_inequality','last-p5']:
 X=np.load(x+'.npy')
 T=orbits(3)
 t={''.join(map(str,v)):round(float(H.sum()*len(set(tuple(a[v[i]] for i in e)for p,a,e in sym(3)))/X.sum()/720),5) for H,v in zip(blocks(A@X),T)}
 print(x,t,flush=True)
