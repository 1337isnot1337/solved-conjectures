from extmetric import *
def search(w, total):
 rng=np.random.default_rng(1655); hist={}
 # Use simple cycles length at most four plus all length three with repeats
 blocks=[np.array(list(I.combinations_with_replacement(range(9),k)) if k==2 or k==3 else list(gen_cycles(k,k))) for k in [2,3,4]]
 cyc=np.vstack([]) if False else [tuple(z) for b in blocks for z in b]
 M=vw(cyc)
 x=np.array(E)
 for l in range(total):
  d=dist(rng.integers(0,6,9))
  aa=d[x[:,0,None],x[:,0]]+d[x[:,1,None],x[:,1]];bb=d[x[:,0,None],x[:,1]]+d[x[:,1,None],x[:,0]]
  f=.5*np.minimum(aa,bb);g=.5*np.abs(aa-bb);h=(aa<bb).astype(int)
  c=np.concatenate([f[b,np.roll(b,-1,1)].sum(1)+g[b,np.roll(b,-1,1)].min(1)*(h[b,np.roll(b,-1,1)].sum(1)%2) for b in blocks])
  r=linprog(-c,A_eq=M,b_eq=w,bounds=(0,None))
  v=-r.fun-w@d[x[:,0],x[:,1]]
  hist[round(v,4)]=hist.get(round(v,4),0)+1
  if v>1e-6:
   print('bad',v,d.tolist(),[(cyc[j],round(xx,3)) for j,xx in enumerate(r.x) if xx>1e-6]);return
 print('hist',sorted(hist.items())[-10:])
if __name__=='__main__':search(np.ones(9),3000)
