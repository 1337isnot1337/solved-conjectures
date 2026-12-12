from extmetric import *
def rigidmetric(d,w):
 x=np.array(E)
 u=d[x[:,0],x[:,1]]
 a=d[x[:,0,None],x[:,0]]+d[x[:,1,None],x[:,1]]; b=d[x[:,0,None],x[:,1]]+d[x[:,1,None],x[:,0]]
 f=.5*np.minimum(a,b);g=.5*np.abs(a-b);h=(a<b).astype(int)
 # 2 and 3 cycles only
 c=np.concatenate([f[blk,np.roll(blk,-1,1)].sum(1)+g[blk,np.roll(blk,-1,1)].min(1)*(h[blk,np.roll(blk,-1,1)].sum(1)%2) for blk in blocks])
 r=linprog(-c,A_eq=M,b_eq=w)
 val=-r.fun-w@u
 return val, tuple(cyc[i] for i in np.where(r.x>1e-6)[0]), (-M.T@r.eqlin.marginals-c)
blocks=[np.array(list(I.combinations_with_replacement(range(9),k))) for k in [2,3]]
cyc=[tuple(int(a) for a in z) for b in blocks for z in b]
M=vw(cyc)
if __name__=='__main__':
 for w in ([3]*6+[4]*3,[1]*9):
  for n,d in generate():
   val,zz,h=rigidmetric(d,w)
   print(n,round(val,3),sum(h<=1e-6),zz if abs(val)<1e-6 and n in ('(0, 2)','(0, 1)','(2, 3)','b(0, 1)','b(0, 2)','b(2, 3)') else '')
