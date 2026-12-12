from b3 import *
def observed(X,ps,fn):
 D={};rows=[]
 codebook=np.array([D.setdefault(fn(tuple(x)),len(D))for x in product(range(6),repeat=len(ps[0]))])
 for p in ps:rows.append(codebook[code(X,p)])
 v=sp.csr_matrix((np.ones((len(rows)*len(X),)),(np.concatenate(rows),np.tile(np.arange(len(X)),len(rows)))),shape=(len(D),len(X)))
 return list(D),v
@cache
def sym(q):
 a,b,c,d=q[:4]
 return min(red(f+q[4:])for f in [(a,b,c,d),(b,a,c,d),(a,b,d,c),(b,a,d,c)])
@cache
def sym4(q):
 a,b,c,d=q[:4]
 return min(red(f+q[4:])for f in permutations([a,b,c,d]))
@cache
def sym3(q):return min(red(f+q[3:])for f in permutations(q[:3]))
def orbit(t):return sorted(set(pts(p,t) for p in frames(9)))
def obs(X,t,fn):
 return observed(X,orbit(t),fn)
def redmat(X,t,fn):
 D,P=obs(X,t,fn)
 E={};N=np.zeros((len(D),len(D)))
 N={} # number of final assignments
 for f in D:
  h=f[:-1]
  if h in N:continue
  N[h]=Counter(fn(h+(i,)) for i in range(6))
 M=sp.lil_matrix((len(D),len(D)))
 for i,f in enumerate(D):
  for j,g in enumerate(D):
   if f[:-1]==g[:-1]:M[i,j]=6*(i==j)-N[f[:-1]][f]
 return P,normrows(M.tocsr()@P)
def run():
 X=arrays(9)
 blocks=[]
 for t in [(0,1,3,4,2),(0,1,3,4,5),(0,1,3,4,7)]:
  p,a=redmat(X,t,red)
  stamp(t,a.shape,a.nnz)
  blocks.append(a)
 # force uniform on axes and edges
 for t in [(0,),(3,)]:
  q,a=redmat(X,t,red);blocks.append(a)
 # all forms a+b=c have same distribution
 D,T=obs(X,(0,1,3),sym3);D2,T2=obs(X,(3,5,8),sym3)
 blocks.append(normrows(T*len(orbit((3,5,8)))-T2*len(orbit((0,1,3)))))
 # force independent third coordinate off this plane
 for t in [(3,5,8,0),(3,5,8,1),(3,5,8,4),(3,5,8,6)]:blocks.append(redmat(X,t,red)[1])
 # uniform over independent triples
 for t in combinations(range(9),3):
  if t==min(orbit(t)) and abs(np.linalg.det(V[list(t)]))>.5:
   blocks.append(redmat(X,t,red)[1])
 B=sp.vstack(blocks).tocsr();B.eliminate_zeros()
 stamp('eq',B.shape,B.nnz)
 sp.save_npz('lin9.npz',B)
 res=solve(np.zeros(len(X)),B,verbose=True,time_limit=220)
 stamp('lp',res.message)
if __name__=='__main__':run()
