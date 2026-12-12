from b9 import *
# positions 0x 1y 2z 3xy 4x/Y 5zy 6z/Y 7x/Z
O=[(0,1,2,3,4,5,6,7),(2,1,0,5,6,3,4,7),(0,1,2,4,3,6,5,7),(2,1,0,6,5,4,3,7)]
T=[(0,1,3),(0,1,4),(0,2,7),(1,2,5),(1,2,6),(3,5,7),(4,6,7)]
def inp8():
 print(8,len(O),len(T))
 for p in O:print(*p)
 for p in T:print(*p)
 for p in product(range(6),repeat=3):print(int(p in OK),end=' ')
 print()
def run8():
 import b9
 def orbit(t):return sorted(set(pts(p,t) for p in O))
 b9.orbit=orbit
 X=arrays(8);stamp('size',X.shape)
 blocks=[]
 # every independent variable after 4th or 3rd
 for t in [(0,1,3,4,2),(0,1,3,4,5),(0,1,3,4,7),(3,5,7,0),(3,5,7,1),(3,5,7,4),(3,5,7,6),(0,),(1,),(3,),(7,)]:
  p,a=redmat(X,t,red)
  stamp(t,a.shape,a.nnz)
  blocks.append(a)
 # all triples have same distribution up to reversal/rotation
 D,P=obs(X,T[0],red)
 for t in list(dict.fromkeys(min(orbit(q)) for h in T for q in permutations(h))):
  D,V=obs(X,t,red);blocks.append(normrows(P*len(orbit(t))-V*len(orbit(T[0]))))
 # any non-circuit triangle at a time
 F=VECT=np.array([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,-1,0],[0,1,1],[0,-1,1],[1,0,-1]])
 for t in combinations(range(8),3):
  if t==min(tuple(sorted(v)) for v in orbit(t)) and abs(np.linalg.det(F[list(t)]))>.5:
   blocks.append(redmat(X,t,red)[1])
 # uniform per pair including ambiguous determinant pairs
 for t in combinations(range(8),2):
  if t==min(tuple(sorted(v)) for v in orbit(t)):blocks.append(redmat(X,t,red)[1])
 B=sp.vstack(blocks).tocsr();B.eliminate_zeros()
 stamp('eq',B.shape,B.nnz)
 sp.save_npz('lin8.npz',B)
 res=solve(np.zeros(len(X)),B,verbose=True,time_limit=400)
 stamp('lp',res.message)
if __name__=='__main__':
 if len(sys.argv)>1:inp8()
 else:run8()
