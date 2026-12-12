from orbit import *
Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
from collections import Counter
R=orbits(4)
def bad(G):
 for i,j,k in permutations(range(len(G)),3):
  a,b,c=G[i][j],G[i][k],G[j][k]
  if a==b and (a==c+3 or (a!=c and max(a,c)<3)):return True
 return False
def prepare():
 L=[]
 for q,z in enumerate(R):
  G=graph(4,z);n=len(rows(G));h=sum([tuple(a[z[u]] for u in e)==z for p,a,e in sym(4)])
  L.append((bad(G),n,h))
 print(len(R),Counter((x,z)for x,y,z in L),sum(b*b for a,b,c in L if a),sum(b*b for a,b,c in L))
 print(np.percentile([b for a,b,c in L],[0,10,50,80,100]))
 np.array(R,dtype='uint8').tofile('O4.dat')
 np.array(L,dtype='int32').tofile('R4.dat')
if __name__=='__main__':prepare()
