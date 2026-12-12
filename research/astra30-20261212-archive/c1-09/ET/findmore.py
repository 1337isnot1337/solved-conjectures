from itertools import *
from collections import Counter
import struct,sys
def e(i,j):
 if i>j:i,j=j,i
 return i+j*(j-1)//2
Z=open('O5.dat','rb').read()
S=open('S6.dat','rb').read()
def graph6(i):
 a,j=struct.unpack_from('<HH',S,24*i)
 h=list(Z[a*10:a*10+10])+[j//6**(4-k)%6 for k in range(5)]
 return [[h[e(j,k)] if j!=k else -1 for k in range(6)] for j in range(6)]
def uniq(G):
 return [(''.join(str(G[i][j])for j in range(len(G))if i!=j),i) for i in range(len(G))]
def twin(G):
 return [(i,j)for i,j in combinations(range(len(G)),2) if all(G[i][z]==G[j][z]for z in range(len(G)) if z not in {i,j})]
def bad(G):
 return any((a==b and (a==c+3 or(a<3 and c<3 and a!=c))) for i,j,k in permutations(range(len(G)),3)for a,b,c in [(G[i][j],G[i][k],G[j][k])])
if __name__=='__main__':
 import numpy as np
 R=np.fromfile('support.dat',dtype=np.int32).reshape(-1,565359).sum(axis=0)
 a=np.fromfile(sys.argv[1]+'.scores')
 sel=np.argsort(a*(R==0))
 for i in sel[:10]:
  G=graph6(i)
  print(i,round(a[i],4),''.join(str(G[r][s])for s in range(6)for r in range(s)),twin(G),bad(G))
