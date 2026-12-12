from itertools import combinations,permutations
from collections import Counter
import struct
def edge(i,j):return j*(j-1)//2+i if i<j else i*(i-1)//2+j
Z=open('O5.dat','rb').read()
C=Counter()
with open('danger.npy','wb') as f:
 f.write(bytes(128))
 for n in range(6222):
  z=Z[n*10:n*10+10]
  a=b=0
  for i,j,k in permutations(range(5),3):
   x,y,w=z[edge(i,j)],z[edge(i,k)],z[edge(j,k)]
   if x!=y or x==w:continue
   if x<3 and w<3:a+=1
   if x==w+3:b+=1
  C[a!=0,b!=0]+=1
  f.write(struct.pack('<q',int(not (a or b))))
print(C)
