from shapes import *
from itertools import chain
openN=[69,86,70,87,63,62,71,72,61,88,60,59,89,90,73,74,75,76,77,78,79,91,92,93,94,95]
def pack(N,key,b,remove,bud=120):
 if remove not in b:return
 c=b.copy();del c[remove]
 run(f'{N}{key}Z{remove}',N-1,c,eps=1.0001,bud=bud)
if __name__=='__main__':
 for x in (0,1,2,3,4,5,6):
  for N in openN:
   T='M'if N<80 else 'V'
   b=mv(N,T,2,.5)
   if N-x in (80,64):continue
   pack(N,T,b,2*(N-x))
