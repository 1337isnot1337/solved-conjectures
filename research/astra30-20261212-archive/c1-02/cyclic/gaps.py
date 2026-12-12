from itertools import combinations_with_replacement
import sys
p=int(sys.argv[1]); M=p**4+p**2+1
U=list(map(int,open('cyclic/U%d.txt'%p).read().split()))
A=[0]+U
if len(sys.argv)>2:
 d=int(sys.argv[2])
 C={y for x in U for y in (x, M-x)}
 U=sorted(x*d%M for x in C if sum((x*d*pow(p,2*k,M))%M for k in range(3))==M)
 A=[0]+U
buf=bytearray((2*M+7)//8)
for i,j in combinations_with_replacement(A,2):
 s=i+j
 buf[s//8]|=1<<(s%8)
bits=int.from_bytes(buf,'little')
L=0
for x in A:L|=bits<<x
mask=(1<<M)-1
assert (L|L>>M|L>>(2*M))&mask==mask
print('prefix by thirds',[(i, (mask & (L>>(i*M))).bit_count()) for i in range(3)])
missing=(~L)&mask
print('N',M,'missing',missing.bit_count(),'last',missing.bit_length()-1)
W=M//20
print('counts',[((missing>>(t*W))&((1<<W)-1)).bit_count() for t in range(20)])
print('misses at N-y',sum((missing>>(M-x))&1 for x in U))
print('low A',A[:5],'top A',A[-5:])
print('hi N-y forced',len([x for x in U if x>=M//2]))
for k in range(10):
 i=missing.bit_length()-1
 print('gap',i,'at delta',M-i)
 missing^=1<<i
