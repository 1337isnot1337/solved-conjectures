# check whether 4*P_y+1 is a perfect square (P_y = primorial) for primes y up to a bound
import math, sys
N=int(sys.argv[1])
s=bytearray([1])*(N+1); s[0]=s[1]=0
for i in range(2,int(N**0.5)+1):
    if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
P=1; hits=[]
for p in range(2,N+1):
    if s[p]:
        P*=p
        X=4*P+1; r=math.isqrt(X)
        if r*r==X: hits.append((p,(r+1)//2))
print("primes y<=%d with primorial = e(e-1):"%N, hits)
