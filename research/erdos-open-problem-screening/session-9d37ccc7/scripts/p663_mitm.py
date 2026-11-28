# Least n>=1 such that every prime p<=y divides (n+1)...(n+k)  (k fixed), via meet-in-the-middle over CRT residues.
import math, sys, bisect, itertools, time
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]
PR=primes_upto(2000)
def sums(group, M, k):
    vals=[0]
    for p in group:
        Ep=(M//p)*pow(M//p,-1,p) % M
        res=[(-i)%p for i in range(1,k+1)]
        vals=[(v+r*Ep)%M for v in vals for r in res]
    return vals
def least_n(k, npr):
    ps=[p for p in PR[:npr] if p>k]
    M=math.prod(ps)
    # balance halves by count
    g1=ps[0::2]; g2=ps[1::2]
    S1=sums(g1,M,k); S2=sorted(set(sums(g2,M,k)))
    best=None
    mn2=S2[0]
    for s1 in S1:
        j=bisect.bisect_left(S2, M-s1)
        if j<len(S2):
            c=s1+S2[j]-M
            if c>=1 and (best is None or c<best): best=c
            # if c==0, need next one
            if c==0 and j+1<len(S2):
                c2=s1+S2[j+1]-M
                if best is None or c2<best: best=c2
        c=s1+mn2
        if 1<=c<M and (best is None or c<best): best=c
    return best, M
if __name__=='__main__':
    k=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3])
    for npr in range(lo,hi+1):
        t=time.time()
        n,M=least_n(k,npr)
        y=PR[npr-1]; P=math.prod(PR[:npr])
        # verify
        prod=math.prod(n+i for i in range(1,k+1)); assert prod%P==0
        th=math.log(P); ln=math.log(n)
        j=0
        while prod%PR[j]==0: j+=1
        q=PR[j]
        npat=sum(1 for p in PR[:npr] if p>k)
        heur=math.log(M)-npat*math.log(k)
        print(f"k={k} pi={npr:2d} y={y:4d} ln n={ln:8.2f}  ln M - #p*ln k={heur:8.2f}  q={q:4d} q/ln n={q/ln:6.4f}  t={time.time()-t:.1f}s  n={n if n<10**30 else '...'}", flush=True)
