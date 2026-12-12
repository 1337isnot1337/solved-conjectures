from sp import *
for n in range(3,9):
 N=n*(n-1)//2
 sstats=Counter()
 examples={}
 for l in open(f'{n}.txt'):
    s=l.strip();a=mat(n,s);ds=tuple(sorted(abs(2*x.bit_count()-n+1)for x in a));f=dp(n,a)
    x=f[-1];k=n//2
    while k and not valid(x//(Q+1)**k,N-k):
        k-=1
    sstats[k]+=1
    if k not in examples:examples[k]=(s,ds)
 print(n,sstats,examples,flush=True)

