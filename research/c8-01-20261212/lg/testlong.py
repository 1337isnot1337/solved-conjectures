from collections import Counter
from sys import argv
def bad(d,c,b,n,*rev):
    bs=[d]+[d-1-x for x in reversed(rev)]+[b,0]
    cs=[0]+[1]*len(rev)+[1,c]
    a=[d-x-y for x,y in zip(bs,cs)]
    v=[1]+[0]*(len(bs)-1)
    for j in range(1,224):
        v=[u*v[i-1]+l*v[i]+r*v[(i+1)%len(v)] for i,(u,l,r) in enumerate(zip(cs,a,bs))]
        if j in primes and (n*v[0])%j:
            return j
    return None
primes={p for p in range(3,224,2) if all(p%q for q in range(2,p))}
if __name__=='__main__':
 stat=Counter()
 for fname in argv[1:]:
    for line in open(fname):
      arg=list(map(int,line.split()))
      res=bad(*arg)
      stat[res]+=1
      if not res:print(*arg,flush=True)
 print(stat, file=__import__('sys').stderr)
