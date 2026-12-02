from itertools import combinations,product
from collections import deque,Counter
from functools import cache

def excluded(rows,original):
    n=len(rows); base=len(rows[0])
    @cache
    def step(lane,z):
        i,j,carry,strict=lane
        nxt=[]
        for x,a in enumerate(rows[i]):
            if a<0:continue
            for y,b in enumerate(rows[j]):
                if b<0 or (not strict and x>y):continue
                c=base*carry+2*y-x-z
                if abs(c)<=1:nxt.append((a,b,c,strict or x<y))
        return tuple(nxt)
    def finish(l):return l[2]==0 and l[3]
    # (target state, witness lane); every attainable selected continuation
    # must avoid a nonconstant AP. All live states are terminal.
    tmp={(t,(a,b,c,True)) for t,a,b,c in product(range(n),range(n),range(n),(-1,1))}
    tmp.update((t,(a,a,c,False)) for t,a,c in product(range(n),range(n),(-1,1)))
    tmp.update((t,(t,t,0,False)) for t in range(n))
    while True:
        clean={(t,l) for t,l in tmp if all((nt,k) in tmp for z,nt in enumerate(rows[t]) if nt>=0 for k in step(l,z))}
        if clean==tmp:break
        tmp=clean
    start=original,frozenset(l for t,l in tmp if t==original)
    queue=deque([(start,())]);seen={start}
    while queue:
        (target,lanes),word=queue.popleft()
        if target<0 and not any(finish(l) for l in lanes):return word
        if len(seen)>100000:return 'cap'
        for d in range(base):
            nt=rows[target][d] if target>=0 else -1
            nlanes=frozenset(k for l in lanes for k in step(l,d))
            key=nt,nlanes
            if key not in seen:seen.add(key);queue.append((key,word+(d,)))
    return None

def scan(n,base,degrees):
 opts=[]
 for length in degrees:
  for ds in combinations(range(base),length):
    for dest in product(range(n),repeat=length):
        row=[-1]*base
        for d,j in zip(ds,dest):row[d]=j
        opts.append(tuple(row))
 cnt=Counter();maxlen=0
 for rows in product(opts,repeat=n):
    words=[excluded(rows,t) for t in range(n)]
    for word in words:
        if isinstance(word,tuple):maxlen=max(maxlen,len(word))
    reachable=[set([s]) for s in range(n)]
    for s in range(n):
        for _ in range(n):reachable[s]|={dst for q in reachable[s] for dst in rows[q] if dst>=0}
    viable=[s for s in range(n) if all(words[t] is None for t in reachable[s])]
    verdict=('unresolved' if viable else 'capped' if 'cap' in words else 'excluded')
    cnt[verdict]+=1
    if verdict!='excluded':print(rows,words,viable,flush=True)
 print(n,base,degrees,cnt,'longest certificate',maxlen)
if __name__=='__main__':
 import sys
 scan(int(sys.argv[1]),int(sys.argv[2]),[int(v) for v in sys.argv[3].split(',')])
