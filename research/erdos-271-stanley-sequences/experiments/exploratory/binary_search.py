from collections import Counter,deque
from itertools import product,combinations
from exact_dfa import check
import sys,time

def rows_for(n):
    # State 0 accepts zero and is never reached by a positive word. Positive
    # state numbers use the order of their first appearance in BFS.
    table=[0,1]
    def generate(pos,seen):
        if pos==2*n+2:
            if seen==n:yield tuple(zip(table[::2],table[1::2]))
            return
        if pos//2>seen:return
        for dest in range(-1,min(n,seen+1)+1):
            if dest==0:continue
            table.append(dest)
            yield from generate(pos+1,max(seen,dest))
            table.pop()
    yield from generate(2,1)

def labels(rows):
    n=len(rows)-1
    for bits in range(1,1<<n):
        acc={0}|{i+1 for i in range(n) if bits>>i&1}
        if any(rows[i][0] in acc for i in acc if i):continue
        live=set(acc)
        while True:
            nex=live|{i for i,row in enumerate(rows) if live.intersection(row)}
            if nex==live:break
            live=nex
        if len(live)!=n+1:continue
        # Reject equivalent states, including the rejecting sink.
        allrows=tuple(tuple(n+1 if v<0 else v for v in row) for row in rows)+((n+1,n+1),)
        cls=tuple(int(i in acc) for i in range(n+2))
        while True:
            keys=[(cls[i],cls[a],cls[b]) for i,(a,b) in enumerate(allrows)]
            dic={k:i for i,k in enumerate(dict.fromkeys(keys))}
            new=tuple(dic[k] for k in keys)
            if len(set(new))==len(set(cls)):break
            cls=new
        if len(set(new))==n+2:yield tuple(sorted(acc))

def screen(n):
    count=Counter(); now=time.monotonic()
    for visited,rows in enumerate(rows_for(n),1):
        if visited%100000==0:
            print('progress',visited,count,time.monotonic()-now,flush=True)
        norm=[]
        for acc in labels(rows):norm.append(acc)
        if not norm:continue
        N=256; pos=[0]*N; bit=[0]*(n+1);bit[0]=1
        for k in range(1,N):
            root=pos[k//2]
            child=rows[root][k%2] if root>=0 else -1
            pos[k]=child
            if child>=0:bit[child]|=1<<k
        for acc in norm:
            mask=sum(bit[i] for i in acc)
            if any(mask&(mask>>d)&(mask>>(2*d)) for d in range(1,N//2)):
                count['progression in prefix']+=1;continue
            outcome,extra=check(rows,acc,cap=16000)
            if outcome=='state limit':
                outcome,extra=check(rows,acc,cap=30000,verbose_rays=True)
                if outcome=='hole ray':outcome='infinitely many omissions'
            count[outcome]+=1
            if outcome not in ('progression','infinitely many omissions'):
                print(rows,acc,outcome,extra,flush=True)
    print('positive live states',n,'totals',count,'seconds',time.monotonic()-now,flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):screen(n)
