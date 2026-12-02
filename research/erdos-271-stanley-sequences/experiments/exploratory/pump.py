"""Evaluate exact occurrence and reflected-pair predicates on w followed by v^k."""
from functools import cache
from itertools import combinations

class Labels:
    def __init__(self,M):
        self.M=M
        self.rows=[];self.labels=[]
        self.ids={}
        def put(t,s):
            if (t,s) not in self.ids:
                self.ids[t,s]=len(self.labels)
                self.labels.append((t,s))
            return self.ids[t,s]
        put(0,0)
        for t,s in self.labels:
            row=[]
            for d in range(4):
                if t<M:
                    n=4*t+d;row.append(put(n,0))
                else:
                    e=s|(1<<d);row.append(put(t,e) if e.bit_count()<=2 else -1)
            self.rows.append(tuple(row))

    @cache
    def edge(self,p,d):
        i,j,c,strict=p
        out=[]
        for dx,ix in enumerate(self.rows[i]):
            if ix<0:continue
            for dy,iy in enumerate(self.rows[j]):
                if iy<0 or (not strict and dx>dy):continue
                h=4*c+2*dy-dx-d
                if -1<=h<=1:
                    out.append((ix,iy,h,strict or dx<dy))
        return tuple(out)
    def step(self,state,d):
        t,p=state
        return self.rows[t][d] if t>=0 else -1,frozenset(q for x in p for q in self.edge(x,d))
    def read(self,s,word):
        for d in word:s=self.step(s,d)
        return s
    def base(self):
        return 0,frozenset([(0,0,0,False)])
    def signature(self,state):
        v,p=state
        return v,frozenset((min(i,j),max(i,j)) for i,j,c,strict in p if c==0 and strict)
    def cycle(self,state,word):
        seen={};path=[]
        while state not in seen:
            seen[state]=len(path);path.append(state)
            state=self.read(state,word)
        return [self.signature(s) for s in path[seen[state]:]]
    def prefix(self,n):
        ds=[]
        while n:
            ds.append(n%4);n//=4
        return self.read(self.base(),reversed(ds))
