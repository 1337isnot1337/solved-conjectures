from dataclasses import dataclass
from itertools import combinations
from random import Random

rng = Random(76113)

@dataclass
class State:
    v: set
    e: dict
    retired: set
    common: int = 0
    kernel: int = 0
    joins: int = 0

def pair(a,b):
    return tuple(sorted((a,b)))

def rename(state, old, new):
    assert pair(old,new) not in state.e
    edge_sets={}
    for (u,v), represented in state.e.items():
        key=pair(new if u==old else u,new if v==old else v)
        edge_sets.setdefault(key,set()).update(represented)
    state.v.remove(old)
    state.e=edge_sets

def fold(state):
    options=[pair(a,b) for a,b in combinations(sorted(state.v),2) if pair(a,b) not in state.e]
    if not options:
        return
    u,v=rng.choice(options)
    h=sum(pair(u,t) in state.e and pair(v,t) in state.e for t in state.v-{u,v})
    state.common+=h
    state.kernel+=max(0,h-1)
    rename(state,u,v)

def join(a,b):
    x,y=rng.choice(sorted(a.e)); z,w=rng.choice(sorted(b.e))
    a.retired.update(a.e.pop(pair(x,y)))
    b.retired.update(b.e.pop(pair(z,w)))
    state=State(a.v|b.v,a.e|b.e,a.retired|b.retired,a.common+b.common,a.kernel+b.kernel,a.joins+b.joins+1)
    rename(state,z,x)
    state.e[pair(y,w)]=set()
    return state

def rank(n,edges):
    parent=list(range(n))
    def root(v):
        while parent[v]!=v:
            v=parent[v]
        return v
    total=0
    for u,v in edges:
        x,y=root(u),root(v)
        if x!=y:
            parent[x]=y
            total+=1
    return total

def trial(s,m):
    states=[]
    for i in range(m):
        vs=set(range(i*s,(i+1)*s))
        states.append(State(vs,{pair(a,b):{(i,a%s,b%s)} for a,b in combinations(sorted(vs),2)},set()))
    while len(states)>1:
        rng.shuffle(states)
        r=join(states.pop(),states.pop())
        for _ in range(rng.randrange(s+1)):
            fold(r)
        states.append(r)
    r=states[0]
    erased=[[(u,v) for j,u,v in r.retired if i==j] for i in range(m)]
    cycle_sum=sum(len(edges)-rank(s,edges) for edges in erased)
    assert len(r.retired)<=2*r.joins+r.common
    assert cycle_sum<=2*r.joins+r.kernel
    assert sum(map(len,r.e.values()))+len(r.retired)==m*s*(s-1)//2
    return r.common,r.kernel,cycle_sum

checks=[trial(rng.randrange(3,7),rng.randrange(2,10)) for _ in range(1000)]
print('verified',len(checks),'mixed constructions; maxima in the tests',list(map(max,zip(*checks))))
