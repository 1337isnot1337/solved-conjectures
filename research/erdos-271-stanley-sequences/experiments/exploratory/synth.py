"""Search finite high-prefix assignments, then check surviving automata exactly."""
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
from msd_check import check
import sys

def run(M,limit,cutoff,prefixes=0,max_period=1):
    masks=list(combinations(range(4),2))
    opts={}; nextvar=1
    clauses=set(); specs={}
    def fresh():
        nonlocal nextvar
        v=nextvar;nextvar+=1;return v
    def clause(*lits):
        clauses.add(tuple(sorted(set(lits))))
    for t in range(4*M):
        if t<M:
            opts[t]=[fresh()]
        else:
            opts[t]=[fresh() for _ in masks]
            for a,b in combinations(opts[t],2):clause(-a,-b)
    clause(opts[0][0])
    def pred(t,ds):
        ds=frozenset(ds)
        if t<M:return opts[t][0]
        key=t,ds
        if key in specs:return specs[key]
        choices=[v for v,mask in zip(opts[t],masks) if ds.issubset(mask)]
        if not choices:v=0
        elif len(choices)==1:v=choices[0]
        else:
            v=fresh()
            clause(-v,*choices)
            for c in choices:clause(-c,v)
        specs[key]=v
        return v
    types=[]
    for z in range(limit):
        t=z;ds=set()
        while t>=4*M:
            ds.add(t%4);t//=4
        types.append(pred(t,ds))
    pairs={};covers=set()
    for z,vz in enumerate(types):
        targets=set()
        for y in range((z+1)//2,z):
            vx,vy=types[2*y-z],types[y]
            if not vx or not vy:continue
            if vz:clause(-vx,-vy,-vz)
            if z<=cutoff:continue
            k=tuple(sorted((vx,vy)))
            if vx==vy:targets.add(vx)
            else:
                if k not in pairs:
                    p=pairs[k]=fresh()
                    clause(-p,vx);clause(-p,vy);clause(p,-vx,-vy)
                targets.add(pairs[k])
        if z>cutoff:
            if vz:targets.add(vz)
            covers.add(frozenset(targets))
    if prefixes:
        from pump import Labels
        from itertools import product
        autom=Labels(M)
        tests=set()
        for pref in range(1,prefixes+1):
            start=autom.prefix(pref)
            for length in range(1,max_period+1):
                for pattern in product(range(4),repeat=length):
                    tests.update(autom.cycle(start,pattern))
        def atom(label):
            if label<0:return 0
            t,mask=autom.labels[label]
            return pred(t,[d for d in range(4) if mask>>d&1])
        for label,poss in tests:
            vz=atom(label); options=set([vz]) if vz else set()
            for a,b in poss:
                vx,vy=atom(a),atom(b)
                if vz:clause(-vz,-vx,-vy)
                if vx==vy:options.add(vx);continue
                key=tuple(sorted((vx,vy)))
                if key not in pairs:
                    p=pairs[key]=fresh()
                    clause(-p,vx);clause(-p,vy);clause(p,-vx,-vy)
                options.add(pairs[key])
            covers.add(frozenset(options))
        print('infinite signatures',len(tests),flush=True)
    # Coverage conditions with fewer alternatives imply supersets.
    minimal=[]
    for row in sorted(covers,key=len):
        if not any(prev<=row for prev in minimal):minimal.append(row);clause(*row)
    print('search parameters',M,limit,cutoff,'clauses',len(clauses),'minimal coverage tests',len(minimal),flush=True)
    tally=Counter()
    with Solver(name='cadical195',bootstrap_with=clauses) as slv:
        while slv.solve():
            yes={v for v in slv.get_model() if v>0}
            assignment={t:next((i for i,v in enumerate(oo) if v in yes),-1) for t,oo in opts.items()}
            rows=[];accept=[]
            for t in range(M):
                if assignment[t]>=0:accept.append(t)
                row=[]
                for d in range(4):
                    s=4*t+d
                    if s<M:row.append(s)
                    else:
                        k=assignment[s];row.append(-1 if k<0 else M+k)
                rows.append(row)
            for i,mask in enumerate(masks):
                rows.append([M+i if d in mask else -1 for d in range(4)])
                accept.append(M+i)
            oc,n=check(rows,accept,cap=30000)
            tally[oc]+=1
            if oc not in ('progression','infinitely many omissions'):
                print(oc,n,assignment,flush=True)
            slv.add_clause([-v if v in yes else v for oo in opts.values() for v in oo])
    print('survivors',tally,flush=True)
if __name__=='__main__':run(*(int(v) for v in sys.argv[1:]))
