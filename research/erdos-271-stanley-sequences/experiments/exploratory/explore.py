from itertools import combinations, product
from collections import Counter
from automaton import analyze

def reverse(msd,accept):
    states=[frozenset(accept)]; idx={states[0]:0}
    rows=[];final=[]
    for stateset in states:
        final.append(0 in stateset)
        row=[]
        for d in range(len(msd[0])):
            v=frozenset(s for s,old in enumerate(msd) if old[d] in stateset)
            if v not in idx:
                idx[v]=len(states); states.append(v)
            row.append(idx[v])
        rows.append(row)
    return rows,final

def families(base,degree,size):
    opts=[]
    for ds in combinations(range(base),degree):
        for dest in product(range(size),repeat=degree):
            row=[-1]*base
            for d,s in zip(ds,dest):row[d]=s
            opts.append(tuple(row))
    for initial in opts:
        if initial[0]!=0 or (size>1 and max(initial)<1):
            continue
        for rest in product(opts,repeat=size-1):
            t=(initial,)+rest
            reaches={0}
            for i in range(size):reaches|={v for s in reaches for v in t[s] if v>=0}
            if len(reaches)!=size: continue
            for mask in range(1,2**size):
                yield t,tuple(i for i in range(size) if mask>>i & 1)

def screen(base, degree, size):
    tally=Counter()
    for trans,accept in families(base,degree,size):
        rows,fin=reverse(trans,accept)
        res=analyze(rows,fin,limit=10000)
        tally[res['outcome']]+=1
        if res['outcome'] not in ('progression','infinitely many omissions'):
            print(trans,accept,res,flush=True)
    print(base,degree,size,tally,flush=True)
if __name__=='__main__':screen(4,2,2)
