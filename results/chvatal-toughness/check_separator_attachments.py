from functools import lru_cache
from random import Random

def cut_test(s, rows, demand, reserved):
    allow=((1<<s)-1)^reserved
    x=allow
    while True:
        right=allow^x
        misses=sum(max(0,d-sum(b for B,b in row if B&right)) for row,d in zip(rows,demand))
        if x.bit_count()<misses:return False
        if not x:return True
        x=(x-1)&allow

def literal(s,rows,demand,reserved):
    row=[(B,b,i) for i,Q in enumerate(rows) for B,b in Q]
    masks=[B for B,b,i in row]
    init=tuple(b for B,b,i in row)
    group=[i for B,b,i in row]
    m=(1<<s)-1

    @lru_cache(None)
    def walk(used,capacity,remaining):
        if not any(remaining):return True
        options=[]
        for i,x in enumerate(remaining):
            if not x:continue
            yes=[(j,masks[j]&~used&m) for j,c in enumerate(capacity)
                 if group[j]==i and c and masks[j]&~used&m]
            if not yes:return False
            options.append((sum(z.bit_count() for _,z in yes),i,yes))
        _,i,choices=min(options)
        need=list(remaining);need[i]-=1;need=tuple(need)
        for j,z in choices:
            cap=list(capacity);cap[j]-=1;cap=tuple(cap)
            while z:
                q=z&-z;z^=q
                if walk(used|q,cap,need):return True
        return False
    return walk(reserved,init,tuple(demand))

def main():
    rng=Random(398600)
    outcomes={True:0,False:0}
    for _ in range(1600):
        s=rng.randrange(1,9)
        rows=[]
        for i in range(rng.randrange(2,5)):
            R=[]
            for _ in range(rng.randrange(1,5)):
                if rng.random()<.2:continue
                mask=sum((1<<j) for j in range(s) if rng.random()<.50)
                R.append((mask,rng.randrange(1,4)))
            rows.append(R)
        demand=[rng.randrange(1,4) for _ in rows]
        reserves=sum((1<<j) for j in range(s) if rng.random()<.2)
        a=cut_test(s,rows,demand,reserves)
        assert a==literal(s,rows,demand,reserves),(s,rows,demand,reserves)
        outcomes[a]+=1
    assert all(outcomes.values())
    print("Exact separator min-cut / literal allocation comparisons:",sum(outcomes.values()),outcomes)

if __name__=='__main__':main()
