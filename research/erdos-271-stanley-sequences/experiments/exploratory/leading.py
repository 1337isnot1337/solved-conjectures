from collections import Counter
from itertools import combinations, product
from msd_check import check

def candidates(b):
    # One state for each distinct tail alphabet. The first nonzero digit
    # either rejects the word or chooses one of these stationary alphabets.
    masks=[None,*combinations(range(b),2)]
    for tails in product(masks, repeat=b-1):
        alph=sorted(set(t for t in tails if t))
        if not alph: continue
        ind={ds:i+1 for i,ds in enumerate(alph)}
        tr=[tuple([0]+[ind.get(ds,-1) for ds in tails])]
        for ds in alph:
            tr.append(tuple(ind[ds] if d in ds else -1 for d in range(b)))
        yield tails,tr

if __name__=='__main__':
    cnt=Counter()
    for tails,t in candidates(4):
        result,num=check(t,range(len(t)))
        cnt[result]+=1
        if result not in ('infinitely many omissions','progression'):
            print(tails,result,num,flush=True)
    print(cnt)
