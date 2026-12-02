from itertools import combinations
def members(seed, upper):
    terms=list(seed); covered=set()
    for i,y in enumerate(terms):
        covered.update(2*y-x for x in terms[:i])
    for z in range(terms[-1]+1,upper):
        if z not in covered:
            covered.update(2*z-x for x in terms)
            terms.append(z)
    return terms
def first_broken_modulo(seq,b):
    present=set()
    for s in seq:
        a=s%b
        if a in present:continue
        if (any((2*a-x)%b in present for x in present) or
             any((2*x-a)%b in present or (2*x-a)%b==a for x in present)):
            return s
        present.add(a)
best=(0,None)
for maxseed in range(1,17):
    for size in range(2,min(7,maxseed+1)+1):
        for inner in combinations(range(1,maxseed),size-2):
            seed=(0,)+inner+(maxseed,)
            if any(2*y-x in seed for i,y in enumerate(seed) for x in seed[:i]):continue
            seq=members(seed,12*65)
            for b in range(maxseed+1,65):
                first=first_broken_modulo(seq,b)
                if first and first/b>best[0]:
                    best=first/b,(seed,b,first);print(best,flush=True)
print('done',best)
