from g4 import *
def filterS(E,n,C):
    if n+4<=len(E)+2:return "tight"
    if None not in C:return "allfour"
    required=sum(1<<x for x in list(combinations(range(4),3))[C.index(None)])
    best=999
    for S in range(required,1<<(n+4),16):
        if any(not any(e&x and not e&~S for e in E[:8]) for x in bits(required)):continue
        best=min(best,sum((e&S).bit_count() for e in E if e&~S))
    return best
if __name__=='__main__':
    cases=list(combs())
    print(Counter(filterS(E,len(A),C) for E,C,M,A in cases))
    for E,C,M,A in cases:
        if len(A)==6:print('small example',fmt(E),C);break
