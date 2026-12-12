from itertools import combinations_with_replacement as multi, combinations,product
from collections import Counter
def counts(k,score):
    J=range(k); P=list(multi(J,2))
    groups=[(a,b,c) for a in multi(J,1) for b,c in multi(P,2)]
    def fit(l):
        return all(score[j]!=2 or sum(e.count(j) for e in l)<=1 for j in J)
    groups=list(filter(fit,groups))
    cap=[2 if w==4 else 1 for w in score]
    C=Counter();eg={}
    for end in multi(J,3):
        if not fit([end]):continue
        def bad(g):
            return not any(all(t.count(j)<=cap[j] for j in J) for t in product(*g,end))
        fails=list(filter(bad,groups))
        for a,b in multi(fails,2):
            l=a+b+(end,)
            C['initial']+=1
            if any(sum(e.count(j) for e in l)<3 for j in J):continue
            C['n']+=1
            if any(sum(j in e for e in l)<3 for j in J):continue
            C['links']+=1
            if any(sum(j in e for e in a+b)+int(j in end and len(set(end))>1)<3 for j in J):continue
            C['external']+=1;eg['ex']=l
            if any(sum(bool(set(X)&set(e)) for e in l)<=sum(cap[j] for j in X) for m in range(2,k+1) for X in combinations(J,m)):continue
            C['hall']+=1;eg['hall']=l
    print(score,C,eg)
for k in [3,4]:
 for score in multi([0,2,4],k):
    if sum(score)>=9 and k+score.count(4)<=6:counts(k,score)
