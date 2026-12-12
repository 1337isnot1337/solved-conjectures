from probe11 import *
from pysat.solvers import Solver
from pysat.card import CardEnc
P=Counter()
for n,m,t,H in cases11():
    c=len(list(co(H)))
    assert c==1 and len(H)==m and len(de(H))==n
    assert all(len(e)==3 for e in H)
    assert all(len(e&f)<=1 for e,f in combinations(H,2))
    for val in (t,t-1):
        clauses=[[x+1 for x in e] for e in H]
        cnt=CardEnc.atmost([x+1 for x in de(H)],bound=val,top_id=max(de(H))+1)
        with Solver(name='g3',bootstrap_with=clauses+cnt.clauses) as solver:
            assert solver.solve()==(val==t)
    P[3*n+3*m+c-13*t]+=1
    if max(de(H).values())<=3 and min(de(H).values())==1 and 3*n+3*m+c==13*t:
        assert (n,m)==(10,7)
print(sum(P.values()),P)
