from profiles import *
J=[a for a in I if len(a)>1]
def nam(a):
    for i in V:
        for c,X in [('X',(-2,0,2)),('Y',(-1,1)),('Z',(-2,2))]:
            if a=={(i+r)%7 for r in X}:return c+str(i)
    assert False
D={nam(a):a for a in J}
N={s:{t for t,b in D.items() if good(a,b)} for s,a in D.items()}
R={s:set().union(*(N[b] for b in N[s])) for s in D}
if __name__=='__main__':
 for s in ('X0','Y0','Z0'):
    print(s,sorted(N[s]),sorted(R[s]),sorted(set(D)-N[s]-R[s]))
