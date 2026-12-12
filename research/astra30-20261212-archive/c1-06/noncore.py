from sqsat import *
def noncore(E,n,non):
 s,H=base(n,E)
 for l,r in non:
    for i,j in E:s.add(Or(Not(H[l][i]),Not(H[r][j])),Or(Not(H[l][j]),Not(H[r][i])))
 print(n,s.check())
 if s.check()==sat:
    m=s.model();print([tuple(i for i,h in enumerate(row) if is_true(m.eval(h))) for row in H])
    return
 S=Solver();S.set('core.minimize',True)
 for k,a in enumerate(s.assertions()):S.assert_and_track(a,Bool('a'+str(k)))
 S.check()
 for h in S.unsat_core(): print(s.assertions()[int(str(h)[1:])])
if __name__=='__main__':
 E=path(0,1,2,3,4)+path(0,5,6,7,8,4)+path(1,9,7)+path(3,10,6)
 noncore(E,11,[(0,2),(2,4)])
