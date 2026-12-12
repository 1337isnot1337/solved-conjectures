from showsq import *
ed=edges+path(5,12,9);n=13
def core(ed,n):
 s,H=base(n,ed)
 s.set('core.minimize', True)
 S=Solver()
 ids={}
 for k,a in enumerate(s.assertions()):
    ids[str(k)]=a
    S.assert_and_track(a,Bool("a"+str(k)))
 S.set('core.minimize',True)
 print(S.check())
 v=S.unsat_core();print("size",len(v))
 for t in v:print(ids[str(t)[1:]])
core(ed,n)
