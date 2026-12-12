from sqx import *
s=Test()
use=[f for f in s.fam if f.i==4 or f.j==4]
for f in use:
 f.update(s.box)
 boundsA(f,[])
def query(v):
 bad=[]
 for f in use:
  bad+=f.oracle(v,s.s)
 worst=max(bad,key=lambda m:m[0]) if bad else None
 print(np.round(v,3),len(bad),(worst[2],round(worst[0],5)) if worst else '',flush=True)
for z in [.035,.05,.075,.10,.16]:
 for x,y in [(0,0),(.15,0),(.15,.15),(.35,.15),(.45,.45),(.65,.65)]:
  v=np.r_[z*(1+np.array([x,-x,y,-y])),1-4*z]
  query(v)
