from sqrob import *
s=STrial()
def run(hlo,hhi,plo,phi):
 box=[u for a,b in zip(np.broadcast_to(hlo,4),np.broadcast_to(hhi,4)) for u in (b,-a)]+[-plo,phi]*4
 yes,w,it,use=s.run(box)
 print(box[:4],plo,phi,yes,w.round(4),it,flush=True)
 for x,v in use: print(round(v,4),x[2],x[3].round(3),np.round(x[4],3),flush=True)
for lo,hi in [(.527,1),(.527,.7),(.527,.6),(.527,.5858),(.66,.8),(.85,1)]:
 run(0.,10.,lo,hi)
for h in [.2,.4,.6,.75,.9,1.,1.2]:
 run([h,h,h,h],10.,.527,1)
