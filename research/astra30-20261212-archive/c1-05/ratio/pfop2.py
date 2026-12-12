exec(open('pr5.py').read().split('X2,X3')[0])
import scipy.optimize as so
def calc(z):
 u,v,w,p,r,s,L,Q=z
 Y=1-u-p;Z=1-v-r-Q;W=1-w-s
 GG=np.array([u/2+p/3,sqrt(u*v/6)+2*sqrt(p*r/18),sqrt(u*w/8)+3*sqrt(p*s/18),v/3+2*r/3+Q,2*sqrt(v*w/12)+3*sqrt(r*s/36)])
 B=np.array([L*Y,sqrt((1-L)*Y*Z/2),sqrt(Y*W),Z,sqrt(Z*W)])
 return GG,B
def run(t,y):
 def ok(z):
  G,B=calc(z)
  return np.r_[G[:3]-.286,.0+G+t*B/sqrt(2)-.45457,G*(2-sqrt(2))+y*B-(2-sqrt(2)-5/14)]
 w=so.minimize(lambda z:-calc(z)[0][3],[.595,.621,.827,.067,.09,.057,.406,.003],constraints=[dict(type='ineq',fun=ok)],bounds=[(.55,.75),(.6201,.76),(.8266,.845),(.0001,.14),(.0001,.2),(.0001,.14),(.32,.51),(0.,.09)])
 G,B=calc(w.x)
 print(t,y,w.success,np.round(w.x,6),np.round(G,6),np.round((9/14-G*sqrt(2))/B,6))
for t in [1.414,1.411,1.407,1.40]:
 for y in [.39,.36]:run(t,y)
