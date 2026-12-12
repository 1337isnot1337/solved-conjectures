from centers9 import *
def diagnose(n,H,typ,cap=9,kind='E',mark_max=3):
 val,sy,levels=trial(n,H,typ,cap,kind,mark_max)
 for h,L in levels.items():
  cfg=L.idx[0]
  q=L.p@sy.primal
  if h>18:
   print('p,b,u,e',h,np.round([q]+[L.mean(3,p)@sy.primal/q for p in ('B','U','E')],5))
   continue
  inds=[(3,p)for p in ('B','U','E')]
  print('p',h,q,'means',np.round([L.mean(3,p)@sy.primal/q for a,p in inds],6))
  if hasattr(L,'center'):print('center averages',np.round(np.array(L.center)@sy.primal/q*84,3))
  if hasattr(L,'dist'):print('weights',[(i+28,round(float(w),4))for i,w in enumerate(L.dist@sy.primal/q)if w>1e-4])
  print('intersection moments b2,bu,be,u2,ue,e2')
  for l in range(4):
   print(l,np.round([L.x(3,3,l,p,b)@sy.primal/q for i,(a,p)in enumerate(inds)for _,b in inds[i:]],5))
  print('harmonics')
  for r in range(4):
   print(r,np.round([L.H[r][L.idx[r][a,p],L.idx[r][3,b]]@sy.primal/q*comb(h,3) if (a,p) in L.idx[r] and (a,b)in L.idx[r] else 0. for i,(a,p)in enumerate(inds)for _,b in inds[i:]],4))
  if h==9:
   print('anchor',np.round(np.array(anchors())*84,3))
 print('complete',flush=True)
if __name__=='__main__':
 diagnose(39,36,(4,)+(2,)*8)

