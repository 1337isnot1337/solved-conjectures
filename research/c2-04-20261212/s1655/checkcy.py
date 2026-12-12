from cham4 import *
from fractions import Fraction
def inspect(L,full=False):
 f,g,sign=cals(L)
 C=list(cycles(L,3))
 r=lpsetC(L,C)
 p=r.x[:9*len(L)].reshape((len(L),9))
 s=np.array([p[:,u]+p[:,v]-f[:,i] for i,(u,v) in enumerate(P)])
 d=np.array(g).T
 if full:
  for z,t in zip(L,p): print(rays.index(canon(z)),''.join(map(str,z)),t.round(3))
 print('active',[(i,u,v) for i,(u,v) in enumerate(P) if (d[i]>s[i]+1.e-7).any()][:20])
 rows=Counter()
 bad=Counter()
 def walk(seq,inds,val,red):
  v=seq[-1];h=seq[0]
  rows[len(seq)]+=1
  if len(seq)>=3 and seq[1]<seq[-1]:
   e=Pc[h,v]
   if red^(sign[e]>0):
    b=val+s[e]
    if all((b<d[i]-1.e-8).any() for i in inds+[e]):
     bad[len(seq)]+=1
  for j in range(h+1,9):
   if j in seq:continue
   e=Pc[tuple(sorted((v,j)))]
   b=val+s[e]
   if any(not (b<d[i]-1.e-8).any() for i in inds+[e]): continue
   walk(seq+[j],inds+[e],b,red^(sign[e]>0))
 for h in range(8):
  walk([h],[],0,False)
 print('paths',rows,'bad',bad,flush=True)
if __name__=='__main__':
 for k,l in enumerate(reduce_fan()):
  if k in (17,25,37,38,42):
   print('chamber',k,flush=True);inspect(l,k==25)
