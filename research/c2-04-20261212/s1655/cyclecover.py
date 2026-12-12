from cham4 import *
from fractions import Fraction
from collections import Counter
def inspect(L,r,verbose=0):
 f,g,sign=cals(L)
 p=r.x[:9*len(L)].reshape((len(L),9))
 s=np.array([p[:,u]+p[:,v]-f[:,i] for i,(u,v) in enumerate(P)])
 d=g.T
 # collect only paths where combined surplus cannot pay outright for one flip
 rows=Counter();bad=set(); tries=Counter()
 def check(seq,inds,base):
  if len(seq)<=2: return
  if len(seq)>3 and seq[-1]==seq[0]:return
  b=base+s[Pc[seq[0],seq[-1]]]
  if any(not (b<d[i]-1.e-8).any() for i in inds):return
  tries[len(seq)]+=1
  h=linprog(np.ones(len(inds)),A_ub=d[inds].T,b_ub=b,A_eq=np.ones((1,len(inds))),b_eq=[1],method='highs',options={'threads':1})
  if not h.success:
   # canonical
   rr=tuple(seq[::-1]);q=tuple(seq)
   bad.add(min(*(q[i:]+q[:i] for i in range(len(q))),*(rr[i:]+rr[:i] for i in range(len(q)))))
 def walk(seq,inds,val,red,doubled):
  v=seq[-1];h=seq[0]
  rows[len(seq)]+=1
  e=Pc[h,v]
  if red^(sign[e]>0):
   check(seq,inds+[e],val)
  for j in range(h,9):
   dup=(j==v)
   if dup and doubled:continue
   if j in seq and not dup:continue
   e=Pc[tuple(sorted((v,j)))]
   b=val+s[e]
   if any(not (b<d[i]-1.e-8).any() for i in inds+[e]):continue
   walk(seq+[j],inds+[e],b,red^(sign[e]>0),doubled or dup)
 for h in range(9):walk([h],[],0,False,False)
 return sorted(bad),rows,tries
def run(k,L):
 C=list(cycles(L,3))
 for m in range(6):
  r=lpsetC(L,C)
  if not r.success:
   print(k,'unsat',m,len(C),C[-6:],flush=True);return False
  bad,rows,tt=inspect(L,r)
  if not bad:
   p=r.x[:9*len(L)].reshape((len(L),9))
   print(k,'ok',m,len(C),sum(rows.values()),sum(tt.values()),max(Fraction(float(x)).limit_denominator().denominator for x in p.flat),flush=True)
   return True
  print(k,'failed',m,len(bad),bad[:3],flush=True);C+=bad
if __name__=='__main__':
 for k,L in enumerate(reduce_fan()):
  if k in (17,21,22,24,25,26,27,28,30,34,35,36,37,38,39,42):
   run(k,L)
