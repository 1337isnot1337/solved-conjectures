from small import *
import numpy as np
from pysat.card import CardEnc,EncType
def adapt():
 s=open('small.py').read()
 s=s[s.index('def build'):s.index("if __name__")]
 s=s.replace('  for a in combinations(l,t+1)', '''  if t>1:
   eq=CardEnc.equals(lits=l,bound=t,vpool=p,encoding=EncType.seqcounter)
   S.append_formula(eq.clauses)
   return
  for a in combinations(l,t+1)''')
 c={**globals()}
 exec(s,c)
 return c['build']
if __name__=='__main__':
 S,f=adapt()(18,3,5)
 Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
 start=time();D={}
 for m in [4896,4601,4592,4740,5696,5042,5540,4881,4902,4787,5539,4891,4700,5627,5457,5341]:
  z=Z[m];S.conf_budget(20000)
  b=S.solve_limited(assumptions=[f(i,j,int(z[j*(j-1)//2+i]))for j in range(5)for i in range(j)])
  print(m,b,round(time()-start,1),S.accum_stats()['conflicts'],flush=True)
  if b:
   L=set(S.get_model());G=[[next(c for c in range(6) if f(i,j,c)in L)for j in range(18)]for i in range(18)]
   D[m]=G;json.dump(D,open('samples18.json','w'))
 S.delete()
