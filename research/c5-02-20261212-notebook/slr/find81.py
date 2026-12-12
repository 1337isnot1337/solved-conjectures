from tube import *
sys.path.insert(0,'../repo/results/shifted-lonely-runner-counterexamples')
from verify import covers
for line in open('out1'):
 t,y,*a=line.split()
 if y!='OK' or not t.startswith("82V"):continue
 items=[p.split(':') for p in a[4:]]
 v=[int(x) for x,y in items]
 assert len(set(v))==len(v)==81 and min(v)>0
 for b in [10**10,10**9,10**8,10**7,10**6,10**5,10**4]:
  d=[round(b*(F(y)%1))%b for x,y in items]
  s=[F(x,b) for x in d]
  ok=covers(v,s,F(100000,8200009))
  print(t,b,ok,flush=True)
  if ok:
   json.dump(dict(n=81,speeds=v,shift_den=b,shift_num=d),open(t+'.json','w'))
  else:break
