from hard import *
def weightbounds(K,dp,b,B):
 ranks=[0.5]
 for i in range(1,160):
  ranks.append(2/i*sum(dp**(j-1)*ranks[i-j] for j in range(1,i+1,2)))
 E=[ranks[i]*(B**i+(1-B)**i) if i>=3 else 0 for i in range(len(ranks))]
 P=[e**2 for e in E]
 for k in range(3,7):
  P[k]=min(P[k],sum((float(c) if c>0 else (0 if all(u%2 or q.count(u)%2==0 for u in q) else -float(c)))*dp**(sum(q)-len(q)) for q,c in co[(k,k)].items())*(B**k+(1-B)**k)**2)
 U=prod((1+e)/(1-P[j]) for j,e in enumerate(E))
 A=prod((1+(-1)**(i-1)*e)/(1-P[i]) for i,e in enumerate(E))
 M=(U-A)/2
 tail=M
 W=Counter();neg=total=0
 for q in list(co):
  if sum(q)>K:continue
  if not 2 in q and (sum(q)-len(q))%2==1:
   tail-=prod(E[k]**(m%2)*P[k]**(m//2) for k,m in Counter(q).items())
  sign=(-1)**(sum(q)-len(q))
  if sign==1 and sum(q)+2>K:continue
  if sign==1:
   factor=prod(b**k-((1-b)**k if k%2==0 else 0) for k in q)
  else:factor=-prod(B**k+(1-B)**k for k in q)
  for m,v in co[q].items():W[m]+=factor*float(v)
 def contribution(m,v):
  if all(k%2 or m.count(k)%2==0 for k in m):return min(0,v) if m else v
  return -abs(v)
 for m,v in W.items():
  r=contribution(m,v)*dp**(sum(m)-len(m))
  total+=r
  if r<0:neg+=r
 return [total-tail,total,tail,-neg,W[()]]
if __name__=='__main__':
 import sys
 N=int(sys.argv[1]);co=prepare(N)
 for d in [0,.2,.25,.3,1/3,.34,.375,.4,.425,.45,.5]:
  print('delta',d)
  for K in [12,14,16,18,20,22,24]:
   if K>N:continue
   val=weightbounds(K,d,1,1)
   print(K,*[round(e,4) for e in val])
