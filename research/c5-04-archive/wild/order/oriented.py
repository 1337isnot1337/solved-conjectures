from groups import *
from socket_pair_moment import price_function
from joint_transfers import supports
from cut_transfer import partitions
from collections import Counter
def chg(m,key):
 cap,avg=cached(m,key)
 p=price_function(26,cap,10**9,expected_outside=avg)
 sig=price_function(26,cap,10**9,signature_only=True,expected_outside=avg)
 ratio=1275/(math.comb(51,9)*partitions(42)*10**18)
 for t in [(26,),(4,)+11*(2,),(2,)*13,(4,4,5,6,7)]:
  cost=p(t)
  c=Counter();parts=Counter()
  for (a,b,i,r,s),v in cost.items():
   if a!=6 or b<6:continue
   f=cost[b,a,i,s,r]
   d='short' if b==6 else 'long'
   c[d,'direct']+=v*ratio;c[d,'minimum']+=min(v,f)*ratio
   parts[b,i]+=(v-min(v,f))*ratio
  print(t,{k:round(v,3)for k,v in c.items()},[(k,round(v,3))for k,v in parts.most_common(4)])
  if len(t)==1:
   for mask,z in supports(t).items():
    s,both,alpha,mate,last=mask
    if (2*s-alpha)!=6 or both or mate:continue
    by=Counter()
    for k,v in sig(*mask):
     if k[1]>=6:by['short' if k[1]==6 else 'long',k[2]]+=v*ratio*117300*32/1275
    print(mask,dict(by))
if __name__=='__main__':chg(1200,'caps0_0_54375_54375')
