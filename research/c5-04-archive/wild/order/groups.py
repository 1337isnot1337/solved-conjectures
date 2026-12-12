from start import *
from socket_pair_moment import price_function
from cut_transfer import partitions
from collections import Counter
def cached(m,key):
 data,by=pickle.load(open(W/'t1195_1205'/key,'rb'))
 def cap(h,q):return min(data[h,q],data[0,q-h])
 avg=conditional_outside_prices(m,cap,by)
 return cap,avg
if __name__=='__main__':
 cap,avg=cached(1195,'caps0_1000_53000_85000')
 p=price_function(26,cap,10**9,expected_outside=avg)
 for t in [(26,),(4,)+11*(2,),(2,)*13,(4,4,5,6,7)]:
  cost=p(t)
  m=Counter();A=Counter();cnt=Counter()
  for (a,b,i,r,s),v in cost.items():
   if min(a,b)<6:continue
   f=min(v,cost[b,a,i,s,r])*1275/(math.comb(51,9)*partitions(42)*10**18)
   m[min(a,b),max(a,b),i]+=f
   A[51-a-b+i]+=f
   cnt[min(a,b)]+=f
  print(t,sum(m.values()),[(k,round(v,3))for k,v in m.most_common(12)],flush=True)
  print('q',sorted((k,round(v,2))for k,v in A.items()),sorted((k,round(v,3))for k,v in cnt.items()),flush=True)
