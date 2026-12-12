from trial import *
from collections import Counter
from socket_pair_moment import price_function
m=int(sys.argv[2]);d=int(sys.argv[3]);x=int(sys.argv[4]);w=root/f'w{m}_{m}'
cs,by=pickle.load((w/f'c_{m}_{d}_{x}').open('rb'))
def cap(h,q):return min(cs[h,q],cs[0,q-h])
avg=conditional_outside_prices(m,cap,by)
ev=price_function(p+1,cap,10**9,expected_outside=avg)
from cut_transfer import partitions
from socket_price_transfer import FRAMES
for ty in [(p+1,),(p-1,2),(p-3,4),(p-7,4,4)]:
 counts=ev(ty);ab=Counter();ii=Counter();loss=Counter();c=Counter()
 for (a,b,i,r,s),v in counts.items():
  if min(a,b)<6: continue
  h=min(v,counts[b,a,i,s,r])
  val=float(h*W/(FRAMES*10**18));ab[min(a,b),max(a,b)]+=val
  ii[i]+=val;loss[a]+=float((v-h)*W/(FRAMES*10**18));c[n-a-b+i]+=val
 print('type',ty,'full',sum(ab.values()),'loss',sum(loss.values()))
 for r in [ab,ii,c]:
  print([(k,round(v,2)) for k,v in r.most_common(11)])
print('caps',[(q,round(float(cap(5,q)),4))for q in range(5,n+1,3)])
