exec(open('times.py').read().split("for k in [100")[0])
from itertools import groupby
for k in [1,2,3,4,5,6,7,8,10,11,14,16,19,20,24,25,27,28,29,30,31,32,33,35,36,39,43,45,50,64,77,91,100,117,125,140]:
 a=pairs[k]
 events=[]; f=0
 for z in sorted(a):
  if z>500:break
  if a[z]>z:f+=1
  else:f-=1
  if f==0:events.append(z)
 print(k,events[:6],[(min(g),max(g),len(g)) for d,G in groupby((z for z in sorted(a)if z<=500),key=lambda z:a[z]>z)if len(g:=list(G))>=k/3][:6])
