from pc0 import *
for ix,line in enumerate(open('rootsq')):
 if ix not in [50,103,110,145,165]:continue
 n,k,*a=map(int,line.split()); Q=list(zip(a[n::2],a[n+1::2]));a=a[:n]
 deg=collections.Counter(itertools.chain.from_iterable(Q))
 D=[x for x in deg if deg[x]==5]
 print(ix,k, D, [loss(a,x,y)for x,y in Q if x in D and y in D])
 print('w',sum(3/(17+3*loss(a,x,y))*(1-((x in D and y in D)/16)) for x,y in Q))
 for x in D:
  print(x,' '.join(str(i)+'/'+str(loss(a,x,i))+':'+''.join(str((a[i]&a[j]).bit_count()-1)for j in bits(a[x])if j!=i) for i in bits(a[x])))
