from pc0 import *
for ix,line in enumerate(open('rootsq')):
 n,k,*a=map(int,line.split()); Q=list(zip(a[n::2],a[n+1::2]));a=a[:n]
 deg=collections.Counter(itertools.chain.from_iterable(Q))
 D=[x for x in deg if deg[x]==5]
 L=sorted(loss(a,x,y)for x,y in Q if x in D and y in D)
 if k>18 and not(k==19 and len(L)==6):continue
 print(ix,k,L,sorted(loss(a,x,y)for x,y in Q))
