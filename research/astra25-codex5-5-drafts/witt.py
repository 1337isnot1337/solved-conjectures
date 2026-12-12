import itertools
def graph():
 g=sum(1<<i for i in [0,1,5,6,7,9,11]); set0=[0]
 for j in range(12):set0+=[x^(g<<j) for x in set0]
 blocks=[x for x in set0 if x.bit_count()==8]; n=len(blocks)
 assert n==506
 return [{j for j,y in enumerate(blocks) if not x&y} for x in blocks]
if __name__=='__main__':
 from collections import Counter
 a=graph()
 b=[set().union(*(a[y] for y in adj)) | adj for adj in a]
 print('degree/b2',Counter((len(x),len(y)) for x,y in zip(a,b)))
 print('unique',Counter(len(a[x]&a[y]) for adj in a for x,y in itertools.combinations(adj,2)))
 print('locked',Counter(sum(len(a[y]-b[x]-b[u]) for u in a[x]-b[y]) for adj in a for x,y in itertools.combinations(adj,2)))
