from linkcnt import *
def enumerate_links(n,ds,es):
 F=forbidden(n)
 q=[]
 for i,d in enumerate(ds):
  if d:q.append([pair(*p) for p in combinations(range(3*i,3*i+3),2)])
 for (i,j),e in zip(combinations(range(n),2),es):
  if e:q.append(options(i,j,e))
 return set(extend(q,F))
if __name__=='__main__':
 for n in [2,3,4]:
  v=enumerate_links(n,[1]*n,[2]*(n*(n-1)//2))
  print('all',n,len(v))
  for w in sorted(v)[:5]:print(fmt(w))
 v=enumerate_links(3,[0,0,1],[4,3,1]);print('4+1',len(v))
 v=enumerate_links(4,[0]*4,[3,2,3,3,2,3]);print('C4',len(v))
