from hess import *
def table():
 t=defaultdict(list)
 for i,j,l,w in cases():t[i,j].append(l)
 return { (i,j):[x for x in a if len(x)==max(map(len,a))] for (i,j),a in t.items()}
if __name__=='__main__':
 T=table()
 for i in [0,1,2,10,13,14,15]:
  print(i,' '.join('%s/%s/%s'%(j,term(i,j),'|'.join(''.join(map(str,e))for e in T[min(i,j),max(i,j)])) for j in range(36) if (min(i,j),max(i,j))in T))
 print('zero',[(i,j) for i in range(36) for j in range(i,36) if not term(i,j) and j!=i])
