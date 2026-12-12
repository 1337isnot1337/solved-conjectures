from anchor import *
def mk(T,smap):
 return basic(T)|{(r,3+i,3+j) for (i,j),r in smap.items() if r>=0}
def label(i,j,att):
 if i==j:return -1
 if not att:return 3-i-j
 return j if (j-i)%3==1 else i
def buildrow(T,D):
 return {(i,j):label(T[i],T[j],True)for i,j in combinations(range(3),2)}|{(i,3+u):D[u][i] for i in range(3) for u in range(len(D))}
def masks(t):
 out=[]
 T=(0,1,2,t)
 for p in product(*[[-1] if i==t else range(3) for i in range(3)]):
  E=mk(T,buildrow(T,[p]))|{(3,4,5)}
  if good(len(T)+3,E):
   out.append(p)
   print(t,p,[l for l in combinations([3,4,5],2) if good(len(T)+3,E|{(*l,6)})])
 return out
if __name__=='__main__':masks(0)
