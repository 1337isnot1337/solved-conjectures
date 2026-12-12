from h2 import good
from linkcnt import *
def basic(T):
 return {(0,1,2)}|{(*sorted({0,1,2}-{t}),3+i) for i,t in enumerate(T)}
def cases(T):
 E=basic(T)
 for L in product(*[([-1] if t==s else [0,1,2]) for t,s in combinations(T,2)]):
  A=E|{(k,3+i,3+j) for k,(i,j) in zip(L,combinations(range(3),2)) if k>=0}
  if good(6,A):yield L,good(6,A|{(3,4,5)})
if __name__=='__main__':
 for t in [(0,0,0),(0,0,1),(0,1,2)]:print(t,*cases(t),sep='\n')
