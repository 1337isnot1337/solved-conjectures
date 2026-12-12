from cyclestate import *
from scipy.optimize import linear_sum_assignment
Pq=list(I.combinations_with_replacement(range(9),2))
def score(c,cycles=cyc):return np.array([min(sum(c[a,b] for a,b in demand) for demand in ent(ch)) for ch in cycles])
def testpair(c,w,prt=False):
 a=np.zeros((9,9)); w=np.array(w)
 for i,j in Pq:
  s,t=sorted([c[E[i][0],E[j][k]]+c[E[i][1],E[j][1-k]] for k in range(2)])
  a[i,j]=a[j,i]=(2*s+t)/6
 l=np.repeat(range(9),w);z=l[linear_sum_assignment(-a[l[:,None],l])[1]]
 val=a[l,z].sum()-sum(x*c[u,v] for x,(u,v) in zip(w,E))
 if prt:print('gap',val,'pairs',list(zip(l,z)))
 return val
def generate():
 for sm in I.chain(I.combinations(H,1),I.combinations(H,2)):
  yield str(sm),dist([int((a in sm)!=(b in sm)) for a,b in E])
 for sm in I.combinations(H,2):
  yield 'b'+str(sm),dist([1+int((a in sm)==(b in sm)) for a,b in E])
if __name__=='__main__':
 for name,c in generate():
  w=[1]*9;v=testdual(c,cyc,w,False);u=testpair(c,w)
  if u>-2:print(name,round(v,4),round(u,4))
