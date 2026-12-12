import numpy as np, itertools,warnings
from scipy.optimize import linprog
warnings.filterwarnings("ignore")
def pressure(a=3,m=.527,e=1):
 t=(a+4)/7
 for i,j in [(1,3),(1,7),(3,5),(3,13),(3,7),(7,11),(3,15),(7,15),(1,15)]:
  V=sorted({1,2,4,8,15,i,j})
  E=[tuple(sorted((i,j)))]+[p for p in itertools.combinations_with_replacement(V,2) if (p[0]&p[1]) and p!=(i,j)]
  def profile(u):
   return np.array([sum(tuple(sorted(e))==ij for e in itertools.combinations(u,2)) for ij in E])
  A=[]
  for l in range(2,6):
   for x in itertools.combinations_with_replacement(V,l):
    if all(k&r for k,r in itertools.combinations(x,2)):
     A.append(profile(x))
  for k in V:A.append(10*profile((k,k)))
  for k in [1,2,4,8]:
   A.append(-profile((k,15))/m)
  def v(k):return sum((a if s==15 else 1)*profile((k,s)) for s in (1,2,4,8,15))
  A=np.array(A)
  out=[]
  for y in [.01,.5,.585786437627,.75,1.]:
   if j==15 and i==1:y=max(m,y)
   ans=linprog(-v(i)-e*v(j),A,np.r_[np.ones(len(A)-4),-np.ones(4)],bounds=[(y,y)]+[(None,None)]*(len(E)-1),options={'threads':1})
   if ans.success:out.append(round(-ans.fun-(1+e)*t,5))
   if y==.585786437627 and ans.success:
    X=ans.x
    if i==1 and j==7:
     print('det',dict((x,round(float(w),3)) for x,w in zip(E,X)),flush=True)
  print(a,(i,j),out, flush=True)
if __name__=='__main__':
 for a in [3.,2.7,2.5,2.15,3.5]:pressure(a)
