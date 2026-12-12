import itertools as it, math
from collections import Counter
import numpy as np
from scipy.optimize import linprog
cycles=[[16],[4,12],[12,4],[6,10],[10,6],[8,8],[4,4,8],[8,4,4],[4,6,6],[6,4,6],[4,4,4,4]]
# labels 0..2 root to S, i=S pairs, 3..6 root to Y
def hist(c):
 j=0;u=[];v=[]
 for k in c:
  u.extend((1<<(j+x))|(1<<(j+x+1))for x in range(0,k,2))
  v.extend((1<<(j+x))|(1<<(j+(x+1)%k))for x in range(1,k,2))
  j+=k
 v.sort(key=lambda u:not(u&1))
 def kind(s,m): return sum(s&t==t for t in m[1:])+3*(s&m[0]!=m[0])
 z=Counter()
 for p in it.combinations(range(1,16),6):
  s=1+sum(1<<i for i in p)
  a,b=kind(s,u),kind(s,v)
  z[min(a,b),max(a,b)]+=1
 return z
def choices():
 for t in range(7):
  for h in range(7-t):
   for y in range(6):
    for x in range(10-y):
     d=6-h-2*t+x-2*y
     v=9-x-d-y
     if min(d,v)<0:continue
     yield (h,x,t,y),(6-h-t,h,t,x,v,d,y)
allc=list(choices())
hh=[hist(c) for c in cycles]
p=list(it.combinations_with_replacement(range(7),2))
M=np.array([[n[i]*(n[j]-(i==j))//(1+(i==j)) for i,j in p] for k,n in allc]+[[-h[i,j] for i,j in p] for h in hh],float).T
M=np.vstack([M,[0]*len(allc)+[1]*len(hh)])
b=[0]*len(p)+[105]
def lp(goal,show=0):
 res=linprog([goal(*k)for k,f in allc]+[0]*len(hh),A_eq=M,b_eq=b)
 if show:
  print([(k,round(float(x),1))for (k,n),x in zip(allc,res.x)if x>.05 and not k[3]])
  print([(v,round(float(x),1))for v,x in zip(cycles,res.x[len(allc):])if x>.05])
 return res.fun
if __name__=='__main__':
 for h0 in range(2,6):
  for x0 in range(4):
   print(h0,x0,lp(lambda h,x,t,y:int(not y+t and h<=h0 and x<=x0),h0==3 and x0==2))
