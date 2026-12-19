import numpy as np
from itertools import combinations_with_replacement, product
from scipy.optimize import milp,Bounds,LinearConstraint
def generate(ms,l,R):
 n=np.array([l+27,l]+[v for x in ms for v in [x,x]])
 ds=np.array([2*m-R for m in ms]);dd=9*l-72+3*R
 Vs=[]
 for g in range(8):
  if g>=2:
   for h in range(3):
    v=[3+h,h]+[2-h]*6; v[g]=3+h;v[g^1]=h
    if h<=l:Vs.append((g,v))
  else:
   for h in range(min(l,7)+1):
    for x in range(8):
     for y in range(8):
      z=(7 if g else 4)-x-y-h
      if z<0 or (not g and any(i%2 for i in [h,x,y,z])):continue
      if g and h>=l:continue
      Vs.append((g,[h if g else 6+h,h,x,x,y,y,z,z]))
 L=len(Vs)
 groups=np.array([g for g,_ in Vs]);T=np.eye(8)[groups];V=np.array([v for _,v in Vs])
 M=[];B=[]
 for i in range(8):
  M.append(T[:,i]);B.append(n[i])
  M.append(T[:,i]*V[:,1]);B.append(dd if i<2 else ds[(i-2)//2])
  for j in range(i+1):
   M.append(V[:,i]*V[:,j]+T[:,i]*V[:,j]);B.append(2*n[i]*n[j]+12*n[i]*(i==j))
   if i!=j:M.append(V[:,i]*T[:,j]-V[:,j]*T[:,i]);B.append(0)
 M=np.array(M);B=np.array(B)
 hi=np.full(L,99.0)
 for i,(g,v) in enumerate(Vs):
  if g==1 and h_min_contradiction(v,ms,l):hi[i]=0
 res=milp(np.zeros(L),integrality=1,bounds=Bounds(np.zeros(L),hi),constraints=LinearConstraint(M,B,B),options={'time_limit':45})
 print(ms,l,R,res.message[:49])
 if res.x is not None:
  print(' '.join(str(g)+':'+''.join(str(b) for b in v)+'x'+str(round(t)) for (g,v),t in zip(Vs,res.x)if t>0.5))
 return Vs,M,B,hi
def h_min_contradiction(v,ms,l):return False
def options():
 for s in combinations_with_replacement([36,44,48],3):
  m=[sum(s)//4-x//2 for x in s];l=36-sum(m)
  if min(m)<8:continue
  for R in range(2*min(m)+1):
   e=[2*x-R for x in m];h=9*l-72+3*R
   if h%2 or not 0<=h<=l*l//2 or any((3*x+y)%2 or 3*x+3*y+max(0,y-x)>x*(x-1)-3*x-y for x,y in zip(m,e)):continue
   yield m,l,R
if __name__=='__main__':
 for m,l,R in options():generate(m,l,R)
