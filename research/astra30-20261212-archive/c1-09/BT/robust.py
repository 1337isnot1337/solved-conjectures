from local import *
from fam import Q
from scipy.optimize import milp,LinearConstraint,Bounds
def cost(F):
 tri=sorted(Q)
 def ix(a,b,c):
  if len({a,b,c})<3:return -1
  h=(1<<a)|(1<<b)|(1<<c)
  if h in F:return -1
  return min(tri.index(h),tri.index(63^h))
 L=[]
 for a,b in it.combinations(C,2):
  for c in C:
   q=np.zeros(82,dtype=int)
   q[6*a+c]+=1;q[6*b+c]+=1;q[36+6*a+b]-=1
   if ix(a,b,c)>=0:q[72+ix(a,b,c)]+=1
   L.append(q)
 w=np.zeros(82,dtype=int);w[:36]=-1;w[36:72]=np.triu(np.ones((6,6),int),1).ravel()
 L.append(w)
 w=np.zeros(82,dtype=int);w[:36]=diag[:36];L.append(w)
 M=np.array(L);low=np.zeros(len(M));low[-1]=1
 cost=np.zeros(82,dtype=float);cost[72:]=1;cost[:36]=1e-5
 r=linprog(cost,A_ub=-M,b_ub=-low,method='highs-ds',options={'threads':1})
 assert r.success
 u=integral(r.x)
 assert min(M@u-low)>=0
 w=u[:36].reshape(6,6)
 val=sum(min(w[i,c]+w[j,c]for c in C if len({i,j,c})<3 or (1<<i|1<<j|1<<c) in F) for i,j in it.combinations(C,2))
 print(' '.join(map(digits,F)),':',' '.join(''.join(map(str,g))for g in w), ':',val,w.sum(),w.trace(),sum(u[72:]),str(Qr(int(w.trace()),int(sum(u[72:])))),flush=True)
 return w
if __name__=='__main__':
 for line in open('local-certs.txt'):
  F=tuple(sum(1<<int(i)for i in t)for t in line.split(':')[0].split());cost(F)
