from patterns import *
def mx(v):
 m=Real('m'+str(v[0])+str(len(v)))
 s.add(Or(*[m==p for p in v]),*[m>=p for p in v])
 return m
def fixedA():
 A=profile(s,"A",mi=4)
 # Max at pos 1, sorted singletons. Avoid use of A row inequalities other than weights.
 return A
def fixedR(name):
 R=profile(s,name,0)
 # assume a chosen max terminal row 16, other positions sorted by pair weight at row
 s.add(*[R[15]<=R[31-i]for i in pts])
 s.add(*[R[16+i]>=R[16+2*i]for i in (1,2,4)])
 s.add(R[24]+A[1]<15)
 return R
def maxby(W):
 return [mx([W[t]for t in row]) for row in sets]
def prepare():
 global s,A,B,D,I,M
 s=solver()
 A=fixedA();B=fixedR("B");D=fixedR("D");I=[A,B,D]
 M=[maxby(i) for i in I]
 v,x,z=[m[2]for m in M]
 s.add(x>=z)
 s.add(Or(v+x+z<=11+A[2],And(v==A[1],A[2]==0,z==0),x==0))
 for j in range(2,5):
  t=11*j-sum(m[j]for m in M)
  s.add(t>=11-A[1])
  if j==3:s.add(t>=3)
  if j==4:s.add(t>=Q(9,2))
 # A may hide a position among 2,4,8,16 when selecting row. use maxima on 1,2,4,8 subset.
def test(row,perm1,perm2):
 points=[[i for i in pts if i!=row],perm1,perm2]
 def mask(b,s):return sum(y for j,y in enumerate(b)if s>>j&1)
 conflicts=[]
 for J in range(1,15):
  a,y,z=[mask(p,J)for p in points]
  bound=11*J.bit_count()+4
  if J.bit_count()==1 and a!=1:continue
  conflicts.extend([A[a]+B[y+16]+D[z]>=bound,A[a]+B[y]+D[z+16]>=bound])
 return Or(*conflicts)
def show(s,I):
 for W in I:showmodel(s,W)
def main():
 prepare()
 row=16
 if len(sys.argv)>1: row=int(sys.argv[1])
 perms=list(permutations(pts[:-1]))
 print('start',row,flush=True)
 for t,b in enumerate(perms):
  for d in perms:s.add(test(row,b,d))
  if t in [0,1,3,7,11,15,23]:
   print('sub',t,flush=True)
   res=s.check()
   print(res,flush=True)
   if res==unsat: break
   show(s,I)
if __name__=='__main__': main()
