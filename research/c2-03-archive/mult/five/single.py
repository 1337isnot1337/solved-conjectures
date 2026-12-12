from patterns import *
def mx(v):
 m=FreshReal()
 s.add(Or(*[m==p for p in v]),*[m>=p for p in v])
 return m
def show(s,I):
 for W in I:showmodel(s,W)
def run(extra=''):
 global s
 s=solver()
 A=profile(s,'A',mi=4)
 B=profile(s,"B",0)
 # Allow enlargement of A by any four chosen positions, maximum singleton first.
 # Only A on 4 positions needed. A[16] can be taken zero on extending the restriction to the unused point.
 s.add(*[B[16+i]>=B[16+2*i]for i in (1,2,4)])
 s.add(B[24]+A[1]<15)
 v=mx([A[m]for m in sets[2]])
 x=mx([B[m]for m in sets[2]])
 z,Z=Reals('z Z')
 s.add(B[15]<=12,B[15]+x<=16,z<=8,Z<=12,z<=Z,z>=0)
 t=mx([A[m]for m in sets[3]])
 y=mx([B[m]for m in sets[3]])
 u=A[1]
 s.add(v+x+z<=11+u,t+y+Z<=30)
 s.add(Or(v+x+z<=11+A[2],And(v==u,A[2]==0,Or(x==0,z==0)),And(x==0,z==0)))
 if extra=='low':s.add(Z<10)
 if extra=='core':s.add(Z<10,z<5)
 if extra=='heavy':s.add(u>=9)
 if extra=='atom':s.add(A[2]>=6)
 if extra=='pairs':s.add(z>0,x>0)
 if extra=='no3':s.add(Z==z)
 for b in permutations(pts[:-1]):
  bad=[]
  for S in range(1,15):
   U=sum(b[j]for j in range(4)if (S>>j)&1)
   bound=11*S.bit_count()+4
   bad.append(A[S]+B[U+16]+[0,0,z,Z][S.bit_count()]>=bound)
  s.add(Or(*bad))
 res=s.check()
 print(extra,res,flush=True)
 if res==sat:
  M=s.model()
  print([str(M.eval(a))for a in (u,A[2],v,t,x,y,z,Z,B[15])]);show(s,[A,B])
if __name__=='__main__':
 for case in ('','low','core','heavy','atom','pairs','no3'):
  run(case)
