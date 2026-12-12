from probe11 import *
def twin(H):
 seen=set()
 for x,r in de(H).items():
  if r>=3:
   for q in combinations((e-{x} for e in H if x in e),3):
    z=frozenset.union(*q)
    if z in seen:return True
    seen.add(z)
 return False
def q9(n,m,t,H=None):return 2*(n+m)-9*t
def s9(n,m,t,H=None):return 3*n+m-9*t
def p11(n,m,t,H=None):return 3*n+2*m-11*t
def p5(n,m,t,H=None):return 5*n+3*m-18*t
def p27(n,m,t,H=None):return 7*n+5*m-27*t
if __name__=='__main__':
 A=list(cases11()); B=[a for a in A if not twin(a[3])]
 print(len(A),len(B))
 for L in [A,B]:
  for f in [q9,s9,p11,p5,p27]:
   C=Counter((f(n,m,t),n,m,t) for n,m,t,H in L)
   print(f.__name__,sorted(C.items())[:14])
  print("I11 leaf",Counter((n,m,t,max(de(H).values())) for n,m,t,H in L if p11(n,m,t)<=1 and min(de(H).values())==1))
  print("I9b",Counter((q9(n,m,t),n,m,t,min(de(H).values()),max(de(H).values())) for n,m,t,H in L if q9(n,m,t)<0).most_common(18))
