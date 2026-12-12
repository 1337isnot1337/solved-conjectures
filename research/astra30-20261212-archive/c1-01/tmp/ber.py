from itertools import product, combinations_with_replacement
from collections import Counter
from time import monotonic

G=8
Q=(2*G)**4
N=6421*32
J=500*32
matrix=((36,0,0,0,0),(-39,144,-108,48,-9),(26,-128,240,-128,26),(-9,48,-108,144,-39),(0,0,0,0,36))
def grid(points):
 for i,j in [(x,x) for x in points]+list(zip(points,points[1:])):
  yield i*j*(Q//(G*G)),2*G-i-j

def transform(v):
 a,b,c,d,e=v
 return (36*a,-39*a+144*b-108*c+48*d-9*e,26*a-128*b+240*c-128*d+26*e,-9*a+48*b-108*c+144*d-39*e,36*e)
def split(v):
 a,b,c,d,e=v
 m=a+4*b+6*c+4*d+e
 return (16*a,8*(a+b),4*(a+2*b+c),2*(a+3*b+3*c+d),m),(m,2*(b+3*c+3*d+e),4*(c+2*d+e),8*(d+e),16*e)
count=Counter()
def verify(rows,k=0):
 if min(map(min,rows))>=0:
  count[k]+=1
  return True
 if k>20 or min(rows[i][j] for i in (0,-1) for j in (0,-1))<0:return False
 left,right=zip(*(split(row) for row in rows))
 return verify(list(zip(*left)),k+1) and verify(list(zip(*right)),k+1)
def check(first,second):
 (a,na),(b,nb)=first
 (d,nd),(e,ne)=second
 A=Q-a;B=Q-d;R=A+b;V=B+e;M=A*B//Q-na*nb*nd*ne
 sharp=(A==B==M==Q and {b,e}=={0,Q})
 def val(i,j):
  T=N//8*((4+i) if sharp else 2*i); S=T*j//4;Y=T-S;H=N-T
  C=2*Q*J+R*S+V*Y;L=C+Q*H;F=S*(C+H*R);W=Y*(C+H*V)
  K=(S*A+Y*B)*J+M*S*Y
  return 12*J*L*(J*L+F+W)-16*L*H*K-(F-W)**2
 z=[transform([val(i,j) for j in range(5)]) for i in range(5)]
 return verify([transform(row) for row in zip(*z)])
if __name__=='__main__':
 start=monotonic()
 pars=list(product(grid([0,1,2,4,8]),grid([0,1,3,5,8])))
 failures=0
 for f,s in combinations_with_replacement(pars,2):
  if not check(f,s):
   failures+=1
   if failures<12:print('bad',f,s,flush=True)
 print(len(pars),failures,sorted(count.items()),monotonic()-start)
