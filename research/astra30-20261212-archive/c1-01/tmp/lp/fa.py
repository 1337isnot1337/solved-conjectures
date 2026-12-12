from fractions import Fraction as Q
from math import comb
s=Q(3,125)
six=Q(1,3)
nodes=[((six+s)/2,s),(six-s,s),(2*six/3,six/3)]
def evaluate(a,d):
 M=a+six; C=a+d; P=1+d-M
 V=six-s
 G=Q(608,1000)
 small=a*(C*(G+2*d-M)+s*(M-d/2))-Q(3,10)*d*(a+V)
 G=Q(6152,10000)
 big=a*(C*(G+d-M)+s*P)-d*V*(G-a)
 return small,big
def coeff(t=nodes):
 w=[evaluate(*p) for p in t]
 for e in (0,1):
  a,b,c=[z[e]for z in w]
  edge=[]
  for i,j in ((0,1),(1,2),(2,0)):
   for h in [1,2]:
    aa,bb=[w[k][e]for k in (i,j)]
    q,r=[evaluate(*[(m*x+(3-m)*y)/3 for x,y in zip(t[i],t[j])])[e]for m in [h,3-h]]
    # b2: q*27=A+6X+12Y+8B and r*27=8A+12X+6Y+B
    edge.append((2*(27*q-h**3*aa-(3-h)**3*bb)-(27*r-(3-h)**3*aa-h**3*bb))/18)
  cen=evaluate(*[sum(z)/3 for z in zip(*t)])[e]
  interior=(27*cen-a-b-c-3*sum(edge))/6
  print([round(float(z),7)for z in [a,b,c]+edge+[interior]])
coeff()
