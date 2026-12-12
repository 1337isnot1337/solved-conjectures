from poly import *
import math
def bounds(d):
 def top(q):
  return sum(c*pow(d,sum(k-1 for k in beta)) for beta,c in coeff(q).items() if c>0 or not beta)
 def bottom(q):
  return sum(c*pow(d,sum(k-1 for k in beta)) for beta,c in coeff(q).items() if c<0 or not beta)
 def difflo(m,n):
  return sum(c*pow(d,sum(k-1 for k in beta)) for beta,c in diff([(1,coeff(m)),(-1,coeff(n))]).items() if c<0 or not beta)
 H=[.5]
 for i in range(1,141):H.append(2/i*sum(pow(d,j-1)*H[i-j] for j in range(1,i+1,2)))
 b,c,e,f,g=[top(q) for q in [(3,),(3,3),(4,),(4,4),(4,3)]]
 V3=(1+b)/(1-c)
 V5=prod(1/(1-H[j]) for j in range(5,140,2))
 pe=prod(1/(1-H[j]) for j in range(6,140,2))
 ne=prod(1/(1+H[j]) for j in range(6,140,2))
 V4=1/(1-f)
 cost=V3*(V5*V4*((pe+ne)*e/2+(pe-ne)/2)-e)
 J=difflo((2,2),(2,)*3)
 K=difflo((3,),(3,2))
 r=J+min(0,K-e-g*V3)-cost
 extra=difflo((4,2),(4,2,2))*1/3+difflo((3,3),(3,3,2))*(2/3)**6+difflo((5,),(5,2))*(2/3)**5
 print(d,*(round(float(t),4)for t in [J,K,e,g,c,f,cost,r,r+extra]))
if __name__=="__main__":
 for d in [0,.1,.125,.15,1/6,.175,.19,.2,.25,1/3,.4,.5]:bounds(d)
