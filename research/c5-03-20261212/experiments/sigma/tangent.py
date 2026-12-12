from math import *
for d,f in [(2,[.588,0]),(4,[.83,.535,.24,0]),(4,[.83,.539,.248,0]),(4,[.83,.54,.25,0]),(2,[.58,0])]:
 t=.7;c=.18;C=.32; r=.59
 mm=[]
 for k in range(d):
  s=f[k:]
  for j in range(10):
   v=s[0];w=v-s[min(1,len(s)-1)]
   x=min(r,max(0,1/c-(1-v)/w)) if w>0 else 0
   g=-log(1-v+w*x)+c*(j*r+x)+C*k
   mm.append((round(g,6),j,k,round(x,5)))
   s=[(1-r)*a+r*b for a,b in zip(s,s[1:]+[0])]
 print(f,sorted(mm)[:3])
b=.0845
for d in (1,2,3,4,5,6,7,8,9):
 z=t+t*t+(t**4 if d>=4 else 0) if d>=2 else 1
 mass=(t+2*t*t+(2*t**3 if d>=3 else 0)+(4*t**4 if d>=4 else 0)+(4*t**5 if d>=5 else 0))/z
 h=sum((t*exp(C*1.2/11))**j for j in range(6,d+1))
 print(d,'needs',11*(log(z)-b*d)+c*mass,'cost',log(z*exp(c*mass/11)+h)/d,'highw',log(max(1,t**1.2+t**2.4+(t**4.8 if d>=4 else 0)+sum(t**(1.2*j) for j in range(6,d+1))))/(1.2*d)+C/11)
