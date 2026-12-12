from ast import literal_eval
from itertools import product
d=literal_eval(open('phasedata').read())
periods=[900,600,450,360,300,225]
L=[-40,0,175,-23,120,40]
U=[-20,0,181,-17,120,40]
def verifies(x):
 for sign in (1,-1):
  y=x if sign==1 else list(zip(*x))
  for t in (0,600,1200):
   s=[]
   for i in range(6):
    k=(2*(t-L[i])-y[i][1])//(2*periods[i])
    r=t-k*periods[i]
    if 2*r+y[1][i]>2*U[i]:break
    s.append(r)
   else:
    if 2*(s[2]-s[3])+y[3][2]<=396:return (sign,t,s)
for x in d:
 s=verifies(x)
 print(s)
 assert s
for a,(b,c) in product((20,40),[(175,-23),(175,-17),(181,-17)]):
 p=0
 for l,r in sorted((x+k*q-240//i,x+k*q+240//i)for i,x,q in zip([2,3,4,5,6,8],[-a,0,b,c,120,40],periods)for k in range(-1,i+2)):
  if l>=1800:break
  assert l<=p
  p=max(p,r)
 assert p>=1800
print('all pass')
