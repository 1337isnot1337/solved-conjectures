from two import *
t=[]
for l in open('sat2.log'):
 z=l.split()
 if len(z)!=14 or z[0] not in ('3','5'):continue
 k,w,r=map(int,z[:3]);a=z[3:]
 S=tuple((i,2*j+1) for i,x in enumerate(a) for j in range(1,5) if x[j-1]!=x[j])
 R=[(2*i-1)%11 for i,x in enumerate(a) if x[-1]==a[(i+5)%11][0]]
 T=[]
 for i,h in S:
  T.append(((2*i+h-1)%11,(2*i-1)%11,2*i%11))
 def norm(m):
  return min((tuple(sorted(((i*d+b)%11,h if d==1 else 12-h) for i,h in S)),tuple(sorted((x*d+(0 if d==1 else -1)+2*b)%11 for x in R))) for b in range(11) for d in [1,-1])
 print('S',S,'R',R,'crossing, L, R',T,'normal',norm(0))
