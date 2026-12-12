from decimal import Decimal as N,getcontext
getcontext().prec=60
def poly(y):
 return 384*y**7+1744*y**6-832*y**5-86712*y**4+379016*y**3-697963*y**2+617212*y-215708
lo=N('1.46387722696');hi=N('1.46387722697')
for _ in range(138):
 m=(lo+hi)/2
 if poly(m)>0:hi=m
 else:lo=m
y=(lo+hi)/2
def dr(L):
 return 8*(L-1)*((6-4*y)*L-(y-1)**2)+4*(L-1)**2*(6-4*y)-2*L+2*y
lo=N('1.85053');hi=N('1.85055')
for _ in range(145):
 m=(lo+hi)/2
 if dr(m)>0:hi=m
 else:lo=m
L=(lo+hi)/2
U=2+1/L; V=1+2/L; W=2*(L-1)**2; F=2+(y-1)/L; det=4*U*W-V**2
a=(2*W*F-V)/det; c=(2*U-V*F)/det
s=(L-1)*c; x=c+s; D=y-2*(a+c); miss=a*(1-a-D)/x; p=c-s+miss; w=1-a-x-p; theta=1-miss/a
print('coefficient, ratio, masses',*[str(i)[:30] for i in [y,L,a,p,x,w]],flush=True)
# Build all adjacency rows. For each edge actually look for a highest-degree common neighbor.
for n in (501,512,773,1024,1235,1386,1667):
 A=int(n*a); P=int(n*p); X=int(n*x); Z=n-A-P-X
 g=[0]*n
 def edge(i,j):
  assert i!=j
  g[i] |= 1<<j;g[j] |= 1<<i
 for i in range(A):
  g[i]=((1<<P)-1)<<A|((1<<Z)-1)<<(n-Z)
 for j in range(A,A+P):
  g[j]=((1<<A)-1)|((1<<X)-1)<<(A+P)
 for j in range(A+P,n-Z):g[j]=((1<<P)-1)<<A
 for j in range(n-Z,n):g[j]=(1<<A)-1
 run=int(theta*X)
 for i in range(A):
  for j in range(run):edge(i,A+P+(i*run+j)%X)
 for i in range(Z):
  for j in range(1,int(n*c+100)//2+1):edge(n-Z+i,n-Z+(i+j)%Z)
 d=list(map(int.bit_count,g))
 assert 2*sum(d)>n*n
 bands=sorted(set(d),reverse=True)
 sets=[(degree,sum(1<<i for i,di in enumerate(d) if di==degree))for degree in bands]
 best=0
 for i,row in enumerate(g):
  assert (row>>i)&1==0
  choices=row&((1<<i)-1)
  while choices:
   bit=choices&-choices; j=bit.bit_length()-1
   assert g[j]&(1<<i)
   common=g[j]&row
   if common:best=max(best,d[i]+d[j]+next(b for b,mask in sets if mask&common))
   choices-=bit
 print(n, sum(d)//2, best, str(best-y*n)[:14],flush=True)
 assert y*n<best<=y*n+300

