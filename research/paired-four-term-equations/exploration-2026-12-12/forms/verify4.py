u=list(map(int,open("cert4-320")));m=len(u)
z=[sum(u[(i-j)%m]for j in range(4))for i in range(m)]
print(m,sum((u[i]+u[(-i-3)%m])**2 for i in range(m)),sum(u),max(map(abs,u)))
print(sum(x*x for x in u),sum(y*y for y in z),sum(v*z[(4*i)%m]for i,v in enumerate(z)))
print(' '.join(map(str,u[:159])))
for t in [1,2,3,6,12]:
 n=m*4*t;N=n//4
 def U(i):return u[i%m] if 1<=i<=n-4 else 0
 def F(i):return sum(U(i-j)for j in range(4))
 A=2*sum(U(i)**2 for i in range(1,n+1))
 B=4*sum((F(i)-F(i-N))**2 for i in range(1,n+N))
 C=8*sum(F(d)*F(4*d) for d in range(1,N+1))
 print(t,A,B,C,A+B+C,'intercept',A+B+C+n//80,flush=True)
