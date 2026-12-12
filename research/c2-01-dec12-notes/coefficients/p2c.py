from math import sqrt,pi
for n in range(5,10):
 N=n-1;r=(2*n-5)/(2*n-1)
 c=sqrt(1/8)*r**(1.5-N)*sqrt(1+3*r*r-8*r*r*(1-r*r)/3)/((1-r)**2*(1+r))
 u=sqrt(sum(((N-j)*(N-j+1))**2/(2*j-1) for j in range(1,N)))/N
 v=sqrt(sum((N-i-j-k+1)**2/((2*i-1)*(2*j-1)*(2*k-1)) for i in range(1,N-1)for j in range(1,N-i) for k in range(1,N+1-i-j)))
 D=.1 if n==5 else 12/(n*n-1);A=1-D/2;w=n*(n*n-1)/6 +4*A*(n-2)
 L=12*A/(2 if n==6 else 1)
 b=[2*c,2*N-1, 2*u/sqrt(2*N-1),2/((4*A-3)*N*(2*N-1)),3*sqrt(N-1),sqrt(D)*v,1+8*L/3/(L-1) if n==5 else 4/3*(n-3)*L/(L-1)]
 print(n,round(w,2),round(sum(b),2),[round(x,1)for x in b],round(sum(b)/w,3))
