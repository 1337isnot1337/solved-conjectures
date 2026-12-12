from split import *
for n in range(5,17):
 delta= min(2,40/(n*n-4))
 W=n*(n*n-1)/6
 V=W*(n*n-4)/20
 S=sum((n-m)*m*(m*m-4)//3 for m in range(3,n))
 b,u,v,s=basics(n)
 E=(b+2*s*basics(n+1)[1]+sqrt(delta)*v+4*s*s/n)/3
 print(n,'credit',S/2,'cost',(n-1)/2+12*(n-2)+E,'E',E,'V',V,'W',W)
