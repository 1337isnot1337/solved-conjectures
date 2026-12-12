from tube import *
for strategy in (0,1,2,3):
 for N in [69,86,70,87,71,72,88,63,62,61,60,59,73,74,75,76,77,78,79,89,90,91,92,93,94,95]:
  T='M'if N<80 else 'V'
  for j in (2,3,4,5,6,7,8,9,10,12):
   if (j*N)%2:continue
   r=(.9,.9,.95,.9)[strategy]
   b=mv(N,T,j,r,wide=strategy in [1,2])
   if strategy==2:
    for i in b:
     x,R=b[i]
     if x==0 and i>2:b[i]=(.05/(N+.0001),r)
   if strategy==3:
    for i in b:
     x,R=b[i]
     if i in [12,24,48,8,16,32] and x:
      h=round(x*4)*.25
      b[i]=(2*h-x,R)
   run(f'{N}{T}w{strategy}_{j}',N,b,bud=450)
