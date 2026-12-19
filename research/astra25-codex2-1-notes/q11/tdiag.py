from g import *
n=90
for k in range(5):
 print('k',k)
 for i in range(n,n+8):
  print(i,[g(*norm(i,j,k) if i%2 else norm(j,i,k))for j in range(i-2*k-3,i+2*k+4,2)])
