from math import prod,comb
def counts(N,K=None):
 # D[n][d] total deranged partitions using signed? positive only, relaxing c
 a=[[0]*(N+1) for i in range(N+1)]
 a[0][0]=1
 for j in range(2,1+(K or N)):
  for i in range(j,N+1):
   for k in range(i+1):
    a[i][k]+=a[i-j][k]+(a[i-j][k-j] if k>=j else 0)
 return a
def minf(n,L):
 t=n-L;u,r=divmod(t,L)
 h=comb(n,L)
 for i in range(L):h*= (L-i)/(L-i+u+(i<r))
 return h
def E(n,d,A):
 L=n-d
 return sum(A[n][max(0,d-L+1):d+1])/minf(n,L)
if __name__=='__main__':
 N=280
 a=counts(N)
 for n in [18,20,22,24,26,28,30,35,40,45,50,55,60,70,80,100,125,150,200,250,280]:
  print(n,*(f'{E(n,round(t*n/100),a):.4g}' for t in [10,15,20,25,30,35,40,45,50,55,65,75,85]))
