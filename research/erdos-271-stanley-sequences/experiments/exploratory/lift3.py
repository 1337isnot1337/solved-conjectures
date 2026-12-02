def stanley(n,N):
 A=[0,n];hit=1<<(2*n)
 for z in range(n+1,N):
  if hit>>z&1:continue
  for x in A:hit|=1<<(2*z-x)
  A.append(z)
 return A

def compare(n,N):
 S=stanley(n,N); C=stanley(1,N)
 P={3*x for x in S if 3*x<N}|{3*(n+x)+1 for x in C if 3*(n+x)+1<N}
 U=set(stanley(3*n,N))
 return min(U^P,default=None)
if __name__=='__main__':
 for n in range(1,41):
  print(n,compare(n,40000),flush=True)
