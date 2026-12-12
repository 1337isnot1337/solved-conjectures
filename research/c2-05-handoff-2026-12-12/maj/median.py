from prob import *
@cache
def prob(a,b,c=0):
 return sum(comb(a,i)*comb(b,j)*2**(a-i+j) for i in range(0,a+1)for j in range(max(0,(a+2*b+c)//2+1-i),b+1))/3**(a+b)
def mx(k,c):
 return max((prob(a,b,c),a,b)for b in range(k+1)for a in range(k-b, max(k+13,2*k)+1)if min(k,a+b)+b>=1.5*k)
if __name__=='__main__':
 s=0
 for k in range(14):
  vals=[mx(k,c)for c in range(3)]
  F=max(vals[0][0]+vals[1][0]+vals[2][0],vals[1][0]*3)
  s+=F
  print(k,[[round(p,3),a,b] for p,a,b in vals],round(F,3),round(s,3))
