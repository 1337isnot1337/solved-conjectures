def test(l,h,s=.75):
 a=min(1,(1+l)/2); A=min(1,(1+h)/2)
 D=4*s-1-h
 m=(1+(s+3*a)/2)/9
 M=(D+4*A)/(7*D+4)
 lower=[(s+(k-1)*a)/k for k in (1,2,3)]
 def bounds(p):
  return (p-M)/2,min((p-m)/(4*p-1-h),(p-m)/(6*p-1-3*h) if 6*p-1-3*h>0 else 10)
 def top(p,y):
  v=min(1,1-p-y,1-2*p+h-2*y)
  low,hi=bounds(p)
  return v*(low if v<0 else hi)
 testpoints=[-1.,1.]+[x for u in lower for x in (-u,h-u,(h-2*u)/2,1-u,(1-2*u+h)/2)]
 return min((m-y-sum(top(p,y) for p in lower[:k]),y,k) for y in testpoints for k in (2,3))
if __name__=='__main__':
 for k in range(50,131,5):print(k,min(test(j/100,j/100+.01) for j in range(k,k+5)))
