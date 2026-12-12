exec(open('roundpack.py').read().split('def check')[0])
H=1-x-y
cap=.35714
f=lambda p:np.maximum(p,2*p-(2-sqrt(2)))
def su(a,b,d,p):
 g=gain(a,b,d)
 return np.maximum(0,(p-g*f(p)-cap*np.minimum(1,2*p))/sqrt(H[a-1]*H[b-1]))
for a in range(1,q+1):
 total=np.zeros(4)
 for b in range(1,q+1):
  d=max(1,a+b-q)
  m=comb(a,d)*comb(q-a,b-d)
  if a==b==d:continue
  p=np.array([.5,.585786,.75,1])
  B=su(a,b,d,p)
  print(a,b,d,m,np.round(B,3),round(gain(a,b,d),3)) if a<=3 else None
  total+=m*B
 print('sum',a,np.round(total,3))
